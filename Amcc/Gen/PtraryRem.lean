import Amcc.Gen.PtraryIns
import Amcc.Gen.TaryC

/-!
# `Ptrary`: `Remove`, `RemoveAll` (card `ptrary`)

`Remove(o, q)` compacts the array: every entry but `q`, in order, to the
front, and the count is what is left. `unique:Y` does it only when `q`'s
flag is set, clearing it first.

* `compact`: the compaction, from any memory holding the array `A`: the
  memory holds `A.filter (· != q)`, only the count and the block written.
* `remove_spec`: `unique:N` any `q`, `unique:Y` a row of the array: the rows
  `A.filter (· != q)` (for `unique:Y`, `A.erase q`, `remove_erase`), `q`'s
  flag clear. `remove_out`: `unique:Y`, flag clear: nothing happens.
* `removeAll_spec`: no rows; `unique:Y`: every row's flag clear.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.PtraryC

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.Rbtree (SepOn)
open Amcc.Gen.BheapC.Bh (toNat_ofNat ofNat_inj readMem_blk_wrP readMem_wrA_self rdP_wrP_other rdP_wrA_ne ev_add1)
open Amcc.Gen.ThashC (fld_nov root_nov keep_fld)

namespace Pa

variable (t : Pa)

/-- The representation without `unique:Y`'s conjunct. -/
def Base (m : Mem) (o : Path) (A : List Path) : Prop :=
  ∃ mx, rdP m o t.nN = some (.u32 (UInt32.ofNat A.length)) ∧ rdP m o t.mX = some (.u32 (UInt32.ofNat mx)) ∧
    ((mx = 0 ∧ rdP m o t.eE = some .null) ∨
     (0 < mx ∧ ∃ b, rdP m o t.eE = some (.ptr ⟨.blk b, []⟩) ∧ Arr m b mx A ∧ o.root ≠ .blk b)) ∧
    A.length ≤ mx ∧ mx ≤ 2 ^ 30

theorem rep_base {m : Mem} {o : Path} {A : List Path} :
    t.Rep m o A ↔ t.Base m o A ∧ (t.uniq = true → A.Nodup ∧ (∀ r ∈ A, rdP m r t.inl = some (.bool true)) ∧ SepOn o A) := by
  constructor
  · rintro ⟨mx, a, b, c, d, e, f⟩; exact ⟨⟨mx, a, b, c, d, e⟩, f⟩
  · rintro ⟨⟨mx, a, b, c, d, e⟩, f⟩; exact ⟨mx, a, b, c, d, e, f⟩

/-- A base representation through a memory agreeing on the owner's fields
and the block. -/
theorem base_frame {m m' : Mem} {o : Path} {A : List Path} (hb : t.Base m o A)
    (ho : ∀ f ∈ t.parFields, rdP m' o f = rdP m o f)
    (hblk : ∀ b, rdP m o t.eE = some (.ptr ⟨.blk b, []⟩) → readMem m' ⟨.blk b, []⟩ = readMem m ⟨.blk b, []⟩) :
    t.Base m' o A := by
  obtain ⟨mx, hn, hx, hc, hle, h30⟩ := hb
  refine ⟨mx, by rw [ho _ (by simp [parFields])]; exact hn, by rw [ho _ (by simp [parFields])]; exact hx, ?_, hle, h30⟩
  rcases hc with ⟨h0, h1⟩ | ⟨hpos, b, hE, ⟨vs, hvs, a1, a2, a3, a4⟩, hob⟩
  · exact Or.inl ⟨h0, by rw [ho _ (by simp [parFields])]; exact h1⟩
  · exact Or.inr ⟨hpos, b, by rw [ho _ (by simp [parFields])]; exact hE, ⟨vs, by rw [hblk b hE]; exact hvs, a1, a2, a3, a4⟩, hob⟩

/-- What the compaction writes: the count and the block. -/
def cW (m : Mem) (o : Path) (w : Path) : Prop := w = fldPath o t.nN ∨ t.blkW m o w

theorem cW_opW {m : Mem} {o : Path} {R : Path → Prop} {w : Path} (h : t.cW m o w) : t.opW m o R w := by
  rcases h with rfl | h
  · exact Or.inl ⟨t.nN, by simp [parFields], rfl⟩
  · exact Or.inr (Or.inr h)

/-- The compaction's statements. -/
theorem compact_eq : Ptrary.compactSS t.c =
    [ set (lv "_n") (t.c.rpf "n"), set (lv "_a") (t.c.rpf "elems")
    , .forN "_i" (.var "_n") (Stmt.block
        [ set (lv "_e") (.rd (Ptrary.at_ "_a" "_i"))
        , when (ne (rv "_e") (rv "row")) [set (Ptrary.at_ "_a" "_j") (rv "_e"), set (lv "_j") (add (rv "_j") (u32l 1))] ])
    , set (t.c.pf "n") (rv "_j") ] := rfl

theorem filter_take_succ (A : List Path) (q : Path) {k : Nat} (hk : k < A.length) :
    (A.take (k + 1)).filter (· != q) = (A.take k).filter (· != q) ++ (if A[k] != q then [A[k]] else []) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.filter_append]
  simp only [List.filter_cons, List.filter_nil]

/-- **The compaction**: from a memory holding the array `A` (with `|A| <
2^30`), the array becomes `A.filter (· != q)`; only the count and the block
are written; `elems` and `max` stay. -/
theorem compact {p : Program} {cc : Cl} {m : Mem} {o : Path} {A : List Path} {q : Path} (hb : t.Base m o A)
    {loc : Env} (hpar : loc.get? "parent" = some (.ptr o)) (hrow : loc.get? "row" = some (.ptr q))
    (hn : (loc.get? "_n").isSome) (hi : (loc.get? "_i").isSome) (hj : loc.get? "_j" = some (.u32 (UInt32.ofNat 0)))
    (ha : (loc.get? "_a").isSome) (he : (loc.get? "_e").isSome) :
    Ex p cc (Ptrary.compactSS t.c) (m.toStore loc) (fun σ o' => outV o' = none ∧ (t.Base σ.toMem o (A.filter (· != q)) ∧
      PWrites (t.cW m o) m σ.toMem ∧ (m.Fresh → σ.toMem.Fresh) ∧
      rdP σ.toMem o t.eE = rdP m o t.eE ∧ rdP σ.toMem o t.mX = rdP m o t.mX)) := by
  obtain ⟨mx, hnN, hmX, hcase, hle, hmx30⟩ := hb
  rw [compact_eq]
  refine s_var hn (ev_pq hpar hnN) ?_
  generalize hl1 : loc.set "_n" (.u32 (UInt32.ofNat A.length)) = loc1
  have h1 : ∀ y, y ≠ "_n" → loc1.get? y = loc.get? y := fun y hy => by rw [← hl1, Env.get?_set_ne _ hy]
  have h1n : loc1.get? "_n" = some (.u32 (UInt32.ofNat A.length)) := by
    rw [← hl1, Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hn; rw [hw]; rfl
  obtain ⟨vE, hvE⟩ := Option.isSome_iff_exists.mp (show (rdP m o t.eE).isSome by
    rcases hcase with ⟨-, h⟩ | ⟨-, b, h, -⟩ <;> rw [h] <;> rfl)
  refine s_var (by rw [h1 _ (by decide)]; exact ha) (ev_pq (by rw [h1 _ (by decide)]; exact hpar) hvE) ?_
  generalize hl2 : loc1.set "_a" vE = loc2
  have h2 : ∀ y, y ≠ "_a" → loc2.get? y = loc1.get? y := fun y hy => by rw [← hl2, Env.get?_set_ne _ hy]
  have h2a : loc2.get? "_a" = some vE := by
    rw [← hl2, Env.get?_set_self, h1 _ (by decide)]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ha; rw [hw]; rfl
  have h2n : loc2.get? "_n" = some (.u32 (UInt32.ofNat A.length)) := by rw [h2 _ (by decide)]; exact h1n
  have hpar2 : loc2.get? "parent" = some (.ptr o) := by rw [h2 _ (by decide), h1 _ (by decide)]; exact hpar
  have hrow2 : loc2.get? "row" = some (.ptr q) := by rw [h2 _ (by decide), h1 _ (by decide)]; exact hrow
  have hj2 : loc2.get? "_j" = some (.u32 (UInt32.ofNat 0)) := by rw [h2 _ (by decide), h1 _ (by decide)]; exact hj
  have hl30 : A.length < 2 ^ 30 + 1 := by omega
  -- the loop: block `b` (when there is one) holds `vs'`, whose first
  -- `|F|` entries are the kept rows `F` of the first `k`, and whose entries
  -- from `k` on are `A`'s
  let F : Nat → List Path := fun k => (A.take k).filter (· != q)
  let I : Nat → CSubset.Store → Prop := fun k σ => ∃ M loc', σ = M.toStore loc' ∧
      (∀ y, y ≠ "_i" → y ≠ "_e" → y ≠ "_j" → loc'.get? y = loc2.get? y) ∧ (loc'.get? "_i").isSome ∧
      (loc'.get? "_e").isSome ∧ loc'.get? "_j" = some (.u32 (UInt32.ofNat (F k).length)) ∧
      PWrites (t.cW m o) m M ∧ (m.Fresh → M.Fresh) ∧ (∀ P, (∀ b, vE = .ptr ⟨.blk b, []⟩ → P.root ≠ .blk b) → readMem M P = readMem m P) ∧
      (∀ b, vE = .ptr ⟨.blk b, []⟩ → ∃ vs', readMem M ⟨.blk b, []⟩ = some (.arr vs') ∧ vs'.length = mx ∧
        (∀ v ∈ vs', IsPtrV v) ∧ (∀ i (h : i < (F k).length), vs'[i]? = some (.ptr (F k)[i])) ∧
        ∀ i (h : i < A.length), k ≤ i → vs'[i]? = some (.ptr A[i]))
  have hFlen : ∀ k, (F k).length ≤ k := fun k => Nat.le_trans (List.length_filter_le _ _) (List.length_take_le _ _)
  refine ex_forN_inv (n := A.length) (by rw [evalIndex_var h2n, toNat_ofNat (by omega)]) I ?_
    ⟨m, loc2, rfl, fun _ _ _ _ => rfl, by rw [h2 _ (by decide), h1 _ (by decide)]; exact hi,
      by rw [h2 _ (by decide), h1 _ (by decide)]; exact he, by simpa [F] using hj2, PWrites.refl _ _, id, fun _ _ => rfl,
      fun b hb => by
        rcases hcase with ⟨-, h⟩ | ⟨-, b', h, ⟨vs, hvs, hvl, hvp, -, hcs⟩, -⟩
        · rw [h] at hvE; cases hvE; cases hb
        · rw [h] at hvE; cases hvE; cases hb
          exact ⟨vs, hvs, hvl, hvp, fun i hi' => by simp [F] at hi', fun i hi' _ => hcs i hi'⟩⟩ ?_
  · -- one step
    rintro k σ hk ⟨M, loc', rfl, hl', hi', he', hj', hpw, hfr, hout, hblk⟩
    rcases hcase with ⟨h0, -⟩ | ⟨-, b, hE, -, hob⟩
    · omega
    rw [hE] at hvE; cases hvE
    obtain ⟨vs', hvs', hvl', hvp', hpre, hsuf⟩ := hblk b rfl
    rw [toStore_setLocal]
    generalize hlk : loc'.set "_i" (.u32 (UInt32.ofNat k)) = lk
    have hlk_i : lk.get? "_i" = some (.u32 (UInt32.ofNat k)) := by
      rw [← hlk, Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hi'; rw [hw]; rfl
    have hlk_o : ∀ y, y ≠ "_i" → lk.get? y = loc'.get? y := fun y hy => by rw [← hlk, Env.get?_set_ne _ hy]
    have hka : lk.get? "_a" = some (.ptr ⟨.blk b, []⟩) := by
      rw [hlk_o _ (by decide), hl' _ (by decide) (by decide) (by decide)]; exact h2a
    have hkN : (UInt32.ofNat k).toNat = k := toNat_ofNat (by omega)
    have hbM : M.hp.get? b = some (.arr vs') := by rw [← ThashC.readMem_root]; exact hvs'
    have hAk := hsuf k hk (Nat.le_refl _)
    refine s_var (by rw [hlk_o _ (by decide)]; exact he') (ev_idx hka hlk_i hbM (by rw [hkN]; exact hAk)) ?_
    generalize hle' : lk.set "_e" (.ptr A[k]) = le
    have hle_e : le.get? "_e" = some (.ptr A[k]) := by
      rw [← hle', Env.get?_set_self, hlk_o _ (by decide)]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp he'; rw [hw]; rfl
    have hle_o : ∀ y, y ≠ "_e" → le.get? y = lk.get? y := fun y hy => by rw [← hle', Env.get?_set_ne _ hy]
    have hle_row : le.get? "row" = some (.ptr q) := by
      rw [hle_o _ (by decide), hlk_o _ (by decide), hl' _ (by decide) (by decide) (by decide)]; exact hrow2
    have hcmp : evalExpr (M.toStore le) (ne (rv "_e") (rv "row")) = .ok (.bool (A[k] != q)) :=
      ev_bin_ok (by decide) (by decide) (ev_var hle_e) (ev_var hle_row) rfl
    refine ex_when hcmp ?_
    have hFk : F (k + 1) = F k ++ (if A[k] != q then [A[k]] else []) := filter_take_succ A q hk
    by_cases hkq : (A[k] != q) = true
    · -- kept: written at `_j`
      simp only [hkq, if_true, List.cons_append, List.nil_append]
      have hjl : le.get? "_j" = some (.u32 (UInt32.ofNat (F k).length)) := by
        rw [hle_o _ (by decide), hlk_o _ (by decide)]; exact hj'
      have hla : le.get? "_a" = some (.ptr ⟨.blk b, []⟩) := by rw [hle_o _ (by decide)]; exact hka
      have hFkl := hFlen k
      have hjN : (UInt32.ofNat (F k).length).toNat = (F k).length := toNat_ofNat (by omega)
      have hx := x_set_idx (p := p) (c := cc) (m := M) hla hjl hbM (by rw [hjN, hvl']; omega) (ev_var hle_e)
      rw [hjN] at hx
      refine ex_cons hx ?_
      refine ex_cons (x_set_var hjl (ev_add1 hjl (by omega))) (ex_nil ⟨rfl, ?_⟩)
      have hbne : ∀ P : Path, P.root ≠ .blk b → readMem (wrA M b vs' (F k).length (.ptr A[k])) P = readMem M P :=
        fun P hP => ThashC.readMem_wrA_ne hP
      refine ⟨wrA M b vs' (F k).length (.ptr A[k]), _, rfl, fun y a1 a2 a3 => ?_, ?_, ?_, ?_, ?_, ?_, fun P hP => ?_,
        fun b' hb' => ?_⟩
      · rw [Env.get?_set_ne _ a3, hle_o _ a2, hlk_o _ a1]; exact hl' y a1 a2 a3
      · rw [Env.get?_set_ne _ (by decide), hle_o _ (by decide)]; rw [hlk_i]; rfl
      · rw [Env.get?_set_ne _ (by decide), hle_e]; rfl
      · rw [Env.get?_set_self, hjl, hFk]; simp [hkq]
      · exact ThashC.PWrites.wrA hpw (Or.inr ⟨b, hE, rfl⟩) _ _ _
      · exact fun h => ThashC.wrA_fresh (hfr h) (by rw [hbM]; rfl) _ _ _
      · rw [hbne P (hP b rfl)]; exact hout P hP
      · cases hb'
        refine ⟨vs'.set (F k).length (.ptr A[k]), readMem_wrA_self hvs' _ _, by simp [hvl'], fun v hv => ?_,
          fun i hi'' => ?_, fun i hi'' hki => ?_⟩
        · rcases List.mem_or_eq_of_mem_set hv with h | rfl
          · exact hvp' v h
          · trivial
        · simp only [hFk, hkq, if_true, List.length_append, List.length_singleton] at hi'' ⊢
          by_cases hil : i < (F k).length
          · rw [List.getElem?_set_ne (by omega), List.getElem_append_left hil]; exact hpre i hil
          · have : i = (F k).length := by omega
            subst this
            rw [List.getElem?_set_self (by omega), List.getElem_append_right (by omega)]; simp
        · rw [List.getElem?_set_ne (by omega)]; exact hsuf i hi'' (by omega)
    · -- dropped
      simp only [show (A[k] != q) = false by simpa using hkq, Bool.false_eq_true, if_false, List.nil_append]
      refine ex_nil ⟨rfl, M, le, rfl, fun y a1 a2 a3 => ?_, ?_, by rw [hle_e]; rfl, ?_, hpw, hfr, hout,
        fun b' hb' => ?_⟩
      · rw [hle_o _ a2, hlk_o _ a1]; exact hl' y a1 a2 a3
      · rw [hle_o _ (by decide), hlk_i]; rfl
      · rw [hle_o _ (by decide), hlk_o _ (by decide), hj', hFk]; simp [show (A[k] != q) = false by simpa using hkq]
      · cases hb'
        refine ⟨vs', hvs', hvl', hvp', fun i hi'' => ?_, fun i hi'' hki => hsuf i hi'' (by omega)⟩
        simp only [hFk, show (A[k] != q) = false by simpa using hkq, Bool.false_eq_true, if_false, List.append_nil] at hi'' ⊢
        exact hpre i hi''
  · -- the count
    rintro σ' ⟨M, loc', rfl, hl', -, -, hj', hpw, hfr, hout, hblk⟩
    rw [toStore_setLocal]
    have hFA : F A.length = A.filter (· != q) := by simp [F]
    rw [hFA] at hj' hblk
    have hpo : (loc'.set "_i" (.u32 (UInt32.ofNat A.length))).get? "parent" = some (.ptr o) := by
      rw [Env.get?_set_ne _ (by decide), hl' _ (by decide) (by decide) (by decide)]; exact hpar2
    have hjj : (loc'.set "_i" (.u32 (UInt32.ofNat A.length))).get? "_j" =
        some (.u32 (UInt32.ofNat (A.filter (· != q)).length)) := by
      rw [Env.get?_set_ne _ (by decide)]; exact hj'
    -- the owner's fields in `M`
    have hMo : ∀ f, rdP M o f = rdP m o f := fun f => by
      show readMem M (fldPath o f) = readMem m (fldPath o f)
      refine hout _ (fun b hb => ?_)
      rcases hcase with ⟨-, h⟩ | ⟨-, b', h, -, hob⟩
      · rw [h] at hvE; cases hvE; cases hb
      · rw [h] at hvE; cases hvE; cases hb; simpa [fldPath] using hob
    refine ex_cons (x_set_pq hpo (by rw [hMo]; exact hnN) (ev_var hjj)) (ex_nil ⟨rfl, ?_⟩)
    simp only [Mem.toStore_toMem]
    have hflen := List.length_filter_le (· != q) A
    have hne : ∀ f, f ≠ t.nN → rdP (wrP M o t.nN (.u32 (UInt32.ofNat (A.filter (· != q)).length))) o f = rdP m o f :=
      fun f hf => by rw [rdP_wrP_fld _ _ hf, hMo]
    refine ⟨⟨mx, rdP_wrP_self (by rw [hMo, hnN]; rfl) _, by rw [hne _ (Tary.pfN_ne (by decide))]; exact hmX, ?_, by omega, hmx30⟩,
      hpw.wrP (Or.inl rfl) _, fun h => ThashC.wrP_fresh (hfr h) _ _ _, hne _ (Tary.pfN_ne (by decide)),
      hne _ (Tary.pfN_ne (by decide))⟩
    rcases hcase with ⟨h0, h1⟩ | ⟨hpos, b, hE, -, hob⟩
    · exact Or.inl ⟨h0, by rw [hne _ (Tary.pfN_ne (by decide))]; exact h1⟩
    · rw [hE] at hvE; cases hvE
      obtain ⟨vs', hvs', hvl', hvp', hpre, -⟩ := hblk b rfl
      exact Or.inr ⟨hpos, b, by rw [hne _ (Tary.pfN_ne (by decide))]; exact hE,
        ⟨vs', by rw [readMem_blk_wrP hob]; exact hvs', hvl', hvp', by omega, hpre⟩, hob⟩

/-- `Remove`'s statements, by uniqueness. -/
def remSS : List Stmt :=
  if t.uniq then [when (rf "row" (Ptrary.inF t.c)) ([set (fx "row" (Ptrary.inF t.c)) (bl false)] ++ Ptrary.compactSS t.c)]
  else Ptrary.compactSS t.c

theorem rem_body : (Ptrary.removeDef t.c t.uniq).body = Stmt.block t.remSS := by
  unfold Ptrary.removeDef remSS FieldCtx.fnP; cases t.uniq <;> rfl

theorem rem_parent : stmtMentions "parent" (blk t.remSS) = true := by
  unfold remSS Ptrary.compactSS; cases t.uniq <;> rfl

/-- `Remove`'s locals. -/
def remLs : List LocalDef := [u32L "_n", u32L "_i", u32L "_j", Ptrary.arrL t.c "_a", ptrL "_e" t.c.elem]

theorem rem_frame {m : Mem} {o : Path} {A : List Path} {q : Path} (hown : OwnerAt t.c o) (hr : t.Rep m o A) :
    ∃ loc, buildFrame m (Ptrary.removeDef t.c t.uniq) (argsV t.c o ++ [.ptr q]) = .ok loc ∧
      loc.get? "parent" = some (.ptr o) ∧ loc.get? "row" = some (.ptr q) ∧ (loc.get? "_n").isSome ∧
      (loc.get? "_i").isSome ∧ loc.get? "_j" = some (.u32 (UInt32.ofNat 0)) ∧ (loc.get? "_a").isSome ∧
      (loc.get? "_e").isSome := by
  have hfr := frame_fnPV (c := t.c) (m := m) hown (t.rep_glob hr hown) (op := "Remove") (ps := [("row", t.c.eT)])
    (r := none) (ls := t.remLs) (body := t.remSS) t.rem_parent (by
      intro ld hld
      simp only [remLs, List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := [.ptr q]) rfl
  refine ⟨_, hfr, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [remLs] <;> pa_get hown

/-- **`Remove(o, q)`**, `q` a row of the array when `unique:Y`: the rows
`A.filter (· != q)`, `q`'s flag clear; only the owner's count, `q`'s flag
and the block are written. -/
theorem remove_spec (hv : t.Valid) {p : Program} (hlk : lookupFun p (t.c.fn "Remove") = .ok (Ptrary.removeDef t.c t.uniq))
    {m : Mem} {o : Path} {A : List Path} {q : Path} (hown : OwnerAt t.c o) (hr : t.Rep m o A)
    (hq : t.uniq = true → q ∈ A) (d : Nat) :
    ∃ m', callAt p d m (t.c.fn "Remove") (argsV t.c o ++ [.ptr q]) = .ok (m', none) ∧
      t.Rep m' o (A.filter (· != q)) ∧ (t.uniq = true → rdP m' q t.inl = some (.bool false)) ∧
      PWrites (t.opW m o (· = q)) m m' ∧ (m.Fresh → m'.Fresh) ∧
      rdP m' o t.eE = rdP m o t.eE ∧ rdP m' o t.mX = rdP m o t.mX := by
  obtain ⟨loc, hfr, hpar, hrow, hn, hi, hj, ha, he⟩ := t.rem_frame (q := q) hown hr
  obtain ⟨hb, huq⟩ := (t.rep_base).mp hr
  cases hu : t.uniq
  · obtain ⟨m', hc, hP⟩ := callAt_none (P := fun M => t.Base M o (A.filter (· != q)) ∧
        PWrites (t.cW m o) m M ∧ (m.Fresh → M.Fresh) ∧ rdP M o t.eE = rdP m o t.eE ∧ rdP M o t.mX = rdP m o t.mX)
      hlk hfr t.rem_body (by
        unfold remSS; rw [hu]; simp only [Bool.false_eq_true, if_false]
        exact t.compact hb hpar hrow hn hi hj ha he)
    obtain ⟨h1, h2, h3, h4, h5⟩ := hP
    refine ⟨m', hc, (t.rep_base).mpr ⟨h1, fun h => by rw [hu] at h; cases h⟩, (fun h => nomatch h),
      h2.mono (fun w hw => t.cW_opW hw), h3, h4, h5⟩
  · have hqA := hq hu
    obtain ⟨hnd, hfl, hsep⟩ := huq hu
    have hqf := hfl q hqA
    have hso : Sep o q := hsep o q (Or.inl rfl) (Or.inr hqA)
    -- the flag cleared: the array as it was
    generalize hm0 : wrP m q t.inl (.bool false) = m0
    have hk0 : ∀ x f, (q ≠ x ∨ f ≠ t.inl) → Sep q x → rdP m0 x f = rdP m x f := fun x f h hs => by
      rw [← hm0]; exact rdP_wrP_other hs h
    have hqb : ∀ b, rdP m o t.eE = some (.ptr ⟨.blk b, []⟩) → q.root ≠ .blk b := fun b hE => by
      obtain ⟨mx, -, -, hc, -⟩ := hr
      rcases hc with ⟨-, h⟩ | ⟨-, b0, hb0, ⟨vs0, hvs0, -, hvp0, -⟩, -⟩
      · rw [h] at hE; cases hE
      · rw [hb0] at hE; cases hE; exact t.row_root hvs0 hvp0 hqf
    have hb0 : t.Base m0 o A := t.base_frame hb
      (fun f hf => hk0 o f (Or.inr (Valid.inl_par t hv hf).symm) hso.symm)
      (fun b hE => by rw [← hm0]; exact readMem_blk_wrP (hqb b hE) _)
    have hE0 : rdP m0 o t.eE = rdP m o t.eE := hk0 o _ (Or.inr (Valid.inl_par t hv (by simp [parFields])).symm) hso.symm
    have hX0 : rdP m0 o t.mX = rdP m o t.mX := hk0 o _ (Or.inr (Valid.inl_par t hv (by simp [parFields])).symm) hso.symm
    have hrow0 : (loc).get? "row" = some (.ptr q) := hrow
    obtain ⟨m', hc, hP⟩ := callAt_none (P := fun M => t.Base M o (A.filter (· != q)) ∧
        PWrites (t.cW m0 o) m0 M ∧ (m0.Fresh → M.Fresh) ∧ rdP M o t.eE = rdP m0 o t.eE ∧ rdP M o t.mX = rdP m0 o t.mX)
      hlk hfr t.rem_body (by
        unfold remSS; rw [hu]; simp only [if_true]
        refine ex_when (ev_pq hrow hqf) ?_
        simp only [if_true, List.cons_append, List.nil_append, List.append_nil]
        refine ex_cons (x_set_pq hrow0 hqf rfl) ?_
        rw [hm0]
        exact t.compact hb0 hpar hrow hn hi hj ha he)
    obtain ⟨h1, h2, h3, h4, h5⟩ := hP
    -- a flag through the compaction
    have hkc : ∀ x, Sep o x → (∀ b, rdP m o t.eE = some (.ptr ⟨.blk b, []⟩) → x.root ≠ .blk b) →
        (rdP m0 x t.inl).isSome → rdP m' x t.inl = rdP m0 x t.inl := fun x hs hxb hx =>
      keep_fld h2 hx (fun w hw => by
        rcases hw with rfl | ⟨b, hbE, rfl⟩
        · exact fld_nov hs (fun _ => (Valid.inl_par t hv (by simp [parFields])).symm)
        · rw [hE0] at hbE; exact root_nov (hxb b hbE))
    have hqf0 : rdP m0 q t.inl = some (.bool false) := by rw [← hm0]; exact rdP_wrP_self (by rw [hqf]; rfl) _
    refine ⟨m', hc, (t.rep_base).mpr ⟨h1, fun _ => ⟨hnd.filter _, fun x hx => ?_, fun a c ha hc => ?_⟩⟩,
      fun _ => by rw [hkc q hso hqb (by rw [hqf0]; rfl)]; exact hqf0, ?_, fun hf => h3 (by rw [← hm0]; exact ThashC.wrP_fresh hf _ _ _),
      by rw [h4, hE0], by rw [h5, hX0]⟩
    · obtain ⟨hxA, hxq⟩ := List.mem_filter.mp hx
      have hxq' : q ≠ x := fun e => by subst e; simp at hxq
      have hsx : Sep o x := hsep o x (Or.inl rfl) (Or.inr hxA)
      have hxb : ∀ b, rdP m o t.eE = some (.ptr ⟨.blk b, []⟩) → x.root ≠ .blk b := fun b hE => by
        obtain ⟨mx, -, -, hc', -⟩ := hr
        rcases hc' with ⟨-, h⟩ | ⟨-, b0, hb0, ⟨vs0, hvs0, -, hvp0, -⟩, -⟩
        · rw [h] at hE; cases hE
        · rw [hb0] at hE; cases hE; exact t.row_root hvs0 hvp0 (hfl x hxA)
      have e0 : rdP m0 x t.inl = rdP m x t.inl := hk0 x _ (Or.inl hxq') (hsep q x (Or.inr hqA) (Or.inr hxA))
      rw [hkc x hsx hxb (by rw [e0, hfl x hxA]; rfl), e0]; exact hfl x hxA
    · exact hsep a c (by rcases ha with h | h; exact Or.inl h; exact Or.inr (List.mem_filter.mp h).1)
        (by rcases hc with h | h; exact Or.inl h; exact Or.inr (List.mem_filter.mp h).1)
    · have hpw0 : PWrites (t.opW m o (· = q)) m m0 := by
        rw [← hm0]; exact (PWrites.refl _ m).wrP (Or.inr (Or.inl ⟨q, rfl, rfl⟩)) _
      exact hpw0.trans (h2.mono (fun w hw => by
        rcases hw with rfl | ⟨b, hbE, rfl⟩
        · exact Or.inl ⟨t.nN, by simp [parFields], rfl⟩
        · exact Or.inr (Or.inr ⟨b, by rw [← hE0]; exact hbE, rfl⟩)))

/-- **`Remove(o, q)`, `unique:Y`, `q` a row of the array**: the rows `A.erase q`. -/
theorem remove_erase (hv : t.Valid) {p : Program} (hlk : lookupFun p (t.c.fn "Remove") = .ok (Ptrary.removeDef t.c t.uniq))
    (hu : t.uniq = true) {m : Mem} {o : Path} {A : List Path} {q : Path} (hown : OwnerAt t.c o) (hr : t.Rep m o A)
    (hq : q ∈ A) (d : Nat) :
    ∃ m', callAt p d m (t.c.fn "Remove") (argsV t.c o ++ [.ptr q]) = .ok (m', none) ∧
      t.Rep m' o (A.erase q) ∧ rdP m' q t.inl = some (.bool false) ∧
      PWrites (t.opW m o (· = q)) m m' ∧ (m.Fresh → m'.Fresh) ∧
      rdP m' o t.eE = rdP m o t.eE ∧ rdP m' o t.mX = rdP m o t.mX := by
  obtain ⟨m', hc, h1, h2, h3⟩ := t.remove_spec hv hlk hown hr (fun _ => hq) d
  have hnd := (((t.rep_base).mp hr).2 hu).1
  rw [← List.Nodup.erase_eq_filter hnd] at h1
  exact ⟨m', hc, h1, h2 hu, h3⟩

/-- **`Remove(o, q)`, `unique:Y`, `q`'s flag clear**: nothing happens. -/
theorem remove_out {p : Program} (hlk : lookupFun p (t.c.fn "Remove") = .ok (Ptrary.removeDef t.c t.uniq))
    (hu : t.uniq = true) {m : Mem} {o : Path} {A : List Path} {q : Path} (hown : OwnerAt t.c o) (hr : t.Rep m o A)
    (hq : rdP m q t.inl = some (.bool false)) (d : Nat) :
    callAt p d m (t.c.fn "Remove") (argsV t.c o ++ [.ptr q]) = .ok (m, none) := by
  obtain ⟨loc, hfr, hpar, hrow, -⟩ := t.rem_frame (q := q) hown hr
  obtain ⟨m', hc, rfl⟩ := callAt_none (P := fun m' => m' = m) hlk hfr t.rem_body (by
    unfold remSS; rw [hu]; simp only [if_true]
    refine ex_when (ev_pq hrow hq) ?_
    simp only [Bool.false_eq_true, if_false, List.nil_append]
    exact ex_nil ⟨rfl, rfl⟩)
  exact hc

/-! ## `RemoveAll` -/

/-- `RemoveAll`'s statements, `unique:Y`. -/
def remAllSS : List Stmt :=
  [ set (lv "_n") (t.c.rpf "n")
  , set (lv "_a") (t.c.rpf "elems")
  , .forN "_i" (.var "_n") (blk [set (lv "_e") (.rd (Ptrary.at_ "_a" "_i")), set (fx "_e" (Ptrary.inF t.c)) (bl false)])
  , set (t.c.pf "n") (u32l 0) ]

/-- The empty array after `n := 0`, from the array `A` at `m`. -/
theorem rep_nil {m M : Mem} {o : Path} {A : List Path} (hr : t.Rep m o A)
    (ho : ∀ f ∈ t.parFields, rdP M o f = rdP m o f)
    (hblk : ∀ b, rdP m o t.eE = some (.ptr ⟨.blk b, []⟩) → readMem M ⟨.blk b, []⟩ = readMem m ⟨.blk b, []⟩) :
    t.Rep (wrP M o t.nN (.u32 (UInt32.ofNat 0))) o [] := by
  obtain ⟨mx, hnN, hmX, hc, hle, h30, -⟩ := hr
  have hne : ∀ f ∈ t.parFields, f ≠ t.nN → rdP (wrP M o t.nN (.u32 (UInt32.ofNat 0))) o f = rdP m o f :=
    fun f hf h => by rw [rdP_wrP_fld _ _ h, ho f hf]
  refine ⟨mx, rdP_wrP_self (by rw [ho _ (by simp [parFields]), hnN]; rfl) _,
    by rw [hne _ (by simp [parFields]) (Tary.pfN_ne (by decide))]; exact hmX, ?_, by simp, h30,
    fun _ => ⟨List.nodup_nil, (fun r h => by cases h), fun a c ha hc => ?_⟩⟩
  · rcases hc with ⟨h0, h1⟩ | ⟨hpos, b, hE, ⟨vs, hvs, hvl, hvp, -, -⟩, hob⟩
    · exact Or.inl ⟨h0, by rw [hne _ (by simp [parFields]) (Tary.pfN_ne (by decide))]; exact h1⟩
    · exact Or.inr ⟨hpos, b, by rw [hne _ (by simp [parFields]) (Tary.pfN_ne (by decide))]; exact hE,
        ⟨vs, by rw [readMem_blk_wrP hob, hblk b hE]; exact hvs, hvl, hvp, by simp, fun i h => by simp at h⟩, hob⟩
  · rcases ha with rfl | h
    · rcases hc with rfl | h
      · exact Sep.refl _
      · cases h
    · cases h

/-- **`RemoveAll(o)`**: no rows; `unique:Y`: every row's flag clear; only
the owner's count and the rows' flags are written. -/
theorem removeAll_spec (hv : t.Valid) {p : Program}
    (hlk : lookupFun p (t.c.fn "RemoveAll") = .ok (Ptrary.removeAllDef t.c t.uniq))
    {m : Mem} {o : Path} {A : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o A) (d : Nat) :
    ∃ m', callAt p d m (t.c.fn "RemoveAll") (argsV t.c o) = .ok (m', none) ∧ t.Rep m' o [] ∧
      (t.uniq = true → ∀ q ∈ A, rdP m' q t.inl = some (.bool false)) ∧
      PWrites (t.opW m o (· ∈ A)) m m' ∧ (m.Fresh → m'.Fresh) := by
  have hnN := t.rep_n hr
  have hl := t.rep_len hr
  cases hu : t.uniq
  · obtain ⟨loc, hfr, hpar⟩ := reader_frame (c := t.c) hown (t.rep_glob hr hown) (op := "RemoveAll") (r := none)
      (body := [set (t.c.pf "n") (u32l 0)]) rfl
    have hlk' : lookupFun p (t.c.fn "RemoveAll") = .ok (t.c.fnP "RemoveAll" [] none [] [set (t.c.pf "n") (u32l 0)]) := by
      rw [hlk, hu]; rfl
    obtain ⟨m', hc, rfl⟩ := callAt_none (P := fun m' => m' = wrP m o t.nN (.u32 (UInt32.ofNat 0))) hlk' hfr rfl
      (ex_cons (x_set_pq hpar hnN rfl) (ex_nil ⟨rfl, rfl⟩))
    refine ⟨_, hc, t.rep_nil hr (fun _ _ => rfl) (fun _ _ => rfl), (fun h => nomatch h),
      (PWrites.refl _ m).wrP (Or.inl ⟨t.nN, by simp [parFields], rfl⟩) _, fun h => ThashC.wrP_fresh h _ _ _⟩
  · obtain ⟨hnd, hfl, hsep⟩ := ((t.rep_base).mp hr).2 hu
    have hfr := frame_fnPV (c := t.c) (m := m) hown (t.rep_glob hr hown) (op := "RemoveAll") (ps := [])
      (r := none) (ls := [u32L "_n", u32L "_i", Ptrary.arrL t.c "_a", ptrL "_e" t.c.elem]) (body := t.remAllSS) rfl (by
        intro ld hld
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hld
        rcases hld with rfl | rfl | rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
      (vs := []) rfl
    rw [List.append_nil] at hfr
    have hlk' : lookupFun p (t.c.fn "RemoveAll") = .ok (t.c.fnP "RemoveAll" [] none
        [u32L "_n", u32L "_i", Ptrary.arrL t.c "_a", ptrL "_e" t.c.elem] t.remAllSS) := by
      rw [hlk, hu]; rfl
    generalize hloc : frameOfV t.c o [] [] [u32L "_n", u32L "_i", Ptrary.arrL t.c "_a", ptrL "_e" t.c.elem] = loc at hfr
    have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; pa_get hown
    have hn : (loc.get? "_n").isSome := by rw [← hloc]; pa_get hown
    have hi : (loc.get? "_i").isSome := by rw [← hloc]; pa_get hown
    have ha : (loc.get? "_a").isSome := by rw [← hloc]; pa_get hown
    have he : (loc.get? "_e").isSome := by rw [← hloc]; pa_get hown
    obtain ⟨vE, hvE⟩ := Option.isSome_iff_exists.mp (show (rdP m o t.eE).isSome by
      obtain ⟨mx, -, -, hc, -⟩ := hr
      rcases hc with ⟨-, h⟩ | ⟨-, b, h, -⟩ <;> rw [h] <;> rfl)
    -- a row's block facts
    have hrb : ∀ b, rdP m o t.eE = some (.ptr ⟨.blk b, []⟩) → ∀ x ∈ A, x.root ≠ .blk b := fun b hE x hx => by
      obtain ⟨mx, -, -, hc, -⟩ := hr
      rcases hc with ⟨-, h⟩ | ⟨-, b0, hb0, ⟨vs0, hvs0, -, hvp0, -⟩, -⟩
      · rw [h] at hE; cases hE
      · rw [hb0] at hE; cases hE; exact t.row_root hvs0 hvp0 (hfl x hx)
    obtain ⟨m', hc, hP⟩ := callAt_none (P := fun M => t.Rep M o [] ∧ (∀ q ∈ A, rdP M q t.inl = some (.bool false)) ∧
        PWrites (t.opW m o (· ∈ A)) m M ∧ (m.Fresh → M.Fresh)) hlk' hfr rfl (by
      simp only [remAllSS]
      refine s_var hn (ev_pq hpar hnN) ?_
      generalize hl1 : loc.set "_n" (.u32 (UInt32.ofNat A.length)) = loc1
      have h1 : ∀ y, y ≠ "_n" → loc1.get? y = loc.get? y := fun y hy => by rw [← hl1, Env.get?_set_ne _ hy]
      have h1n : loc1.get? "_n" = some (.u32 (UInt32.ofNat A.length)) := by
        rw [← hl1, Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hn; rw [hw]; rfl
      refine s_var (by rw [h1 _ (by decide)]; exact ha) (ev_pq (by rw [h1 _ (by decide)]; exact hpar) hvE) ?_
      generalize hl2 : loc1.set "_a" vE = loc2
      have h2 : ∀ y, y ≠ "_a" → loc2.get? y = loc1.get? y := fun y hy => by rw [← hl2, Env.get?_set_ne _ hy]
      have h2a : loc2.get? "_a" = some vE := by
        rw [← hl2, Env.get?_set_self, h1 _ (by decide)]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ha; rw [hw]; rfl
      have h2n : loc2.get? "_n" = some (.u32 (UInt32.ofNat A.length)) := by rw [h2 _ (by decide)]; exact h1n
      have hpar2 : loc2.get? "parent" = some (.ptr o) := by rw [h2 _ (by decide), h1 _ (by decide)]; exact hpar
      let I : Nat → CSubset.Store → Prop := fun k σ => ∃ M loc', σ = M.toStore loc' ∧
          (∀ y, y ≠ "_i" → y ≠ "_e" → loc'.get? y = loc2.get? y) ∧ (loc'.get? "_i").isSome ∧ (loc'.get? "_e").isSome ∧
          (∀ f ∈ t.parFields, rdP M o f = rdP m o f) ∧
          (∀ b, rdP m o t.eE = some (.ptr ⟨.blk b, []⟩) → readMem M ⟨.blk b, []⟩ = readMem m ⟨.blk b, []⟩) ∧
          (∀ j (h : j < A.length), rdP M A[j] t.inl = some (.bool (decide (k ≤ j)))) ∧
          PWrites (t.opW m o (· ∈ A)) m M ∧ (m.Fresh → M.Fresh)
      refine ex_forN_inv (n := A.length) (by rw [evalIndex_var h2n, toNat_ofNat (by omega)]) I ?_
        ⟨m, loc2, rfl, fun _ _ _ => rfl, by rw [h2 _ (by decide), h1 _ (by decide)]; exact hi,
          by rw [h2 _ (by decide), h1 _ (by decide)]; exact he, fun _ _ => rfl, fun _ _ => rfl,
          fun j h => by rw [hfl _ (List.getElem_mem h)]; simp, PWrites.refl _ _, id⟩ ?_
      · rintro k σ hk ⟨M, loc', rfl, hl', hi', he', ho, hblk, hflg, hpw, hfrM⟩
        obtain ⟨b, vs, hE, hvs, hcs⟩ := t.rep_blk hr (by omega)
        rw [hE] at hvE; cases hvE
        rw [toStore_setLocal]
        generalize hlk : loc'.set "_i" (.u32 (UInt32.ofNat k)) = lk
        have hlk_i : lk.get? "_i" = some (.u32 (UInt32.ofNat k)) := by
          rw [← hlk, Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hi'; rw [hw]; rfl
        have hlk_o : ∀ y, y ≠ "_i" → lk.get? y = loc'.get? y := fun y hy => by rw [← hlk, Env.get?_set_ne _ hy]
        have hka : lk.get? "_a" = some (.ptr ⟨.blk b, []⟩) := by
          rw [hlk_o _ (by decide), hl' _ (by decide) (by decide)]; exact h2a
        have hbM : M.hp.get? b = some (.arr vs) := by rw [← ThashC.readMem_root, hblk b hE]; exact hvs
        have hkN : (UInt32.ofNat k).toNat = k := toNat_ofNat (by omega)
        refine s_var (by rw [hlk_o _ (by decide)]; exact he') (ev_idx hka hlk_i hbM (by rw [hkN]; exact hcs k hk)) ?_
        have hle_e : (lk.set "_e" (.ptr A[k])).get? "_e" = some (.ptr A[k]) := by
          rw [Env.get?_set_self, hlk_o _ (by decide)]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp he'; rw [hw]; rfl
        have hfk := hflg k hk
        refine ex_cons (x_set_pq hle_e hfk rfl) (ex_nil ⟨rfl, ?_⟩)
        have hAk := List.getElem_mem hk
        have hso : Sep A[k] o := (hsep o A[k] (Or.inl rfl) (Or.inr hAk)).symm
        refine ⟨wrP M A[k] t.inl (.bool false), _, rfl, fun y a1 a2 => ?_, ?_, by rw [hle_e]; rfl, fun f hf => ?_,
          fun b' hb' => ?_, fun j hj => ?_, ?_, fun h => ThashC.wrP_fresh (hfrM h) _ _ _⟩
        · rw [Env.get?_set_ne _ a2, hlk_o _ a1]; exact hl' y a1 a2
        · rw [Env.get?_set_ne _ (by decide), hlk_i]; rfl
        · rw [rdP_wrP_other hso (Or.inr (Valid.inl_par t hv hf).symm)]; exact ho f hf
        · rw [readMem_blk_wrP (hrb b' hb' _ hAk)]; exact hblk b' hb'
        · by_cases hjk : j = k
          · subst hjk; rw [rdP_wrP_self (by rw [hfk]; rfl)]; simp
          · have hne : A[k] ≠ A[j] := by
              have hp := List.pairwise_iff_getElem.mp hnd
              rcases Nat.lt_or_gt_of_ne hjk with h | h
              · exact fun e => hp j k hj hk h e.symm
              · exact hp k j hk hj h
            rw [rdP_wrP_other (hsep A[k] A[j] (Or.inr hAk) (Or.inr (List.getElem_mem hj))) (Or.inl hne), hflg j hj]
            simp only [Option.some.injEq, Value.bool.injEq, decide_eq_decide]; omega
        · exact hpw.wrP (Or.inr (Or.inl ⟨A[k], hAk, rfl⟩)) _
      · rintro σ' ⟨M, loc', rfl, hl', -, -, ho, hblk, hflg, hpw, hfrM⟩
        rw [toStore_setLocal]
        have hpo : (loc'.set "_i" (.u32 (UInt32.ofNat A.length))).get? "parent" = some (.ptr o) := by
          rw [Env.get?_set_ne _ (by decide), hl' _ (by decide) (by decide)]; exact hpar2
        refine ex_cons (x_set_pq hpo (by rw [ho _ (by simp [parFields])]; exact hnN) rfl) (ex_nil ⟨rfl, ?_⟩)
        simp only [Mem.toStore_toMem]
        refine ⟨t.rep_nil hr ho hblk, fun q hq => ?_, hpw.wrP (Or.inl ⟨t.nN, by simp [parFields], rfl⟩) _,
          fun h => ThashC.wrP_fresh (hfrM h) _ _ _⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
        rw [rdP_wrP_other (hsep o A[j] (Or.inl rfl) (Or.inr hq)) (Or.inr (Valid.inl_par t hv (by simp [parFields]))),
          hflg j hj]
        simp; omega)
    exact ⟨m', hc, hP.1, fun _ => hP.2.1, hP.2.2⟩

end Pa

end Amcc.Gen.PtraryC
