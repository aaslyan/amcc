import Amcc.Gen.BheapIns

/-!
# `Bheap`: `Remove`

`Remove(o, q)`, `q` in the heap at index `old` (its stored `idx`): its flag
cleared, the count down by one; unless `q` was last, the last row `e` goes
into the hole at `old`: `Upheap`, and `Downheap` if that did not move it,
then `e`'s `idx` and slot. `remove_spec`: the memory holds the set without
`q`; `q` is ready to go in again (flag clear, `idx` there, key unchanged);
only the owner's count, the rows' `idx`, `q`'s flag and the block are
written.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.BheapC

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.RbtreeC (encPtr decKey key_lt)
open Amcc.Gen.Rbtree (SepOn)
open Amcc.Gen.BheapModel (up down)
open Amcc.Gen.ThashC (fld_nov root_nov keep_fld)

/-- In a list without duplicates, erasing the element at `i` is erasing index `i`. -/
theorem erase_getElem_nodup {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List α} {i : Nat} (h : i < l.length), l.Nodup → l.erase l[i] = l.eraseIdx i
  | [], i, h, _ => by simp at h
  | a :: l, 0, _, _ => by simp
  | a :: l, i + 1, h, hnd => by
    rw [List.nodup_cons] at hnd
    have hi : i < l.length := by simpa using h
    have hne : a ≠ l[i] := fun e => hnd.1 (e ▸ List.getElem_mem hi)
    simp only [List.getElem_cons_succ, List.eraseIdx_cons_succ]
    rw [List.erase_cons_tail (by simpa using hne), erase_getElem_nodup hi hnd.2]

theorem eraseIdx_last {α : Type} (l : List α) : l.eraseIdx (l.length - 1) = l.take (l.length - 1) := by
  rw [List.eraseIdx_eq_take_drop_succ]
  cases l with
  | nil => rfl
  | cons a l => simp

theorem sepOn_erase {o : Path} {rs : List Path} (h : SepOn o rs) (q : Path) : SepOn o (rs.erase q) :=
  fun a b ha hb => h a b (ha.imp id (fun h => List.mem_of_mem_erase h)) (hb.imp id (fun h => List.mem_of_mem_erase h))

namespace Bh

variable (t : Bh)

/-- `Remove`'s statements when the row is in. -/
def remSS : List Stmt :=
  [ set (lv "_old") (rf "row" (Bheap.idxF t.c))
  , set (fx "row" (Bheap.inF t.c)) (bl false)
  , set (lv "_n") (sub (t.c.rpf "n") (u32l 1))
  , set (t.c.pf "n") (rv "_n")
  , when (ne (rv "_old") (rv "_n"))
    [ set (lv "_a") (t.c.rpf "elems")
    , set (lv "_e") (.rd (Bheap.at_ "_a" "_n"))
    , callTo "_ni" (t.c.fn "Upheap") (t.c.args ++ [rv "_e", rv "_old"])
    , when (eq (rv "_ni") (rv "_old")) [callTo "_ni" (t.c.fn "Downheap") (t.c.args ++ [rv "_e", rv "_old"])]
    , set (fx "_e" (Bheap.idxF t.c)) (rv "_ni")
    , set (Bheap.at_ "_a" "_ni") (rv "_e") ] ]

theorem rem_body : (Bheap.removeDef t.c).body = Stmt.block [when (rf "row" (Bheap.inF t.c)) t.remSS] := rfl

/-- **`Remove(o, q)`**, `q` in the set: the memory holds the set without
`q`; `q` is ready to go in again, its key unchanged; only the owner's count,
the rows' `idx`, `q`'s flag and the block are written; the block stays. -/
theorem remove_spec (hv : t.Valid) {p : Program} (hlk : lookupFun p (t.c.fn "Remove") = .ok (Bheap.removeDef t.c))
    (hlkU : lookupFun p (t.c.fn "Upheap") = .ok (Bheap.upheapDef t.c t.key))
    (hlkD : lookupFun p (t.c.fn "Downheap") = .ok (Bheap.downheapDef t.c t.key))
    {m : Mem} {o : Path} {rs : List Path} {q : Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (hq : q ∈ rs)
    (d : Nat) :
    ∃ m', callAt p (d + 1) m (t.c.fn "Remove") (argsV t.c o ++ [.ptr q]) = .ok (m', none) ∧
      t.Rep m' o (rs.erase q) ∧ t.Ready m' q ∧ rdP m' q t.key = rdP m q t.key ∧
      PWrites (t.opW m o (· ∈ rs)) m m' ∧ rdP m' o t.eE = rdP m o t.eE ∧ rdP m' o t.mX = rdP m o t.mX ∧ (m.Fresh → m'.Fresh) := by
  obtain ⟨hs, mx, hnN, hmX, hcase, hle, hmx30, hperm, hnd, hfl, hkey, hheap, hsep, hlen⟩ := hr
  have hqs : q ∈ hs := hperm.mem_iff.mpr hq
  have hlrs : hs.length = rs.length := hperm.length_eq
  obtain ⟨old, hold, hqo⟩ := List.getElem_of_mem hqs
  have hN : 0 < hs.length := by omega
  rcases hcase with ⟨h0, -⟩ | ⟨-, b, hE, hc, hob⟩
  · omega
  have hc0 := hc
  obtain ⟨vs, hvs, hvl, hvp, hAL, hcs⟩ := hc0
  have hroots : ∀ x ∈ hs, x.root ≠ .blk b := fun x hx => t.rep_root hc hx
  have hsepH : ∀ a, (a = o ∨ a ∈ hs) → ∀ c, (c = o ∨ c ∈ hs) → Sep a c := fun a ha c hc' =>
    hsep a c (ha.imp id (fun h => hperm.mem_iff.mp h)) (hc'.imp id (fun h => hperm.mem_iff.mp h))
  have hqix : rdP m q t.ix = some (.u32 (UInt32.ofNat old)) := by rw [← hqo]; exact (hcs old hold (by omega)).2
  have hg : ∀ g, t.c.glob = some g → ∃ v, Env.get? m.glb g = some v := by
    intro g hg'; have h := hown; unfold OwnerAt at h; rw [hg'] at h; subst h; exact glob_of_rdP hnN
  have hfr := frame_fnPV (c := t.c) (m := m) hown hg (op := "Remove") (ps := [("row", t.c.eT)])
    (r := none) (ls := [u32L "_old", u32L "_n", u32L "_ni", Bheap.arrL t.c "_a", ptrL "_e" t.c.elem])
    (body := [when (rf "row" (Bheap.inF t.c)) t.remSS]) (by unfold remSS FieldCtx.args; cases t.c.glob <;> rfl) (by
      intro ld hld
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := [.ptr q]) rfl
  generalize hloc : frameOfV t.c o [("row", t.c.eT)] [.ptr q]
    [u32L "_old", u32L "_n", u32L "_ni", Bheap.arrL t.c "_a", ptrL "_e" t.c.elem] = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by rw [← hloc]; bh_get hown
  have hrow : loc0.get? "row" = some (.ptr q) := by rw [← hloc]; bh_get hown
  have hsome : ∀ y ∈ ["_old", "_n", "_ni", "_a", "_e"], (loc0.get? y).isSome := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rw [← hloc]
    rcases hy with rfl | rfl | rfl | rfl | rfl <;> bh_get hown
  have hinq : rdP m q t.inl = some (.bool true) := hfl q hqs
  have hsoq : Sep o q := hsepH o (Or.inl rfl) q (Or.inr hqs)
  have hqroot : q.root ≠ .blk b := hroots q hqs
  obtain ⟨m', hcall, hP⟩ := callAt_none (P := fun m' => t.Rep m' o (rs.erase q) ∧ t.Ready m' q ∧
      rdP m' q t.key = rdP m q t.key ∧ PWrites (t.opW m o (· ∈ rs)) m m' ∧ rdP m' o t.eE = rdP m o t.eE ∧
      rdP m' o t.mX = rdP m o t.mX ∧ (m.Fresh → m'.Fresh)) hlk hfr rfl (by
    refine ex_when (ev_pq hrow hinq) ?_
    simp only [if_true, remSS, List.cons_append, List.nil_append]
    -- `_old = row.idx`; `row.in = false`
    refine s_var (hsome "_old" (by simp)) (ev_pq hrow hqix) ?_
    generalize hl1 : loc0.set "_old" (.u32 (UInt32.ofNat old)) = loc1
    have h1 : ∀ y, y ≠ "_old" → loc1.get? y = loc0.get? y := fun y hy => by rw [← hl1, Env.get?_set_ne _ hy]
    have h1old : loc1.get? "_old" = some (.u32 (UInt32.ofNat old)) := by
      rw [← hl1, Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_old" (by simp)); rw [hw]; rfl
    refine ex_cons (x_set_pq (by rw [h1 _ (by decide)]; exact hrow) hinq (rfl : evalExpr _ (bl false) = .ok (.bool false))) ?_
    generalize hm1 : wrP m q t.inl (.bool false) = m1
    -- what the flag write keeps: every other field of every row and the owner
    have k1 : ∀ x f, (x ≠ q ∨ f ≠ t.inl) → Sep q x → rdP m1 x f = rdP m x f := fun x f h hs' => by
      rw [← hm1]; exact rdP_wrP_other hs' (h.imp Ne.symm id)
    have hn1 : rdP m1 o t.nN = some (.u32 (UInt32.ofNat hs.length)) := by
      rw [k1 o _ (Or.inr (Valid.row_par t hv (by simp [rowFields]) (by simp [parFields])).symm) hsoq.symm]; exact hnN
    have hsub : evalExpr (m1.toStore loc1) (sub (t.c.rpf "n") (u32l 1)) = .ok (.u32 (UInt32.ofNat (hs.length - 1))) := by
      refine ev_bin_ok (by decide) (by decide) (ev_pq (by rw [h1 _ (by decide)]; exact hpar) hn1) rfl ?_
      rw [bin_sub_u32]; congr 2
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, toNat_ofNat (by omega)]; simp; omega),
        toNat_ofNat (by omega), toNat_ofNat (by omega)]; simp; omega
    refine s_var (by rw [h1 _ (by decide)]; exact hsome "_n" (by simp)) hsub ?_
    generalize hl2 : loc1.set "_n" (.u32 (UInt32.ofNat (hs.length - 1))) = loc2
    have h2 : ∀ y, y ≠ "_n" → loc2.get? y = loc1.get? y := fun y hy => by rw [← hl2, Env.get?_set_ne _ hy]
    have h2n : loc2.get? "_n" = some (.u32 (UInt32.ofNat (hs.length - 1))) := by
      rw [← hl2, Env.get?_set_self, h1 _ (by decide)]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_n" (by simp)); rw [hw]; rfl
    have h2par : loc2.get? "parent" = some (.ptr o) := by rw [h2 _ (by decide), h1 _ (by decide)]; exact hpar
    refine ex_cons (x_set_pq h2par hn1 (ev_var h2n)) ?_
    generalize hm2 : wrP m1 o t.nN (.u32 (UInt32.ofNat (hs.length - 1))) = m2
    have k2 : ∀ x f, (x ≠ o ∨ f ≠ t.nN) → Sep o x → rdP m2 x f = rdP m1 x f := fun x f h hs' => by
      rw [← hm2]; exact rdP_wrP_other hs' (h.imp Ne.symm id)
    -- the rows' fields but `q`'s flag, and the owner's but `n`, as in `m`
    have r2 : ∀ x ∈ hs, ∀ f ∈ t.rowFields, (x ≠ q ∨ f ≠ t.inl) → rdP m2 x f = rdP m x f := fun x hx f hf h => by
      rw [k2 x f (Or.inr (Valid.row_par t hv hf (by simp [parFields]))) (hsepH o (Or.inl rfl) x (Or.inr hx)),
        k1 x f h (hsepH q (Or.inr hqs) x (Or.inr hx))]
    have o2 : ∀ f ∈ t.parFields, f ≠ t.nN → rdP m2 o f = rdP m o f := fun f hf h => by
      rw [k2 o f (Or.inr h) (Sep.refl _), k1 o f (Or.inr (Valid.row_par t hv (by simp [rowFields]) hf).symm) hsoq.symm]
    have hE2 : rdP m2 o t.eE = some (.ptr ⟨.blk b, []⟩) := by rw [o2 _ (by simp [parFields]) hv.eE_nN]; exact hE
    have hb2 : readMem m2 ⟨.blk b, []⟩ = some (.arr vs) := by
      rw [← hm2, readMem_blk_wrP hob, ← hm1, readMem_blk_wrP hqroot]; exact hvs
    have hnN2 : rdP m2 o t.nN = some (.u32 (UInt32.ofNat (hs.length - 1))) := by
      rw [← hm2]; exact rdP_wrP_self (by rw [hn1]; rfl) _
    have hf2 : m.Fresh → m2.Fresh := fun h => by rw [← hm2, ← hm1]; exact ThashC.wrP_fresh (ThashC.wrP_fresh h _ _ _) _ _ _
    have hpw2 : PWrites (t.opW m o (· ∈ rs)) m m2 := by
      rw [← hm2, ← hm1]
      exact ((PWrites.refl _ m).wrP (Or.inr (Or.inl ⟨q, t.inl, hq, by simp [wFields], rfl⟩)) _).wrP
        (Or.inl ⟨t.nN, by simp [parFields], rfl⟩) _
    -- `q` after: ready, its key the same
    have hready : ∀ M, (∀ f ∈ t.rowFields, rdP M q f = rdP m2 q f) → t.Ready M q ∧ rdP M q t.key = rdP m q t.key := by
      intro M hM
      have hk : rdP M q t.key = rdP m q t.key := by
        rw [hM _ (by simp [rowFields]), r2 q hqs _ (by simp [rowFields]) (Or.inr hv.key_inl)]
      refine ⟨⟨?_, ?_, ?_⟩, hk⟩
      · rw [hM _ (by simp [rowFields]), ← hm2, rdP_wrP_other hsoq (Or.inr (Valid.row_par t hv (by simp [rowFields])
          (by simp [parFields]))), ← hm1]
        exact rdP_wrP_self (by rw [hinq]; rfl) _
      · rw [hM _ (by simp [rowFields]), r2 q hqs _ (by simp [rowFields]) (Or.inr hv.ix_inl), hqix]; rfl
      · unfold keyN; rw [hk]; exact hkey q hqs
    -- `_old != _n`
    have hne : evalExpr (m2.toStore loc2) (ne (rv "_old") (rv "_n")) =
        .ok (.bool (UInt32.ofNat old != UInt32.ofNat (hs.length - 1))) :=
      ev_bin_ok (by decide) (by decide) (ev_var (by rw [h2 _ (by decide)]; exact h1old)) (ev_var h2n) rfl
    by_cases hlast : old = hs.length - 1
    · -- `q` was last: the array is the first `n - 1` rows
      rw [hlast] at hne
      refine ex_when hne ?_
      simp only [bne_self_eq_false, Bool.false_eq_true, if_false]
      refine ex_nil ⟨rfl, ?_⟩
      simp only [Mem.toStore_toMem]
      have hA : hs.take (hs.length - 1) = hs.eraseIdx old := by rw [hlast, eraseIdx_last]
      have hqA : q ∉ hs.take (hs.length - 1) := by
        rw [hA, ← hqo, ← erase_getElem_nodup hold hnd]; exact fun h => (List.Nodup.mem_erase_iff hnd).mp h |>.1 rfl
      have hperm' : (hs.take (hs.length - 1)).Perm (rs.erase q) := by
        rw [hA, ← erase_getElem_nodup hold hnd, hqo]; exact hperm.erase q
      have hmemA : ∀ x ∈ hs.take (hs.length - 1), x ∈ hs ∧ x ≠ q := fun x hx =>
        ⟨List.mem_of_mem_take hx, fun e => hqA (e ▸ hx)⟩
      have hkA : ∀ x ∈ hs.take (hs.length - 1), t.keyN m2 x = t.keyN m x := fun x hx => by
        unfold keyN; rw [r2 x (hmemA x hx).1 _ (by simp [rowFields]) (Or.inl (hmemA x hx).2)]
      refine ⟨⟨hs.take (hs.length - 1), mx, by rw [hnN2]; simp, by rw [o2 _ (by simp [parFields]) hv.nN_mX.symm]; exact hmX,
        Or.inr ⟨by omega, b, hE2, ⟨vs, hb2, hvl, hvp, by simp; omega, fun i hi _ => ?_⟩, hob⟩, by simp; omega, hmx30,
        hperm', hnd.sublist (List.take_sublist _ _), fun x hx => ?_, fun x hx => by rw [hkA x hx]; exact hkey x (hmemA x hx).1,
        BheapModel.heap_congr _ (BheapModel.heap_take _ hheap _) (fun x hx => by unfold kf; rw [hkA x hx]),
        sepOn_erase hsep q, by rw [List.length_erase_of_mem hq]; omega⟩, ?_⟩
      · have hi' : i < hs.length := by simp at hi; omega
        simp only [List.getElem_take]
        refine ⟨(hcs i hi' (by omega)).1, ?_⟩
        rw [r2 _ (List.getElem_mem hi') _ (by simp [rowFields]) (Or.inr hv.ix_inl)]
        exact (hcs i hi' (by omega)).2
      · rw [r2 x (hmemA x hx).1 _ (by simp [rowFields]) (Or.inl (hmemA x hx).2)]; exact hfl x (hmemA x hx).1
      · exact ⟨(hready m2 (fun _ _ => rfl)).1, (hready m2 (fun _ _ => rfl)).2, hpw2,
          o2 _ (by simp [parFields]) hv.eE_nN, o2 _ (by simp [parFields]) hv.nN_mX.symm, hf2⟩
    -- `q` was not last: the last row into the hole
    have hlt' : old < hs.length - 1 := by omega
    have hne' : (UInt32.ofNat old != UInt32.ofNat (hs.length - 1)) = true := by
      rw [bne_iff_ne]; intro e; exact hlast (ofNat_inj (by omega) (by omega) e)
    rw [hne'] at hne
    refine ex_when hne ?_
    simp only [if_true, List.cons_append, List.nil_append]
    refine s_var (by rw [h2 _ (by decide), h1 _ (by decide)]; exact hsome "_a" (by simp)) (ev_pq h2par hE2) ?_
    generalize hl3 : loc2.set "_a" (.ptr ⟨.blk b, []⟩) = loc3
    have h3 : ∀ y, y ≠ "_a" → loc3.get? y = loc2.get? y := fun y hy => by rw [← hl3, Env.get?_set_ne _ hy]
    have h3a : loc3.get? "_a" = some (.ptr ⟨.blk b, []⟩) := by
      rw [← hl3, Env.get?_set_self, h2 _ (by decide), h1 _ (by decide)]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_a" (by simp)); rw [hw]; rfl
    -- `_e = a[_n]`
    have hNl : hs.length - 1 < hs.length := by omega
    generalize he : hs[hs.length - 1] = e
    have hlc := hcs (hs.length - 1) hNl (by omega)
    rw [he] at hlc
    have heH : e ∈ hs := he ▸ List.getElem_mem hNl
    refine s_var (by rw [h3 _ (by decide), h2 _ (by decide), h1 _ (by decide)]; exact hsome "_e" (by simp))
      (ev_idx h3a (by rw [h3 _ (by decide)]; exact h2n) (by rw [← ThashC.readMem_root]; exact hb2)
        (by rw [toNat_ofNat (by omega)]; exact hlc.1)) ?_
    generalize hl4 : loc3.set "_e" (.ptr e) = loc4
    have h4 : ∀ y, y ≠ "_e" → loc4.get? y = loc3.get? y := fun y hy => by rw [← hl4, Env.get?_set_ne _ hy]
    have h4e : loc4.get? "_e" = some (.ptr e) := by
      rw [← hl4, Env.get?_set_self, h3 _ (by decide), h2 _ (by decide), h1 _ (by decide)]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_e" (by simp)); rw [hw]; rfl
    have h4old : loc4.get? "_old" = some (.u32 (UInt32.ofNat old)) := by
      rw [h4 _ (by decide), h3 _ (by decide), h2 _ (by decide)]; exact h1old
    have h4par : loc4.get? "parent" = some (.ptr o) := by rw [h4 _ (by decide), h3 _ (by decide)]; exact h2par
    have h4a : loc4.get? "_a" = some (.ptr ⟨.blk b, []⟩) := by rw [h4 _ (by decide)]; exact h3a
    -- the array without its last, the hole at `old`; the rows but `q` and `e`
    generalize hAdef : hs.take (hs.length - 1) = A
    have hAl : A.length = hs.length - 1 := by rw [← hAdef]; simp
    have hAget : ∀ i (h : i < A.length), A[i] = hs[i]'(by omega) := fun i h => by
      subst hAdef; simp
    have hix : ∀ i (h : i < hs.length), rdP m hs[i] t.ix = some (.u32 (UInt32.ofNat i)) := fun i h =>
      (hcs i h (by omega)).2
    have hneq : ∀ i (h : i < A.length), i ≠ old → A[i] ≠ q := fun i h hio => by
      rw [hAget i h, ← hqo]; exact t.ne_of_idx (hix i (by omega)) (hix old hold) (by omega) (by omega) hio
    have hnee : ∀ i (h : i < A.length), A[i] ≠ e := fun i h => by
      rw [hAget i h, ← he]; exact t.ne_of_idx (hix i (by omega)) (hix _ hNl) (by omega) (by omega) (by omega)
    have heq : e ≠ q := by
      rw [← he, ← hqo]; exact t.ne_of_idx (hix _ hNl) (hix old hold) (by omega) (by omega) (by omega)
    generalize hRdef : A.erase q = R
    have hRH : ∀ x ∈ R, x ∈ hs ∧ x ≠ q ∧ x ≠ e := by
      intro x hx
      rw [← hRdef] at hx
      have hxA := List.mem_of_mem_erase hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxA
      refine ⟨by rw [hAget i hi]; exact List.getElem_mem _, fun hq' => ?_, hnee i hi⟩
      have hio : i = old := Classical.byContradiction fun hne2 => hneq i hi hne2 hq'
      subst hio
      have hnd' : A.Nodup := by rw [← hAdef]; exact hnd.sublist (List.take_sublist _ _)
      rw [hq'] at hx; exact (List.Nodup.mem_erase_iff hnd').mp hx |>.1 rfl
    have hInR : InR R A old := fun i hi hio => by
      rw [← hRdef]; exact (List.mem_erase_of_ne (hneq i hi hio)).mpr (List.getElem_mem hi)
    have hcA : t.Cons m2 b mx A old := by
      refine ⟨vs, hb2, hvl, hvp, by omega, fun i hi hio => ?_⟩
      rw [hAget i hi]
      refine ⟨(hcs i (by omega) (by omega)).1, ?_⟩
      rw [r2 _ (List.getElem_mem _) _ (by simp [rowFields]) (Or.inr hv.ix_inl)]; exact hix i (by omega)
    have hmemR : ∀ x ∈ e :: R, x ∈ hs := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact heH
      · exact (hRH x hx).1
    have hkey2 : ∀ x ∈ hs, x ≠ q → t.keyN m2 x = t.keyN m x := fun x hx hxq => by
      unfold keyN; rw [r2 x hx _ (by simp [rowFields]) (Or.inl hxq)]
    have hneR : ∀ x ∈ e :: R, x ≠ q := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact heq
      · exact (hRH x hx).2.1
    -- `Upheap(e, old)`
    have hU := t.upheap_call hv hlkU hown hE2 (R := R) (x := e) hcA (by omega) hmx30 hInR
      (fun x hx => hroots x (hmemR x hx)) (fun a ha c hc' => hsepH a (Or.inr (hmemR a ha)) c (Or.inr (hmemR c hc')))
      (fun x hx => by rw [hkey2 x (hmemR x hx) (hneR x hx)]; exact hkey x (hmemR x hx)) d
    obtain ⟨m3, hcU, hc3, hR3, hpw3, hf3⟩ := hU
    let K := t.kf m
    have hKA : ∀ a, (a = e ∨ a ∈ A) → a ∈ hs ∧ a ≠ q ∨ a = q := fun a ha => by
      rcases ha with rfl | ha
      · exact Or.inl ⟨heH, heq⟩
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
        by_cases hio : i = old
        · subst hio; right; rw [hAget]; exact hqo
        · exact Or.inl ⟨by rw [hAget i hi]; exact List.getElem_mem _, hneq i hi hio⟩
    have hk2K : ∀ a, (a = e ∨ a ∈ A) → t.kf m2 a = K a := fun a ha => by
      unfold kf
      rcases hKA a ha with ⟨hah, haq⟩ | rfl
      · rw [hkey2 a hah haq]; rfl
      · unfold keyN; rw [r2 a hqs _ (by simp [rowFields]) (Or.inr hv.key_inl)]; rfl
    rw [BheapModel.up_congr K hk2K] at hcU hc3 hR3
    generalize hUdef : up K e A old = U at hcU hc3 hR3
    obtain ⟨U1, Un⟩ := U
    simp only at hcU hc3 hR3
    have hUn : Un ≤ old := by have := BheapModel.up_le K (x := e) (i := old) (A := A); rw [hUdef] at this; exact this
    have hU1l : U1.length = A.length := by
      have := BheapModel.up_length K (x := e) (i := old) (A := A); rw [hUdef] at this; exact this
    have hrm := BheapModel.remove_heap K hheap (old := old) (by omega)
    simp only [he, hAdef, hUdef] at hrm
    refine ex_call_to (by rw [h4 _ (by decide), h3 _ (by decide), h2 _ (by decide), h1 _ (by decide)]; exact hsome "_ni" (by simp))
      (args_two h4par h4e h4old) hcU ?_
    generalize hl5 : loc4.set "_ni" (.u32 (UInt32.ofNat Un)) = loc5
    have h5 : ∀ y, y ≠ "_ni" → loc5.get? y = loc4.get? y := fun y hy => by rw [← hl5, Env.get?_set_ne _ hy]
    have h5ni : loc5.get? "_ni" = some (.u32 (UInt32.ofNat Un)) := by
      rw [← hl5, Env.get?_set_self, h4 _ (by decide), h3 _ (by decide), h2 _ (by decide), h1 _ (by decide)]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_ni" (by simp)); rw [hw]; rfl
    -- what a walk keeps
    have kw : ∀ {M M' : Mem}, PWrites (t.walkW R b) M M' → ∀ x f, (x = o ∨ x ∈ hs) → (x ∈ R → f ≠ t.ix) →
        x.root ≠ .blk b → (rdP M x f).isSome → rdP M' x f = rdP M x f := fun hw x f hx hf hb' hs' =>
      t.keep_walk hw (fun r hr => hsepH r (Or.inr (hRH r hr).1) x hx) hf hb' hs'
    have hRq : q ∉ R := fun h => (hRH q h).2.1 rfl
    have hRe : e ∉ R := fun h => (hRH e h).2.2 rfl
    -- a row of the set's field in `m2`, readable
    have hrd2 : ∀ x ∈ hs, ∀ f ∈ t.rowFields, (x ≠ q ∨ f ≠ t.inl) → (rdP m2 x f).isSome := by
      intro x hx f hf h
      rw [r2 x hx f hf h]
      simp only [rowFields, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · have := hkey x hx; unfold keyN at this; cases h' : rdP m x t.key <;> simp_all [decKey]
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; rw [hix i hi]; rfl
      · rw [hfl x hx]; rfl
    have hqinl2 : rdP m2 q t.inl = some (.bool false) := by
      rw [← hm2, rdP_wrP_other hsoq (Or.inr (Valid.row_par t hv (by simp [rowFields]) (by simp [parFields]))), ← hm1]
      exact rdP_wrP_self (by rw [hinq]; rfl) _
    have hrdq : ∀ f ∈ t.rowFields, (rdP m2 q f).isSome := fun f hf => by
      by_cases hfi : f = t.inl
      · subst hfi; rw [hqinl2]; rfl
      · exact hrd2 q hqs f hf (Or.inr hfi)
    -- the tail: `e`'s `idx`, its slot
    have kfin : ∀ (M : Mem) (Af : List Path) (nf : Nat) (loc' : Env), loc'.get? "_ni" = some (.u32 (UInt32.ofNat nf)) →
        (∀ y, y ≠ "_ni" → loc'.get? y = loc4.get? y) → t.Cons M b mx Af nf → InR R Af nf → Af.length = A.length →
        nf < A.length → PWrites (t.walkW R b) m2 M → (m2.Fresh → M.Fresh) →
        BheapModel.Heap K (Af.set nf e) → (Af.set nf e).Perm (hs.eraseIdx old) →
        Ex p (cl p d) [set (fx "_e" (Bheap.idxF t.c)) (rv "_ni"), set (Bheap.at_ "_a" "_ni") (rv "_e")] (M.toStore loc')
          (fun σ o' => outV o' = none ∧ (t.Rep σ.toMem o (rs.erase q) ∧ t.Ready σ.toMem q ∧
            rdP σ.toMem q t.key = rdP m q t.key ∧ PWrites (t.opW m o (· ∈ rs)) m σ.toMem ∧
            rdP σ.toMem o t.eE = rdP m o t.eE ∧ rdP σ.toMem o t.mX = rdP m o t.mX ∧ (m.Fresh → σ.toMem.Fresh))) := by
      intro M Af nf loc' hni hlo hcM hRM hAfl hnf hpwM hfM hH hPF
      have heM : loc'.get? "_e" = some (.ptr e) := by rw [hlo _ (by decide)]; exact h4e
      have haM : loc'.get? "_a" = some (.ptr ⟨.blk b, []⟩) := by rw [hlo _ (by decide)]; exact h4a
      have heix : rdP M e t.ix = some (.u32 (UInt32.ofNat (hs.length - 1))) := by
        rw [kw hpwM e t.ix (Or.inr heH) (fun h => absurd h hRe) (hroots e heH)
            (hrd2 e heH _ (by simp [rowFields]) (Or.inl heq)), r2 e heH _ (by simp [rowFields]) (Or.inl heq)]
        exact hlc.2
      refine ex_cons (x_set_pq heM heix (ev_var hni)) ?_
      obtain ⟨vM, hvM, hvMl, hvMp, hAfL, hcsM⟩ := id hcM
      have hb5 : readMem (wrP M e t.ix (.u32 (UInt32.ofNat nf))) ⟨.blk b, []⟩ = some (.arr vM) := by
        rw [readMem_blk_wrP (hroots e heH)]; exact hvM
      refine ex_cons (x_set_idx (t := "_a") (i := "_ni") haM hni (by rw [← ThashC.readMem_root]; exact hb5)
        (by rw [toNat_ofNat (by omega), hvMl]; omega) (ev_var heM)) ?_
      rw [toNat_ofNat (by omega)]
      generalize hm6 : wrA (wrP M e t.ix (.u32 (UInt32.ofNat nf))) b vM nf (.ptr e) = m6
      -- reads in `m6`
      have r6 : ∀ x f, (x = o ∨ x ∈ hs) → (x = e → f ≠ t.ix) → x.root ≠ .blk b → rdP m6 x f = rdP M x f :=
        fun x f hx hf hb' => by
          rw [← hm6, rdP_wrA_ne hb']
          by_cases hxe : x = e
          · subst hxe; exact rdP_wrP_fld _ _ (hf rfl) _
          · exact rdP_wrP_other (hsepH e (Or.inr heH) x hx) (Or.inl (Ne.symm hxe))
      have hFmem : ∀ x ∈ Af.set nf e, x ∈ hs ∧ x ≠ q := fun x hx => by
        rcases hRM.mem_set hx with rfl | hx'
        · exact ⟨heH, heq⟩
        · exact ⟨(hRH x hx').1, (hRH x hx').2.1⟩
      -- a row of the result: its fields but `idx` as in `m`
      have hrowK : ∀ x ∈ Af.set nf e, ∀ f ∈ t.rowFields, f ≠ t.ix → rdP m6 x f = rdP m x f := fun x hx f hf hfi => by
        obtain ⟨hxh, hxq⟩ := hFmem x hx
        rw [r6 x f (Or.inr hxh) (fun _ => hfi) (hroots x hxh),
          kw hpwM x f (Or.inr hxh) (fun _ => hfi) (hroots x hxh) (hrd2 x hxh f hf (Or.inl hxq)),
          r2 x hxh f hf (Or.inl hxq)]
      -- `q`'s fields as in `m2`
      have hq6 : ∀ f ∈ t.rowFields, rdP m6 q f = rdP m2 q f := fun f hf => by
        rw [r6 q f (Or.inr hqs) (fun h => absurd h.symm heq) hqroot]
        exact kw hpwM q f (Or.inr hqs) (fun h => absurd h hRq) hqroot (hrdq f hf)
      have hoK : ∀ f ∈ t.parFields, rdP m6 o f = rdP m2 o f := fun f hf => by
        have hfr : (rdP m2 o f).isSome := by
          simp only [parFields, List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl
          · rw [hE2]; rfl
          · rw [hnN2]; rfl
          · rw [o2 _ (by simp [parFields]) hv.nN_mX.symm, hmX]; rfl
        rw [r6 o f (Or.inl rfl) (fun _ e' => Valid.row_par t hv (by simp [rowFields]) hf e'.symm) hob,
          kw hpwM o f (Or.inl rfl) (fun _ e' => Valid.row_par t hv (by simp [rowFields]) hf e'.symm) hob hfr]
      have hkF : ∀ x ∈ Af.set nf e, t.keyN m6 x = t.keyN m x := fun x hx => by
        unfold keyN; rw [hrowK x hx _ (by simp [rowFields]) hv.key_ix]
      have hPF' : (Af.set nf e).Perm (rs.erase q) := by
        refine hPF.trans ?_
        rw [← erase_getElem_nodup hold hnd, hqo]; exact hperm.erase q
      refine ex_nil ⟨rfl, ?_⟩
      simp only [Mem.toStore_toMem]
      refine ⟨⟨Af.set nf e, mx, ?_, ?_, Or.inr ⟨by omega, b, ?_, ⟨vM.set nf (.ptr e), ?_, by simp [hvMl], ?_, by simp; omega,
          fun i hi _ => ?_⟩, hob⟩, by simp; omega, hmx30, hPF', ?_, fun x hx => ?_, fun x hx => ?_, ?_,
          sepOn_erase hsep q, by rw [List.length_erase_of_mem hq]; omega⟩, (hready m6 hq6).1, (hready m6 hq6).2, ?_, ?_, ?_, ?_⟩
      · rw [hoK _ (by simp [parFields]), hnN2]; simp [hAfl, hAl]
      · rw [hoK _ (by simp [parFields]), o2 _ (by simp [parFields]) hv.nN_mX.symm]; exact hmX
      · rw [hoK _ (by simp [parFields])]; exact hE2
      · rw [← hm6]; exact readMem_wrA_self hb5 _ _
      · intro v hv'
        rcases List.mem_or_eq_of_mem_set hv' with h | rfl
        · exact hvMp v h
        · trivial
      · simp only [List.length_set] at hi
        by_cases hin' : i = nf
        · subst hin'
          refine ⟨by rw [List.getElem?_set_self (by omega)]; simp, ?_⟩
          simp only [List.getElem_set_self]
          rw [← hm6, rdP_wrA_ne (hroots e heH)]
          exact rdP_wrP_self (by rw [heix]; rfl) _
        · have hc' := hcsM i hi hin'
          have hAi : Af[i] ∈ R := hRM i hi hin'
          refine ⟨by rw [List.getElem?_set_ne (Ne.symm hin')]; simp only [List.getElem_set_ne (Ne.symm hin')]; exact hc'.1, ?_⟩
          simp only [List.getElem_set_ne (Ne.symm hin')]
          rw [r6 _ _ (Or.inr (hRH _ hAi).1) (fun h => absurd (h ▸ hAi) hRe) (hroots _ (hRH _ hAi).1)]; exact hc'.2
      · exact (List.Perm.nodup_iff hPF).mpr (hnd.eraseIdx old)
      · rw [hrowK x hx _ (by simp [rowFields]) hv.ix_inl.symm]; exact hfl x (hFmem x hx).1
      · rw [hkF x hx]; exact hkey x (hFmem x hx).1
      · exact BheapModel.heap_congr _ hH (fun x hx => by unfold kf; rw [hkF x hx]; rfl)
      · rw [← hm6]
        refine ThashC.PWrites.wrA ((hpw2.trans (hpwM.mono (fun w hw' => ?_))).wrP
          (Or.inr (Or.inl ⟨e, t.ix, hperm.mem_iff.mp heH, by simp [wFields], rfl⟩)) _) (Or.inr (Or.inr ⟨b, hE, rfl⟩)) _ _ _
        rcases hw' with ⟨r, hr', rfl⟩ | rfl
        · exact Or.inr (Or.inl ⟨r, t.ix, hperm.mem_iff.mp (hRH r hr').1, by simp [wFields], rfl⟩)
        · exact Or.inr (Or.inr ⟨b, hE, rfl⟩)
      · rw [hoK _ (by simp [parFields]), hE2, hE]
      · rw [hoK _ (by simp [parFields]), o2 _ (by simp [parFields]) hv.nN_mX.symm]
      · intro h0
        rw [← hm6]
        exact ThashC.wrA_fresh (ThashC.wrP_fresh (hfM (hf2 h0)) _ _ _) (by rw [← ThashC.readMem_root, hb5]; rfl) _ _ _
    -- `_ni == _old`: `Downheap` when `Upheap` did not move it
    have heqv : evalExpr (m3.toStore loc5) (eq (rv "_ni") (rv "_old")) =
        .ok (.bool (UInt32.ofNat Un == UInt32.ofNat old)) :=
      ev_bin_ok (by decide) (by decide) (ev_var h5ni) (ev_var (by rw [h5 _ (by decide)]; exact h4old)) rfl
    by_cases hsame : Un = old
    · subst hsame
      have hU1 : U1 = A := by
        have := BheapModel.up_same K (x := e) (i := Un) (A := A) (by rw [hUdef])
        rw [hUdef] at this; exact this
      subst hU1
      rw [beq_self_eq_true] at heqv
      refine ex_when heqv ?_
      simp only [if_true, List.cons_append, List.nil_append]
      have hE3 : rdP m3 o t.eE = some (.ptr ⟨.blk b, []⟩) := by
        rw [kw hpw3 o _ (Or.inl rfl) (fun _ e' => Valid.row_par t hv (by simp [rowFields]) (by simp [parFields]) e'.symm) hob
          (by rw [hE2]; rfl)]; exact hE2
      have hn3 : rdP m3 o t.nN = some (.u32 (UInt32.ofNat U1.length)) := by
        rw [kw hpw3 o _ (Or.inl rfl) (fun _ e' => Valid.row_par t hv (by simp [rowFields]) (by simp [parFields]) e'.symm) hob
          (by rw [hnN2]; rfl), hnN2, hAl]
      have hk3 : ∀ x ∈ e :: R, t.keyN m3 x = t.keyN m x := fun x hx => by
        unfold keyN
        rw [kw hpw3 x _ (Or.inr (hmemR x hx)) (fun _ => hv.key_ix) (hroots x (hmemR x hx))
          (hrd2 x (hmemR x hx) _ (by simp [rowFields]) (Or.inl (hneR x hx))),
          r2 x (hmemR x hx) _ (by simp [rowFields]) (Or.inl (hneR x hx))]
      have hD := t.downheap_call hv hlkD hown hE3 (R := R) (x := e) hn3 hc3 (by omega) hmx30 hR3
        (fun x hx => hroots x (hmemR x hx)) (fun a ha c hc' => hsepH a (Or.inr (hmemR a ha)) c (Or.inr (hmemR c hc')))
        (fun x hx => by rw [hk3 x hx]; exact hkey x (hmemR x hx)) d
      obtain ⟨m4, hcD, hc4, hR4, hpw4, hf4⟩ := hD
      have hk3K : ∀ a, (a = e ∨ a ∈ U1) → t.kf m3 a = K a := fun a ha => by
        unfold kf
        rcases hKA a ha with ⟨hah, haq⟩ | rfl
        · have hx : a ∈ e :: R := by
            rcases ha with rfl | ha
            · exact List.mem_cons_self ..
            · rw [← hRdef]; exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne haq).mpr ha)
          rw [hk3 a hx]; rfl
        · unfold keyN
          rw [kw hpw3 a _ (Or.inr hqs) (fun h => absurd h hRq) hqroot (hrdq _ (by simp [rowFields])),
            r2 a hqs _ (by simp [rowFields]) (Or.inr hv.key_inl)]; rfl
      rw [BheapModel.down_congr K _ _ _ rfl hk3K] at hcD hc4 hR4
      refine ex_call_to (by rw [h5ni]; rfl) (args_two (by rw [h5 _ (by decide)]; exact h4par)
        (by rw [h5 _ (by decide)]; exact h4e) (by rw [h5 _ (by decide)]; exact h4old)) hcD ?_
      rw [if_pos rfl] at hrm
      exact kfin m4 _ _ _ (by rw [Env.get?_set_self, h5ni]; rfl) (fun y hy => by rw [Env.get?_set_ne _ hy, h5 _ hy]) hc4 hR4
        (BheapModel.down_length K e _ Un U1 rfl) (BheapModel.down_lt K e _ Un U1 rfl (by omega)) (hpw3.trans hpw4)
        (fun h => hf4 (hf3 h)) hrm.1 hrm.2.1
    · have hne3 : (UInt32.ofNat Un == UInt32.ofNat old) = false := by
        rw [beq_eq_false_iff_ne]; intro e'; exact hsame (ofNat_inj (by omega) (by omega) e')
      rw [hne3] at heqv
      refine ex_when heqv ?_
      simp only [Bool.false_eq_true, if_false, List.nil_append]
      rw [if_neg hsame] at hrm
      exact kfin m3 U1 Un loc5 h5ni h5 hc3 hR3 hU1l (by omega) hpw3 hf3 hrm.1 hrm.2.1
    )
  exact ⟨m', hcall, hP⟩

end Bh

end Amcc.Gen.BheapC
