import Amcc.Gen.BheapReheap

/-!
# `Bheap`: `EmptyQ`, `ElemLt`, `ElemLtval`, `RemoveAll`, `Dealloc`, and the walks (card `bheap-rest`)

* `emptyQ_spec`: whether the set is empty; nothing written.
* `elemLt_spec`, `elemLtval_spec`: the key comparisons, on the decoded keys.
* `removeAll_spec`: every row's flag cleared (each ready to go in again,
  its key unchanged), no rows; the block stays.
* `dealloc_spec`: `RemoveAll`, the block freed, no block (`max = 0`,
  `elems = NULL`): the memory holds the empty set as zero does.
* `upheap_spec`, `downheap_spec`: the walks' theorems (`upheap_call`,
  `downheap_call`) with `Valid` first, as every call specification here.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.BheapC

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.RbtreeC (encPtr decKey key_lt)
open Amcc.Gen.Rbtree (SepOn)
open Amcc.Gen.BheapModel (up down)
open Amcc.Gen.ThashC (fld_nov root_nov keep_fld freeM readMem_free_ne free_fresh)

namespace Bh

variable (t : Bh)

/-- **`Upheap(o, x, i)`**: `upheap_call`. -/
theorem upheap_spec (hv : t.Valid) {p : Program}
    (hlk : lookupFun p (t.c.fn "Upheap") = .ok (Bheap.upheapDef t.c t.key))
    {m : Mem} {o : Path} (hown : OwnerAt t.c o) {b L : Nat} (hE : rdP m o t.eE = some (.ptr ⟨.blk b, []⟩))
    {A R : List Path} {i : Nat} {x : Path} (hc : t.Cons m b L A i) (hi : i < A.length) (hL : L ≤ 2 ^ 30)
    (hAR : InR R A i) (hroot : ∀ r ∈ x :: R, r.root ≠ .blk b)
    (hsep : ∀ a ∈ x :: R, ∀ c ∈ x :: R, Sep a c) (hkey : ∀ r ∈ x :: R, (t.keyN m r).isSome) (d : Nat) :
    ∃ m', callAt p d m (t.c.fn "Upheap") (argsV t.c o ++ [.ptr x, .u32 (UInt32.ofNat i)]) =
        .ok (m', some (.u32 (UInt32.ofNat (up (t.kf m) x A i).2))) ∧
      t.Cons m' b L (up (t.kf m) x A i).1 (up (t.kf m) x A i).2 ∧ InR R (up (t.kf m) x A i).1 (up (t.kf m) x A i).2 ∧
      PWrites (t.walkW R b) m m' ∧ (m.Fresh → m'.Fresh) :=
  t.upheap_call hv hlk hown hE hc hi hL hAR hroot hsep hkey d

/-- **`Downheap(o, x, i)`**: `downheap_call`. -/
theorem downheap_spec (hv : t.Valid) {p : Program}
    (hlk : lookupFun p (t.c.fn "Downheap") = .ok (Bheap.downheapDef t.c t.key))
    {m : Mem} {o : Path} (hown : OwnerAt t.c o) {b L : Nat} (hE : rdP m o t.eE = some (.ptr ⟨.blk b, []⟩))
    {A R : List Path} {i : Nat} {x : Path} (hn : rdP m o t.nN = some (.u32 (UInt32.ofNat A.length)))
    (hc : t.Cons m b L A i) (hi : i < A.length) (hL : L ≤ 2 ^ 30)
    (hAR : InR R A i) (hroot : ∀ r ∈ x :: R, r.root ≠ .blk b)
    (hsep : ∀ a ∈ x :: R, ∀ c ∈ x :: R, Sep a c) (hkey : ∀ r ∈ x :: R, (t.keyN m r).isSome) (d : Nat) :
    ∃ m', callAt p d m (t.c.fn "Downheap") (argsV t.c o ++ [.ptr x, .u32 (UInt32.ofNat i)]) =
        .ok (m', some (.u32 (UInt32.ofNat (down (t.kf m) x A i).2))) ∧
      t.Cons m' b L (down (t.kf m) x A i).1 (down (t.kf m) x A i).2 ∧ InR R (down (t.kf m) x A i).1 (down (t.kf m) x A i).2 ∧
      PWrites (t.walkW R b) m m' ∧ (m.Fresh → m'.Fresh) :=
  t.downheap_call hv hlk hown hE hn hc hi hL hAR hroot hsep hkey d

/-- **`EmptyQ()`**: whether the set is empty; nothing is written. -/
theorem emptyQ_spec {p : Program} (hlk : lookupFun p (t.c.fn "EmptyQ") = .ok (Bheap.emptyQDef t.c))
    {m : Mem} {o : Path} {rs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (d : Nat) :
    callAt p d m (t.c.fn "EmptyQ") (argsV t.c o) = .ok (m, some (.bool (decide (rs = [])))) := by
  have hl : rs.length + 2 < 2 ^ 29 := by obtain ⟨_, _, -, -, -, -, -, -, -, -, -, -, -, h⟩ := hr; exact h
  have hn : rdP m o t.nN = some (.u32 (UInt32.ofNat rs.length)) := by
    obtain ⟨hs, _, h, -, -, -, -, hperm, -⟩ := hr; rw [h, hperm.length_eq]
  obtain ⟨loc, hfr, hpar⟩ := reader_frame (c := t.c) hown (t.rep_glob hr hown) (op := "EmptyQ")
    (r := some (.scalar .bool)) (body := [ret (eq (t.c.rpf "n") (u32l 0))]) rfl
  refine callAt_ret_read hlk hfr rfl (ev_bin_ok (by decide) (by decide) (ev_pq hpar hn) rfl ?_) d
  show Except.ok (Value.bool (UInt32.ofNat rs.length == UInt32.ofNat 0)) = _
  congr 2
  cases rs with
  | nil => rfl
  | cons a l =>
    simp only [List.length_cons, reduceCtorEq, decide_false]
    rw [beq_eq_false_iff_ne]; intro e
    have := ofNat_inj (by simp at hl; omega) (by decide) e; simp at this

/-- **`ElemLt(a, b)`**: `a`'s key below `b`'s; nothing is written. -/
theorem elemLt_spec {p : Program} (hlk : lookupFun p (t.c.fn "ElemLt") = .ok (Bheap.elemLtDef t.c t.key))
    {m : Mem} {a b : Path} (ha : (t.keyN m a).isSome) (hb : (t.keyN m b).isSome) (d : Nat) :
    callAt p d m (t.c.fn "ElemLt") [.ptr a, .ptr b] = .ok (m, some (.bool (decide (t.kf m a < t.kf m b)))) := by
  obtain ⟨va, hva, hda⟩ := t.key_val ha
  obtain ⟨vb, hvb, hdb⟩ := t.key_val hb
  exact callAt_ret_read hlk rfl rfl
    (ev_bin_ok (by decide) (by decide) (ev_pq rfl hva) (ev_pq rfl hvb) (key_lt hda hdb)) d

/-- **`ElemLtval(a, v)`**, `v` decoding to `n`: `a`'s key below `n`; nothing is written. -/
theorem elemLtval_spec {p : Program}
    (hlk : lookupFun p (t.c.fn "ElemLtval") = .ok (Bheap.elemLtvalDef t.c t.key t.kt))
    {m : Mem} {a : Path} (ha : (t.keyN m a).isSome) {v : Value} {n : Nat} (hv : decKey t.kt (some v) = some n)
    (d : Nat) :
    callAt p d m (t.c.fn "ElemLtval") [.ptr a, v] = .ok (m, some (.bool (decide (t.kf m a < n)))) := by
  obtain ⟨va, hva, hda⟩ := t.key_val ha
  exact callAt_ret_read hlk rfl rfl
    (ev_bin_ok (by decide) (by decide) (ev_pq rfl hva) (ev_var rfl) (key_lt hda hv)) d

/-- `RemoveAll`'s statements. -/
def remAllSS : List Stmt :=
  [ set (lv "_n") (t.c.rpf "n")
  , set (lv "_a") (t.c.rpf "elems")
  , .forN "_i" (.var "_n") (blk [set (lv "_e") (.rd (Bheap.at_ "_a" "_i")), set (fx "_e" (Bheap.inF t.c)) (bl false)])
  , set (t.c.pf "n") (u32l 0) ]

theorem remAll_body : (Bheap.removeAllDef t.c).body = Stmt.block t.remAllSS := rfl

def remAllLs : List LocalDef := [u32L "_n", u32L "_i", Bheap.arrL t.c "_a", ptrL "_e" t.c.elem]

/-- **`RemoveAll()`**: no rows; every row of the set ready to go in again,
its key unchanged; only the owner's count and the rows' flags are written;
the block stays. -/
theorem removeAll_spec (hv : t.Valid) {p : Program}
    (hlk : lookupFun p (t.c.fn "RemoveAll") = .ok (Bheap.removeAllDef t.c))
    {m : Mem} {o : Path} {rs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (d : Nat) :
    ∃ m', callAt p d m (t.c.fn "RemoveAll") (argsV t.c o) = .ok (m', none) ∧ t.Rep m' o [] ∧
      (∀ q ∈ rs, t.Ready m' q ∧ rdP m' q t.key = rdP m q t.key) ∧ PWrites (t.opW m o (· ∈ rs)) m m' ∧
      rdP m' o t.eE = rdP m o t.eE ∧ rdP m' o t.mX = rdP m o t.mX ∧ (m.Fresh → m'.Fresh) := by
  have hg := t.rep_glob hr hown
  obtain ⟨hs, mx, hnN, hmX, hcase, hle, hmx30, hperm, hnd, hfl, hkey, hheap, hsep, hlen⟩ := id hr
  have hlrs : hs.length = rs.length := hperm.length_eq
  have hsepH : ∀ a, (a = o ∨ a ∈ hs) → ∀ c, (c = o ∨ c ∈ hs) → Sep a c := fun a ha c hc' =>
    hsep a c (ha.imp id (fun h => hperm.mem_iff.mp h)) (hc'.imp id (fun h => hperm.mem_iff.mp h))
  obtain ⟨vE, hvE⟩ : ∃ vE, rdP m o t.eE = some vE := by
    rcases hcase with ⟨-, h⟩ | ⟨-, b, h, -⟩ <;> exact ⟨_, h⟩
  -- the rows' roots are not the block's
  have hrb : ∀ b, rdP m o t.eE = some (.ptr ⟨.blk b, []⟩) → ∀ x ∈ hs, x.root ≠ .blk b := fun b hE x hx => by
    rcases hcase with ⟨-, h⟩ | ⟨-, b0, hb0, hc0, -⟩
    · rw [h] at hE; cases hE
    · rw [hb0] at hE; cases hE; exact t.rep_root hc0 hx
  have hrd : ∀ x ∈ hs, ∀ f ∈ t.rowFields, (rdP m x f).isSome := by
    intro x hx f hf
    simp only [rowFields, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · have := hkey x hx; unfold keyN at this; cases h' : rdP m x t.key <;> simp_all [decKey]
    · rcases hcase with ⟨h0, -⟩ | ⟨-, b, -, ⟨vs, -, -, -, -, hcs⟩, -⟩
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; omega
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; rw [(hcs i hi (by omega)).2]; rfl
    · rw [hfl x hx]; rfl
  have hfr := frame_fnPV (c := t.c) (m := m) hown hg (op := "RemoveAll") (ps := [])
    (r := none) (ls := t.remAllLs) (body := t.remAllSS) rfl (by
      intro ld hld
      simp only [remAllLs, List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl | rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := []) rfl
  rw [List.append_nil] at hfr
  generalize hloc : frameOfV t.c o [] [] t.remAllLs = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; simp only [remAllLs]; bh_get hown
  have hn : (loc.get? "_n").isSome := by rw [← hloc]; simp only [remAllLs]; bh_get hown
  have hi : (loc.get? "_i").isSome := by rw [← hloc]; simp only [remAllLs]; bh_get hown
  have ha : (loc.get? "_a").isSome := by rw [← hloc]; simp only [remAllLs]; bh_get hown
  have he : (loc.get? "_e").isSome := by rw [← hloc]; simp only [remAllLs]; bh_get hown
  obtain ⟨m', hc, hP⟩ := callAt_none (P := fun M => t.Rep M o [] ∧
      (∀ q ∈ rs, t.Ready M q ∧ rdP M q t.key = rdP m q t.key) ∧ PWrites (t.opW m o (· ∈ rs)) m M ∧
      rdP M o t.eE = rdP m o t.eE ∧ rdP M o t.mX = rdP m o t.mX ∧ (m.Fresh → M.Fresh)) hlk hfr t.remAll_body (by
    simp only [remAllSS]
    refine s_var hn (ev_pq hpar hnN) ?_
    generalize hl1 : loc.set "_n" (.u32 (UInt32.ofNat hs.length)) = loc1
    have h1 : ∀ y, y ≠ "_n" → loc1.get? y = loc.get? y := fun y hy => by rw [← hl1, Env.get?_set_ne _ hy]
    have h1n : loc1.get? "_n" = some (.u32 (UInt32.ofNat hs.length)) := by
      rw [← hl1, Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hn; rw [hw]; rfl
    refine s_var (by rw [h1 _ (by decide)]; exact ha) (ev_pq (by rw [h1 _ (by decide)]; exact hpar) hvE) ?_
    generalize hl2 : loc1.set "_a" vE = loc2
    have h2 : ∀ y, y ≠ "_a" → loc2.get? y = loc1.get? y := fun y hy => by rw [← hl2, Env.get?_set_ne _ hy]
    have h2a : loc2.get? "_a" = some vE := by
      rw [← hl2, Env.get?_set_self, h1 _ (by decide)]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ha; rw [hw]; rfl
    have h2n : loc2.get? "_n" = some (.u32 (UInt32.ofNat hs.length)) := by rw [h2 _ (by decide)]; exact h1n
    have hpar2 : loc2.get? "parent" = some (.ptr o) := by rw [h2 _ (by decide), h1 _ (by decide)]; exact hpar
    let I : Nat → CSubset.Store → Prop := fun k σ => ∃ M loc', σ = M.toStore loc' ∧
        (∀ y, y ≠ "_i" → y ≠ "_e" → loc'.get? y = loc2.get? y) ∧ (loc'.get? "_i").isSome ∧ (loc'.get? "_e").isSome ∧
        (∀ f ∈ t.parFields, rdP M o f = rdP m o f) ∧
        (∀ b, rdP m o t.eE = some (.ptr ⟨.blk b, []⟩) → readMem M ⟨.blk b, []⟩ = readMem m ⟨.blk b, []⟩) ∧
        (∀ j (h : j < hs.length), rdP M hs[j] t.inl = some (.bool (decide (j ≥ k)))) ∧
        (∀ x ∈ hs, ∀ f ∈ t.rowFields, f ≠ t.inl → rdP M x f = rdP m x f) ∧
        PWrites (t.opW m o (· ∈ rs)) m M ∧ (m.Fresh → M.Fresh)
    refine ex_forN_inv (n := hs.length) (by rw [evalIndex_var h2n, toNat_ofNat (by omega)]) I ?_
      ⟨m, loc2, rfl, fun _ _ _ => rfl, by rw [h2 _ (by decide), h1 _ (by decide)]; exact hi,
        by rw [h2 _ (by decide), h1 _ (by decide)]; exact he, fun _ _ => rfl, fun _ _ => rfl,
        fun j h => by rw [hfl _ (List.getElem_mem h)]; simp, fun _ _ _ _ _ => rfl, PWrites.refl _ _, id⟩ ?_
    · rintro k σ hk ⟨M, loc', rfl, hl', hi', he', ho, hblk, hflg, hrow, hpw, hfrM⟩
      rcases hcase with ⟨h0, -⟩ | ⟨-, b, hE, ⟨vs, hvs, -, -, -, hcs⟩, -⟩
      · omega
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
      refine s_var (by rw [hlk_o _ (by decide)]; exact he')
        (ev_idx hka hlk_i hbM (by rw [hkN]; exact (hcs k hk (by omega)).1)) ?_
      have hle_e : (lk.set "_e" (.ptr hs[k])).get? "_e" = some (.ptr hs[k]) := by
        rw [Env.get?_set_self, hlk_o _ (by decide)]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp he'; rw [hw]; rfl
      have hfk := hflg k hk
      refine ex_cons (x_set_pq hle_e hfk rfl) (ex_nil ⟨rfl, ?_⟩)
      have hAk := List.getElem_mem hk
      have hso : Sep hs[k] o := hsepH hs[k] (Or.inr hAk) o (Or.inl rfl)
      refine ⟨wrP M hs[k] t.inl (.bool false), _, rfl, fun y a1 a2 => ?_, ?_, by rw [hle_e]; rfl, fun f hf => ?_,
        fun b' hb' => ?_, fun j hj => ?_, fun x hx f hf hfi => ?_, ?_, fun h => ThashC.wrP_fresh (hfrM h) _ _ _⟩
      · rw [Env.get?_set_ne _ a2, hlk_o _ a1]; exact hl' y a1 a2
      · rw [Env.get?_set_ne _ (by decide), hlk_i]; rfl
      · rw [rdP_wrP_other hso (Or.inr (Valid.row_par t hv (f := t.inl) (by simp [rowFields]) hf).symm)]; exact ho f hf
      · rw [readMem_blk_wrP (hrb b' hb' _ hAk)]; exact hblk b' hb'
      · by_cases hjk : j = k
        · subst hjk; rw [rdP_wrP_self (by rw [hfk]; rfl)]; simp
        · have hne : hs[k] ≠ hs[j] := by
            have hp := List.pairwise_iff_getElem.mp hnd
            rcases Nat.lt_or_gt_of_ne hjk with h | h
            · exact fun e => hp j k hj hk h e.symm
            · exact hp k j hk hj h
          rw [rdP_wrP_other (hsepH hs[k] (Or.inr hAk) hs[j] (Or.inr (List.getElem_mem hj))) (Or.inl hne), hflg j hj]
          simp only [Option.some.injEq, Value.bool.injEq, decide_eq_decide]; omega
      · by_cases hxk : x = hs[k]
        · subst hxk; rw [rdP_wrP_fld _ _ hfi]; exact hrow _ hAk f hf hfi
        · rw [rdP_wrP_other (hsepH hs[k] (Or.inr hAk) x (Or.inr hx)) (Or.inl (Ne.symm hxk))]; exact hrow x hx f hf hfi
      · exact hpw.wrP (Or.inr (Or.inl ⟨hs[k], t.inl, hperm.mem_iff.mp hAk, by simp [wFields], rfl⟩)) _
    · rintro σ' ⟨M, loc', rfl, hl', -, -, ho, hblk, hflg, hrow, hpw, hfrM⟩
      rw [toStore_setLocal]
      have hpo : (loc'.set "_i" (.u32 (UInt32.ofNat hs.length))).get? "parent" = some (.ptr o) := by
        rw [Env.get?_set_ne _ (by decide), hl' _ (by decide) (by decide)]; exact hpar2
      refine ex_cons (x_set_pq hpo (by rw [ho _ (by simp [parFields])]; exact hnN) rfl) (ex_nil ⟨rfl, ?_⟩)
      simp only [Mem.toStore_toMem]
      have hoF : ∀ f ∈ t.parFields, f ≠ t.nN → rdP (wrP M o t.nN (.u32 (UInt32.ofNat 0))) o f = rdP m o f :=
        fun f hf h => by rw [rdP_wrP_fld _ _ h, ho f hf]
      have hrF : ∀ x ∈ hs, ∀ f ∈ t.rowFields, rdP (wrP M o t.nN (.u32 (UInt32.ofNat 0))) x f = rdP M x f :=
        fun x hx f hf => rdP_wrP_other (hsepH o (Or.inl rfl) x (Or.inr hx))
          (Or.inr (Valid.row_par t hv hf (by simp [parFields])))
      refine ⟨⟨[], mx, rdP_wrP_self (by rw [ho _ (by simp [parFields]), hnN]; rfl) _,
        by rw [hoF _ (by simp [parFields]) hv.nN_mX.symm]; exact hmX, ?_, by simp, hmx30, List.Perm.refl _,
        List.nodup_nil, (fun r h => by cases h), (fun r h => by cases h), fun c _ a b ha _ => by simp at ha,
        fun a c ha hc => ?_, by simp⟩, fun q hq => ?_, ?_, hoF _ (by simp [parFields]) hv.eE_nN,
        hoF _ (by simp [parFields]) hv.nN_mX.symm, fun h => ThashC.wrP_fresh (hfrM h) _ _ _⟩
      · rcases hcase with ⟨h0, h1⟩ | ⟨hpos, b, hE, ⟨vs, hvs, hvl, hvp, -, -⟩, hob⟩
        · exact Or.inl ⟨h0, by rw [hoF _ (by simp [parFields]) hv.eE_nN]; exact h1⟩
        · exact Or.inr ⟨hpos, b, by rw [hoF _ (by simp [parFields]) hv.eE_nN]; exact hE,
            ⟨vs, by rw [readMem_blk_wrP hob, hblk b hE]; exact hvs, hvl, hvp, by simp, fun i h => by simp at h⟩, hob⟩
      · rcases ha with rfl | h
        · rcases hc with rfl | h
          · exact Sep.refl _
          · cases h
        · cases h
      · have hqs : q ∈ hs := hperm.mem_iff.mpr hq
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hqs
        have hk : rdP (wrP M o t.nN (.u32 (UInt32.ofNat 0))) hs[j] t.key = rdP m hs[j] t.key := by
          rw [hrF _ hqs _ (by simp [rowFields]), hrow _ hqs _ (by simp [rowFields]) hv.key_inl]
        refine ⟨⟨?_, ?_, ?_⟩, hk⟩
        · rw [hrF _ hqs _ (by simp [rowFields]), hflg j hj]; simp; omega
        · rw [hrF _ hqs _ (by simp [rowFields]), hrow _ hqs _ (by simp [rowFields]) hv.ix_inl]
          exact hrd _ hqs _ (by simp [rowFields])
        · unfold keyN; rw [hk]; exact hkey _ hqs
      · exact hpw.wrP (Or.inl ⟨t.nN, by simp [parFields], rfl⟩) _)
  exact ⟨m', hc, hP⟩

/-- A free keeps every field of a row outside the block. -/
theorem rdP_free {m : Mem} {b : Nat} {x : Path} {f : Ident} (h : x.root ≠ .blk b) : rdP (freeM m b) x f = rdP m x f :=
  readMem_free_ne (by simpa [fldPath] using h)

/-- `Dealloc`'s statements. -/
def deallocSS : List Stmt :=
  [ call (t.c.fn "RemoveAll") t.c.args
  , when (lt (u32l 0) (t.c.rpf "max")) [set (lv "_a") (t.c.rpf "elems"), .free "_a" (Bheap.arrTy t.c)]
  , set (t.c.pf "max") (u32l 0)
  , set (t.c.pf "elems") (.null (Bheap.arrTy t.c)) ]

theorem dealloc_body : (Bheap.deallocDef t.c).body = Stmt.block t.deallocSS := rfl

/-- **`Dealloc()`**: no rows and no block (`max = 0`, `elems = NULL`); every
row of the set ready to go in again, its key unchanged; only the owner's
fields, the rows' flags and the freed block are written. -/
theorem dealloc_spec (hv : t.Valid) {p : Program} (hlk : lookupFun p (t.c.fn "Dealloc") = .ok (Bheap.deallocDef t.c))
    (hlkA : lookupFun p (t.c.fn "RemoveAll") = .ok (Bheap.removeAllDef t.c))
    {m : Mem} {o : Path} {rs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (d : Nat) :
    ∃ m', callAt p (d + 1) m (t.c.fn "Dealloc") (argsV t.c o) = .ok (m', none) ∧ t.Rep m' o [] ∧
      rdP m' o t.eE = some .null ∧ rdP m' o t.mX = some (.u32 (UInt32.ofNat 0)) ∧
      (∀ q ∈ rs, t.Ready m' q ∧ rdP m' q t.key = rdP m q t.key) ∧ PWrites (t.opW m o (· ∈ rs)) m m' ∧
      (m.Fresh → m'.Fresh) := by
  have hg := t.rep_glob hr hown
  obtain ⟨hs, mx, hnN, hmX, hcase, hle, hmx30, hperm, hnd, hfl, hkey, hheap, hsep, hlen⟩ := id hr
  have hsepH : ∀ a, (a = o ∨ a ∈ hs) → ∀ c, (c = o ∨ c ∈ hs) → Sep a c := fun a ha c hc' =>
    hsep a c (ha.imp id (fun h => hperm.mem_iff.mp h)) (hc'.imp id (fun h => hperm.mem_iff.mp h))
  have hfr := frame_fnPV (c := t.c) (m := m) hown hg (op := "Dealloc") (ps := [])
    (r := none) (ls := [Bheap.arrL t.c "_a"]) (body := t.deallocSS)
    (by unfold deallocSS FieldCtx.args; cases t.c.glob <;> rfl) (by
      intro ld hld
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := []) rfl
  rw [List.append_nil] at hfr
  generalize hloc : frameOfV t.c o [] [] [Bheap.arrL t.c "_a"] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; bh_get hown
  have ha : (loc.get? "_a").isSome := by rw [← hloc]; bh_get hown
  obtain ⟨m1, hcA, hr1, hrdy1, hpw1, hE1, hmX1, hf1⟩ := t.removeAll_spec hv hlkA hown hr d
  obtain ⟨hs1, mx1, hnN1, hmX1', hcase1, -, hmx130, hperm1, -⟩ := id hr1
  have hs1nil : hs1 = [] := List.Perm.eq_nil hperm1
  subst hs1nil
  have hmxe : mx1 = mx := by
    rw [hmX1, hmX] at hmX1'
    exact ofNat_inj (by omega) (by omega) (by injection hmX1' with h; injection h with h; exact h.symm)
  subst hmxe
  have hmX1v : rdP m1 o t.mX = some (.u32 (UInt32.ofNat mx1)) := by rw [hmX1]; exact hmX
  have hlt0 := ev_lt_u32 (m := m1) (loc := loc) (a := u32l 0) (b := t.c.rpf "max") (i := 0) rfl
    (ev_pq hpar hmX1v) (by decide) (by omega)
  -- the two owner writes, from a memory holding the empty set's count, the rows as in `m1`
  have hfin : ∀ M L, L.get? "parent" = some (.ptr o) → rdP M o t.nN = some (.u32 (UInt32.ofNat 0)) → (rdP M o t.mX).isSome → (rdP M o t.eE).isSome →
      (∀ x ∈ hs, ∀ f ∈ t.rowFields, rdP M x f = rdP m1 x f) → PWrites (t.opW m o (· ∈ rs)) m M →
      (m.Fresh → M.Fresh) →
      Ex p (cl p d) [set (t.c.pf "max") (u32l 0), set (t.c.pf "elems") (.null (Bheap.arrTy t.c))] (M.toStore L)
        (fun σ o' => outV o' = none ∧ (t.Rep σ.toMem o [] ∧ rdP σ.toMem o t.eE = some .null ∧
          rdP σ.toMem o t.mX = some (.u32 (UInt32.ofNat 0)) ∧
          (∀ q ∈ rs, t.Ready σ.toMem q ∧ rdP σ.toMem q t.key = rdP m q t.key) ∧
          PWrites (t.opW m o (· ∈ rs)) m σ.toMem ∧ (m.Fresh → σ.toMem.Fresh))) := by
    intro M L hL hnM hmM heM hrowM hpwM hfM
    obtain ⟨w1, hw1⟩ := Option.isSome_iff_exists.mp hmM
    obtain ⟨w2, hw2⟩ := Option.isSome_iff_exists.mp heM
    refine ex_cons (x_set_pq hL hw1 rfl) ?_
    have hw2' : rdP (wrP M o t.mX (.u32 (UInt32.ofNat 0))) o t.eE = some w2 := by
      rw [rdP_wrP_fld _ _ hv.eE_mX]; exact hw2
    refine ex_cons (x_set_pq hL hw2' rfl) (ex_nil ⟨rfl, ?_⟩)
    simp only [Mem.toStore_toMem]
    generalize hM' : wrP (wrP M o t.mX (.u32 (UInt32.ofNat 0))) o t.eE .null = M'
    have hrow' : ∀ x ∈ hs, ∀ f ∈ t.rowFields, rdP M' x f = rdP m1 x f := fun x hx f hf => by
      rw [← hM', rdP_wrP_other (hsepH o (Or.inl rfl) x (Or.inr hx)) (Or.inr (Valid.row_par t hv hf (by simp [parFields]))),
        rdP_wrP_other (hsepH o (Or.inl rfl) x (Or.inr hx)) (Or.inr (Valid.row_par t hv hf (by simp [parFields])))]
      exact hrowM x hx f hf
    have hE' : rdP M' o t.eE = some .null := by rw [← hM']; exact rdP_wrP_self (by rw [hw2']; rfl) _
    have hmX' : rdP M' o t.mX = some (.u32 (UInt32.ofNat 0)) := by
      rw [← hM', rdP_wrP_fld _ _ hv.eE_mX.symm]; exact rdP_wrP_self (by rw [hw1]; rfl) _
    have hn' : rdP M' o t.nN = some (.u32 (UInt32.ofNat 0)) := by
      rw [← hM', rdP_wrP_fld _ _ hv.eE_nN.symm, rdP_wrP_fld _ _ hv.nN_mX]; exact hnM
    refine ⟨⟨[], 0, hn', hmX', Or.inl ⟨rfl, hE'⟩, by simp, by decide, List.Perm.refl _, List.nodup_nil,
      (fun r h => by cases h), (fun r h => by cases h), fun c _ a b ha _ => by simp at ha,
      fun a c ha hc => ?_, by simp⟩, hE', hmX', fun q hq => ?_, ?_, fun h => ?_⟩
    · rcases ha with rfl | h
      · rcases hc with rfl | h
        · exact Sep.refl _
        · cases h
      · cases h
    · have hqs : q ∈ hs := hperm.mem_iff.mpr hq
      obtain ⟨hrd, hk⟩ := hrdy1 q hq
      obtain ⟨h1, h2, h3⟩ := hrd
      refine ⟨⟨by rw [hrow' q hqs _ (by simp [rowFields])]; exact h1, by rw [hrow' q hqs _ (by simp [rowFields])]; exact h2,
        by unfold keyN; rw [hrow' q hqs _ (by simp [rowFields])]; exact h3⟩, by rw [hrow' q hqs _ (by simp [rowFields])]; exact hk⟩
    · rw [← hM']
      exact (hpwM.wrP (Or.inl ⟨t.mX, by simp [parFields], rfl⟩) _).wrP (Or.inl ⟨t.eE, by simp [parFields], rfl⟩) _
    · rw [← hM']; exact ThashC.wrP_fresh (ThashC.wrP_fresh (hfM h) _ _ _) _ _ _
  obtain ⟨m', hc, hP⟩ := callAt_none (P := fun M => t.Rep M o [] ∧ rdP M o t.eE = some .null ∧
      rdP M o t.mX = some (.u32 (UInt32.ofNat 0)) ∧ (∀ q ∈ rs, t.Ready M q ∧ rdP M q t.key = rdP m q t.key) ∧
      PWrites (t.opW m o (· ∈ rs)) m M ∧ (m.Fresh → M.Fresh)) hlk hfr t.dealloc_body (by
    simp only [deallocSS]
    refine ex_call (args_nil (fun _ => hpar)) hcA ?_
    rcases hcase with ⟨h0, hE0⟩ | ⟨hpos, b, hE, hc0, hob⟩
    · subst h0
      refine ex_when hlt0 ?_
      simp only [Nat.lt_irrefl, decide_false, Bool.false_eq_true, if_false, List.nil_append]
      exact hfin m1 loc hpar hnN1 (by rw [hmX1v]; rfl) (by rw [hE1, hE0]; rfl) (fun _ _ _ _ => rfl) hpw1 hf1
    · refine ex_when hlt0 ?_
      simp only [hpos, decide_true, if_true, List.cons_append, List.nil_append]
      have hE1' : rdP m1 o t.eE = some (.ptr ⟨.blk b, []⟩) := by rw [hE1]; exact hE
      refine s_var ha (ev_pq hpar hE1') ?_
      have hla : (loc.set "_a" (.ptr ⟨.blk b, []⟩)).get? "_a" = some (.ptr ⟨.blk b, []⟩) := by
        rw [Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ha; rw [hw]; rfl
      obtain ⟨vs1, hvs1⟩ : ∃ vs1, readMem m1 ⟨.blk b, []⟩ = some (.arr vs1) := by
        rcases hcase1 with ⟨h0, -⟩ | ⟨-, b1, hb1, ⟨vs1, hvs1, -⟩, -⟩
        · omega
        · rw [hE1'] at hb1; cases hb1; exact ⟨vs1, hvs1⟩
      refine ex_cons (x_free hla (by rw [← ThashC.readMem_root]; exact hvs1)) ?_
      have hroots : ∀ x ∈ hs, x.root ≠ .blk b := fun x hx => t.rep_root hc0 hx
      have hpar' : (loc.set "_a" (.ptr ⟨.blk b, []⟩)).get? "parent" = some (.ptr o) := by
        rw [Env.get?_set_ne _ (by decide)]; exact hpar
      exact hfin (freeM m1 b) _ hpar' (by rw [rdP_free hob]; exact hnN1) (by rw [rdP_free hob, hmX1v]; rfl)
        (by rw [rdP_free hob, hE1']; rfl) (fun x hx f _ => rdP_free (hroots x hx))
        (ThashC.PWrites.free hpw1 (Or.inr (Or.inr ⟨b, hE, rfl⟩))) (fun h => free_fresh (hf1 h) b))
  exact ⟨m', hc, hP⟩

end Bh

end Amcc.Gen.BheapC
