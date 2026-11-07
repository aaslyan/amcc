import Amcc.Gen.BheapProof
import Amcc.Gen.BheapRest
import Amcc.Gen.BheapReheapModel

/-!
# `Bheap`: `Reheap` (card `bheap-rest`)

`Reheap(o, q)` after `q`'s key changed. The memory `m` is one where `Rep`
held (`m₀`) with only `q`'s key written since (`PWrites (keyW q) m₀ m`).

* `reheap_in`: `q` in the set: `Upheap` from its `idx`, `Downheap` if that
  did not move it, then its `idx` and slot. The memory holds the same set,
  in heap order by the new keys (`BheapModel.reheap_heap`); only the
  owner's block and the rows' `idx` are written.
* `reheap_new`: `q` not in the set: `Insert` (`insert_spec`), then its `idx`
  is returned.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.BheapC

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.RbtreeC (encPtr decKey key_lt)
open Amcc.Gen.Rbtree (SepOn)
open Amcc.Gen.BheapModel (up down)
open Amcc.Gen.ThashC (fld_nov root_nov keep_fld)

namespace Bh

variable (t : Bh)

/-- The one path a key change writes: `q`'s key. -/
def keyW (q : Path) (w : Path) : Prop := w = fldPath q t.key

/-- A key change keeps every readable field but `q`'s key. -/
theorem keyW_keep {m₀ m : Mem} {q x : Path} {f : Ident} (hk : PWrites (t.keyW q) m₀ m) (hs : Sep q x)
    (hf : x = q → f ≠ t.key) (hrd : (rdP m₀ x f).isSome) : rdP m x f = rdP m₀ x f :=
  keep_fld hk hrd (fun w hw => by
    rw [hw]; exact fld_nov hs (fun e h' => hf e.symm h'.symm))

/-- A key change keeps a block that is not `q`'s. -/
theorem keyW_blk {m₀ m : Mem} {q : Path} {b : Nat} (hk : PWrites (t.keyW q) m₀ m) (hb : q.root ≠ .blk b)
    (hrd : (readMem m₀ ⟨.blk b, []⟩).isSome) : readMem m ⟨.blk b, []⟩ = readMem m₀ ⟨.blk b, []⟩ :=
  hk.2 _ (fun w hw => by rw [hw, overlaps_symm]; exact root_nov hb) hrd

/-- A row of the set has a position, its `idx`. -/
theorem rep_ix {m : Mem} {o : Path} {rs : List Path} (hr : t.Rep m o rs) {q : Path} (hq : q ∈ rs) :
    ∃ i, i < rs.length ∧ rdP m q t.ix = some (.u32 (UInt32.ofNat i)) := by
  obtain ⟨hs, mx, -, -, hcase, hle, -, hperm, -, -, -, -, -, -⟩ := hr
  have hqs : q ∈ hs := hperm.mem_iff.mpr hq
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hqs
  rcases hcase with ⟨h0, -⟩ | ⟨-, b, -, ⟨vs, -, -, -, -, hcs⟩, -⟩
  · omega
  · exact ⟨i, by rw [← hperm.length_eq]; exact hi, (hcs i hi (by omega)).2⟩

/-- `Reheap`'s statements. -/
def reheapSS : List Stmt :=
  when (lnot (rf "row" (Bheap.inF t.c))) [call (t.c.fn "Insert") (t.c.args ++ [rv "row"]), ret (rf "row" (Bheap.idxF t.c))]
  :: Bheap.reheapInSS t.c

theorem reheap_body : (Bheap.reheapDef t.c).body = Stmt.block t.reheapSS := rfl

def reheapLs : List LocalDef := [u32L "_old", u32L "_ni", Bheap.arrL t.c "_a"]

/-- **`Reheap(o, q)`, `q` in the set**, after its key changed (`m` is `m₀`,
where `Rep` held, with only `q`'s key written): the memory holds the same
set, in heap order by the new keys; `q`'s key stays; only the rows' `idx`
and the block are written. -/
theorem reheap_in (hv : t.Valid) {p : Program} (hlk : lookupFun p (t.c.fn "Reheap") = .ok (Bheap.reheapDef t.c))
    (hlkU : lookupFun p (t.c.fn "Upheap") = .ok (Bheap.upheapDef t.c t.key))
    (hlkD : lookupFun p (t.c.fn "Downheap") = .ok (Bheap.downheapDef t.c t.key))
    {m₀ m : Mem} {o : Path} {rs : List Path} {q : Path} (hown : OwnerAt t.c o) (hr : t.Rep m₀ o rs) (hq : q ∈ rs)
    (hk : PWrites (t.keyW q) m₀ m) (hkq : (t.keyN m q).isSome) (d : Nat) :
    ∃ m' v, callAt p (d + 1) m (t.c.fn "Reheap") (argsV t.c o ++ [.ptr q]) = .ok (m', some v) ∧
      t.Rep m' o rs ∧ rdP m' q t.key = rdP m q t.key ∧ PWrites (t.opW m o (· ∈ rs)) m m' ∧
      rdP m' o t.eE = rdP m o t.eE ∧ rdP m' o t.mX = rdP m o t.mX ∧ (m.Fresh → m'.Fresh) := by
  obtain ⟨hs, mx, hnN0, hmX0, hcase, hle, hmx30, hperm, hnd, hfl0, hkey0, hheap, hsep, hlen⟩ := hr
  have hqs : q ∈ hs := hperm.mem_iff.mpr hq
  have hlrs : hs.length = rs.length := hperm.length_eq
  obtain ⟨old, hold, hqo⟩ := List.getElem_of_mem hqs
  rcases hcase with ⟨h0, -⟩ | ⟨-, b, hE0, hc0, hob⟩
  · omega
  obtain ⟨vs, hvs0, hvl, hvp, hAL, hcs0⟩ := hc0
  have hroots : ∀ x ∈ hs, x.root ≠ .blk b := fun x hx => t.rep_root ⟨vs, hvs0, hvl, hvp, hAL, hcs0⟩ hx
  have hsepH : ∀ a, (a = o ∨ a ∈ hs) → ∀ c, (c = o ∨ c ∈ hs) → Sep a c := fun a ha c hc' =>
    hsep a c (ha.imp id (fun h => hperm.mem_iff.mp h)) (hc'.imp id (fun h => hperm.mem_iff.mp h))
  have hsoq : Sep o q := hsepH o (Or.inl rfl) q (Or.inr hqs)
  have hqroot : q.root ≠ .blk b := hroots q hqs
  -- the memory after the key change: what `Rep` reads, but `q`'s key
  have hO : ∀ f ∈ t.parFields, (rdP m₀ o f).isSome → rdP m o f = rdP m₀ o f := fun f hf hs' =>
    t.keyW_keep hk hsoq.symm (fun _ => (Valid.row_par t hv (by simp [rowFields]) hf).symm) hs'
  have hE : rdP m o t.eE = some (.ptr ⟨.blk b, []⟩) := by
    rw [hO _ (by simp [parFields]) (by rw [hE0]; rfl)]; exact hE0
  have hnN : rdP m o t.nN = some (.u32 (UInt32.ofNat hs.length)) := by
    rw [hO _ (by simp [parFields]) (by rw [hnN0]; rfl)]; exact hnN0
  have hmX : rdP m o t.mX = some (.u32 (UInt32.ofNat mx)) := by
    rw [hO _ (by simp [parFields]) (by rw [hmX0]; rfl)]; exact hmX0
  have hvs : readMem m ⟨.blk b, []⟩ = some (.arr vs) := by
    rw [t.keyW_blk hk hqroot (by rw [hvs0]; rfl)]; exact hvs0
  have hrd0 : ∀ x ∈ hs, ∀ f ∈ t.rowFields, (rdP m₀ x f).isSome := by
    intro x hx f hf
    simp only [rowFields, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · have := hkey0 x hx; unfold keyN at this; cases h' : rdP m₀ x t.key <;> simp_all [decKey]
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; rw [(hcs0 i hi (by omega)).2]; rfl
    · rw [hfl0 x hx]; rfl
  have hR : ∀ x ∈ hs, ∀ f ∈ t.rowFields, (x ≠ q ∨ f ≠ t.key) → rdP m x f = rdP m₀ x f := fun x hx f hf h =>
    t.keyW_keep hk (hsepH q (Or.inr hqs) x (Or.inr hx)) (fun e => h.resolve_left (fun hn => hn e)) (hrd0 x hx f hf)
  have hix : ∀ i (h : i < hs.length), rdP m hs[i] t.ix = some (.u32 (UInt32.ofNat i)) := fun i h => by
    rw [hR _ (List.getElem_mem h) _ (by simp [rowFields]) (Or.inr hv.key_ix.symm)]; exact (hcs0 i h (by omega)).2
  have hfl : ∀ x ∈ hs, rdP m x t.inl = some (.bool true) := fun x hx => by
    rw [hR x hx _ (by simp [rowFields]) (Or.inr hv.key_inl.symm)]; exact hfl0 x hx
  have hkeyO : ∀ x ∈ hs, x ≠ q → t.keyN m x = t.keyN m₀ x := fun x hx hxq => by
    unfold keyN; rw [hR x hx _ (by simp [rowFields]) (Or.inl hxq)]
  have hkey : ∀ x ∈ hs, (t.keyN m x).isSome := fun x hx => by
    by_cases hxq : x = q
    · subst hxq; exact hkq
    · rw [hkeyO x hx hxq]; exact hkey0 x hx
  have hrd : ∀ x ∈ hs, ∀ f ∈ t.rowFields, (rdP m x f).isSome := by
    intro x hx f hf
    simp only [rowFields, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · have := hkey x hx; unfold keyN at this; cases h' : rdP m x t.key <;> simp_all [decKey]
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; rw [hix i hi]; rfl
    · rw [hfl x hx]; rfl
  have hqix : rdP m q t.ix = some (.u32 (UInt32.ofNat old)) := by rw [← hqo]; exact hix old hold
  have hinq : rdP m q t.inl = some (.bool true) := hfl q hqs
  -- the frame
  have hg : ∀ g, t.c.glob = some g → ∃ v, Env.get? m.glb g = some v := by
    intro g hg'; have h := hown; unfold OwnerAt at h; rw [hg'] at h; subst h; exact glob_of_rdP hnN
  have hfr := frame_fnPV (c := t.c) (m := m) hown hg (op := "Reheap") (ps := [("row", t.c.eT)])
    (r := some (.scalar .u32)) (ls := t.reheapLs) (body := t.reheapSS)
    (by unfold reheapSS Bheap.reheapInSS FieldCtx.args; cases t.c.glob <;> rfl) (by
      intro ld hld
      simp only [reheapLs, List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := [.ptr q]) rfl
  generalize hloc : frameOfV t.c o [("row", t.c.eT)] [.ptr q] t.reheapLs = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by rw [← hloc]; simp only [reheapLs]; bh_get hown
  have hrow : loc0.get? "row" = some (.ptr q) := by rw [← hloc]; simp only [reheapLs]; bh_get hown
  have hsome : ∀ y ∈ ["_old", "_ni", "_a"], (loc0.get? y).isSome := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rw [← hloc]; simp only [reheapLs]
    rcases hy with rfl | rfl | rfl <;> bh_get hown
  have hguard : evalExpr (m.toStore loc0) (lnot (rf "row" (Bheap.inF t.c))) = .ok (.bool false) :=
    ev_lnot (ev_pq hrow hinq)
  -- the hole at `old`; the rows but `q`
  generalize hRdef : hs.erase q = R
  have hRH : ∀ x ∈ R, x ∈ hs ∧ x ≠ q := fun x hx => by
    rw [← hRdef] at hx
    exact ⟨List.mem_of_mem_erase hx, fun e => by subst e; exact ((List.Nodup.mem_erase_iff hnd).mp hx).1 rfl⟩
  have hneq : ∀ i (h : i < hs.length), i ≠ old → hs[i] ≠ q := fun i h hio => by
    rw [← hqo]; exact t.ne_of_idx (hix i h) (hix old hold) (by omega) (by omega) hio
  have hInR : InR R hs old := fun i hi hio => by
    rw [← hRdef]; exact (List.mem_erase_of_ne (hneq i hi hio)).mpr (List.getElem_mem hi)
  have hcA : t.Cons m b mx hs old := ⟨vs, hvs, hvl, hvp, hAL, fun i hi _ => ⟨(hcs0 i hi (by omega)).1, hix i hi⟩⟩
  have hmemR : ∀ x ∈ q :: R, x ∈ hs := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hqs
    · exact (hRH x hx).1
  have hRq : q ∉ R := fun h => (hRH q h).2 rfl
  have hrm := BheapModel.reheap_heap (t.kf m) hheap hold (fun i hi hio => by
    unfold kf; rw [hkeyO _ (List.getElem_mem hi) (hneq i hi hio)])
  simp only [hqo] at hrm
  obtain ⟨m', v, hcall, -, hP⟩ := callAt_some (P := fun m' v => True ∧ (t.Rep m' o rs ∧
      rdP m' q t.key = rdP m q t.key ∧ PWrites (t.opW m o (· ∈ rs)) m m' ∧
      rdP m' o t.eE = rdP m o t.eE ∧ rdP m' o t.mX = rdP m o t.mX ∧ (m.Fresh → m'.Fresh))) hlk hfr t.reheap_body (by
    simp only [reheapSS]
    refine ex_when hguard ?_
    simp only [Bool.false_eq_true, if_false, List.nil_append, Bheap.reheapInSS]
    refine s_var (hsome "_old" (by simp)) (ev_pq hrow hqix) ?_
    generalize hl1 : loc0.set "_old" (.u32 (UInt32.ofNat old)) = loc1
    have h1 : ∀ y, y ≠ "_old" → loc1.get? y = loc0.get? y := fun y hy => by rw [← hl1, Env.get?_set_ne _ hy]
    have h1old : loc1.get? "_old" = some (.u32 (UInt32.ofNat old)) := by
      rw [← hl1, Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_old" (by simp)); rw [hw]; rfl
    have h1par : loc1.get? "parent" = some (.ptr o) := by rw [h1 _ (by decide)]; exact hpar
    have h1row : loc1.get? "row" = some (.ptr q) := by rw [h1 _ (by decide)]; exact hrow
    -- `Upheap(q, old)`
    obtain ⟨m3, hcU, hc3, hR3, hpw3, hf3⟩ := t.upheap_call hv hlkU hown hE (R := R) (x := q) hcA hold hmx30 hInR
      (fun x hx => hroots x (hmemR x hx)) (fun a ha c hc' => hsepH a (Or.inr (hmemR a ha)) c (Or.inr (hmemR c hc')))
      (fun x hx => hkey x (hmemR x hx)) d
    generalize hUdef : up (t.kf m) q hs old = U at hcU hc3 hR3
    obtain ⟨U1, Un⟩ := U
    simp only at hcU hc3 hR3
    have hUn : Un ≤ old := by
      have := BheapModel.up_le (t.kf m) (x := q) (i := old) (A := hs); rw [hUdef] at this; exact this
    have hU1l : U1.length = hs.length := by
      have := BheapModel.up_length (t.kf m) (x := q) (i := old) (A := hs); rw [hUdef] at this; exact this
    simp only [hUdef] at hrm
    refine ex_call_to (by rw [h1 _ (by decide)]; exact hsome "_ni" (by simp)) (args_two h1par h1row h1old) hcU ?_
    generalize hl5 : loc1.set "_ni" (.u32 (UInt32.ofNat Un)) = loc5
    have h5 : ∀ y, y ≠ "_ni" → loc5.get? y = loc1.get? y := fun y hy => by rw [← hl5, Env.get?_set_ne _ hy]
    have h5ni : loc5.get? "_ni" = some (.u32 (UInt32.ofNat Un)) := by
      rw [← hl5, Env.get?_set_self, h1 _ (by decide)]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_ni" (by simp)); rw [hw]; rfl
    -- what a walk keeps
    have kw : ∀ {M M' : Mem}, PWrites (t.walkW R b) M M' → ∀ x f, (x = o ∨ x ∈ hs) → (x ∈ R → f ≠ t.ix) →
        x.root ≠ .blk b → (rdP M x f).isSome → rdP M' x f = rdP M x f := fun hw x f hx hf hb' hs' =>
      t.keep_walk hw (fun r hr => hsepH r (Or.inr (hRH r hr).1) x hx) hf hb' hs'
    -- the tail: `q`'s `idx`, its slot, the result
    have kfin : ∀ (M : Mem) (Af : List Path) (nf : Nat) (loc' : Env), loc'.get? "_ni" = some (.u32 (UInt32.ofNat nf)) →
        (∀ y, y ≠ "_ni" → loc'.get? y = loc1.get? y) → t.Cons M b mx Af nf → InR R Af nf → Af.length = hs.length →
        nf < hs.length → PWrites (t.walkW R b) m M → (m.Fresh → M.Fresh) →
        BheapModel.Heap (t.kf m) (Af.set nf q) → (Af.set nf q).Perm hs →
        Ex p (cl p d) [set (fx "row" (Bheap.idxF t.c)) (rv "_ni"), set (lv "_a") (t.c.rpf "elems"),
            set (Bheap.at_ "_a" "_ni") (rv "row"), ret (rv "_ni")] (M.toStore loc')
          (fun σ o' => ∃ v, outV o' = some v ∧ (True ∧ (t.Rep σ.toMem o rs ∧ rdP σ.toMem q t.key = rdP m q t.key ∧
            PWrites (t.opW m o (· ∈ rs)) m σ.toMem ∧ rdP σ.toMem o t.eE = rdP m o t.eE ∧
            rdP σ.toMem o t.mX = rdP m o t.mX ∧ (m.Fresh → σ.toMem.Fresh)))) := by
      intro M Af nf loc' hni hlo hcM hRM hAfl hnf hpwM hfM hH hPF
      have hrM : loc'.get? "row" = some (.ptr q) := by rw [hlo _ (by decide)]; exact h1row
      have hpM : loc'.get? "parent" = some (.ptr o) := by rw [hlo _ (by decide)]; exact h1par
      have hqixM : rdP M q t.ix = some (.u32 (UInt32.ofNat old)) := by
        rw [kw hpwM q t.ix (Or.inr hqs) (fun h => absurd h hRq) hqroot (by rw [hqix]; rfl)]; exact hqix
      refine ex_cons (x_set_pq hrM hqixM (ev_var hni)) ?_
      generalize hm5 : wrP M q t.ix (.u32 (UInt32.ofNat nf)) = m5
      have hoM : ∀ f ∈ t.parFields, rdP m5 o f = rdP m o f := fun f hf => by
        have hfr : (rdP m o f).isSome := by
          simp only [parFields, List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl
          · rw [hE]; rfl
          · rw [hnN]; rfl
          · rw [hmX]; rfl
        rw [← hm5, rdP_wrP_other hsoq.symm (Or.inr (Valid.row_par t hv (f := t.ix) (by simp [rowFields]) hf).symm),
          kw hpwM o f (Or.inl rfl) (fun _ e' => Valid.row_par t hv (by simp [rowFields]) hf e'.symm) hob hfr]
      have hE5 : rdP m5 o t.eE = some (.ptr ⟨.blk b, []⟩) := by rw [hoM _ (by simp [parFields])]; exact hE
      refine s_var (by rw [hlo _ (by decide), h1 _ (by decide)]; exact hsome "_a" (by simp)) (ev_pq hpM hE5) ?_
      generalize hl6 : loc'.set "_a" (.ptr ⟨.blk b, []⟩) = loc6
      have h6a : loc6.get? "_a" = some (.ptr ⟨.blk b, []⟩) := by
        rw [← hl6, Env.get?_set_self, hlo _ (by decide), h1 _ (by decide)]
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_a" (by simp)); rw [hw]; rfl
      have h6ni : loc6.get? "_ni" = some (.u32 (UInt32.ofNat nf)) := by rw [← hl6, Env.get?_set_ne _ (by decide)]; exact hni
      have h6row : loc6.get? "row" = some (.ptr q) := by rw [← hl6, Env.get?_set_ne _ (by decide)]; exact hrM
      obtain ⟨vM, hvM, hvMl, hvMp, hAfL, hcsM⟩ := id hcM
      have hb5 : readMem m5 ⟨.blk b, []⟩ = some (.arr vM) := by
        rw [← hm5, readMem_blk_wrP hqroot]; exact hvM
      refine ex_cons (x_set_idx (t := "_a") (i := "_ni") h6a h6ni (by rw [← ThashC.readMem_root]; exact hb5)
        (by rw [toNat_ofNat (by omega), hvMl]; omega) (ev_var h6row)) ?_
      rw [toNat_ofNat (by omega)]
      refine ex_ret (x_ret_some (ev_var h6ni)) ⟨_, rfl, trivial, ?_⟩
      simp only [Mem.toStore_toMem]
      generalize hm6 : wrA m5 b vM nf (.ptr q) = m6
      -- reads in `m6`
      have r6 : ∀ x f, (x = o ∨ x ∈ hs) → (x = q → f ≠ t.ix) → x.root ≠ .blk b → rdP m6 x f = rdP M x f :=
        fun x f hx hf hb' => by
          rw [← hm6, rdP_wrA_ne hb', ← hm5]
          by_cases hxq : x = q
          · subst hxq; exact rdP_wrP_fld _ _ (hf rfl) _
          · exact rdP_wrP_other (hsepH q (Or.inr hqs) x hx) (Or.inl (Ne.symm hxq))
      have hFmem : ∀ x ∈ Af.set nf q, x ∈ hs := fun x hx => by
        rcases hRM.mem_set hx with rfl | hx'
        · exact hqs
        · exact (hRH x hx').1
      -- a row of the result: its fields but `idx` as in `m`
      have hrowK : ∀ x ∈ Af.set nf q, ∀ f ∈ t.rowFields, f ≠ t.ix → rdP m6 x f = rdP m x f := fun x hx f hf hfi => by
        have hxh := hFmem x hx
        rw [r6 x f (Or.inr hxh) (fun _ => hfi) (hroots x hxh),
          kw hpwM x f (Or.inr hxh) (fun _ => hfi) (hroots x hxh) (hrd x hxh f hf)]
      have hoK : ∀ f ∈ t.parFields, rdP m6 o f = rdP m o f := fun f hf => by
        rw [← hm6, rdP_wrA_ne hob]; exact hoM f hf
      have hkF : ∀ x ∈ Af.set nf q, t.keyN m6 x = t.keyN m x := fun x hx => by
        unfold keyN; rw [hrowK x hx _ (by simp [rowFields]) hv.key_ix]
      have hqF : q ∈ Af.set nf q := List.mem_iff_getElem.mpr ⟨nf, by simp; omega, by simp⟩
      refine ⟨⟨Af.set nf q, mx, ?_, ?_, Or.inr ⟨by omega, b, ?_, ⟨vM.set nf (.ptr q), ?_, by simp [hvMl], ?_, by simp; omega,
          fun i hi _ => ?_⟩, hob⟩, by simp; omega, hmx30, hPF.trans hperm, ?_, fun x hx => ?_, fun x hx => ?_, ?_,
          hsep, hlen⟩, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hoK _ (by simp [parFields]), hnN]; simp [hAfl]
      · rw [hoK _ (by simp [parFields])]; exact hmX
      · rw [hoK _ (by simp [parFields])]; exact hE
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
          rw [← hm6, rdP_wrA_ne hqroot, ← hm5]
          exact rdP_wrP_self (by rw [hqixM]; rfl) _
        · have hc' := hcsM i hi hin'
          have hAi : Af[i] ∈ R := hRM i hi hin'
          refine ⟨by rw [List.getElem?_set_ne (Ne.symm hin')]; simp only [List.getElem_set_ne (Ne.symm hin')]; exact hc'.1, ?_⟩
          simp only [List.getElem_set_ne (Ne.symm hin')]
          rw [r6 _ _ (Or.inr (hRH _ hAi).1) (fun h => absurd (h ▸ hAi) hRq) (hroots _ (hRH _ hAi).1)]; exact hc'.2
      · exact (List.Perm.nodup_iff hPF).mpr hnd
      · rw [hrowK x hx _ (by simp [rowFields]) hv.ix_inl.symm]; exact hfl x (hFmem x hx)
      · rw [hkF x hx]; exact hkey x (hFmem x hx)
      · exact BheapModel.heap_congr _ hH (fun x hx => by unfold kf; rw [hkF x hx])
      · exact hrowK q hqF _ (by simp [rowFields]) hv.key_ix
      · rw [← hm6, ← hm5]
        refine ThashC.PWrites.wrA ((hpwM.mono (fun w hw' => ?_)).wrP
          (Or.inr (Or.inl ⟨q, t.ix, hq, by simp [wFields], rfl⟩)) _) (Or.inr (Or.inr ⟨b, hE, rfl⟩)) _ _ _
        rcases hw' with ⟨r, hr', rfl⟩ | rfl
        · exact Or.inr (Or.inl ⟨r, t.ix, hperm.mem_iff.mp (hRH r hr').1, by simp [wFields], rfl⟩)
        · exact Or.inr (Or.inr ⟨b, hE, rfl⟩)
      · exact hoK _ (by simp [parFields])
      · exact hoK _ (by simp [parFields])
      · intro h0
        rw [← hm6]
        refine ThashC.wrA_fresh ?_ (by rw [← ThashC.readMem_root, hb5]; rfl) _ _ _
        rw [← hm5]; exact ThashC.wrP_fresh (hfM h0) _ _ _
    -- `_ni == _old`: `Downheap` when `Upheap` did not move it
    have heqv : evalExpr (m3.toStore loc5) (eq (rv "_ni") (rv "_old")) =
        .ok (.bool (UInt32.ofNat Un == UInt32.ofNat old)) :=
      ev_bin_ok (by decide) (by decide) (ev_var h5ni) (ev_var (by rw [h5 _ (by decide)]; exact h1old)) rfl
    by_cases hsame : Un = old
    · subst hsame
      have hU1 : U1 = hs := by
        have := BheapModel.up_same (t.kf m) (x := q) (i := Un) (A := hs) (by rw [hUdef])
        rw [hUdef] at this; exact this
      subst hU1
      rw [beq_self_eq_true] at heqv
      refine ex_when heqv ?_
      simp only [if_true, List.cons_append, List.nil_append]
      have hE3 : rdP m3 o t.eE = some (.ptr ⟨.blk b, []⟩) := by
        rw [kw hpw3 o _ (Or.inl rfl) (fun _ e' => Valid.row_par t hv (by simp [rowFields]) (by simp [parFields]) e'.symm) hob
          (by rw [hE]; rfl)]; exact hE
      have hn3 : rdP m3 o t.nN = some (.u32 (UInt32.ofNat U1.length)) := by
        rw [kw hpw3 o _ (Or.inl rfl) (fun _ e' => Valid.row_par t hv (by simp [rowFields]) (by simp [parFields]) e'.symm) hob
          (by rw [hnN]; rfl), hnN]
      have hk3 : ∀ x ∈ q :: R, t.keyN m3 x = t.keyN m x := fun x hx => by
        unfold keyN
        rw [kw hpw3 x _ (Or.inr (hmemR x hx)) (fun _ => hv.key_ix) (hroots x (hmemR x hx))
          (hrd x (hmemR x hx) _ (by simp [rowFields]))]
      obtain ⟨m4, hcD, hc4, hR4, hpw4, hf4⟩ := t.downheap_call hv hlkD hown hE3 (R := R) (x := q) hn3 hc3 hold hmx30 hR3
        (fun x hx => hroots x (hmemR x hx)) (fun a ha c hc' => hsepH a (Or.inr (hmemR a ha)) c (Or.inr (hmemR c hc')))
        (fun x hx => by rw [hk3 x hx]; exact hkey x (hmemR x hx)) d
      have hk3K : ∀ a, (a = q ∨ a ∈ U1) → t.kf m3 a = t.kf m a := fun a ha => by
        unfold kf
        have hah : a ∈ q :: R := by
          rcases ha with rfl | ha
          · exact List.mem_cons_self ..
          · by_cases haq : a = q
            · subst haq; exact List.mem_cons_self ..
            · rw [← hRdef]; exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne haq).mpr ha)
        rw [hk3 a hah]
      rw [BheapModel.down_congr (t.kf m) _ _ _ rfl hk3K] at hcD hc4 hR4
      refine ex_call_to (by rw [h5ni]; rfl) (args_two (by rw [h5 _ (by decide)]; exact h1par)
        (by rw [h5 _ (by decide)]; exact h1row) (by rw [h5 _ (by decide)]; exact h1old)) hcD ?_
      rw [if_pos rfl] at hrm
      exact kfin m4 _ _ _ (by rw [Env.get?_set_self, h5ni]; rfl) (fun y hy => by rw [Env.get?_set_ne _ hy, h5 _ hy]) hc4 hR4
        (BheapModel.down_length (t.kf m) q _ Un U1 rfl) (BheapModel.down_lt (t.kf m) q _ Un U1 rfl (by omega))
        (hpw3.trans hpw4) (fun h => hf4 (hf3 h)) hrm.1 hrm.2.1
    · have hne3 : (UInt32.ofNat Un == UInt32.ofNat old) = false := by
        rw [beq_eq_false_iff_ne]; intro e'; exact hsame (ofNat_inj (by omega) (by omega) e')
      rw [hne3] at heqv
      refine ex_when heqv ?_
      simp only [Bool.false_eq_true, if_false, List.nil_append]
      rw [if_neg hsame] at hrm
      exact kfin m3 U1 Un loc5 h5ni h5 hc3 hR3 hU1l (by omega) hpw3 hf3 hrm.1 hrm.2.1)
  exact ⟨m', v, hcall, hP⟩

/-- **`Reheap(o, q)`, `q` not in the set**: it goes in (`insert_spec`): a
trap on a refused growth, or the memory holds the set with `q`. -/
theorem reheap_new (hv : t.Valid) {p : Program} (hlk : lookupFun p (t.c.fn "Reheap") = .ok (Bheap.reheapDef t.c))
    (hlkI : lookupFun p (t.c.fn "Insert") = .ok (Bheap.insertDef t.c))
    (hlkR : lookupFun p (t.c.fn "Reserve") = .ok (Bheap.reserveDef t.c))
    (hlkU : lookupFun p (t.c.fn "Upheap") = .ok (Bheap.upheapDef t.c t.key))
    {m : Mem} {o : Path} {rs : List Path} {q : Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (hf : m.Fresh)
    (hq : q ∉ rs) (hrdy : t.Ready m q) (hsep : SepOn o (q :: rs)) (hcap : rs.length + 3 < 2 ^ 29) (d : Nat) :
    (∃ k, callAt p (d + 2) m (t.c.fn "Reheap") (argsV t.c o ++ [.ptr q]) = .error (.trap k)) ∨
    ∃ m' v, callAt p (d + 2) m (t.c.fn "Reheap") (argsV t.c o ++ [.ptr q]) = .ok (m', some v) ∧
      t.Rep m' o (q :: rs) ∧ PWrites (t.opW m o (· ∈ q :: rs)) m m' ∧ m'.Fresh := by
  have hg := t.rep_glob hr hown
  have hfr := frame_fnPV (c := t.c) (m := m) hown hg (op := "Reheap") (ps := [("row", t.c.eT)])
    (r := some (.scalar .u32)) (ls := t.reheapLs) (body := t.reheapSS)
    (by unfold reheapSS Bheap.reheapInSS FieldCtx.args; cases t.c.glob <;> rfl) (by
      intro ld hld
      simp only [reheapLs, List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := [.ptr q]) rfl
  generalize hloc : frameOfV t.c o [("row", t.c.eT)] [.ptr q] t.reheapLs = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by rw [← hloc]; simp only [reheapLs]; bh_get hown
  have hrow : loc0.get? "row" = some (.ptr q) := by rw [← hloc]; simp only [reheapLs]; bh_get hown
  have hguard : evalExpr (m.toStore loc0) (lnot (rf "row" (Bheap.inF t.c))) = .ok (.bool true) :=
    ev_lnot (ev_pq hrow hrdy.1)
  have hargs := args_eval (c := t.c) (m := m) hown hpar hrow
  rcases t.insert_spec hv hlkI hlkR hlkU hown hr hf hq hrdy hsep hcap d with ⟨k, hcI, -⟩ | ⟨m1, hcI, hr1, hpw1, hf1, -, -⟩
  · left
    exact callAt_tp hlk hfr t.reheap_body (tp_when hguard (by
      simp only [if_true, List.cons_append, List.nil_append]
      exact tp_call hargs hcI))
  · right
    obtain ⟨i, -, hqi⟩ := t.rep_ix hr1 (List.mem_cons_self ..)
    obtain ⟨m', v, hc, rfl, hP⟩ := callAt_some (P := fun m' v => v = .u32 (UInt32.ofNat i) ∧ (t.Rep m' o (q :: rs) ∧
        PWrites (t.opW m o (· ∈ q :: rs)) m m' ∧ m'.Fresh)) hlk hfr t.reheap_body (by
      simp only [reheapSS]
      refine ex_when hguard ?_
      simp only [if_true, List.cons_append, List.nil_append]
      refine ex_call hargs hcI ?_
      exact ex_ret (x_ret_some (ev_pq hrow hqi)) ⟨_, rfl, rfl, hr1, hpw1, hf1⟩)
    exact ⟨m', _, hc, hP⟩

/-! ## `ReheapFirst` -/

/-- **The first row**: slot 0 of the owner's block holds `q`. -/
def Top (m : Mem) (o q : Path) : Prop :=
  ∃ b vs, rdP m o t.eE = some (.ptr ⟨.blk b, []⟩) ∧ readMem m ⟨.blk b, []⟩ = some (.arr vs) ∧ vs[0]? = some (.ptr q)

/-- The first row of a non-empty set is a row of it. -/
theorem top_mem {m : Mem} {o : Path} {rs : List Path} (hr : t.Rep m o rs) (hne : rs ≠ []) {q : Path}
    (htop : t.Top m o q) : q ∈ rs := by
  obtain ⟨hs, mx, -, -, hcase, hle, -, hperm, -⟩ := hr
  have hpos : 0 < hs.length := by
    rw [hperm.length_eq]; exact List.length_pos_iff.mpr hne
  obtain ⟨b, vs, hE, hvs, h0⟩ := htop
  rcases hcase with ⟨h0', -⟩ | ⟨-, b', hE', ⟨vs', hvs', -, -, -, hcs⟩, -⟩
  · omega
  rw [hE] at hE'; cases hE'
  rw [hvs] at hvs'; cases hvs'
  rw [(hcs 0 hpos (by omega)).1] at h0; cases h0
  exact hperm.mem_iff.mp (List.getElem_mem hpos)

/-- **`First()` on a non-empty set** returns its first row (`Top`), a row of
the set whose key is at most every row's; nothing is written. -/
theorem first_top {p : Program} (hlk : lookupFun p (t.c.fn "First") = .ok (Bheap.firstDef t.c))
    {m : Mem} {o : Path} {rs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (hne : rs ≠ []) (d : Nat) :
    ∃ q ∈ rs, callAt p d m (t.c.fn "First") (argsV t.c o) = .ok (m, some (.ptr q)) ∧ t.Top m o q ∧
      ∀ r ∈ rs, t.kf m q ≤ t.kf m r := by
  have hg := t.rep_glob hr hown
  obtain ⟨hs, mx, hnN, hmX, hcase, hle, hmx30, hperm, hnd, hfl, hkey, hheap, hsep, hlen⟩ := hr
  have hfr := frame_fnPV (c := t.c) (m := m) hown hg (op := "First") (ps := []) (r := some t.c.eT)
    (ls := [u32L "_z", Bheap.arrL t.c "_a"]) (body := t.firstSS) rfl (by
      intro ld hld
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := []) rfl
  rw [List.append_nil] at hfr
  generalize hloc : frameOfV t.c o [] [] [u32L "_z", Bheap.arrL t.c "_a"] = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by rw [← hloc]; bh_get hown
  have hz : loc0.get? "_z" = some (.u32 (UInt32.ofNat 0)) := by rw [← hloc]; bh_get hown
  have ha : (loc0.get? "_a").isSome := by rw [← hloc]; bh_get hown
  have hzero : evalExpr (m.toStore loc0) (eq (t.c.rpf "n") (u32l 0)) = .ok (.bool (UInt32.ofNat hs.length == UInt32.ofNat 0)) :=
    ev_bin_ok (by decide) (by decide) (ev_pq hpar hnN) rfl rfl
  have hpos : 0 < hs.length := by rw [hperm.length_eq]; exact List.length_pos_iff.mpr hne
  have hne' : (UInt32.ofNat hs.length == UInt32.ofNat 0) = false := by
    rw [beq_eq_false_iff_ne]; intro e; exact (show hs.length ≠ 0 by omega) (ofNat_inj (by omega) (by decide) e)
  rw [hne'] at hzero
  rcases hcase with ⟨hm0, -⟩ | ⟨-, b, hE, ⟨vs, hvs, -, -, -, hcs⟩, -⟩
  · omega
  refine ⟨hs[0], hperm.mem_iff.mp (List.getElem_mem hpos), callAt_val hlk hfr t.first_body ?_,
    ⟨b, vs, hE, hvs, (hcs 0 hpos (by omega)).1⟩,
    fun r hr => BheapModel.heap_min _ hheap (List.getElem?_eq_getElem hpos) r (hperm.mem_iff.mpr hr)⟩
  refine ex_when hzero ?_
  simp only [Bool.false_eq_true, if_false, List.nil_append]
  refine s_var ha (ev_pq hpar hE) ?_
  have h1a : (loc0.set "_a" (.ptr ⟨.blk b, []⟩)).get? "_a" = some (.ptr ⟨.blk b, []⟩) := by
    rw [Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ha; rw [hw]; rfl
  refine ex_ret (x_ret_some (ev_idx h1a
    (by rw [Env.get?_set_ne _ (by decide)]; exact hz) (by rw [← ThashC.readMem_root]; exact hvs)
    (by rw [toNat_ofNat (by decide)]; exact (hcs 0 hpos (by omega)).1))) ⟨rfl, rfl⟩

/-- `ReheapFirst`'s statements. -/
def reheapFirstSS : List Stmt :=
  [ when (eq (t.c.rpf "n") (u32l 0)) [ret (u32l 0)]
  , set (lv "_a") (t.c.rpf "elems"), set (lv "_r") (.rd (Bheap.at_ "_a" "_z"))
  , callTo "_ni" (t.c.fn "Reheap") (t.c.args ++ [rv "_r"])
  , ret (rv "_ni") ]

theorem reheapFirst_body : (Bheap.reheapFirstDef t.c).body = Stmt.block t.reheapFirstSS := rfl

def reheapFirstLs : List LocalDef := [u32L "_z", u32L "_ni", Bheap.arrL t.c "_a", ptrL "_r" t.c.elem]

/-- **`ReheapFirst()` on the empty set**: `0`, nothing written. -/
theorem reheapFirst_empty {p : Program} (hlk : lookupFun p (t.c.fn "ReheapFirst") = .ok (Bheap.reheapFirstDef t.c))
    {m : Mem} {o : Path} (hown : OwnerAt t.c o) (hr : t.Rep m o []) (d : Nat) :
    callAt p d m (t.c.fn "ReheapFirst") (argsV t.c o) = .ok (m, some (.u32 (UInt32.ofNat 0))) := by
  have hg := t.rep_glob hr hown
  have hnN : rdP m o t.nN = some (.u32 (UInt32.ofNat 0)) := by
    obtain ⟨hs, _, h, -, -, -, -, hperm, -⟩ := hr; rw [h, hperm.length_eq]; rfl
  have hfr := frame_fnPV (c := t.c) (m := m) hown hg (op := "ReheapFirst") (ps := []) (r := some (.scalar .u32))
    (ls := t.reheapFirstLs) (body := t.reheapFirstSS) rfl (by
      intro ld hld
      simp only [reheapFirstLs, List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl | rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := []) rfl
  rw [List.append_nil] at hfr
  generalize hloc : frameOfV t.c o [] [] t.reheapFirstLs = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by rw [← hloc]; simp only [reheapFirstLs]; bh_get hown
  refine callAt_val hlk hfr t.reheapFirst_body ?_
  refine ex_when (β := true) (ev_bin_ok (by decide) (by decide) (ev_pq hpar hnN) rfl rfl) ?_
  exact ex_ret (x_ret_some rfl) ⟨rfl, rfl⟩

/-- **`ReheapFirst()`** after the first row `q`'s key changed (`m` is `m₀`,
where `Rep` held and `q` was first, with only `q`'s key written): as
`reheap_in` for `q`. -/
theorem reheapFirst_spec (hv : t.Valid) {p : Program}
    (hlk : lookupFun p (t.c.fn "ReheapFirst") = .ok (Bheap.reheapFirstDef t.c))
    (hlkH : lookupFun p (t.c.fn "Reheap") = .ok (Bheap.reheapDef t.c))
    (hlkU : lookupFun p (t.c.fn "Upheap") = .ok (Bheap.upheapDef t.c t.key))
    (hlkD : lookupFun p (t.c.fn "Downheap") = .ok (Bheap.downheapDef t.c t.key))
    {m₀ m : Mem} {o : Path} {rs : List Path} {q : Path} (hown : OwnerAt t.c o) (hr : t.Rep m₀ o rs) (hne : rs ≠ [])
    (htop : t.Top m₀ o q) (hk : PWrites (t.keyW q) m₀ m) (hkq : (t.keyN m q).isSome) (d : Nat) :
    ∃ m' v, callAt p (d + 2) m (t.c.fn "ReheapFirst") (argsV t.c o) = .ok (m', some v) ∧
      t.Rep m' o rs ∧ rdP m' q t.key = rdP m q t.key ∧ PWrites (t.opW m o (· ∈ rs)) m m' ∧
      rdP m' o t.eE = rdP m o t.eE ∧ rdP m' o t.mX = rdP m o t.mX ∧ (m.Fresh → m'.Fresh) := by
  have hq := t.top_mem hr hne htop
  obtain ⟨hs, mx, hnN0, -, -, -, -, hperm, -, -, -, -, hsep, hlen⟩ := id hr
  have hlrs : hs.length = rs.length := hperm.length_eq
  obtain ⟨b, vs, hE0, hvs0, h0⟩ := htop
  have hsoq : Sep o q := hsep o q (Or.inl rfl) (Or.inr hq)
  have hO : ∀ f ∈ t.parFields, (rdP m₀ o f).isSome → rdP m o f = rdP m₀ o f := fun f hf hs' =>
    t.keyW_keep hk hsoq.symm (fun _ => (Valid.row_par t hv (by simp [rowFields]) hf).symm) hs'
  have hE : rdP m o t.eE = some (.ptr ⟨.blk b, []⟩) := by
    rw [hO _ (by simp [parFields]) (by rw [hE0]; rfl)]; exact hE0
  have hnN : rdP m o t.nN = some (.u32 (UInt32.ofNat hs.length)) := by
    rw [hO _ (by simp [parFields]) (by rw [hnN0]; rfl)]; exact hnN0
  have hqroot : q.root ≠ .blk b := by
    obtain ⟨hs', mx', -, -, hcase, -, -, hperm', -⟩ := id hr
    rcases hcase with ⟨-, h⟩ | ⟨-, b', hb', hc', -⟩
    · rw [h] at hE0; cases hE0
    · rw [hb'] at hE0; cases hE0; exact t.rep_root hc' (hperm'.mem_iff.mpr hq)
  have hvs : readMem m ⟨.blk b, []⟩ = some (.arr vs) := by
    rw [t.keyW_blk hk hqroot (by rw [hvs0]; rfl)]; exact hvs0
  have hpos : 0 < hs.length := by rw [hperm.length_eq]; exact List.length_pos_iff.mpr hne
  have hne' : (UInt32.ofNat hs.length == UInt32.ofNat 0) = false := by
    rw [beq_eq_false_iff_ne]; intro e; exact (show hs.length ≠ 0 by omega) (ofNat_inj (by omega) (by decide) e)
  have hg : ∀ g, t.c.glob = some g → ∃ v, Env.get? m.glb g = some v := by
    intro g hg'; have h := hown; unfold OwnerAt at h; rw [hg'] at h; subst h; exact glob_of_rdP hnN
  have hfr := frame_fnPV (c := t.c) (m := m) hown hg (op := "ReheapFirst") (ps := []) (r := some (.scalar .u32))
    (ls := t.reheapFirstLs) (body := t.reheapFirstSS) rfl (by
      intro ld hld
      simp only [reheapFirstLs, List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl | rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := []) rfl
  rw [List.append_nil] at hfr
  generalize hloc : frameOfV t.c o [] [] t.reheapFirstLs = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by rw [← hloc]; simp only [reheapFirstLs]; bh_get hown
  have hz : loc0.get? "_z" = some (.u32 (UInt32.ofNat 0)) := by rw [← hloc]; simp only [reheapFirstLs]; bh_get hown
  have hsome : ∀ y ∈ ["_ni", "_a", "_r"], (loc0.get? y).isSome := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rw [← hloc]; simp only [reheapFirstLs]
    rcases hy with rfl | rfl | rfl <;> bh_get hown
  obtain ⟨m', v, hcH, hP⟩ := t.reheap_in hv hlkH hlkU hlkD hown hr hq hk hkq d
  obtain ⟨m'', v', hc, rfl, rfl, hP'⟩ := callAt_some (P := fun m'' v' => m'' = m' ∧ v' = v ∧ True) hlk hfr
    t.reheapFirst_body (by
      simp only [reheapFirstSS]
      have hzero : evalExpr (m.toStore loc0) (eq (t.c.rpf "n") (u32l 0)) = .ok (.bool false) := by
        rw [← hne']; exact ev_bin_ok (by decide) (by decide) (ev_pq hpar hnN) rfl rfl
      refine ex_when hzero ?_
      simp only [Bool.false_eq_true, if_false, List.nil_append]
      refine s_var (hsome "_a" (by simp)) (ev_pq hpar hE) ?_
      generalize hl1 : loc0.set "_a" (.ptr ⟨.blk b, []⟩) = loc1
      have h1a : loc1.get? "_a" = some (.ptr ⟨.blk b, []⟩) := by
        rw [← hl1, Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_a" (by simp)); rw [hw]; rfl
      have h1 : ∀ y, y ≠ "_a" → loc1.get? y = loc0.get? y := fun y hy => by rw [← hl1, Env.get?_set_ne _ hy]
      refine s_var (by rw [h1 _ (by decide)]; exact hsome "_r" (by simp))
        (ev_idx h1a (by rw [h1 _ (by decide)]; exact hz) (by rw [← ThashC.readMem_root]; exact hvs)
          (by rw [toNat_ofNat (by decide)]; exact h0)) ?_
      generalize hl2 : loc1.set "_r" (.ptr q) = loc2
      have h2r : loc2.get? "_r" = some (.ptr q) := by
        rw [← hl2, Env.get?_set_self, h1 _ (by decide)]
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_r" (by simp)); rw [hw]; rfl
      have h2 : ∀ y, y ≠ "_r" → loc2.get? y = loc1.get? y := fun y hy => by rw [← hl2, Env.get?_set_ne _ hy]
      have h2p : loc2.get? "parent" = some (.ptr o) := by rw [h2 _ (by decide), h1 _ (by decide)]; exact hpar
      refine ex_call_to (by rw [h2 _ (by decide), h1 _ (by decide)]; exact hsome "_ni" (by simp))
        (args_eval (c := t.c) hown h2p h2r) hcH ?_
      have h3 : (loc2.set "_ni" v).get? "_ni" = some v := by
        rw [Env.get?_set_self, h2 _ (by decide), h1 _ (by decide)]
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_ni" (by simp)); rw [hw]; rfl
      exact ex_ret (x_ret_some (ev_var h3)) ⟨_, rfl, by simp, rfl, trivial⟩)
  exact ⟨_, _, hc, hP⟩

end Bh

end Amcc.Gen.BheapC
