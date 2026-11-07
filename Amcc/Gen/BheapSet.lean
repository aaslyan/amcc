import Amcc.Gen.BheapClear
import Amcc.Gen.XrefProof

/-!
# `Bheap`: `Set` and `SetIfBetter` (card `bheap-rest`)

`Set(o, q, v)` writes `q`'s key, then evaluates the field's `inscond`
(`Bh.cond`) on `q`, its value `β` (`Xref.condV`, read after the write):
`Reheap` if it holds, else `Remove` with the old key put back around it.

* `set_in`: `q` in the set: the set, or the set without `q` (then ready).
* `set_new`: `q` not in the set: a trap (a refused growth), or the set with
  `q` when `β`; the set unchanged otherwise.
* `setIfBetter_in`: `q` in the set: `set_in` when the new key `n` is at most
  `q`'s, else nothing. `setIfBetter_new`: `set_new`.
* `remove_out`: `Remove` of a row whose flag is clear writes nothing.

In every case `q`'s key is `v` afterwards.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.BheapC

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.RbtreeC (encPtr decKey key_lt)
open Amcc.Gen.Rbtree (SepOn)
open Amcc.Gen.ThashC (fld_nov root_nov keep_fld)
open Amcc.Gen.Xref (condV ev_condV)

namespace Bh

variable (t : Bh)

/-- A row of the set is outside the owner's block. -/
theorem rep_root' {m : Mem} {o : Path} {rs : List Path} (hr : t.Rep m o rs) {q : Path} (hq : q ∈ rs) {b : Nat}
    (hb : rdP m o t.eE = some (.ptr ⟨.blk b, []⟩)) : q.root ≠ .blk b := by
  obtain ⟨hs, mx, -, -, hcase, -, -, hperm, -⟩ := hr
  rcases hcase with ⟨-, h⟩ | ⟨-, b', hb', hc, -⟩
  · rw [h] at hb; cases hb
  · rw [hb'] at hb; cases hb; exact t.rep_root hc (hperm.mem_iff.mpr hq)

/-- A readable row field is outside the owner's block. -/
theorem rep_root_rd {m : Mem} {o : Path} {rs : List Path} (hr : t.Rep m o rs) {q : Path} {f : Ident}
    (hq : (rdP m q f).isSome) {b : Nat} (hb : rdP m o t.eE = some (.ptr ⟨.blk b, []⟩)) : q.root ≠ .blk b := by
  obtain ⟨hs, mx, -, -, hcase, -⟩ := hr
  rcases hcase with ⟨-, h⟩ | ⟨-, b', hb', ⟨vs, hvs, -, hvp, -⟩, -⟩
  · rw [h] at hb; cases hb
  · rw [hb'] at hb; cases hb; exact fld_not_ptrarr hvs hvp hq

/-- **Writing the key of a row not in the set** keeps the set. -/
theorem rep_wrKey (hv : t.Valid) {m : Mem} {o : Path} {rs : List Path} {q : Path} (hr : t.Rep m o rs) (hq : q ∉ rs)
    (hsq : ∀ x, (x = o ∨ x ∈ rs) → Sep q x) (hroot : ∀ b, rdP m o t.eE = some (.ptr ⟨.blk b, []⟩) → q.root ≠ .blk b)
    (w : Value) : t.Rep (wrP m q t.key w) o rs :=
  t.rep_frame hr (fun r hrf => by
    rcases hrf with ⟨f, hf, rfl⟩ | ⟨x, f, hx, hf, rfl⟩ | ⟨b, hb, rfl⟩
    · exact rdP_wrP_other (hsq o (Or.inl rfl)) (Or.inr (Valid.row_par t hv (f := t.key) (by simp [rowFields]) hf).symm)
    · exact rdP_wrP_other (hsq x (Or.inr hx)) (Or.inl (fun e => hq (e ▸ hx)))
    · exact readMem_blk_wrP (hroot b hb) w)

/-- **A key written and the old one put back** keeps the set. -/
theorem rep_wrKey_back (hv : t.Valid) {m : Mem} {o : Path} {rs : List Path} {q : Path} (hr : t.Rep m o rs)
    (hq : q ∈ rs) {k0 : Value} (hk0 : rdP m q t.key = some k0) (w : Value) :
    t.Rep (wrP (wrP m q t.key w) q t.key k0) o rs := by
  have hsep : SepOn o rs := by obtain ⟨_, _, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hr; exact h
  refine t.rep_frame hr (fun r hrf => ?_)
  rcases hrf with ⟨f, hf, rfl⟩ | ⟨x, f, hx, hf, rfl⟩ | ⟨b, hb, rfl⟩
  · have hs := hsep q o (Or.inr hq) (Or.inl rfl)
    have hne := (Valid.row_par t hv (f := t.key) (by simp [rowFields]) hf).symm
    show rdP _ o f = rdP m o f
    rw [rdP_wrP_other hs (Or.inr hne), rdP_wrP_other hs (Or.inr hne)]
  · have hs := hsep q x (Or.inr hq) (Or.inr hx)
    show rdP _ x f = rdP m x f
    by_cases h : x = q ∧ f = t.key
    · obtain ⟨rfl, rfl⟩ := h
      rw [hk0]; exact rdP_wrP_self (by rw [rdP_wrP_self (by rw [hk0]; rfl)]; rfl) _
    · have h' : q ≠ x ∨ f ≠ t.key := by
        by_cases hx' : x = q
        · exact Or.inr (fun e => h ⟨hx', e⟩)
        · exact Or.inl (Ne.symm hx')
      rw [rdP_wrP_other hs h', rdP_wrP_other hs h']
  · rw [readMem_blk_wrP (t.rep_root' hr hq hb), readMem_blk_wrP (t.rep_root' hr hq hb)]

/-- **`Remove(o, q)`, `q`'s flag clear**: nothing is written. -/
theorem remove_out {p : Program} (hlk : lookupFun p (t.c.fn "Remove") = .ok (Bheap.removeDef t.c))
    {m : Mem} {o : Path} {rs : List Path} {q : Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs)
    (hin : rdP m q t.inl = some (.bool false)) (d : Nat) :
    callAt p d m (t.c.fn "Remove") (argsV t.c o ++ [.ptr q]) = .ok (m, none) := by
  have hfr := frame_fnPV (c := t.c) (m := m) hown (t.rep_glob hr hown) (op := "Remove") (ps := [("row", t.c.eT)])
    (r := none) (ls := [u32L "_old", u32L "_n", u32L "_ni", Bheap.arrL t.c "_a", ptrL "_e" t.c.elem])
    (body := [when (rf "row" (Bheap.inF t.c)) t.remSS]) (by unfold remSS FieldCtx.args; cases t.c.glob <;> rfl) (by
      intro ld hld
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := [.ptr q]) rfl
  generalize hloc : frameOfV t.c o [("row", t.c.eT)] [.ptr q]
    [u32L "_old", u32L "_n", u32L "_ni", Bheap.arrL t.c "_a", ptrL "_e" t.c.elem] = loc0 at hfr
  have hrow : loc0.get? "row" = some (.ptr q) := by rw [← hloc]; bh_get hown
  obtain ⟨m', hc, rfl⟩ := callAt_none (P := fun m' => m' = m) hlk hfr rfl
    (ex_when (ev_pq hrow hin) (ex_nil ⟨rfl, rfl⟩))
  exact hc

/-- `Set`'s statements. -/
def setSS : List Stmt :=
  [ set (lv "_k") (rf "row" t.key)
  , set (fx "row" t.key) (rv "new_key")
  , ifte t.cond [call (t.c.fn "Reheap") (t.c.args ++ [rv "row"])]
      [set (fx "row" t.key) (rv "_k"), call (t.c.fn "Remove") (t.c.args ++ [rv "row"]), set (fx "row" t.key) (rv "new_key")] ]

theorem set_body : (Bheap.setDef t.c t.key t.kt t.cond).body = Stmt.block t.setSS := rfl

/-- The frame of a root field's function whose body names no `parent`: it has none. -/
theorem frame_glob_nom {c : FieldCtx} {m : Mem} {o : Path} {g : Ident} (hc : c.glob = some g)
    {op : String} {ps : List (Ident × ValTy)} {r : Option ValTy} {ls : List LocalDef} {body : List Stmt}
    (hm : stmtMentions "parent" (blk body) = false) (hls : ∀ ld ∈ ls, ConstInit ld.init)
    {vs : List Value} (hlen : ps.length = vs.length) :
    buildFrame m (c.fnP op ps r ls body) (argsV c o ++ vs) = .ok (bp ps vs ++ nlv ls) := by
  unfold argsV
  simp only [buildFrame, FieldCtx.fnP, FieldCtx.params, hc, hm, Bool.false_eq_true, if_false, List.nil_append,
    bindParams_ok ps vs hlen, bind, Except.bind]
  exact foldlM_consts (fun acc ld h => by simp [ev_initV h]) ls _ hls

/-- `Set`'s frame: `parent` (unless under the root with an `inscond` that
does not need it), `row`, `new_key`, `_k`. -/
theorem set_frame {m : Mem} {o : Path} (hown : OwnerAt t.c o) (hg : ∀ g, t.c.glob = some g → ∃ v, Env.get? m.glb g = some v)
    (q : Path) (v : Value) :
    ∃ loc0, buildFrame m (Bheap.setDef t.c t.key t.kt t.cond) (argsV t.c o ++ [.ptr q, v]) = .ok loc0 ∧
      (t.c.glob = none → loc0.get? "parent" = some (.ptr o)) ∧ loc0.get? "row" = some (.ptr q) ∧
      loc0.get? "new_key" = some v ∧ (loc0.get? "_k").isSome := by
  have hls : ∀ ld ∈ [LocalDef.zeroed "_k" t.kt], ConstInit ld.init := by
    intro ld hld
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hld
    subst hld; cases t.kt <;> exact Or.inl ⟨_, rfl⟩
  cases hm : stmtMentions "parent" (blk t.setSS)
  · cases hc : t.c.glob with
    | none =>
      exfalso; revert hm
      simp [setSS, FieldCtx.args, hc, stmtMentions, exprMentions, lvalMentions, blk, ifte, call, set, rv, Stmt.block]
    | some g =>
      refine ⟨bp [("row", t.c.eT), ("new_key", .scalar t.kt)] [.ptr q, v] ++ nlv [LocalDef.zeroed "_k" t.kt],
        frame_glob_nom (c := t.c) hc (op := "Set") (r := none) (body := t.setSS) hm hls rfl,
        fun h => by simp at h, ?_, ?_, ?_⟩ <;> cases t.kt <;> simp [Env.get?, bp, nlv, initV, LocalDef.zeroed]
  · have hfr := frame_fnPV (c := t.c) (m := m) hown hg (op := "Set") (ps := [("row", t.c.eT), ("new_key", .scalar t.kt)])
      (r := none) (ls := [LocalDef.zeroed "_k" t.kt]) (body := t.setSS) hm hls (vs := [.ptr q, v]) rfl
    refine ⟨_, hfr, fun _ => ?_, ?_, ?_, ?_⟩ <;> cases t.kt <;> bh_get hown

/-- **`Set(o, q, v)`, `q` in the set**, `v` a key, `β` the `inscond` on `q`
with the new key: the set (`β`), or the set without `q`, then ready; `q`'s
key is `v`; only the owner's fields, the rows' `idx` and flag, `q`'s key and
the block are written. -/
theorem set_in (hv : t.Valid) {p : Program} (hlk : lookupFun p (t.c.fn "Set") = .ok (Bheap.setDef t.c t.key t.kt t.cond))
    (hlkH : lookupFun p (t.c.fn "Reheap") = .ok (Bheap.reheapDef t.c))
    (hlkU : lookupFun p (t.c.fn "Upheap") = .ok (Bheap.upheapDef t.c t.key))
    (hlkD : lookupFun p (t.c.fn "Downheap") = .ok (Bheap.downheapDef t.c t.key))
    (hlkR : lookupFun p (t.c.fn "Remove") = .ok (Bheap.removeDef t.c))
    {m : Mem} {o : Path} {rs : List Path} {q : Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (hq : q ∈ rs)
    {v : Value} {n : Nat} (hkv : decKey t.kt (some v) = some n)
    {β : Bool} (hβ : condV (wrP m q t.key v) q t.cond = some β) (d : Nat) :
    ∃ m', callAt p (d + 3) m (t.c.fn "Set") (argsV t.c o ++ [.ptr q, v]) = .ok (m', none) ∧
      t.Rep m' o (if β then rs else rs.erase q) ∧ rdP m' q t.key = some v ∧ (β = false → t.Ready m' q) ∧
      PWrites (fun w => t.opW m o (· ∈ rs) w ∨ t.keyW q w) m m' ∧ (m.Fresh → m'.Fresh) := by
  obtain ⟨loc0, hfr, hpar, hrow, hnk, hk⟩ := t.set_frame hown (t.rep_glob hr hown) q v
  obtain ⟨hs, mx, -, -, -, -, -, hperm, hnd, -, hkey, -, hsep, -⟩ := id hr
  have hqs : q ∈ hs := hperm.mem_iff.mpr hq
  obtain ⟨k0, hk0, -⟩ := t.key_val (hkey q hqs)
  have hsoq : Sep o q := hsep o q (Or.inl rfl) (Or.inr hq)
  have heE : ∀ M w, rdP (wrP M q t.key w) o t.eE = rdP M o t.eE := fun M w =>
    rdP_wrP_other hsoq.symm (Or.inr (Valid.row_par t hv (f := t.key) (by simp [rowFields]) (by simp [parFields])).symm)
  -- `opW` of a memory with the same block is `opW m`
  have hopW : ∀ M, rdP M o t.eE = rdP m o t.eE → ∀ R x, t.opW M o R x → t.opW m o R x := fun M hM R x h => by
    rcases h with h | h | ⟨b, hb, rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨b, by rw [← hM]; exact hb, rfl⟩)
  have hpk : ∀ M w, PWrites (fun w => t.opW m o (· ∈ rs) w ∨ t.keyW q w) M (wrP M q t.key w) := fun M w =>
    (PWrites.refl _ M).wrP (Or.inr rfl) w
  have hkey1 : rdP (wrP m q t.key v) q t.key = some v := rdP_wrP_self (by rw [hk0]; rfl) v
  have hkq1 : (t.keyN (wrP m q t.key v) q).isSome := by unfold keyN; rw [hkey1, hkv]; rfl
  obtain ⟨m', hc, hP⟩ := callAt_none (P := fun M => t.Rep M o (if β then rs else rs.erase q) ∧ rdP M q t.key = some v ∧
      (β = false → t.Ready M q) ∧ PWrites (fun w => t.opW m o (· ∈ rs) w ∨ t.keyW q w) m M ∧ (m.Fresh → M.Fresh))
      hlk hfr t.set_body (by
    simp only [setSS]
    refine s_var hk (ev_pq hrow hk0) ?_
    generalize hl1 : loc0.set "_k" k0 = loc1
    have h1 : ∀ y, y ≠ "_k" → loc1.get? y = loc0.get? y := fun y hy => by rw [← hl1, Env.get?_set_ne _ hy]
    have h1k : loc1.get? "_k" = some k0 := by
      rw [← hl1, Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hk; rw [hw]; rfl
    have h1row : loc1.get? "row" = some (.ptr q) := by rw [h1 _ (by decide)]; exact hrow
    have h1nk : loc1.get? "new_key" = some v := by rw [h1 _ (by decide)]; exact hnk
    have h1par : t.c.glob = none → loc1.get? "parent" = some (.ptr o) := fun h => by rw [h1 _ (by decide)]; exact hpar h
    refine ex_cons (x_set_pq h1row hk0 (ev_var h1nk)) ?_
    refine ex_cond (ev_condV h1row t.cond hβ) ?_
    cases β
    · -- the condition fails: the old key back, `Remove`, the new key
      simp only [Bool.false_eq_true, if_false]
      refine ex_blk ?_
      simp only [List.cons_append, List.nil_append]
      refine ex_cons (x_set_pq h1row hkey1 (ev_var h1k)) ?_
      have hr2 := t.rep_wrKey_back hv hr hq hk0 v
      have hk2 : rdP (wrP (wrP m q t.key v) q t.key k0) q t.key = some k0 := rdP_wrP_self (by rw [hkey1]; rfl) k0
      obtain ⟨m3, hcR, hr3, hrdy3, hk3, hpw3, hE3, -, hf3⟩ := t.remove_spec hv hlkR hlkU hlkD hown hr2 hq (d + 1)
      refine ex_call (args_lit' h1par (rv "row") (ev_var h1row)) hcR ?_
      rw [hk2] at hk3
      refine ex_cons (x_set_pq h1row hk3 (ev_var h1nk)) (ex_nil ⟨rfl, ?_⟩)
      simp only [Mem.toStore_toMem]
      have hE3' : rdP m3 o t.eE = rdP m o t.eE := by rw [hE3, heE, heE]
      have hnd' : rs.Nodup := (List.Perm.nodup_iff hperm).mp hnd
      have hqe : q ∉ rs.erase q := fun h => ((List.Nodup.mem_erase_iff hnd').mp h).1 rfl
      refine ⟨t.rep_wrKey hv hr3 hqe (fun x hx => ?_) (fun b hb => ?_) v, rdP_wrP_self (by rw [hk3]; rfl) v,
        fun _ => ?_, ?_, fun h => ThashC.wrP_fresh (hf3 (ThashC.wrP_fresh (ThashC.wrP_fresh h _ _ _) _ _ _)) _ _ _⟩
      · rcases hx with rfl | hx
        · exact hsoq.symm
        · exact hsep q x (Or.inr hq) (Or.inr (List.mem_of_mem_erase hx))
      · rw [hE3'] at hb; exact t.rep_root' hr hq hb
      · obtain ⟨h1', h2', h3'⟩ := hrdy3
        refine ⟨by rw [rdP_wrP_fld _ _ hv.key_inl.symm]; exact h1', by rw [rdP_wrP_fld _ _ hv.key_ix.symm]; exact h2', ?_⟩
        unfold keyN; rw [rdP_wrP_self (by rw [hk3]; rfl), hkv]; rfl
      · exact ((hpk m v).trans (hpk _ k0)).trans ((hpw3.mono (fun w h => Or.inl (hopW _ (by rw [heE, heE]) _ _ h))).trans
          (hpk _ v))
    · -- it holds: `Reheap`
      simp only [if_true]
      refine ex_blk ?_
      obtain ⟨m4, w4, hcH, hr4, hk4, hpw4, hE4, -, hf4⟩ :=
        t.reheap_in hv hlkH hlkU hlkD hown hr hq ((PWrites.refl (t.keyW q) m).wrP (rfl : t.keyW q (fldPath q t.key)) v) hkq1 (d + 1)
      refine ex_call (args_lit' h1par (rv "row") (ev_var h1row)) hcH (ex_nil ⟨rfl, ?_⟩)
      simp only [Mem.toStore_toMem]
      refine ⟨hr4, by rw [hk4]; exact hkey1, fun h => absurd h (by decide), ?_,
        fun h => hf4 (ThashC.wrP_fresh h _ _ _)⟩
      exact (hpk m v).trans (hpw4.mono (fun w h => Or.inl (hopW _ (heE m v) _ _ h))))
  exact ⟨m', hc, hP⟩

/-- **`Set(o, q, v)`, `q` not in the set and ready**, `β` the `inscond` on `q`
with the new key: when `β`, a trap (a refused growth) or the set with `q`;
otherwise the set unchanged and `q` still ready. `q`'s key is `v`. -/
theorem set_new (hv : t.Valid) {p : Program} (hlk : lookupFun p (t.c.fn "Set") = .ok (Bheap.setDef t.c t.key t.kt t.cond))
    (hlkH : lookupFun p (t.c.fn "Reheap") = .ok (Bheap.reheapDef t.c))
    (hlkI : lookupFun p (t.c.fn "Insert") = .ok (Bheap.insertDef t.c))
    (hlkRs : lookupFun p (t.c.fn "Reserve") = .ok (Bheap.reserveDef t.c))
    (hlkU : lookupFun p (t.c.fn "Upheap") = .ok (Bheap.upheapDef t.c t.key))
    (hlkR : lookupFun p (t.c.fn "Remove") = .ok (Bheap.removeDef t.c))
    {m : Mem} {o : Path} {rs : List Path} {q : Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (hf : m.Fresh)
    (hq : q ∉ rs) (hrdy : t.Ready m q) (hsep : SepOn o (q :: rs)) (hcap : rs.length + 3 < 2 ^ 29)
    {v : Value} {n : Nat} (hkv : decKey t.kt (some v) = some n)
    {β : Bool} (hβ : condV (wrP m q t.key v) q t.cond = some β) (d : Nat) :
    (β = true ∧ ∃ k, callAt p (d + 3) m (t.c.fn "Set") (argsV t.c o ++ [.ptr q, v]) = .error (.trap k)) ∨
    ∃ m', callAt p (d + 3) m (t.c.fn "Set") (argsV t.c o ++ [.ptr q, v]) = .ok (m', none) ∧
      t.Rep m' o (if β then q :: rs else rs) ∧ rdP m' q t.key = some v ∧ (β = false → t.Ready m' q) ∧
      PWrites (fun w => t.opW m o (· ∈ q :: rs) w ∨ t.keyW q w) m m' ∧ m'.Fresh := by
  obtain ⟨loc0, hfr, hpar, hrow, hnk, hk⟩ := t.set_frame hown (t.rep_glob hr hown) q v
  obtain ⟨hin, hix, hkq⟩ := hrdy
  obtain ⟨k0, hk0, -⟩ := t.key_val hkq
  have hsoq : Sep o q := hsep o q (Or.inl rfl) (Or.inr (List.mem_cons_self ..))
  have hsq : ∀ x, (x = o ∨ x ∈ rs) → Sep q x := fun x hx =>
    hsep q x (Or.inr (List.mem_cons_self ..)) (hx.imp id (List.mem_cons_of_mem _))
  have heE : ∀ M w, rdP (wrP M q t.key w) o t.eE = rdP M o t.eE := fun M w =>
    rdP_wrP_other hsoq.symm (Or.inr (Valid.row_par t hv (f := t.key) (by simp [rowFields]) (by simp [parFields])).symm)
  have hroot : ∀ b, rdP m o t.eE = some (.ptr ⟨.blk b, []⟩) → q.root ≠ .blk b := fun b hb =>
    t.rep_root_rd hr (f := t.key) (by rw [hk0]; rfl) hb
  -- a key write keeps the set, the flag, the `idx`
  have hRk : ∀ M, t.Rep M o rs → rdP M o t.eE = rdP m o t.eE → ∀ w, t.Rep (wrP M q t.key w) o rs := fun M hM hME w =>
    t.rep_wrKey hv hM hq hsq (fun b hb => hroot b (by rw [← hME]; exact hb)) w
  have hopW : ∀ M, rdP M o t.eE = rdP m o t.eE → ∀ R x, t.opW M o R x → t.opW m o R x := fun M hM R x h => by
    rcases h with h | h | ⟨b, hb, rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨b, by rw [← hM]; exact hb, rfl⟩)
  have hpk : ∀ M w, PWrites (fun w => t.opW m o (· ∈ q :: rs) w ∨ t.keyW q w) M (wrP M q t.key w) := fun M w =>
    (PWrites.refl _ M).wrP (Or.inr rfl) w
  have hm1 : rdP (wrP m q t.key v) q t.key = some v := rdP_wrP_self (by rw [hk0]; rfl) v
  have hr1 : t.Rep (wrP m q t.key v) o rs := hRk m hr rfl v
  have hrdy1 : t.Ready (wrP m q t.key v) q :=
    ⟨by rw [rdP_wrP_fld _ _ hv.key_inl.symm]; exact hin, by rw [rdP_wrP_fld _ _ hv.key_ix.symm]; exact hix,
      by unfold keyN; rw [hm1, hkv]; rfl⟩
  -- the steps before the branch
  obtain ⟨w0, hw0⟩ := Option.isSome_iff_exists.mp hk
  generalize hl1 : loc0.set "_k" k0 = loc1
  have h1 : ∀ y, y ≠ "_k" → loc1.get? y = loc0.get? y := fun y hy => by rw [← hl1, Env.get?_set_ne _ hy]
  have h1k : loc1.get? "_k" = some k0 := by rw [← hl1, Env.get?_set_self, hw0]; rfl
  have h1row : loc1.get? "row" = some (.ptr q) := by rw [h1 _ (by decide)]; exact hrow
  have h1nk : loc1.get? "new_key" = some v := by rw [h1 _ (by decide)]; exact hnk
  have h1par : t.c.glob = none → loc1.get? "parent" = some (.ptr o) := fun h => by rw [h1 _ (by decide)]; exact hpar h
  have hs1 : execAt p (cl p (d + 3)) (set (lv "_k") (rf "row" t.key)) (m.toStore loc0) = .ok (m.toStore loc1, .normal) := by
    rw [← hl1]; exact x_set_var hw0 (ev_pq hrow hk0)
  have hs2 : execAt p (cl p (d + 3)) (set (fx "row" t.key) (rv "new_key")) (m.toStore loc1) =
      .ok ((wrP m q t.key v).toStore loc1, .normal) := x_set_pq h1row hk0 (ev_var h1nk)
  have hcnd := ev_condV (m := wrP m q t.key v) h1row t.cond hβ
  cases β
  · -- the condition fails: `Remove` does nothing
    right
    have hr2 := hRk _ hr1 (heE m v) k0
    have hin2 : rdP (wrP (wrP m q t.key v) q t.key k0) q t.inl = some (.bool false) := by
      rw [rdP_wrP_fld _ _ hv.key_inl.symm, rdP_wrP_fld _ _ hv.key_inl.symm]; exact hin
    have hcR := t.remove_out hlkR hown hr2 hin2 (d + 2)
    obtain ⟨m', hc, hP⟩ := callAt_none (P := fun M => t.Rep M o rs ∧ rdP M q t.key = some v ∧ t.Ready M q ∧
        PWrites (fun w => t.opW m o (· ∈ q :: rs) w ∨ t.keyW q w) m M ∧ M.Fresh) hlk hfr t.set_body (by
      simp only [setSS]
      refine ex_cons hs1 (ex_cons hs2 (ex_cond hcnd ?_))
      simp only [Bool.false_eq_true, if_false]
      refine ex_blk ?_
      simp only [List.cons_append, List.nil_append]
      refine ex_cons (x_set_pq h1row hm1 (ev_var h1k)) ?_
      refine ex_call (args_lit' h1par (rv "row") (ev_var h1row)) hcR ?_
      have hk2 : rdP (wrP (wrP m q t.key v) q t.key k0) q t.key = some k0 := rdP_wrP_self (by rw [hm1]; rfl) k0
      refine ex_cons (x_set_pq h1row hk2 (ev_var h1nk)) (ex_nil ⟨rfl, ?_⟩)
      simp only [Mem.toStore_toMem]
      refine ⟨hRk _ hr2 (by rw [heE, heE]) v, rdP_wrP_self (by rw [hk2]; rfl) v, ⟨?_, ?_, ?_⟩,
        ((hpk m v).trans (hpk _ k0)).trans (hpk _ v),
        ThashC.wrP_fresh (ThashC.wrP_fresh (ThashC.wrP_fresh hf _ _ _) _ _ _) _ _ _⟩
      · rw [rdP_wrP_fld _ _ hv.key_inl.symm]; exact hin2
      · rw [rdP_wrP_fld _ _ hv.key_ix.symm, rdP_wrP_fld _ _ hv.key_ix.symm, rdP_wrP_fld _ _ hv.key_ix.symm]; exact hix
      · unfold keyN; rw [rdP_wrP_self (by rw [hk2]; rfl), hkv]; rfl)
    exact ⟨m', hc, hP.1, hP.2.1, fun _ => hP.2.2.1, hP.2.2.2⟩
  · -- it holds: `Reheap`, which inserts
    have hf1 : (wrP m q t.key v).Fresh := ThashC.wrP_fresh hf _ _ _
    rcases t.reheap_new hv hlkH hlkI hlkRs hlkU hown hr1 hf1 hq hrdy1 hsep hcap d with ⟨k, hcH⟩ | ⟨m4, w4, hcH, hr4, hpw4, hf4⟩
    · left
      refine ⟨rfl, callAt_tp hlk hfr t.set_body ?_⟩
      simp only [setSS]
      refine tp_cons hs1 (tp_cons hs2 (tp_cond hcnd ?_))
      simp only [if_true]
      exact tp_blk (tp_call (args_lit' h1par (rv "row") (ev_var h1row)) hcH)
    · right
      obtain ⟨m', hc, hP⟩ := callAt_none (P := fun M => M = m4) hlk hfr t.set_body (by
        simp only [setSS]
        refine ex_cons hs1 (ex_cons hs2 (ex_cond hcnd ?_))
        simp only [if_true]
        refine ex_blk ?_
        exact ex_call (args_lit' h1par (rv "row") (ev_var h1row)) hcH (ex_nil ⟨rfl, rfl⟩))
      subst hP
      have hk4 : rdP m' q t.key = rdP (wrP m q t.key v) q t.key :=
        t.opW_keep hv hpw4 (by simp [rowFields]) hsoq (fun y hy => hsep y q (Or.inr hy) (Or.inr (List.mem_cons_self ..)))
          (fun _ => by simp [wFields, hv.key_ix, hv.key_inl]) (fun b hb => by rw [heE] at hb; exact hroot b hb)
          (by rw [hm1]; rfl)
      exact ⟨m', hc, hr4, by rw [hk4]; exact hm1, fun h => absurd h (by decide),
        (hpk m v).trans (hpw4.mono (fun w h => Or.inl (hopW _ (heE m v) _ _ h))), hf4⟩

/-! ## `SetIfBetter` -/

theorem args_two' {c : FieldCtx} {o : Path} {m : Mem} {loc : Env}
    (hpar : c.glob = none → loc.get? "parent" = some (.ptr o))
    {x y : Ident} {v w : Value} (hx : loc.get? x = some v) (hy : loc.get? y = some w) :
    (c.args ++ [rv x, rv y]).mapM (evalExpr (m.toStore loc)) = .ok (argsV c o ++ [v, w]) := by
  unfold FieldCtx.args argsV
  cases hc : c.glob with
  | none => exact mapM_evalExpr_cons (ev_var (hpar hc)) (mapM_evalExpr_cons (ev_var hx) (mapM_evalExpr_cons (ev_var hy) rfl))
  | some _ => exact mapM_evalExpr_cons (ev_var hx) (mapM_evalExpr_cons (ev_var hy) rfl)

/-- `SetIfBetter`'s statements. -/
def sibSS : List Stmt :=
  [ set (lv "_b") (bl true)
  , when (rf "row" (Bheap.inF t.c)) [callTo "_b" (t.c.fn "ElemLtval") [rv "row", rv "new_key"], set (lv "_b") (lnot (rv "_b"))]
  , when (rv "_b") [call (t.c.fn "Set") (t.c.args ++ [rv "row", rv "new_key"])] ]

theorem sib_body : (Bheap.setIfBetterDef t.c t.kt).body = Stmt.block t.sibSS := rfl

/-- `SetIfBetter`'s frame. -/
theorem sib_frame {m : Mem} {o : Path} (hown : OwnerAt t.c o) (hg : ∀ g, t.c.glob = some g → ∃ v, Env.get? m.glb g = some v)
    (q : Path) (v : Value) :
    ∃ loc0, buildFrame m (Bheap.setIfBetterDef t.c t.kt) (argsV t.c o ++ [.ptr q, v]) = .ok loc0 ∧
      (t.c.glob = none → loc0.get? "parent" = some (.ptr o)) ∧ loc0.get? "row" = some (.ptr q) ∧
      loc0.get? "new_key" = some v ∧ (loc0.get? "_b").isSome := by
  have hls : ∀ ld ∈ [boolL "_b"], ConstInit ld.init := by
    intro ld hld
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hld
    subst hld; exact Or.inl ⟨_, rfl⟩
  cases hm : stmtMentions "parent" (blk t.sibSS)
  · cases hc : t.c.glob with
    | none =>
      exfalso; revert hm
      simp [sibSS, FieldCtx.args, hc, stmtMentions, exprMentions, lvalMentions, blk, when, call, callTo, set, rv,
        Stmt.block, Stmt.when]
    | some g =>
      refine ⟨bp [("row", t.c.eT), ("new_key", .scalar t.kt)] [.ptr q, v] ++ nlv [boolL "_b"],
        frame_glob_nom (c := t.c) hc (op := "SetIfBetter") (r := none) (body := t.sibSS) hm hls rfl,
        fun h => by simp at h, ?_, ?_, ?_⟩ <;> simp [Env.get?, bp, nlv, initV, boolL, LocalDef.zeroed]
  · have hfr := frame_fnPV (c := t.c) (m := m) hown hg (op := "SetIfBetter")
      (ps := [("row", t.c.eT), ("new_key", .scalar t.kt)])
      (r := none) (ls := [boolL "_b"]) (body := t.sibSS) hm hls (vs := [.ptr q, v]) rfl
    refine ⟨_, hfr, fun _ => ?_, ?_, ?_, ?_⟩ <;> bh_get hown

/-- **`SetIfBetter(o, q, v)`, `q` in the set**, `v` decoding to `n`: when
`q`'s key is below `n`, nothing; otherwise `Set` (`set_in`). -/
theorem setIfBetter_in (hv : t.Valid) {p : Program}
    (hlk : lookupFun p (t.c.fn "SetIfBetter") = .ok (Bheap.setIfBetterDef t.c t.kt))
    (hlkL : lookupFun p (t.c.fn "ElemLtval") = .ok (Bheap.elemLtvalDef t.c t.key t.kt))
    (hlkS : lookupFun p (t.c.fn "Set") = .ok (Bheap.setDef t.c t.key t.kt t.cond))
    (hlkH : lookupFun p (t.c.fn "Reheap") = .ok (Bheap.reheapDef t.c))
    (hlkU : lookupFun p (t.c.fn "Upheap") = .ok (Bheap.upheapDef t.c t.key))
    (hlkD : lookupFun p (t.c.fn "Downheap") = .ok (Bheap.downheapDef t.c t.key))
    (hlkR : lookupFun p (t.c.fn "Remove") = .ok (Bheap.removeDef t.c))
    {m : Mem} {o : Path} {rs : List Path} {q : Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (hq : q ∈ rs)
    {v : Value} {n : Nat} (hkv : decKey t.kt (some v) = some n)
    {β : Bool} (hβ : condV (wrP m q t.key v) q t.cond = some β) (d : Nat) :
    ∃ m', callAt p (d + 4) m (t.c.fn "SetIfBetter") (argsV t.c o ++ [.ptr q, v]) = .ok (m', none) ∧
      ((t.kf m q < n ∧ m' = m) ∨
       (n ≤ t.kf m q ∧ t.Rep m' o (if β then rs else rs.erase q) ∧ rdP m' q t.key = some v ∧
          (β = false → t.Ready m' q) ∧ PWrites (fun w => t.opW m o (· ∈ rs) w ∨ t.keyW q w) m m' ∧
          (m.Fresh → m'.Fresh))) := by
  obtain ⟨loc0, hfr, hpar, hrow, hnk, hb⟩ := t.sib_frame hown (t.rep_glob hr hown) q v
  have hin := t.rep_flag hr hq
  have hkq : (t.keyN m q).isSome := by
    obtain ⟨hs, -, -, -, -, -, -, hperm, -, -, hkey, -⟩ := hr; exact hkey q (hperm.mem_iff.mpr hq)
  have hcL := t.elemLtval_spec hlkL hkq hkv (d + 3)
  have hrun : ∀ (P : Mem → Prop), (t.kf m q < n → P m) →
      (∀ m', callAt p (d + 3) m (t.c.fn "Set") (argsV t.c o ++ [.ptr q, v]) = .ok (m', none) → n ≤ t.kf m q → P m') →
      (∃ m', callAt p (d + 3) m (t.c.fn "Set") (argsV t.c o ++ [.ptr q, v]) = .ok (m', none)) →
      ∃ m', callAt p (d + 4) m (t.c.fn "SetIfBetter") (argsV t.c o ++ [.ptr q, v]) = .ok (m', none) ∧ P m' := by
    intro P hlt0 hge ⟨mS, hcS⟩
    refine callAt_none hlk hfr t.sib_body ?_
    simp only [sibSS]
    refine s_var hb rfl ?_
    have h1 : ∀ y, y ≠ "_b" → (loc0.set "_b" (.bool true)).get? y = loc0.get? y := fun y hy => Env.get?_set_ne _ hy _
    refine ex_when (ev_pq (by rw [h1 _ (by decide)]; exact hrow) hin) ?_
    simp only [if_true, List.cons_append, List.nil_append]
    refine ex_call_to (by rw [Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hb; rw [hw]; rfl)
      (args2 (ev_var (by rw [h1 _ (by decide)]; exact hrow)) (ev_var (by rw [h1 _ (by decide)]; exact hnk))) hcL ?_
    generalize hl2 : (loc0.set "_b" (.bool true)).set "_b" (.bool (decide (t.kf m q < n))) = loc2
    have h2 : loc2.get? "_b" = some (.bool (decide (t.kf m q < n))) := by
      rw [← hl2, Env.get?_set_self, Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hb; rw [hw]; rfl
    refine s_var (by rw [h2]; rfl) (ev_lnot (ev_var h2)) ?_
    generalize hl3 : loc2.set "_b" (.bool (!decide (t.kf m q < n))) = loc3
    have h3 : loc3.get? "_b" = some (.bool (!decide (t.kf m q < n))) := by
      rw [← hl3, Env.get?_set_self, h2]; rfl
    have h3o : ∀ y, y ≠ "_b" → loc3.get? y = loc0.get? y := fun y hy => by
      rw [← hl3, ← hl2, Env.get?_set_ne _ hy, Env.get?_set_ne _ hy, Env.get?_set_ne _ hy]
    by_cases hlt : t.kf m q < n
    · refine ex_when (ev_var h3) ?_
      simp only [hlt, decide_true, Bool.not_true, Bool.false_eq_true, if_false, List.nil_append]
      exact ex_nil ⟨rfl, hlt0 hlt⟩
    · refine ex_when (ev_var h3) ?_
      simp only [hlt, decide_false, Bool.not_false, if_true]
      refine ex_call (args_two' (fun h => by rw [h3o _ (by decide)]; exact hpar h)
        (by rw [h3o _ (by decide)]; exact hrow) (by rw [h3o _ (by decide)]; exact hnk)) hcS (ex_nil ⟨rfl, ?_⟩)
      exact hge mS hcS (Nat.le_of_not_lt hlt)
  obtain ⟨mS, hcS, hS⟩ := t.set_in hv hlkS hlkH hlkU hlkD hlkR hown hr hq hkv hβ d
  exact hrun _ (fun h => Or.inl ⟨h, rfl⟩) (fun m' hc' hge => by
    have e := hcS.symm.trans hc'; simp only [Except.ok.injEq, Prod.mk.injEq, and_true] at e; subst e
    exact Or.inr ⟨hge, hS⟩) ⟨mS, hcS⟩

/-- **`SetIfBetter(o, q, v)`, `q` not in the set and ready**: `Set`
(`set_new`). -/
theorem setIfBetter_new (hv : t.Valid) {p : Program}
    (hlk : lookupFun p (t.c.fn "SetIfBetter") = .ok (Bheap.setIfBetterDef t.c t.kt))
    (hlkS : lookupFun p (t.c.fn "Set") = .ok (Bheap.setDef t.c t.key t.kt t.cond))
    (hlkH : lookupFun p (t.c.fn "Reheap") = .ok (Bheap.reheapDef t.c))
    (hlkI : lookupFun p (t.c.fn "Insert") = .ok (Bheap.insertDef t.c))
    (hlkRs : lookupFun p (t.c.fn "Reserve") = .ok (Bheap.reserveDef t.c))
    (hlkU : lookupFun p (t.c.fn "Upheap") = .ok (Bheap.upheapDef t.c t.key))
    (hlkR : lookupFun p (t.c.fn "Remove") = .ok (Bheap.removeDef t.c))
    {m : Mem} {o : Path} {rs : List Path} {q : Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (hf : m.Fresh)
    (hq : q ∉ rs) (hrdy : t.Ready m q) (hsep : SepOn o (q :: rs)) (hcap : rs.length + 3 < 2 ^ 29)
    {v : Value} {n : Nat} (hkv : decKey t.kt (some v) = some n)
    {β : Bool} (hβ : condV (wrP m q t.key v) q t.cond = some β) (d : Nat) :
    (β = true ∧ ∃ k, callAt p (d + 4) m (t.c.fn "SetIfBetter") (argsV t.c o ++ [.ptr q, v]) = .error (.trap k)) ∨
    ∃ m', callAt p (d + 4) m (t.c.fn "SetIfBetter") (argsV t.c o ++ [.ptr q, v]) = .ok (m', none) ∧
      t.Rep m' o (if β then q :: rs else rs) ∧ rdP m' q t.key = some v ∧ (β = false → t.Ready m' q) ∧
      PWrites (fun w => t.opW m o (· ∈ q :: rs) w ∨ t.keyW q w) m m' ∧ m'.Fresh := by
  obtain ⟨loc0, hfr, hpar, hrow, hnk, hb⟩ := t.sib_frame hown (t.rep_glob hr hown) q v
  obtain ⟨w0, hw0⟩ := Option.isSome_iff_exists.mp hb
  have h1 : ∀ y, y ≠ "_b" → (loc0.set "_b" (.bool true)).get? y = loc0.get? y := fun y hy => Env.get?_set_ne _ hy _
  have h1b : (loc0.set "_b" (.bool true)).get? "_b" = some (.bool true) := by rw [Env.get?_set_self, hw0]; rfl
  have hs1 : execAt p (cl p (d + 4)) (set (lv "_b") (bl true)) (m.toStore loc0) =
      .ok (m.toStore (loc0.set "_b" (.bool true)), .normal) := x_set_var hw0 rfl
  have hin : evalExpr (m.toStore (loc0.set "_b" (.bool true))) (rf "row" (Bheap.inF t.c)) = .ok (.bool false) :=
    ev_pq (by rw [h1 _ (by decide)]; exact hrow) hrdy.1
  have hargs := args_two' (c := t.c) (m := m) (loc := loc0.set "_b" (.bool true)) (x := "row") (y := "new_key")
    (fun h => by rw [h1 "parent" (by decide)]; exact hpar h)
    (by rw [h1 "row" (by decide)]; exact hrow) (by rw [h1 "new_key" (by decide)]; exact hnk)
  rcases t.set_new hv hlkS hlkH hlkI hlkRs hlkU hlkR hown hr hf hq hrdy hsep hcap hkv hβ d with
    ⟨hβt, k, hcS⟩ | ⟨m', hcS, hS⟩
  · left
    refine ⟨hβt, callAt_tp hlk hfr t.sib_body ?_⟩
    simp only [sibSS]
    refine tp_cons hs1 (tp_when hin ?_)
    simp only [Bool.false_eq_true, if_false, List.nil_append]
    refine tp_when (ev_var h1b) ?_
    simp only [if_true]
    exact tp_call hargs hcS
  · right
    obtain ⟨m'', hc, rfl⟩ := callAt_none (P := fun M => M = m') hlk hfr t.sib_body (by
      simp only [sibSS]
      refine ex_cons hs1 (ex_when hin ?_)
      simp only [Bool.false_eq_true, if_false, List.nil_append]
      refine ex_when (ev_var h1b) ?_
      simp only [if_true]
      exact ex_call hargs hcS (ex_nil ⟨rfl, rfl⟩))
    exact ⟨_, hc, hS⟩

end Bh

end Amcc.Gen.BheapC
