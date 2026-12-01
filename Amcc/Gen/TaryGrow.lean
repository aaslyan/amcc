import Amcc.Gen.TaryC

/-!
# `Tary`: growth, `Reserve` and `Alloc`

* `ex_copies`: a run of leaf assignments, source leaf to destination leaf,
  each destination leaf ends holding its source's old value, and only the
  destination's leaves are written. `AbsReserve`'s loop runs it once per
  element, from the old block to the new.
* `absReserve_spec`: `AbsReserve(n)` with `n ≤ 2^29`. With `n ≤ max`
  nothing changes. Otherwise it asks the allocator for `max(2·max, n, 4)`
  elements, each holding the element's zero: refused, the call traps
  (`amc`'s `FatalErrorExit("tary_nomem")`); granted, every row is copied leaf
  by leaf to the new block, the old one is freed, and the owner holds the
  same rows with the new capacity.
* `reserve_spec`: `Reserve(k)`, `AbsReserve(n + k)`.
* `alloc_spec`: `Alloc()` appends a cleared row at the end and returns it;
  it traps only when the array is full and the allocator refuses — with room
  (`|es| < max`, as after `Reserve`) it cannot trap (`alloc_room`).
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.Tary

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.ThashC (allocM freeM readMem_free_ne readMem_alloc_ne allocM_fresh free_fresh)

variable {c : FieldCtx} {structs : List StructDef}

/-! ## Copying leaves -/

theorem ev_rd_path {m : Mem} {loc : Env} {l : LVal} {P : Path} {v : Value}
    (hl : resolve (m.toStore loc) l = .ok (.glb P)) (hv : readMem m P = some v) :
    evalExpr (m.toStore loc) (.rd l) = .ok v := by
  simp only [evalExpr, hl, bind, Except.bind, readLoc, readPath_of_readMem hv]

theorem overlaps_leaves {D : Path} {q r : List PathStep} (h : Disj q r) :
    (pathApp D q).overlaps (pathApp D r) = false := by
  simpa using overlaps_pathApp (P := D) (fs := []) h

/-- **Copying leaves.** Assignments of the leaves `ws` of the object at `S`
to those of the object at `D` (pairwise disjoint, `D`'s readable, `S`'s
readable and apart from `D`'s), through lvalues `dl`, `sl` that resolve to
them. After them each leaf of `D` holds the old value of `S`'s; only `D`'s
leaves were written. -/
theorem ex_copies {prog : Program} {cc : Cl} {Q : CSubset.Store → Outcome → Prop} {as : List Stmt}
    {loc : Env} {dl sl : LVal} {D S : Path}
    (hdl : ∀ (m : Mem) fs, (readMem m (pathApp D fs)).isSome →
      resolve (m.toStore loc) (chainFrom dl fs) = .ok (.glb (pathApp D fs)))
    (hsl : ∀ (m : Mem) fs, (readMem m (pathApp S fs)).isSome →
      resolve (m.toStore loc) (chainFrom sl fs) = .ok (.glb (pathApp S fs)))
    (hSD : ∀ s t, (pathApp D s).overlaps (pathApp S t) = false) :
    ∀ (ws : List (List PathStep × Expr × Value)) (m : Mem),
      ws.Pairwise (fun a b => Disj a.1 b.1) →
      (∀ w ∈ ws, (readMem m (pathApp D w.1)).isSome) →
      (∀ w ∈ ws, (readMem m (pathApp S w.1)).isSome) →
      (∀ m', (∀ w ∈ ws, readMem m' (pathApp D w.1) = readMem m (pathApp S w.1)) →
        PWrites (fun r => ∃ w ∈ ws, r = pathApp D w.1) m m' → (m.Fresh → m'.Fresh) → m'.next = m.next →
        Ex prog cc as (m'.toStore loc) Q) →
      Ex prog cc (ws.map (fun w => set (chainFrom dl w.1) (.rd (chainFrom sl w.1))) ++ as) (m.toStore loc) Q
  | [], m, _, _, _, k => by simpa using k m (by simp) (PWrites.refl _ m) id rfl
  | w :: ws, m, hd, hrD, hrS, k => by
    rw [List.pairwise_cons] at hd
    have hrw := hrD w (by simp)
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hrS w (by simp))
    have h1 := x_assign_path (p := prog) (c := cc) (hdl m w.1 hrw) hrw (ev_rd_path (hsl m w.1 (by rw [hv]; rfl)) hv)
    refine ex_cons h1 ?_
    have hkS : ∀ t, readMem (wrAt m (pathApp D w.1) v) (pathApp S t) = readMem m (pathApp S t) := fun t =>
      readMem_wrAt_of (hSD _ _)
    refine ex_copies hdl hsl hSD ws (wrAt m (pathApp D w.1) v) hd.2 (fun w' hw' => ?_)
      (fun w' hw' => by rw [hkS]; exact hrS w' (by simp [hw']))
      (fun m' hv' hpw hfr hnx => k m' (fun w'' hw'' => ?_) ?_ (fun h => hfr (wrAt_fresh h _ _)) (by rw [hnx, wrAt_next]))
    · rw [readMem_wrAt_of (overlaps_leaves (hd.1 w' hw'))]; exact hrD w' (by simp [hw'])
    · rcases List.mem_cons.mp hw'' with rfl | hw''
      · have hself := readMem_wrAt_self hrw v (m := m)
        rw [hpw.2 _ (fun r ⟨w', hw', e⟩ => e ▸ overlaps_leaves (hd.1 w' hw').symm) (by rw [hself]; rfl), hself, hv]
      · rw [hv' w'' hw'', hkS]
    · have h0 : PWrites (fun r => ∃ w' ∈ w :: ws, r = pathApp D w'.1) m (wrAt m (pathApp D w.1) v) :=
        Amcc.Gen.PWrites.wrAt (PWrites.refl _ m) ⟨w, by simp, rfl⟩ _
      exact h0.trans (hpw.mono (fun r ⟨w', hw', e⟩ => ⟨w', by simp [hw'], e⟩))

/-! ## The new block -/

/-- A granted array of `nm` elements, each the element's zero, at the counter. -/
theorem readMem_newArr {m : Mem} {z : Value} {nm : Nat} {r : AllocReq} {i : Nat} (hi : i < nm) (q : List PathStep) :
    readMem (allocM m (Value.arrOf nm z) r) (pathApp (elemP m.next i) q) = z.getPath q := by
  have : pathApp (elemP m.next i) q = ⟨.blk m.next, .idx i :: q⟩ := rfl
  rw [this]
  simp only [allocM]
  rw [Tpool.readMem_new]
  simp [Value.arrOf, Value.getPath, Value.getStep, hi]

/-! ## `AbsReserve` -/

variable (c structs) in
/-- `AbsReserve`'s statements. -/
def absSS : List Stmt :=
  [ set (lv "_old") (c.rpf "max")
  , when (lt (rv "_old") (rv "n"))
    [ set (lv "_nm") (add (rv "_old") (rv "_old"))
    , when (lt (rv "_nm") (rv "n")) [set (lv "_nm") (rv "n")]
    , when (lt (rv "_nm") (u32l 4)) [set (lv "_nm") (u32l 4)]
    , .alloc "_nb" (arrTy c) (some (.var "_nm"))
    , when (eq (rv "_nb") (.null (arrTy c))) [.trap trapNoMem]
    , set (lv "_ob") (c.rpf "elems")
    , set (lv "_cnt") (c.rpf "n")
    , .forN "_i" (.var "_cnt") (blk (copyAt structs (at_ "_nb" "_i") (at_ "_ob" "_i") (.strct c.elem)))
    , when (lt (u32l 0) (rv "_old")) [.free "_ob" (arrTy c)]
    , set (c.pf "elems") (rv "_nb")
    , set (c.pf "max") (rv "_nm") ] ]

theorem absReserve_body : (absReserveDef c structs).body = Stmt.block (absSS c structs) := rfl

variable (c) in
/-- `AbsReserve`'s locals. -/
def absLs : List LocalDef := [u32L "_old", u32L "_nm", u32L "_i", u32L "_cnt", arrL c "_ob", arrL c "_nb"]

variable (c) in
/-- What a growing call writes: the owner's three fields, and the block the
owner held (whole: it is freed). -/
def opW (m : Mem) (o : Path) : Path → Prop := fun w =>
  w = fldPath o (eF c) ∨ w = fldPath o (nF c) ∨ w = fldPath o (mF c) ∨
    ∃ b, rdP m o (eF c) = some (.ptr ⟨.blk b, []⟩) ∧ w = ⟨.blk b, []⟩

theorem u32_toNat {n : Nat} (h : n < 2 ^ 32) : (UInt32.ofNat n).toNat = n := by
  rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt h

/-- The copy loop's invariant after `k` elements: outside the new block `nb`
everything readable before reads as before; the new block holds `nm`
elements with readable leaves; the first `k` rows are copied. -/
structure CopyInv (m M : Mem) (nb nm : Nat) (es : List Row) (k : Nat) : Prop where
  next : M.next = m.next + 1
  fresh : M.Fresh
  keep : ∀ r, (readMem m r).isSome → r.root ≠ .blk nb → readMem M r = readMem m r
  arr : Arr c structs M nb nm
  rows : ∀ i (h : i < es.length), i < k → leaves c structs M (elemP nb i) = es[i]

/-- **One element copied**: element `i` of the old block `ob` to element `i`
of the new block `nb`. -/
theorem copy_step {p : Program} {cc : Cl} (hz : Tpool.ZOk c structs p) {m M : Mem} {o : Path} {B : Option Nat}
    {mx nm : Nat} {es : List Row} (hr : RepB c structs m o B mx es) (hfresh : m.Fresh) {ob : Nat} (hB : B = some ob)
    {i : Nat} (hi : i < es.length) (hnm : es.length ≤ nm) (hI : CopyInv (c := c) (structs := structs) m M m.next nm es i)
    {loc : Env} (hnb : loc.get? "_nb" = some (.ptr ⟨.blk m.next, []⟩)) (hob : loc.get? "_ob" = some (.ptr ⟨.blk ob, []⟩))
    (hli : loc.get? "_i" = some (.u32 (UInt32.ofNat i))) :
    Ex p cc (copyAt structs (at_ "_nb" "_i") (at_ "_ob" "_i") (.strct c.elem)) (M.toStore loc)
      (fun σ₁ o' => o' = .normal ∧ ∃ M', σ₁ = M'.toStore loc ∧
        CopyInv (c := c) (structs := structs) m M' m.next nm es (i + 1)) := by
  have hiN : (UInt32.ofNat i).toNat = i := u32_toNat (by have := hr.le; have := hr.bound; omega)
  obtain ⟨hrdo, hroot⟩ := hr.arr ob hB
  have hix : i < mx := Nat.lt_of_lt_of_le hi hr.le
  have hobN : ob ≠ m.next := by
    intro e
    have := Tpool.root_ne_next hfresh ((hrdo i hix).1)
    exact this (by rw [← e]; rfl)
  have hSm : ∀ w ∈ Tpool.Zw structs c.elem, (readMem m (pathApp (elemP ob i) w.1)).isSome :=
    (hrdo i hix).2
  have hSM : ∀ t, (readMem m (pathApp (elemP ob i) t)).isSome →
      readMem M (pathApp (elemP ob i) t) = readMem m (pathApp (elemP ob i) t) := fun t ht =>
    hI.keep _ ht (by simp [pathApp, elemP, hobN])
  rw [copyAt_eq, ← List.append_nil (List.map _ _)]
  refine ex_copies (D := elemP m.next i) (S := elemP ob i)
    (fun M' fs h => by rw [← hiN] at h ⊢; exact resolve_at_chain fs hnb hli h)
    (fun M' fs h => by rw [← hiN] at h ⊢; exact resolve_at_chain fs hob hli h)
    (fun s t => overlaps_of_root_ne (by simp [pathApp, elemP, Ne.symm hobN]))
    _ M hz.1 (fun w hw => (hI.arr i (by omega)).2 w hw) (fun w hw => by rw [hSM _ (hSm w hw)]; exact hSm w hw)
    (fun M' hv hpw hfr hnx => ex_nil ⟨rfl, M', rfl, ?_⟩)
  -- the invariant after element `i`
  have hDdisj : ∀ j, j ≠ i → ∀ q, ∀ w ∈ Tpool.Zw structs c.elem,
      (pathApp (elemP m.next i) w.1).overlaps (pathApp (elemP m.next j) q) = false := by
    intro j hj q w _
    simp only [pathApp, elemP, Path.overlaps]
    simp [List.isPrefixOf, hj, Ne.symm hj]
  have hkeepj : ∀ j, j ≠ i → ∀ q, (readMem M (pathApp (elemP m.next j) q)).isSome →
      readMem M' (pathApp (elemP m.next j) q) = readMem M (pathApp (elemP m.next j) q) := fun j hj q hq =>
    hpw.2 _ (fun r ⟨w, hw, e⟩ => e ▸ hDdisj j hj q w hw) hq
  refine ⟨by rw [hnx, hI.next], hfr hI.fresh, fun r hr' hroot' => ?_, fun j hj => ⟨?_, fun w hw => ?_⟩,
    fun j hj hji => ?_⟩
  · rw [hpw.2 r (fun w ⟨w', _, e⟩ => e ▸ overlaps_of_root_ne (by simpa [pathApp, elemP] using Ne.symm hroot'))
      (by rw [hI.keep r hr' hroot']; exact hr'), hI.keep r hr' hroot']
  · by_cases hji : j = i
    · subst hji
      by_cases hZ : Tpool.Zw structs c.elem = []
      · have e := hpw.2 (elemP m.next j) (fun r ⟨w, hw, _⟩ => by rw [hZ] at hw; cases hw) (hI.arr j hj).1
        rw [e]; exact (hI.arr j hj).1
      · obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hZ
        have hl : (readMem M' (pathApp (elemP m.next j) w.1)).isSome := by
          rw [hv w hw, hSM _ (hSm w hw)]; exact hSm w hw
        have : pathApp (elemP m.next j) w.1 = ⟨.blk m.next, [.idx j] ++ w.1⟩ := rfl
        rw [this] at hl
        exact readMem_prefix hl
    · have h0 := (hI.arr j hj).1
      have e := hkeepj j hji [] (by simpa [pathApp_nil] using h0)
      rw [pathApp_nil] at e
      rw [e]; exact h0
  · by_cases hji : j = i
    · subst hji; rw [hv w hw, hSM _ (hSm w hw)]; exact hSm w hw
    · rw [hkeepj j hji _ ((hI.arr j hj).2 w hw)]; exact (hI.arr j hj).2 w hw
  · by_cases e : j = i
    · subst e
      rw [← hr.rows ob hB j hj]
      simp only [leaves]
      refine List.map_congr_left (fun w hw => ?_)
      rw [hv w hw, hSM _ (hSm w hw)]
    · rw [← hI.rows j hj (by omega)]
      simp only [leaves]
      refine List.map_congr_left (fun w hw => ?_)
      exact hkeepj j e _ ((hI.arr j (by omega)).2 w hw)

/-! ## Small steps -/

theorem ex_mono {prog : Program} {cc : Cl} {ss : List Stmt} {σ : CSubset.Store} {Q Q' : CSubset.Store → Outcome → Prop}
    (h : Ex prog cc ss σ Q) (hq : ∀ σ' o, Q σ' o → Q' σ' o) : Ex prog cc ss σ Q' :=
  let ⟨σ', o, hx, q⟩ := h; ⟨σ', o, hx, hq _ _ q⟩

theorem Env.set_same : ∀ {e : Env} {x : Ident} {v : Value}, e.get? x = some v → e.set x v = e
  | [], _, _, h => by simp [Env.get?] at h
  | (k, w) :: rest, x, v, h => by
    simp only [Env.get?] at h
    simp only [Env.set]
    by_cases hk : k = x
    · simp only [hk, if_true, Option.some.injEq] at h ⊢; rw [h]
    · simp only [hk, if_false] at h ⊢; rw [Env.set_same h]

/-- `if (y < e) y = e;` on `u32`s: `y` becomes the larger. -/
theorem x_max_set {prog : Program} {cc : Cl} {m : Mem} {loc : Env} {y : Ident} {e : Expr} {a b : UInt32}
    (hy : loc.get? y = some (.u32 a)) (he : evalExpr (m.toStore loc) e = .ok (.u32 b)) :
    execAt prog cc (when (lt (rv y) e) [set (lv y) e]) (m.toStore loc) =
      .ok (m.toStore (loc.set y (.u32 (if a.toNat < b.toNat then b else a))), .normal) := by
  have hlt : evalExpr (m.toStore loc) (lt (rv y) e) = .ok (.bool (decide (a.toNat < b.toNat))) := by
    refine (ev_bin_ok (by decide) (by decide) (ev_var hy) he rfl).trans ?_
    simp [UInt32.lt_iff_toNat_lt]
  have hex : Ex prog cc [when (lt (rv y) e) [set (lv y) e]] (m.toStore loc)
      (fun σ o => σ = m.toStore (loc.set y (.u32 (if a.toNat < b.toNat then b else a))) ∧ o = .normal) := by
    refine ex_when hlt ?_
    by_cases h : a.toNat < b.toNat
    · simp only [h, decide_true, if_true, List.cons_append, List.nil_append]
      exact s_var (by rw [hy]; rfl) he (ex_nil ⟨rfl, rfl⟩)
    · simp only [h, decide_false, Bool.false_eq_true, if_false, List.nil_append]
      exact ex_nil ⟨by rw [Env.set_same hy], rfl⟩
  obtain ⟨σ', o', hx, rfl, rfl⟩ := ThashC.Th.ex_single hex
  exact hx

theorem rdP_isSome {m : Mem} {o : Path} {f : Ident} {w : Value} (h : rdP m o f = some w) : (rdP m o f).isSome := by
  rw [h]; rfl

/-! ## The end of a growth: the owner takes the new block -/

/-- **After the copy (and the free)**: the owner's `elems` and `max` take the
new block and its size, and the array holds the same rows. -/
theorem grow_final {p : Program} {cc : Cl} {m Mf : Mem} {o : Path} {B : Option Nat} {mx nm : Nat} {es : List Row}
    (hr : RepB c structs m o B mx es) (hfresh : m.Fresh) (hle : es.length ≤ nm) (hnm : nm ≤ 2 ^ 30)
    (hFf : Mf.Fresh)
    (hkeep : ∀ r, (readMem m r).isSome → r.root ≠ .blk m.next → (∀ b, B = some b → r.root ≠ .blk b) →
      readMem Mf r = readMem m r)
    (harr : Arr c structs Mf m.next nm) (hrows : ∀ i (h : i < es.length), leaves c structs Mf (elemP m.next i) = es[i])
    (hpw : PWrites (opW c m o) m Mf)
    {loc : Env} (hpar : loc.get? "parent" = some (.ptr o)) (hnb : loc.get? "_nb" = some (.ptr ⟨.blk m.next, []⟩))
    (hnmv : loc.get? "_nm" = some (.u32 (UInt32.ofNat nm))) :
    Ex p cc [set (c.pf "elems") (rv "_nb"), set (c.pf "max") (rv "_nm")] (Mf.toStore loc)
      (fun σ o' => outV o' = none ∧ RepB c structs σ.toMem o (some m.next) nm es ∧ PWrites (opW c m o) m σ.toMem ∧
        σ.toMem.Fresh) := by
  have hoN : o.root ≠ .blk m.next := by
    have := Tpool.root_ne_next hfresh (P := fldPath o (nF c)) (by rw [show readMem m (fldPath o (nF c)) = rdP m o (nF c) from rfl, hr.n]; rfl)
    simpa [fldPath] using this
  have hoB : ∀ b, B = some b → o.root ≠ .blk b := fun b hb => (hr.arr b hb).2
  have hfk : ∀ f, (rdP m o f).isSome → rdP Mf o f = rdP m o f := fun f hf =>
    hkeep _ hf (by simpa [fldPath] using hoN) (fun b hb => by simpa [fldPath] using hoB b hb)
  have hE : rdP Mf o (eF c) = some (blkV B) := by rw [hfk _ (rdP_isSome hr.elems), hr.elems]
  have hM : rdP Mf o (mF c) = some (.u32 (UInt32.ofNat mx)) := by rw [hfk _ (rdP_isSome hr.max), hr.max]
  have hN : rdP Mf o (nF c) = some (.u32 (UInt32.ofNat es.length)) := by rw [hfk _ (rdP_isSome hr.n), hr.n]
  generalize hm1 : wrP Mf o (eF c) (.ptr ⟨.blk m.next, []⟩) = m1
  have hx1 := x_set_pq (p := p) (c := cc) hpar hE (ev_var hnb)
  rw [hm1] at hx1
  have hM1 : rdP m1 o (mF c) = some (.u32 (UInt32.ofNat mx)) := by
    rw [← hm1, rdP_wrP_fld _ _ (mF_ne_eF c)]; exact hM
  generalize hm2 : wrP m1 o (mF c) (.u32 (UInt32.ofNat nm)) = m2
  have hx2 := x_set_pq (p := p) (c := cc) hpar hM1 (ev_var hnmv)
  rw [hm2] at hx2
  refine ex_cons hx1 (ex_cons hx2 (ex_nil ⟨rfl, ?_⟩))
  show RepB c structs m2 o (some m.next) nm es ∧ PWrites (opW c m o) m m2 ∧ m2.Fresh
  -- reading the final memory
  have hbo : ∀ s, (⟨.blk m.next, s⟩ : Path).overlaps (fldPath o (eF c)) = false ∧
      (⟨.blk m.next, s⟩ : Path).overlaps (fldPath o (mF c)) = false := fun s =>
    ⟨overlaps_of_root_ne (by simpa [fldPath] using Ne.symm hoN), overlaps_of_root_ne (by simpa [fldPath] using Ne.symm hoN)⟩
  have hblk : ∀ s, readMem m2 ⟨.blk m.next, s⟩ = readMem Mf ⟨.blk m.next, s⟩ := fun s => by
    rw [← hm2, readMem_wrP_of (by rw [overlaps_symm]; exact (hbo s).2), ← hm1,
      readMem_wrP_of (by rw [overlaps_symm]; exact (hbo s).1)]
  refine ⟨⟨?_, ?_, ?_, hle, hnm, (fun h => nomatch h), fun b hb => ?_, fun b hb i hi => ?_⟩, ?_, ?_⟩
  · rw [← hm2, rdP_wrP_fld _ _ (nF_ne_mF c), ← hm1, rdP_wrP_fld _ _ (nF_ne_eF c)]; exact hN
  · rw [← hm2]; exact rdP_wrP_self (by rw [hM1]; rfl) _
  · rw [← hm2, rdP_wrP_fld _ _ (Ne.symm (mF_ne_eF c)), ← hm1]; exact rdP_wrP_self (by rw [hE]; rfl) _
  · cases hb
    refine ⟨fun i hi => ⟨?_, fun w hw => ?_⟩, hoN⟩
    · have : elemP m.next i = ⟨.blk m.next, [.idx i]⟩ := rfl
      rw [this, hblk]; exact (harr i hi).1
    · have : pathApp (elemP m.next i) w.1 = ⟨.blk m.next, [.idx i] ++ w.1⟩ := rfl
      rw [this, hblk, ← this]; exact (harr i hi).2 w hw
  · cases hb
    rw [← hrows i hi]
    simp only [leaves]
    refine List.map_congr_left (fun w _ => ?_)
    have : pathApp (elemP m.next i) w.1 = ⟨.blk m.next, [.idx i] ++ w.1⟩ := rfl
    rw [this, hblk]
  · rw [← hm2, ← hm1]
    exact (hpw.wrP (Or.inl rfl) _).wrP (Or.inr (Or.inr (Or.inl rfl))) _
  · rw [← hm2, ← hm1, wrP_eq_wrAt, wrP_eq_wrAt]
    exact wrAt_fresh (wrAt_fresh hFf _ _) _ _

/-- `grow_final`, followed by `as`: what `as` does from the grown owner. -/
theorem grow_final_then {p : Program} {cc : Cl} {m Mf : Mem} {o : Path} {B : Option Nat} {mx nm : Nat} {es : List Row}
    (hr : RepB c structs m o B mx es) (hfresh : m.Fresh) (hle : es.length ≤ nm) (hnm : nm ≤ 2 ^ 30)
    (hFf : Mf.Fresh)
    (hkeep : ∀ r, (readMem m r).isSome → r.root ≠ .blk m.next → (∀ b, B = some b → r.root ≠ .blk b) →
      readMem Mf r = readMem m r)
    (harr : Arr c structs Mf m.next nm) (hrows : ∀ i (h : i < es.length), leaves c structs Mf (elemP m.next i) = es[i])
    (hpw : PWrites (opW c m o) m Mf)
    {loc : Env} (hpar : loc.get? "parent" = some (.ptr o)) (hnb : loc.get? "_nb" = some (.ptr ⟨.blk m.next, []⟩))
    (hnmv : loc.get? "_nm" = some (.u32 (UInt32.ofNat nm)))
    {as : List Stmt} {Q : CSubset.Store → Outcome → Prop}
    (hk : ∀ M, RepB c structs M o (some m.next) nm es ∧ PWrites (opW c m o) m M ∧ M.Fresh →
      Ex p cc as (M.toStore loc) Q) :
    Ex p cc (set (c.pf "elems") (rv "_nb") :: set (c.pf "max") (rv "_nm") :: as) (Mf.toStore loc) Q := by
  have hoN : o.root ≠ .blk m.next := by
    have := Tpool.root_ne_next hfresh (P := fldPath o (nF c)) (by rw [show readMem m (fldPath o (nF c)) = rdP m o (nF c) from rfl, hr.n]; rfl)
    simpa [fldPath] using this
  have hoB : ∀ b, B = some b → o.root ≠ .blk b := fun b hb => (hr.arr b hb).2
  have hfk : ∀ f, (rdP m o f).isSome → rdP Mf o f = rdP m o f := fun f hf =>
    hkeep _ hf (by simpa [fldPath] using hoN) (fun b hb => by simpa [fldPath] using hoB b hb)
  have hE : rdP Mf o (eF c) = some (blkV B) := by rw [hfk _ (rdP_isSome hr.elems), hr.elems]
  have hM : rdP Mf o (mF c) = some (.u32 (UInt32.ofNat mx)) := by rw [hfk _ (rdP_isSome hr.max), hr.max]
  have hN : rdP Mf o (nF c) = some (.u32 (UInt32.ofNat es.length)) := by rw [hfk _ (rdP_isSome hr.n), hr.n]
  generalize hm1 : wrP Mf o (eF c) (.ptr ⟨.blk m.next, []⟩) = m1
  have hx1 := x_set_pq (p := p) (c := cc) hpar hE (ev_var hnb)
  rw [hm1] at hx1
  have hM1 : rdP m1 o (mF c) = some (.u32 (UInt32.ofNat mx)) := by
    rw [← hm1, rdP_wrP_fld _ _ (mF_ne_eF c)]; exact hM
  generalize hm2 : wrP m1 o (mF c) (.u32 (UInt32.ofNat nm)) = m2
  have hx2 := x_set_pq (p := p) (c := cc) hpar hM1 (ev_var hnmv)
  rw [hm2] at hx2
  refine ex_cons hx1 (ex_cons hx2 (hk m2 ?_))
  -- reading the final memory
  have hbo : ∀ s, (⟨.blk m.next, s⟩ : Path).overlaps (fldPath o (eF c)) = false ∧
      (⟨.blk m.next, s⟩ : Path).overlaps (fldPath o (mF c)) = false := fun s =>
    ⟨overlaps_of_root_ne (by simpa [fldPath] using Ne.symm hoN), overlaps_of_root_ne (by simpa [fldPath] using Ne.symm hoN)⟩
  have hblk : ∀ s, readMem m2 ⟨.blk m.next, s⟩ = readMem Mf ⟨.blk m.next, s⟩ := fun s => by
    rw [← hm2, readMem_wrP_of (by rw [overlaps_symm]; exact (hbo s).2), ← hm1,
      readMem_wrP_of (by rw [overlaps_symm]; exact (hbo s).1)]
  refine ⟨⟨?_, ?_, ?_, hle, hnm, (fun h => nomatch h), fun b hb => ?_, fun b hb i hi => ?_⟩, ?_, ?_⟩
  · rw [← hm2, rdP_wrP_fld _ _ (nF_ne_mF c), ← hm1, rdP_wrP_fld _ _ (nF_ne_eF c)]; exact hN
  · rw [← hm2]; exact rdP_wrP_self (by rw [hM1]; rfl) _
  · rw [← hm2, rdP_wrP_fld _ _ (Ne.symm (mF_ne_eF c)), ← hm1]; exact rdP_wrP_self (by rw [hE]; rfl) _
  · cases hb
    refine ⟨fun i hi => ⟨?_, fun w hw => ?_⟩, hoN⟩
    · have : elemP m.next i = ⟨.blk m.next, [.idx i]⟩ := rfl
      rw [this, hblk]; exact (harr i hi).1
    · have : pathApp (elemP m.next i) w.1 = ⟨.blk m.next, [.idx i] ++ w.1⟩ := rfl
      rw [this, hblk, ← this]; exact (harr i hi).2 w hw
  · cases hb
    rw [← hrows i hi]
    simp only [leaves]
    refine List.map_congr_left (fun w _ => ?_)
    have : pathApp (elemP m.next i) w.1 = ⟨.blk m.next, [.idx i] ++ w.1⟩ := rfl
    rw [this, hblk]
  · rw [← hm2, ← hm1]
    exact (hpw.wrP (Or.inl rfl) _).wrP (Or.inr (Or.inr (Or.inl rfl))) _
  · rw [← hm2, ← hm1, wrP_eq_wrAt, wrP_eq_wrAt]
    exact wrAt_fresh (wrAt_fresh hFf _ _) _ _

/-! ## `AbsReserve` -/

theorem arr_ne_next {m : Mem} {o : Path} {B : Option Nat} {mx : Nat} {es : List Row}
    (hr : RepB c structs m o B mx es) (hfresh : m.Fresh) {b : Nat} (hB : B = some b) (hmx : 0 < mx) : b ≠ m.next := by
  intro e
  have := Tpool.root_ne_next hfresh ((hr.arr b hB).1 0 hmx).1
  exact this (by rw [← e]; rfl)

/-- **`AbsReserve(n)`**, `n ≤ 2^29`. With `n ≤ max`, nothing changes.
Otherwise it traps when the allocator refuses `max(2·max, n, 4)` elements;
when it grants, the owner holds the same rows in the new block (fresh),
with at least `n` allocated, and only the owner's fields and the old block
were written. -/
theorem absReserve_spec {p : Program} (hlk : lookupFun p (c.fn "AbsReserve") = .ok (absReserveDef c structs))
    (hz : Tpool.ZOk c structs p) {m : Mem} {o : Path} {B : Option Nat} {mx : Nat} {es : List Row}
    (hown : OwnerAt c o) (hr : RepB c structs m o B mx es) (hfresh : m.Fresh) (n : UInt32)
    (hn : n.toNat ≤ 2 ^ 29) (d : Nat) :
    (∃ k nm, callAt p d m (c.fn "AbsReserve") (argsV c o ++ [.u32 n]) = .error (.trap k) ∧
      m.al.grant m.ah ⟨.strct c.elem, some nm⟩ = false ∧ mx < n.toNat) ∨
    ∃ m' B' mx', callAt p d m (c.fn "AbsReserve") (argsV c o ++ [.u32 n]) = .ok (m', none) ∧
      RepB c structs m' o B' mx' es ∧ n.toNat ≤ mx' ∧ mx ≤ mx' ∧ PWrites (opW c m o) m m' ∧ m'.Fresh ∧
      (n.toNat ≤ mx → m' = m ∧ B' = B ∧ mx' = mx) ∧ (B' = B ∨ ∀ b', B' = some b' → m.next ≤ b') := by
  have hg := hr.glob hown
  obtain ⟨z, hz0, hzw⟩ := hz.zero
  have hfr := frame_fnPV (c := c) (m := m) hown hg (op := "AbsReserve") (ps := [("n", .scalar .u32)])
    (r := none) (ls := absLs c) (body := absSS c structs) rfl (by
      intro ld hld
      simp only [absLs, List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := [.u32 n]) rfl
  generalize hloc : frameOfV c o [("n", .scalar .u32)] [.u32 n] (absLs c) = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by rw [← hloc]; simp only [absLs, arrL]; frame_get hown
  have hnl : loc0.get? "n" = some (.u32 n) := by rw [← hloc]; simp only [absLs, arrL]; frame_get hown
  have hsome : ∀ y ∈ ["_old", "_nm", "_i", "_cnt", "_ob", "_nb"], (loc0.get? y).isSome := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rw [← hloc]; simp only [absLs, arrL]
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> frame_get hown
  have hmxN : (UInt32.ofNat mx).toNat = mx := u32_toNat (by have := hr.bound; omega)
  -- `_old = max`, and the test
  obtain ⟨w0, hw0⟩ := Option.isSome_iff_exists.mp (hsome "_old" (by simp))
  have hx1 := x_set_var (p := p) (c := cl p d) hw0 (ev_pq hpar hr.max)
  generalize hl1 : loc0.set "_old" (.u32 (UInt32.ofNat mx)) = loc1 at hx1
  have h1 : ∀ y, y ≠ "_old" → loc1.get? y = loc0.get? y := fun y hy => by rw [← hl1, Env.get?_set_ne _ hy]
  have h1old : loc1.get? "_old" = some (.u32 (UInt32.ofNat mx)) := by rw [← hl1, Env.get?_set_self, hw0]; rfl
  have hlt : evalExpr (m.toStore loc1) (lt (rv "_old") (rv "n")) = .ok (.bool (decide (mx < n.toNat))) := by
    refine (ev_bin_ok (by decide) (by decide) (ev_var h1old) (ev_var (by rw [h1 _ (by decide)]; exact hnl)) rfl).trans ?_
    simp [UInt32.lt_iff_toNat_lt, hmxN]
  by_cases hgrow : mx < n.toNat
  rotate_left
  · -- room enough: nothing changes
    right
    obtain ⟨m', hc, rfl⟩ := callAt_none (P := fun m' => m' = m) hlk hfr absReserve_body (by
      simp only [absSS]
      refine ex_cons hx1 (ex_when hlt ?_)
      simp only [hgrow, decide_false, Bool.false_eq_true, if_false, List.nil_append]
      exact ex_nil ⟨rfl, rfl⟩)
    exact ⟨_, B, mx, hc, hr, by omega, Nat.le_refl _, PWrites.refl _ _, hfresh, fun _ => ⟨rfl, rfl, rfl⟩, Or.inl rfl⟩
  -- growth: `_nm = max(2·max, n, 4)`
  have hmx29 : mx < 2 ^ 29 := by omega
  have hsome1 : ∀ y ∈ ["_nm", "_i", "_cnt", "_ob", "_nb"], (loc1.get? y).isSome := by
    intro y hy
    have hy' : y ≠ "_old" := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl <;> decide
    rw [h1 _ hy']; exact hsome y (List.mem_cons_of_mem _ hy)
  obtain ⟨w1, hw1⟩ := Option.isSome_iff_exists.mp (hsome1 "_nm" (by simp))
  have hx2 := x_set_var (p := p) (c := cl p d) (m := m) hw1
    (ev_bin_ok (by decide) (by decide) (ev_var h1old) (ev_var h1old) rfl :
      evalExpr (m.toStore loc1) (add (rv "_old") (rv "_old")) = .ok (.u32 (UInt32.ofNat mx + UInt32.ofNat mx)))
  generalize hx0 : UInt32.ofNat mx + UInt32.ofNat mx = x at hx2
  have hxN : x.toNat = 2 * mx := by
    rw [← hx0, UInt32.toNat_add, hmxN, Nat.mod_eq_of_lt (by omega)]; omega
  generalize hl2 : loc1.set "_nm" (.u32 x) = loc2 at hx2
  have h2nm : loc2.get? "_nm" = some (.u32 x) := by rw [← hl2, Env.get?_set_self, hw1]; rfl
  have h2 : ∀ y, y ≠ "_nm" → loc2.get? y = loc1.get? y := fun y hy => by rw [← hl2, Env.get?_set_ne _ hy]
  have hx3 := x_max_set (prog := p) (cc := cl p d) (m := m) h2nm
    (ev_var (by rw [h2 "n" (by decide), h1 "n" (by decide)]; exact hnl))
  generalize hx2v : (if x.toNat < n.toNat then n else x) = x2 at hx3
  generalize hl3 : loc2.set "_nm" (.u32 x2) = loc3 at hx3
  have h3nm : loc3.get? "_nm" = some (.u32 x2) := by rw [← hl3, Env.get?_set_self, h2nm]; rfl
  have hx4 := x_max_set (prog := p) (cc := cl p d) (m := m) (e := u32l 4) (b := Nat.toUInt32 4) h3nm rfl
  generalize hx3v : (if x2.toNat < (Nat.toUInt32 4).toNat then Nat.toUInt32 4 else x2) = x3 at hx4
  generalize hl4 : loc3.set "_nm" (.u32 x3) = loc4 at hx4
  have h4nm : loc4.get? "_nm" = some (.u32 x3) := by rw [← hl4, Env.get?_set_self, h3nm]; rfl
  have h4 : ∀ y, y ≠ "_nm" → loc4.get? y = loc1.get? y := fun y hy => by
    rw [← hl4, Env.get?_set_ne _ hy, ← hl3, Env.get?_set_ne _ hy, h2 y hy]
  have h4N : (Nat.toUInt32 4).toNat = 4 := rfl
  have hx2N : x2.toNat = max (2 * mx) n.toNat := by
    rw [← hx2v]; split <;> simp_all <;> omega
  have hx3N : x3.toNat = max (max (2 * mx) n.toNat) 4 := by
    rw [← hx3v, h4N]; split
    · rename_i h; rw [h4N]; rw [hx2N] at h; omega
    · rename_i h; rw [hx2N] at h ⊢; omega
  generalize hnmd : x3.toNat = nm at hx3N
  have hnmB : nm ≤ 2 ^ 30 := by omega
  have hnmU : UInt32.ofNat nm = x3 := by rw [← hnmd]; exact UInt32.ofNat_toNat
  -- the allocation
  have hreq : allocReq p (m.toStore loc4) (arrTy c) (some (.var "_nm")) =
      .ok (⟨.strct c.elem, some nm⟩, Value.arrOf nm z) := by
    have hle : nm ≤ heapBound := by unfold heapBound; omega
    simp only [allocReq, evalIndex, Store.getLocal, Mem.toStore, h4nm, hnmd, arrTy, hle, if_true, hz0, bind,
      Except.bind]
  obtain ⟨w5, hw5⟩ := Option.isSome_iff_exists.mp (show (loc4.get? "_nb").isSome by
    rw [h4 _ (by decide)]; exact hsome1 "_nb" (by simp))
  cases hgr : m.al.grant m.ah ⟨.strct c.elem, some nm⟩
  · -- refused: the trap
    left
    have hx5 := x_alloc_none (p := p) (c := cl p d) hw5 hreq hgr
    have h5nb : (loc4.set "_nb" .null).get? "_nb" = some .null := by rw [Env.get?_set_self, hw5]; rfl
    obtain ⟨kt, hc⟩ := callAt_tp hlk hfr absReserve_body (by
      simp only [absSS]
      refine tp_cons hx1 (tp_when hlt ?_)
      simp only [hgrow, decide_true, if_true, List.cons_append, List.nil_append]
      refine tp_cons hx2 (tp_cons hx3 (tp_cons hx4 (tp_cons hx5 (tp_when (β := true) ?_ ?_))))
      · exact ev_bin_ok (o := .eq) (by decide) (by decide) (ev_var h5nb) rfl rfl
      · simp only [if_true, List.cons_append, List.nil_append]
        exact tp_head (k := trapNoMem) rfl)
    exact ⟨kt, nm, hc, hgr, hgrow⟩
  -- granted
  right
  have hx5 := x_alloc_some (p := p) (c := cl p d) hw5 hreq hgr
  change execAt p (cl p d) _ (m.toStore loc4) =
    .ok ((allocM m (Value.arrOf nm z) ⟨.strct c.elem, some nm⟩).toStore
      (loc4.set "_nb" (.ptr ⟨.blk m.next, []⟩)), .normal) at hx5
  generalize hmA : allocM m (Value.arrOf nm z) ⟨.strct c.elem, some nm⟩ = mA at hx5
  generalize hl5 : loc4.set "_nb" (.ptr ⟨.blk m.next, []⟩) = loc5 at hx5
  have h5nb : loc5.get? "_nb" = some (.ptr ⟨.blk m.next, []⟩) := by rw [← hl5, Env.get?_set_self, hw5]; rfl
  have h5 : ∀ y, y ≠ "_nb" → y ≠ "_nm" → loc5.get? y = loc1.get? y := fun y a b => by
    rw [← hl5, Env.get?_set_ne _ a, h4 y b]
  have hoN : o.root ≠ .blk m.next := by
    have := Tpool.root_ne_next hfresh (P := fldPath o (nF c)) (by rw [show readMem m (fldPath o (nF c)) = rdP m o (nF c) from rfl, hr.n]; rfl)
    simpa [fldPath] using this
  have hkA : ∀ r, r.root ≠ .blk m.next → readMem mA r = readMem m r := fun r h => by
    rw [← hmA]; exact readMem_alloc_ne h
  have hpA : ∀ f, rdP mA o f = rdP m o f := fun f => hkA _ (by simpa [fldPath] using hoN)
  have hx6 : execAt p (cl p d) (when (eq (rv "_nb") (.null (arrTy c))) [.trap trapNoMem]) (mA.toStore loc5) =
      .ok (mA.toStore loc5, .normal) := by
    have := ex_when (prog := p) (c := cl p d) (as := []) (Q := fun σ o => σ = mA.toStore loc5 ∧ o = .normal)
      (e := eq (rv "_nb") (.null (arrTy c))) (ss := [.trap trapNoMem])
      (β := false) (ev_bin_ok (o := .eq) (b := .null (arrTy c)) (vb := .null) (by decide) (by decide) (ev_var h5nb)
        rfl rfl)
      (ex_nil ⟨rfl, rfl⟩)
    obtain ⟨σ', o', hx, rfl, rfl⟩ := ThashC.Th.ex_single this
    exact hx
  -- `_ob = elems`, `_cnt = n`
  obtain ⟨w6, hw6⟩ := Option.isSome_iff_exists.mp (show (loc5.get? "_ob").isSome by
    rw [h5 _ (by decide) (by decide)]; exact hsome1 "_ob" (by simp))
  have hpar5 : loc5.get? "parent" = some (.ptr o) := by rw [h5 _ (by decide) (by decide), h1 _ (by decide)]; exact hpar
  have hx7 := x_set_var (p := p) (c := cl p d) hw6 (ev_pq hpar5 (by rw [hpA]; exact hr.elems))
  generalize hl6 : loc5.set "_ob" (blkV B) = loc6 at hx7
  obtain ⟨w7, hw7⟩ := Option.isSome_iff_exists.mp (show (loc6.get? "_cnt").isSome by
    rw [← hl6, Env.get?_set_ne _ (by decide), h5 _ (by decide) (by decide)]; exact hsome1 "_cnt" (by simp))
  have hpar6 : loc6.get? "parent" = some (.ptr o) := by rw [← hl6, Env.get?_set_ne _ (by decide)]; exact hpar5
  have hx8 := x_set_var (p := p) (c := cl p d) hw7 (ev_pq hpar6 (by rw [hpA]; exact hr.n))
  generalize hl7 : loc6.set "_cnt" (.u32 (UInt32.ofNat es.length)) = loc7 at hx8
  have h7 : ∀ y, y ≠ "_cnt" → y ≠ "_ob" → loc7.get? y = loc5.get? y := fun y a b => by
    rw [← hl7, Env.get?_set_ne _ a, ← hl6, Env.get?_set_ne _ b]
  have h7ob : loc7.get? "_ob" = some (blkV B) := by
    rw [← hl7, Env.get?_set_ne _ (by decide), ← hl6, Env.get?_set_self, hw6]; rfl
  have h7cnt : loc7.get? "_cnt" = some (.u32 (UInt32.ofNat es.length)) := by
    rw [← hl7, Env.get?_set_self, hw7]; rfl
  have hlenN : (UInt32.ofNat es.length).toNat = es.length := u32_toNat (by have := hr.le; omega)
  have hlenle : es.length ≤ nm := by have := hr.le; omega
  -- the copy loop
  have hI0 : CopyInv (c := c) (structs := structs) m mA m.next nm es 0 := by
    refine ⟨by rw [← hmA]; rfl, by rw [← hmA]; exact allocM_fresh hfresh _ _, fun r _ h => hkA r h,
      fun i hi => ⟨?_, fun w hw => ?_⟩, fun i _ h => absurd h (Nat.not_lt_zero _)⟩
    · rw [← pathApp_nil (elemP m.next i), ← hmA, readMem_newArr hi]; rfl
    · rw [← hmA, readMem_newArr hi, hzw w hw]; rfl
  obtain ⟨m', hc, hRep, hpw', hfr'⟩ := callAt_none
    (P := fun m' => RepB c structs m' o (some m.next) nm es ∧ PWrites (opW c m o) m m' ∧ m'.Fresh)
    hlk hfr absReserve_body (by
      simp only [absSS]
      refine ex_cons hx1 (ex_when hlt ?_)
      simp only [hgrow, decide_true, if_true, List.cons_append, List.nil_append]
      refine ex_cons hx2 (ex_cons hx3 (ex_cons hx4 (ex_cons hx5 (ex_cons hx6 (ex_cons hx7 (ex_cons hx8 ?_))))))
      refine ex_forN_inv (σ := mA.toStore loc7) (n := es.length)
        (by simp only [evalIndex, Store.getLocal, Mem.toStore, h7cnt, hlenN])
        (fun k σ => ∃ M loc', σ = M.toStore loc' ∧ (∀ y, y ≠ "_i" → loc'.get? y = loc7.get? y) ∧
          (loc'.get? "_i").isSome ∧ CopyInv (c := c) (structs := structs) m M m.next nm es k)
        (fun i σ hi ⟨M, loc', hσ, hl', hli, hI⟩ => ?_)
        ⟨mA, loc7, rfl, fun _ _ => rfl, by rw [← hl7, Env.get?_set_ne _ (by decide), ← hl6,
          Env.get?_set_ne _ (by decide), h5 _ (by decide) (by decide)]; exact hsome1 "_i" (by simp), hI0⟩
        (fun σ' ⟨Mc, loc', hσ, hl', hli, hIc⟩ => ?_)
      · -- one element
        subst hσ
        obtain ⟨ob, hB⟩ := hr.some_of_lt hi
        rw [toStore_setLocal]
        have hli' : (loc'.set "_i" (.u32 (UInt32.ofNat i))).get? "_i" = some (.u32 (UInt32.ofNat i)) := by
          obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hli; rw [Env.get?_set_self, hw]; rfl
        have hnb' : (loc'.set "_i" (.u32 (UInt32.ofNat i))).get? "_nb" = some (.ptr ⟨.blk m.next, []⟩) := by
          rw [Env.get?_set_ne _ (by decide), hl' _ (by decide), h7 _ (by decide) (by decide)]; exact h5nb
        have hob' : (loc'.set "_i" (.u32 (UInt32.ofNat i))).get? "_ob" = some (.ptr ⟨.blk ob, []⟩) := by
          rw [Env.get?_set_ne _ (by decide), hl' _ (by decide), h7ob, hB]; rfl
        refine ex_mono (copy_step hz hr hfresh hB hi hlenle hI hnb' hob' hli') ?_
        rintro σ₁ o' ⟨rfl, M', rfl, hI'⟩
        exact ⟨rfl, M', _, rfl, fun y hy => by rw [Env.get?_set_ne _ hy, hl' y hy], by rw [hli']; rfl, hI'⟩
      · -- after the loop: the free, then the owner's fields
        subst hσ
        rw [toStore_setLocal]
        generalize hl8 : loc'.set "_i" (.u32 (UInt32.ofNat es.length)) = loc8
        have h8 : ∀ y, y ≠ "_i" → loc8.get? y = loc7.get? y := fun y hy => by rw [← hl8, Env.get?_set_ne _ hy, hl' y hy]
        have h8old : loc8.get? "_old" = some (.u32 (UInt32.ofNat mx)) := by
          rw [h8 _ (by decide), h7 _ (by decide) (by decide), h5 _ (by decide) (by decide)]; exact h1old
        have h8par : loc8.get? "parent" = some (.ptr o) := by
          rw [h8 _ (by decide), h7 _ (by decide) (by decide)]; exact hpar5
        have h8nb : loc8.get? "_nb" = some (.ptr ⟨.blk m.next, []⟩) := by
          rw [h8 _ (by decide), h7 _ (by decide) (by decide)]; exact h5nb
        have h8nm : loc8.get? "_nm" = some (.u32 (UInt32.ofNat nm)) := by
          rw [h8 _ (by decide), h7 _ (by decide) (by decide), ← hl5, Env.get?_set_ne _ (by decide), h4nm, hnmU]
        have h0lt : evalExpr (Mc.toStore loc8) (lt (u32l 0) (rv "_old")) = .ok (.bool (decide (0 < mx))) := by
          refine (ev_bin_ok (by decide) (by decide) rfl (ev_var h8old) rfl).trans ?_
          simp [UInt32.lt_iff_toNat_lt, hmxN]
        refine ex_when h0lt ?_
        by_cases hmx0 : 0 < mx
        · -- free the old block
          obtain ⟨ob, hB⟩ : ∃ ob, B = some ob := by
            cases hB : B with
            | none => have := hr.none hB; omega
            | some b => exact ⟨b, rfl⟩
          simp only [hmx0, decide_true, if_true, List.cons_append, List.nil_append]
          have hobN := arr_ne_next hr hfresh hB hmx0
          have hrd0 := ((hr.arr ob hB).1 0 hmx0).1
          have hMc0 : (readMem Mc (elemP ob 0)).isSome := by
            rw [hIc.keep _ hrd0 (by simp [elemP, hobN])]; exact hrd0
          have hblk : ∃ w, Mc.hp.get? ob = some w := by
            have := readMem_prefix (s := []) (t := [.idx 0]) (r := .blk ob) (by simpa [elemP] using hMc0)
            rw [readMem_blk_root] at this
            exact Option.isSome_iff_exists.mp this
          obtain ⟨wb, hwb⟩ := hblk
          have h8ob : loc8.get? "_ob" = some (.ptr ⟨.blk ob, []⟩) := by
            rw [h8 _ (by decide), h7ob, hB]; rfl
          have hx9 := x_free (p := p) (c := cl p (d + 1 - 1)) (t := arrTy c) h8ob hwb
          refine ex_cons (x_free h8ob hwb) ?_
          change Ex p _ _ ((freeM Mc ob).toStore loc8) _
          refine grow_final hr hfresh hlenle hnmB (free_fresh hIc.fresh ob) (fun r hrr hr1 hr2 => ?_)
            (fun i hi => ⟨?_, fun w hw => ?_⟩) (fun i hi => ?_) ?_ h8par h8nb h8nm
          · rw [readMem_free_ne (hr2 ob hB), hIc.keep r hrr hr1]
          · have : elemP m.next i = ⟨.blk m.next, [.idx i]⟩ := rfl
            rw [readMem_free_ne (by simp [elemP, Ne.symm hobN])]; exact (hIc.arr i hi).1
          · rw [readMem_free_ne (by simp [pathApp, elemP, Ne.symm hobN])]; exact (hIc.arr i hi).2 w hw
          · rw [← hIc.rows i hi hi]
            simp only [leaves]
            exact List.map_congr_left (fun w _ => readMem_free_ne (by simp [pathApp, elemP, Ne.symm hobN]))
          · refine ⟨by simp only [freeM]; have := hIc.next; omega, fun r hr' hs => ?_⟩
            have hrN : r.root ≠ .blk m.next := Tpool.root_ne_next hfresh hs
            have hrO : r.root ≠ .blk ob := by
              have := hr' _ (Or.inr (Or.inr (Or.inr ⟨ob, by rw [hr.elems, hB]; rfl, rfl⟩)))
              intro e; simp [Path.overlaps, e] at this
            rw [readMem_free_ne hrO, hIc.keep r hs hrN]
        · -- no old block
          simp only [hmx0, decide_false, Bool.false_eq_true, if_false, List.nil_append]
          refine grow_final hr hfresh hlenle hnmB hIc.fresh (fun r hrr hr1 _ => hIc.keep r hrr hr1) hIc.arr
            (fun i hi => hIc.rows i hi hi) ⟨by have := hIc.next; omega, fun r _ hs => hIc.keep r hs
              (Tpool.root_ne_next hfresh hs)⟩ h8par h8nb h8nm)
  refine ⟨m', some m.next, nm, hc, hRep, by omega, by omega, hpw', hfr', fun h => absurd h (by omega),
    Or.inr fun b' hb => ?_⟩
  cases hb; exact Nat.le_refl _

variable (c structs) in
/-- `AbsReserveMaybe`'s statements. -/
def absMSS : List Stmt :=
  [ set (lv "_old") (c.rpf "max")
  , when (lt (rv "_old") (rv "n"))
    [ set (lv "_nm") (add (rv "_old") (rv "_old"))
    , when (lt (rv "_nm") (rv "n")) [set (lv "_nm") (rv "n")]
    , when (lt (rv "_nm") (u32l 4)) [set (lv "_nm") (u32l 4)]
    , .alloc "_nb" (arrTy c) (some (.var "_nm"))
    , when (eq (rv "_nb") (.null (arrTy c))) [ret (bl false)]
    , set (lv "_ob") (c.rpf "elems")
    , set (lv "_cnt") (c.rpf "n")
    , .forN "_i" (.var "_cnt") (blk (copyAt structs (at_ "_nb" "_i") (at_ "_ob" "_i") (.strct c.elem)))
    , when (lt (u32l 0) (rv "_old")) [.free "_ob" (arrTy c)]
    , set (c.pf "elems") (rv "_nb")
    , set (c.pf "max") (rv "_nm") ]
  , ret (bl true) ]

theorem absReserveMaybe_body : (absReserveMaybeDef c structs).body = Stmt.block (absMSS c structs) := rfl

/-- **`AbsReserveMaybe(n)`**, `n ≤ 2^29`: `AbsReserve(n)` that answers.  With
`n ≤ max`, true and nothing changes.  Otherwise, when the allocator refuses
`max(2·max, n, 4)` elements, false, and nothing changes but the allocator's
history, which records the refusal (where `AbsReserve` traps); when it grants, true, and as `AbsReserve`: the owner holds the same
rows in the new block (fresh), with at least `n` allocated, and only the
owner's fields and the old block were written. -/
theorem absReserveMaybe_spec {p : Program}
    (hlk : lookupFun p (c.fn "AbsReserveMaybe") = .ok (absReserveMaybeDef c structs))
    (hz : Tpool.ZOk c structs p) {m : Mem} {o : Path} {B : Option Nat} {mx : Nat} {es : List Row}
    (hown : OwnerAt c o) (hr : RepB c structs m o B mx es) (hfresh : m.Fresh) (n : UInt32)
    (hn : n.toNat ≤ 2 ^ 29) (d : Nat) :
    (∃ nm, callAt p d m (c.fn "AbsReserveMaybe") (argsV c o ++ [.u32 n]) =
        .ok ({ m with ah := .refuse ⟨.strct c.elem, some nm⟩ :: m.ah }, some (.bool false)) ∧
      m.al.grant m.ah ⟨.strct c.elem, some nm⟩ = false ∧ mx < n.toNat) ∨
    ∃ m' B' mx', callAt p d m (c.fn "AbsReserveMaybe") (argsV c o ++ [.u32 n]) = .ok (m', some (.bool true)) ∧
      RepB c structs m' o B' mx' es ∧ n.toNat ≤ mx' ∧ mx ≤ mx' ∧ PWrites (opW c m o) m m' ∧ m'.Fresh ∧
      (n.toNat ≤ mx → m' = m ∧ B' = B ∧ mx' = mx) ∧ (B' = B ∨ ∀ b', B' = some b' → m.next ≤ b') := by
  have hg := hr.glob hown
  obtain ⟨z, hz0, hzw⟩ := hz.zero
  have hfr := frame_fnPV (c := c) (m := m) hown hg (op := "AbsReserveMaybe") (ps := [("n", .scalar .u32)])
    (r := some (.scalar .bool)) (ls := absLs c) (body := absMSS c structs) rfl (by
      intro ld hld
      simp only [absLs, List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := [.u32 n]) rfl
  generalize hloc : frameOfV c o [("n", .scalar .u32)] [.u32 n] (absLs c) = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by rw [← hloc]; simp only [absLs, arrL]; frame_get hown
  have hnl : loc0.get? "n" = some (.u32 n) := by rw [← hloc]; simp only [absLs, arrL]; frame_get hown
  have hsome : ∀ y ∈ ["_old", "_nm", "_i", "_cnt", "_ob", "_nb"], (loc0.get? y).isSome := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rw [← hloc]; simp only [absLs, arrL]
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> frame_get hown
  have hmxN : (UInt32.ofNat mx).toNat = mx := u32_toNat (by have := hr.bound; omega)
  -- `_old = max`, and the test
  obtain ⟨w0, hw0⟩ := Option.isSome_iff_exists.mp (hsome "_old" (by simp))
  have hx1 := x_set_var (p := p) (c := cl p d) hw0 (ev_pq hpar hr.max)
  generalize hl1 : loc0.set "_old" (.u32 (UInt32.ofNat mx)) = loc1 at hx1
  have h1 : ∀ y, y ≠ "_old" → loc1.get? y = loc0.get? y := fun y hy => by rw [← hl1, Env.get?_set_ne _ hy]
  have h1old : loc1.get? "_old" = some (.u32 (UInt32.ofNat mx)) := by rw [← hl1, Env.get?_set_self, hw0]; rfl
  have hlt : evalExpr (m.toStore loc1) (lt (rv "_old") (rv "n")) = .ok (.bool (decide (mx < n.toNat))) := by
    refine (ev_bin_ok (by decide) (by decide) (ev_var h1old) (ev_var (by rw [h1 _ (by decide)]; exact hnl)) rfl).trans ?_
    simp [UInt32.lt_iff_toNat_lt, hmxN]
  by_cases hgrow : mx < n.toNat
  rotate_left
  · -- room enough: nothing changes
    right
    obtain ⟨m', v, hc, rfl, rfl⟩ := callAt_some (P := fun m' v => m' = m ∧ v = .bool true) hlk hfr
      absReserveMaybe_body (by
      simp only [absMSS]
      refine ex_cons hx1 (ex_when hlt ?_)
      simp only [hgrow, decide_false, Bool.false_eq_true, if_false, List.nil_append]
      exact ex_ret (x_ret_some rfl) ⟨_, rfl, by simp [Store.toMem_toStore], rfl⟩)
    exact ⟨_, B, mx, hc, hr, by omega, Nat.le_refl _, PWrites.refl _ _, hfresh, fun _ => ⟨rfl, rfl, rfl⟩, Or.inl rfl⟩
  -- growth: `_nm = max(2·max, n, 4)`
  have hmx29 : mx < 2 ^ 29 := by omega
  have hsome1 : ∀ y ∈ ["_nm", "_i", "_cnt", "_ob", "_nb"], (loc1.get? y).isSome := by
    intro y hy
    have hy' : y ≠ "_old" := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl <;> decide
    rw [h1 _ hy']; exact hsome y (List.mem_cons_of_mem _ hy)
  obtain ⟨w1, hw1⟩ := Option.isSome_iff_exists.mp (hsome1 "_nm" (by simp))
  have hx2 := x_set_var (p := p) (c := cl p d) (m := m) hw1
    (ev_bin_ok (by decide) (by decide) (ev_var h1old) (ev_var h1old) rfl :
      evalExpr (m.toStore loc1) (add (rv "_old") (rv "_old")) = .ok (.u32 (UInt32.ofNat mx + UInt32.ofNat mx)))
  generalize hx0 : UInt32.ofNat mx + UInt32.ofNat mx = x at hx2
  have hxN : x.toNat = 2 * mx := by
    rw [← hx0, UInt32.toNat_add, hmxN, Nat.mod_eq_of_lt (by omega)]; omega
  generalize hl2 : loc1.set "_nm" (.u32 x) = loc2 at hx2
  have h2nm : loc2.get? "_nm" = some (.u32 x) := by rw [← hl2, Env.get?_set_self, hw1]; rfl
  have h2 : ∀ y, y ≠ "_nm" → loc2.get? y = loc1.get? y := fun y hy => by rw [← hl2, Env.get?_set_ne _ hy]
  have hx3 := x_max_set (prog := p) (cc := cl p d) (m := m) h2nm
    (ev_var (by rw [h2 "n" (by decide), h1 "n" (by decide)]; exact hnl))
  generalize hx2v : (if x.toNat < n.toNat then n else x) = x2 at hx3
  generalize hl3 : loc2.set "_nm" (.u32 x2) = loc3 at hx3
  have h3nm : loc3.get? "_nm" = some (.u32 x2) := by rw [← hl3, Env.get?_set_self, h2nm]; rfl
  have hx4 := x_max_set (prog := p) (cc := cl p d) (m := m) (e := u32l 4) (b := Nat.toUInt32 4) h3nm rfl
  generalize hx3v : (if x2.toNat < (Nat.toUInt32 4).toNat then Nat.toUInt32 4 else x2) = x3 at hx4
  generalize hl4 : loc3.set "_nm" (.u32 x3) = loc4 at hx4
  have h4nm : loc4.get? "_nm" = some (.u32 x3) := by rw [← hl4, Env.get?_set_self, h3nm]; rfl
  have h4 : ∀ y, y ≠ "_nm" → loc4.get? y = loc1.get? y := fun y hy => by
    rw [← hl4, Env.get?_set_ne _ hy, ← hl3, Env.get?_set_ne _ hy, h2 y hy]
  have h4N : (Nat.toUInt32 4).toNat = 4 := rfl
  have hx2N : x2.toNat = max (2 * mx) n.toNat := by
    rw [← hx2v]; split <;> simp_all <;> omega
  have hx3N : x3.toNat = max (max (2 * mx) n.toNat) 4 := by
    rw [← hx3v, h4N]; split
    · rename_i h; rw [h4N]; rw [hx2N] at h; omega
    · rename_i h; rw [hx2N] at h ⊢; omega
  generalize hnmd : x3.toNat = nm at hx3N
  have hnmB : nm ≤ 2 ^ 30 := by omega
  have hnmU : UInt32.ofNat nm = x3 := by rw [← hnmd]; exact UInt32.ofNat_toNat
  -- the allocation
  have hreq : allocReq p (m.toStore loc4) (arrTy c) (some (.var "_nm")) =
      .ok (⟨.strct c.elem, some nm⟩, Value.arrOf nm z) := by
    have hle : nm ≤ heapBound := by unfold heapBound; omega
    simp only [allocReq, evalIndex, Store.getLocal, Mem.toStore, h4nm, hnmd, arrTy, hle, if_true, hz0, bind,
      Except.bind]
  obtain ⟨w5, hw5⟩ := Option.isSome_iff_exists.mp (show (loc4.get? "_nb").isSome by
    rw [h4 _ (by decide)]; exact hsome1 "_nb" (by simp))
  cases hgr : m.al.grant m.ah ⟨.strct c.elem, some nm⟩
  · -- refused: false, and nothing changed
    left
    have hx5 := x_alloc_none (p := p) (c := cl p d) hw5 hreq hgr
    have h5nb : (loc4.set "_nb" .null).get? "_nb" = some .null := by rw [Env.get?_set_self, hw5]; rfl
    obtain ⟨m', v, hc, rfl, rfl⟩ := callAt_some
      (P := fun m' v => m' = { m with ah := .refuse ⟨.strct c.elem, some nm⟩ :: m.ah } ∧ v = .bool false) hlk hfr
      absReserveMaybe_body (by
      simp only [absMSS]
      refine ex_cons hx1 (ex_when hlt ?_)
      simp only [hgrow, decide_true, if_true, List.cons_append, List.nil_append]
      refine ex_cons hx2 (ex_cons hx3 (ex_cons hx4 (ex_cons hx5 (ex_when (β := true) ?_ ?_))))
      · exact ev_bin_ok (o := .eq) (by decide) (by decide) (ev_var h5nb) rfl rfl
      · simp only [if_true, List.cons_append, List.nil_append]
        exact ex_ret (x_ret_some rfl) ⟨_, rfl, by simp [Store.toMem_toStore], rfl⟩)
    exact ⟨nm, hc, hgr, hgrow⟩
  -- granted
  right
  have hx5 := x_alloc_some (p := p) (c := cl p d) hw5 hreq hgr
  change execAt p (cl p d) _ (m.toStore loc4) =
    .ok ((allocM m (Value.arrOf nm z) ⟨.strct c.elem, some nm⟩).toStore
      (loc4.set "_nb" (.ptr ⟨.blk m.next, []⟩)), .normal) at hx5
  generalize hmA : allocM m (Value.arrOf nm z) ⟨.strct c.elem, some nm⟩ = mA at hx5
  generalize hl5 : loc4.set "_nb" (.ptr ⟨.blk m.next, []⟩) = loc5 at hx5
  have h5nb : loc5.get? "_nb" = some (.ptr ⟨.blk m.next, []⟩) := by rw [← hl5, Env.get?_set_self, hw5]; rfl
  have h5 : ∀ y, y ≠ "_nb" → y ≠ "_nm" → loc5.get? y = loc1.get? y := fun y a b => by
    rw [← hl5, Env.get?_set_ne _ a, h4 y b]
  have hoN : o.root ≠ .blk m.next := by
    have := Tpool.root_ne_next hfresh (P := fldPath o (nF c)) (by rw [show readMem m (fldPath o (nF c)) = rdP m o (nF c) from rfl, hr.n]; rfl)
    simpa [fldPath] using this
  have hkA : ∀ r, r.root ≠ .blk m.next → readMem mA r = readMem m r := fun r h => by
    rw [← hmA]; exact readMem_alloc_ne h
  have hpA : ∀ f, rdP mA o f = rdP m o f := fun f => hkA _ (by simpa [fldPath] using hoN)
  have hx6 : execAt p (cl p d) (when (eq (rv "_nb") (.null (arrTy c))) [ret (bl false)]) (mA.toStore loc5) =
      .ok (mA.toStore loc5, .normal) := by
    have := ex_when (prog := p) (c := cl p d) (as := []) (Q := fun σ o => σ = mA.toStore loc5 ∧ o = .normal)
      (e := eq (rv "_nb") (.null (arrTy c))) (ss := [ret (bl false)])
      (β := false) (ev_bin_ok (o := .eq) (b := .null (arrTy c)) (vb := .null) (by decide) (by decide) (ev_var h5nb)
        rfl rfl)
      (ex_nil ⟨rfl, rfl⟩)
    obtain ⟨σ', o', hx, rfl, rfl⟩ := ThashC.Th.ex_single this
    exact hx
  -- `_ob = elems`, `_cnt = n`
  obtain ⟨w6, hw6⟩ := Option.isSome_iff_exists.mp (show (loc5.get? "_ob").isSome by
    rw [h5 _ (by decide) (by decide)]; exact hsome1 "_ob" (by simp))
  have hpar5 : loc5.get? "parent" = some (.ptr o) := by rw [h5 _ (by decide) (by decide), h1 _ (by decide)]; exact hpar
  have hx7 := x_set_var (p := p) (c := cl p d) hw6 (ev_pq hpar5 (by rw [hpA]; exact hr.elems))
  generalize hl6 : loc5.set "_ob" (blkV B) = loc6 at hx7
  obtain ⟨w7, hw7⟩ := Option.isSome_iff_exists.mp (show (loc6.get? "_cnt").isSome by
    rw [← hl6, Env.get?_set_ne _ (by decide), h5 _ (by decide) (by decide)]; exact hsome1 "_cnt" (by simp))
  have hpar6 : loc6.get? "parent" = some (.ptr o) := by rw [← hl6, Env.get?_set_ne _ (by decide)]; exact hpar5
  have hx8 := x_set_var (p := p) (c := cl p d) hw7 (ev_pq hpar6 (by rw [hpA]; exact hr.n))
  generalize hl7 : loc6.set "_cnt" (.u32 (UInt32.ofNat es.length)) = loc7 at hx8
  have h7 : ∀ y, y ≠ "_cnt" → y ≠ "_ob" → loc7.get? y = loc5.get? y := fun y a b => by
    rw [← hl7, Env.get?_set_ne _ a, ← hl6, Env.get?_set_ne _ b]
  have h7ob : loc7.get? "_ob" = some (blkV B) := by
    rw [← hl7, Env.get?_set_ne _ (by decide), ← hl6, Env.get?_set_self, hw6]; rfl
  have h7cnt : loc7.get? "_cnt" = some (.u32 (UInt32.ofNat es.length)) := by
    rw [← hl7, Env.get?_set_self, hw7]; rfl
  have hlenN : (UInt32.ofNat es.length).toNat = es.length := u32_toNat (by have := hr.le; omega)
  have hlenle : es.length ≤ nm := by have := hr.le; omega
  -- the copy loop
  have hI0 : CopyInv (c := c) (structs := structs) m mA m.next nm es 0 := by
    refine ⟨by rw [← hmA]; rfl, by rw [← hmA]; exact allocM_fresh hfresh _ _, fun r _ h => hkA r h,
      fun i hi => ⟨?_, fun w hw => ?_⟩, fun i _ h => absurd h (Nat.not_lt_zero _)⟩
    · rw [← pathApp_nil (elemP m.next i), ← hmA, readMem_newArr hi]; rfl
    · rw [← hmA, readMem_newArr hi, hzw w hw]; rfl
  obtain ⟨m', v, hc, rfl, hRep, hpw', hfr'⟩ := callAt_some
    (P := fun m' v => v = .bool true ∧ RepB c structs m' o (some m.next) nm es ∧ PWrites (opW c m o) m m' ∧ m'.Fresh)
    hlk hfr absReserveMaybe_body (by
      simp only [absMSS]
      refine ex_cons hx1 (ex_when hlt ?_)
      simp only [hgrow, decide_true, if_true, List.cons_append, List.nil_append]
      refine ex_cons hx2 (ex_cons hx3 (ex_cons hx4 (ex_cons hx5 (ex_cons hx6 (ex_cons hx7 (ex_cons hx8 ?_))))))
      refine ex_forN_inv (σ := mA.toStore loc7) (n := es.length)
        (by simp only [evalIndex, Store.getLocal, Mem.toStore, h7cnt, hlenN])
        (fun k σ => ∃ M loc', σ = M.toStore loc' ∧ (∀ y, y ≠ "_i" → loc'.get? y = loc7.get? y) ∧
          (loc'.get? "_i").isSome ∧ CopyInv (c := c) (structs := structs) m M m.next nm es k)
        (fun i σ hi ⟨M, loc', hσ, hl', hli, hI⟩ => ?_)
        ⟨mA, loc7, rfl, fun _ _ => rfl, by rw [← hl7, Env.get?_set_ne _ (by decide), ← hl6,
          Env.get?_set_ne _ (by decide), h5 _ (by decide) (by decide)]; exact hsome1 "_i" (by simp), hI0⟩
        (fun σ' ⟨Mc, loc', hσ, hl', hli, hIc⟩ => ?_)
      · -- one element
        subst hσ
        obtain ⟨ob, hB⟩ := hr.some_of_lt hi
        rw [toStore_setLocal]
        have hli' : (loc'.set "_i" (.u32 (UInt32.ofNat i))).get? "_i" = some (.u32 (UInt32.ofNat i)) := by
          obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hli; rw [Env.get?_set_self, hw]; rfl
        have hnb' : (loc'.set "_i" (.u32 (UInt32.ofNat i))).get? "_nb" = some (.ptr ⟨.blk m.next, []⟩) := by
          rw [Env.get?_set_ne _ (by decide), hl' _ (by decide), h7 _ (by decide) (by decide)]; exact h5nb
        have hob' : (loc'.set "_i" (.u32 (UInt32.ofNat i))).get? "_ob" = some (.ptr ⟨.blk ob, []⟩) := by
          rw [Env.get?_set_ne _ (by decide), hl' _ (by decide), h7ob, hB]; rfl
        refine ex_mono (copy_step hz hr hfresh hB hi hlenle hI hnb' hob' hli') ?_
        rintro σ₁ o' ⟨rfl, M', rfl, hI'⟩
        exact ⟨rfl, M', _, rfl, fun y hy => by rw [Env.get?_set_ne _ hy, hl' y hy], by rw [hli']; rfl, hI'⟩
      · -- after the loop: the free, then the owner's fields
        subst hσ
        rw [toStore_setLocal]
        generalize hl8 : loc'.set "_i" (.u32 (UInt32.ofNat es.length)) = loc8
        have h8 : ∀ y, y ≠ "_i" → loc8.get? y = loc7.get? y := fun y hy => by rw [← hl8, Env.get?_set_ne _ hy, hl' y hy]
        have h8old : loc8.get? "_old" = some (.u32 (UInt32.ofNat mx)) := by
          rw [h8 _ (by decide), h7 _ (by decide) (by decide), h5 _ (by decide) (by decide)]; exact h1old
        have h8par : loc8.get? "parent" = some (.ptr o) := by
          rw [h8 _ (by decide), h7 _ (by decide) (by decide)]; exact hpar5
        have h8nb : loc8.get? "_nb" = some (.ptr ⟨.blk m.next, []⟩) := by
          rw [h8 _ (by decide), h7 _ (by decide) (by decide)]; exact h5nb
        have h8nm : loc8.get? "_nm" = some (.u32 (UInt32.ofNat nm)) := by
          rw [h8 _ (by decide), h7 _ (by decide) (by decide), ← hl5, Env.get?_set_ne _ (by decide), h4nm, hnmU]
        have h0lt : evalExpr (Mc.toStore loc8) (lt (u32l 0) (rv "_old")) = .ok (.bool (decide (0 < mx))) := by
          refine (ev_bin_ok (by decide) (by decide) rfl (ev_var h8old) rfl).trans ?_
          simp [UInt32.lt_iff_toNat_lt, hmxN]
        refine ex_when h0lt ?_
        by_cases hmx0 : 0 < mx
        · -- free the old block
          obtain ⟨ob, hB⟩ : ∃ ob, B = some ob := by
            cases hB : B with
            | none => have := hr.none hB; omega
            | some b => exact ⟨b, rfl⟩
          simp only [hmx0, decide_true, if_true, List.cons_append, List.nil_append]
          have hobN := arr_ne_next hr hfresh hB hmx0
          have hrd0 := ((hr.arr ob hB).1 0 hmx0).1
          have hMc0 : (readMem Mc (elemP ob 0)).isSome := by
            rw [hIc.keep _ hrd0 (by simp [elemP, hobN])]; exact hrd0
          have hblk : ∃ w, Mc.hp.get? ob = some w := by
            have := readMem_prefix (s := []) (t := [.idx 0]) (r := .blk ob) (by simpa [elemP] using hMc0)
            rw [readMem_blk_root] at this
            exact Option.isSome_iff_exists.mp this
          obtain ⟨wb, hwb⟩ := hblk
          have h8ob : loc8.get? "_ob" = some (.ptr ⟨.blk ob, []⟩) := by
            rw [h8 _ (by decide), h7ob, hB]; rfl
          have hx9 := x_free (p := p) (c := cl p (d + 1 - 1)) (t := arrTy c) h8ob hwb
          refine ex_cons (x_free h8ob hwb) ?_
          change Ex p _ _ ((freeM Mc ob).toStore loc8) _
          refine grow_final_then hr hfresh hlenle hnmB (free_fresh hIc.fresh ob) (fun r hrr hr1 hr2 => ?_)
            (fun i hi => ⟨?_, fun w hw => ?_⟩) (fun i hi => ?_) ?_ h8par h8nb h8nm
            (fun M hM => ex_ret (x_ret_some rfl) ⟨_, rfl, by simpa [Store.toMem_toStore] using hM⟩)
          · rw [readMem_free_ne (hr2 ob hB), hIc.keep r hrr hr1]
          · have : elemP m.next i = ⟨.blk m.next, [.idx i]⟩ := rfl
            rw [readMem_free_ne (by simp [elemP, Ne.symm hobN])]; exact (hIc.arr i hi).1
          · rw [readMem_free_ne (by simp [pathApp, elemP, Ne.symm hobN])]; exact (hIc.arr i hi).2 w hw
          · rw [← hIc.rows i hi hi]
            simp only [leaves]
            exact List.map_congr_left (fun w _ => readMem_free_ne (by simp [pathApp, elemP, Ne.symm hobN]))
          · refine ⟨by simp only [freeM]; have := hIc.next; omega, fun r hr' hs => ?_⟩
            have hrN : r.root ≠ .blk m.next := Tpool.root_ne_next hfresh hs
            have hrO : r.root ≠ .blk ob := by
              have := hr' _ (Or.inr (Or.inr (Or.inr ⟨ob, by rw [hr.elems, hB]; rfl, rfl⟩)))
              intro e; simp [Path.overlaps, e] at this
            rw [readMem_free_ne hrO, hIc.keep r hs hrN]
        · -- no old block
          simp only [hmx0, decide_false, Bool.false_eq_true, if_false, List.nil_append]
          refine grow_final_then hr hfresh hlenle hnmB hIc.fresh (fun r hrr hr1 _ => hIc.keep r hrr hr1) hIc.arr
            (fun i hi => hIc.rows i hi hi) ⟨by have := hIc.next; omega, fun r _ hs => hIc.keep r hs
              (Tpool.root_ne_next hfresh hs)⟩ h8par h8nb h8nm
            (fun M hM => ex_ret (x_ret_some rfl) ⟨_, rfl, by simpa [Store.toMem_toStore] using hM⟩))
  refine ⟨m', some m.next, nm, hc, hRep, by omega, by omega, hpw', hfr', fun h => absurd h (by omega),
    Or.inr fun b' hb => ?_⟩
  cases hb; exact Nat.le_refl _

/-! ## Clearing an element: `zeroAt` from any lvalue -/

/-- **What `zeroAtF` is**, from any lvalue: one assignment per write. -/
theorem zeroAtF_chainFrom (l : LVal) :
    ∀ n t (fs : List PathStep), zeroAtF structs n (chainFrom l fs) t =
      (zw structs n t).map (fun w => set (chainFrom l (fs ++ w.1)) w.2.1)
  | 0, _, _ => by simp [zeroAtF, zw]
  | _ + 1, .scalar t, fs => by simp [zeroAtF, zw]
  | _ + 1, .ptr (.strct e), fs => by simp [zeroAtF, zw]
  | _ + 1, .ptr (.scalar _), fs => by simp [zeroAtF, zw]
  | _ + 1, .ptr (.ptr _), fs => by simp [zeroAtF, zw]
  | _ + 1, .ptr (.arr _ _), fs => by simp [zeroAtF, zw]
  | _ + 1, .ptr .span, fs => by simp [zeroAtF, zw]
  | _ + 1, .span, fs => by simp [zeroAtF, zw]
  | n + 1, .strct s, fs => by
    simp only [zeroAtF, zw]
    cases structs.find? (fun d => d.name == s) with
    | none => rfl
    | some d =>
      simp only
      rw [List.map_flatMap]
      congr 1
      funext ft
      obtain ⟨f, t⟩ := ft
      simp only
      rw [show LVal.fld (chainFrom l fs) f = chainFrom l (fs ++ [.fld f]) from (chainFrom_snoc l fs (.fld f)).symm,
        zeroAtF_chainFrom l n t (fs ++ [PathStep.fld f]), List.map_map]
      congr 1
      funext w
      simp [List.append_assoc]
  | n + 1, .arr t k, fs => by
    simp only [zeroAtF, zw]
    rw [List.map_flatMap]
    congr 1
    funext i
    rw [show LVal.idx (chainFrom l fs) (.lit i) = chainFrom l (fs ++ [.idx i]) from (chainFrom_snoc l fs (.idx i)).symm,
      zeroAtF_chainFrom l n t (fs ++ [PathStep.idx i]), List.map_map]
    congr 1
    funext w
    simp [List.append_assoc]

theorem zeroAt_eq (l : LVal) :
    zeroAt structs l (.strct c.elem) = (Tpool.Zw structs c.elem).map (fun w => set (chainFrom l w.1) w.2.1) := by
  have := zeroAtF_chainFrom (structs := structs) l (2 * structs.length + 2) (.strct c.elem) []
  simpa [chainFrom] using this

/-- **A list of disjoint writes**, through an lvalue resolving to `D`
(`ZeroProof.ex_writes`, from any lvalue). -/
theorem ex_writesL {prog : Program} {cc : Cl} {Q : CSubset.Store → Outcome → Prop} {as : List Stmt}
    {loc : Env} {dl : LVal} {D : Path}
    (hdl : ∀ (m : Mem) fs, (readMem m (pathApp D fs)).isSome →
      resolve (m.toStore loc) (chainFrom dl fs) = .ok (.glb (pathApp D fs))) :
    ∀ (ws : List (List PathStep × Expr × Value)) (m : Mem),
      ws.Pairwise (fun a b => Disj a.1 b.1) →
      (∀ w ∈ ws, (readMem m (pathApp D w.1)).isSome) →
      (∀ w ∈ ws, ∀ σ, evalExpr σ w.2.1 = .ok w.2.2) →
      (∀ m', (∀ w ∈ ws, readMem m' (pathApp D w.1) = some w.2.2) →
        PWrites (fun r => ∃ w ∈ ws, r = pathApp D w.1) m m' → (m.Fresh → m'.Fresh) → m'.next = m.next →
        Ex prog cc as (m'.toStore loc) Q) →
      Ex prog cc (ws.map (fun w => set (chainFrom dl w.1) w.2.1) ++ as) (m.toStore loc) Q
  | [], m, _, _, _, k => by simpa using k m (by simp) (PWrites.refl _ m) id rfl
  | w :: ws, m, hd, hr, he, k => by
    rw [List.pairwise_cons] at hd
    have hrw := hr w (by simp)
    have h1 := x_assign_path (p := prog) (c := cc) (hdl m w.1 hrw) hrw (he w (by simp) _)
    refine ex_cons h1 ?_
    refine ex_writesL hdl ws (wrAt m (pathApp D w.1) w.2.2) hd.2 (fun w' hw' => ?_)
      (fun w' hw' => he w' (by simp [hw']))
      (fun m' hv hpw hfr hnx => k m' (fun w'' hw'' => ?_) ?_ (fun h => hfr (wrAt_fresh h _ _)) (by rw [hnx, wrAt_next]))
    · rw [readMem_wrAt_of (overlaps_leaves (hd.1 w' hw'))]; exact hr w' (by simp [hw'])
    · rcases List.mem_cons.mp hw'' with rfl | hw''
      · have hself := readMem_wrAt_self hrw w''.2.2 (m := m)
        rw [hpw.2 _ (fun r ⟨w', hw', e⟩ => e ▸ overlaps_leaves (hd.1 w' hw').symm) (by rw [hself]; rfl), hself]
      · exact hv w'' hw''
    · have h0 : PWrites (fun r => ∃ w' ∈ w :: ws, r = pathApp D w'.1) m (wrAt m (pathApp D w.1) w.2.2) :=
        Amcc.Gen.PWrites.wrAt (PWrites.refl _ m) ⟨w, by simp, rfl⟩ _
      exact h0.trans (hpw.mono (fun r ⟨w', hw', e⟩ => ⟨w', by simp [hw'], e⟩))

/-! ## `Reserve` -/

theorem args_eval_e {m : Mem} {loc : Env} {o : Path} (hpar : loc.get? "parent" = some (.ptr o))
    {e : Expr} {v : Value} (he : evalExpr (m.toStore loc) e = .ok v) :
    (c.args ++ [e]).mapM (evalExpr (m.toStore loc)) = .ok (argsV c o ++ [v]) := by
  unfold FieldCtx.args argsV
  cases c.glob with
  | none => exact mapM_evalExpr_cons (ev_var hpar) (mapM_evalExpr_cons he rfl)
  | some _ => exact mapM_evalExpr_cons he rfl

private theorem ex_when_res {p : Program} {d : Nat} {m m' : Mem} {loc : Env} {cond : Expr} {b : Bool}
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

/-- **`Reserve(k)`**: `AbsReserve(|es| + k)`, `|es| + k ≤ 2^29`. -/
theorem reserve_spec {p : Program} (hlk : lookupFun p (c.fn "Reserve") = .ok (reserveDef c))
    (hlkA : lookupFun p (c.fn "AbsReserve") = .ok (absReserveDef c structs)) (hz : Tpool.ZOk c structs p)
    {m : Mem} {o : Path} {B : Option Nat} {mx : Nat} {es : List Row}
    (hown : OwnerAt c o) (hr : RepB c structs m o B mx es) (hfresh : m.Fresh) (k : UInt32)
    (hk : es.length + k.toNat ≤ 2 ^ 29) (d : Nat) :
    (∃ kt nm, callAt p (d + 1) m (c.fn "Reserve") (argsV c o ++ [.u32 k]) = .error (.trap kt) ∧
      m.al.grant m.ah ⟨.strct c.elem, some nm⟩ = false ∧ mx < es.length + k.toNat) ∨
    ∃ m' B' mx', callAt p (d + 1) m (c.fn "Reserve") (argsV c o ++ [.u32 k]) = .ok (m', none) ∧
      RepB c structs m' o B' mx' es ∧ es.length + k.toNat ≤ mx' ∧ mx ≤ mx' ∧ PWrites (opW c m o) m m' ∧ m'.Fresh ∧
      (es.length + k.toNat ≤ mx → m' = m ∧ B' = B ∧ mx' = mx) ∧ (B' = B ∨ ∀ b', B' = some b' → m.next ≤ b') := by
  have hfr := frame_fnP (c := c) (m := m) hown (hr.glob hown) (op := "Reserve") (ps := [("n", .scalar .u32)])
    (r := none) (ls := [])
    (body := [when (lt (c.rpf "max") (add (c.rpf "n") (rv "n")))
      [call (c.fn "AbsReserve") (c.args ++ [add (c.rpf "n") (rv "n")])]])
    (by unfold FieldCtx.args; cases c.glob <;> rfl) (by simp) (vs := [.u32 k]) rfl
  generalize hloc : frameOf c o [("n", .scalar .u32)] [.u32 k] [] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have hn : loc.get? "n" = some (.u32 k) := by rw [← hloc]; frame_get hown
  have hl32 : es.length < 2 ^ 32 := by omega
  have hsum : (UInt32.ofNat es.length + k).toNat = es.length + k.toNat := by
    rw [UInt32.toNat_add, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hl32]
    exact Nat.mod_eq_of_lt (by omega)
  have hmxN : (UInt32.ofNat mx).toNat = mx := by have := hr.bound; rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hsumE : evalExpr (m.toStore loc) (add (c.rpf "n") (rv "n")) = .ok (.u32 (UInt32.ofNat es.length + k)) :=
    ev_bin_ok (by decide) (by decide) (ev_pq hpar hr.n) (ev_var hn) rfl
  have hcond : evalExpr (m.toStore loc) (lt (c.rpf "max") (add (c.rpf "n") (rv "n"))) =
      .ok (.bool (decide (UInt32.ofNat mx < UInt32.ofNat es.length + k))) :=
    ev_bin_ok (by decide) (by decide) (ev_pq hpar hr.max) hsumE rfl
  have hargs := args_eval_e (c := c) (m := m) hpar (e := add (c.rpf "n") (rv "n"))
    (v := .u32 (UInt32.ofNat es.length + k)) hsumE
  rcases absReserve_spec hlkA hz hown hr hfresh (UInt32.ofNat es.length + k) (by rw [hsum]; exact hk) d with
    ⟨kt, nm, hc, hgr, hlt⟩ | ⟨m', B', mx', hc, hr', h1, h2, hpw, hfr', h3, h4⟩
  · left
    have hltT : decide (UInt32.ofNat mx < UInt32.ofNat es.length + k) = true := by
      rw [decide_eq_true_eq, UInt32.lt_iff_toNat_lt]; omega
    rw [hltT] at hcond
    obtain ⟨kt', hc'⟩ := callAt_tp hlk hfr rfl (tp_when hcond (by simp only [if_true]; exact tp_call (as := []) hargs hc))
    exact ⟨kt', nm, hc', hgr, by rw [hsum] at hlt; exact hlt⟩
  · right
    obtain ⟨m'', hc', rfl⟩ := callAt_none (P := fun m'' => m'' = m') hlk hfr rfl (by
      refine ex_when hcond ?_
      by_cases hlt : UInt32.ofNat mx < UInt32.ofNat es.length + k
      · simp only [hlt, decide_true, if_true]
        exact ex_call (d := d) hargs hc (ex_nil ⟨rfl, rfl⟩)
      · simp only [hlt, decide_false, Bool.false_eq_true, if_false]
        have hle : (UInt32.ofNat es.length + k).toNat ≤ mx := by rw [UInt32.lt_iff_toNat_lt] at hlt; omega
        exact ex_nil ⟨rfl, (h3 hle).1.symm⟩)
    rw [hsum] at h1 h3
    exact ⟨_, B', mx', hc', hr', h1, h2, hpw, hfr', h3, h4⟩

/-! ## `Alloc` -/

theorem u32_succ {n : Nat} (h : n + 1 < 2 ^ 32) : UInt32.ofNat n + Nat.toUInt32 1 = UInt32.ofNat (n + 1) := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_add, u32_toNat (by omega), u32_toNat h]
  exact Nat.mod_eq_of_lt (by simpa using h)

/-- **`Alloc()`**, `|es| < 2^29`: it traps only when the array is full
(`max ≤ |es|`) and the allocator refuses to grow it; otherwise it appends a
cleared row (`zrow`) at the end and returns it (element `|es|` of the
block), having written only the owner's fields and the old block (any new
block is fresh). With room (`|es| < max`) nothing is allocated and the
block stays (`alloc_room`). -/
theorem alloc_spec {p : Program} (hlk : lookupFun p (c.fn "Alloc") = .ok (allocDef c structs))
    (hlkR : lookupFun p (c.fn "Reserve") = .ok (reserveDef c))
    (hlkA : lookupFun p (c.fn "AbsReserve") = .ok (absReserveDef c structs)) (hz : Tpool.ZOk c structs p)
    {m : Mem} {o : Path} {B : Option Nat} {mx : Nat} {es : List Row}
    (hown : OwnerAt c o) (hr : RepB c structs m o B mx es) (hfresh : m.Fresh) (hlen : es.length < 2 ^ 29) (d : Nat) :
    (∃ kt nm, callAt p (d + 2) m (c.fn "Alloc") (argsV c o) = .error (.trap kt) ∧
      m.al.grant m.ah ⟨.strct c.elem, some nm⟩ = false ∧ mx ≤ es.length) ∨
    ∃ m' B' mx', callAt p (d + 2) m (c.fn "Alloc") (argsV c o) = .ok (m', some (atV B' es.length)) ∧
      RepB c structs m' o B' mx' (es ++ [zrow c structs]) ∧ PWrites (opW c m o) m m' ∧ m'.Fresh ∧ mx ≤ mx' ∧
      (es.length < mx → B' = B ∧ mx' = mx) ∧ (B' = B ∨ ∀ b', B' = some b' → m.next ≤ b') := by
  have hg := hr.glob hown
  have hfr := frame_fnPV (c := c) (m := m) hown hg (op := "Alloc") (ps := []) (r := some c.eT)
    (ls := [u32L "_i", arrL c "_a"])
    (body := [ when (le (c.rpf "max") (c.rpf "n")) [call (c.fn "Reserve") (c.args ++ [u32l 1])]
             , set (lv "_i") (c.rpf "n")
             , set (lv "_a") (c.rpf "elems") ]
             ++ zeroAt structs (at_ "_a" "_i") (.strct c.elem)
             ++ [ set (c.pf "n") (add (rv "_i") (u32l 1))
                , ret (.addr (at_ "_a" "_i")) ])
    (by simp [blk, Stmt.block, when, Stmt.when, stmtMentions, exprMentions, lvalMentions, FieldCtx.rpf, FieldCtx.pf, fx, set, lv])
    (by simp [u32L, arrL, LocalDef.zeroed, ConstInit]) (vs := []) rfl
  rw [List.append_nil] at hfr
  generalize hloc : frameOfV c o [] [] [u32L "_i", arrL c "_a"] = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by rw [← hloc]; simp only [arrL]; frame_get hown
  have h_i : (loc0.get? "_i").isSome := by rw [← hloc]; simp only [arrL]; frame_get hown
  have h_a : (loc0.get? "_a").isSome := by rw [← hloc]; simp only [arrL]; frame_get hown
  have hargs := args_eval_e (c := c) (m := m) hpar (e := u32l 1) (v := .u32 (Nat.toUInt32 1)) rfl
  have hmxN : (UInt32.ofNat mx).toNat = mx := by have := hr.bound; rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hlenN0 : (UInt32.ofNat es.length).toNat = es.length := u32_toNat (by omega)
  have hcondR : evalExpr (m.toStore loc0) (le (c.rpf "max") (c.rpf "n")) =
      .ok (.bool (decide (UInt32.ofNat mx ≤ UInt32.ofNat es.length))) :=
    ev_bin_ok (by decide) (by decide) (ev_pq hpar hr.max) (ev_pq hpar hr.n) rfl
  rcases reserve_spec hlkR hlkA hz hown hr hfresh (Nat.toUInt32 1) (by simp; omega) d with
    ⟨kt, nm, hc, hgr, hlt⟩ | ⟨m1, B1, mx1, hc, hr1, hroom, hmx1, hpw1, hfr1, hsame, hnew⟩
  · left
    have hleT : decide (UInt32.ofNat mx ≤ UInt32.ofNat es.length) = true := by
      rw [decide_eq_true_eq, UInt32.le_iff_toNat_le]; simp at hlt; omega
    rw [hleT] at hcondR
    obtain ⟨kt', hc'⟩ := callAt_tp hlk hfr rfl (tp_when hcondR (by simp only [if_true, List.cons_append]; exact tp_call hargs hc))
    exact ⟨kt', nm, hc', hgr, by simp at hlt; omega⟩
  right
  have hone : (Nat.toUInt32 1).toNat = 1 := rfl
  rw [hone] at hroom hsame
  obtain ⟨b, hB1⟩ : ∃ b, B1 = some b := by
    cases h : B1 with
    | none => have := hr1.none h; omega
    | some b => exact ⟨b, rfl⟩
  obtain ⟨hA1, hroot1⟩ := hr1.arr b hB1
  have hlenN : (UInt32.ofNat es.length).toNat = es.length := u32_toNat (by omega)
  have hlt1 : es.length < mx1 := by omega
  -- after `Reserve`: `_i = n`, `_a = elems`
  have hpw1' := hpw1
  refine Or.intro_left _ ?_ |>.elim (fun h => h) (fun h => h)
  obtain ⟨m', v, hc', rfl, hRep, hpw', hfr'⟩ := callAt_some
    (P := fun m' v => v = .ptr (elemP b es.length) ∧ RepB c structs m' o (some b) mx1 (es ++ [zrow c structs]) ∧
      PWrites (opW c m o) m m' ∧ m'.Fresh) hlk hfr rfl (by
      refine ex_when_res hcondR hargs hc (fun hf => (hsame (by
        rw [decide_eq_false_iff_not, UInt32.le_iff_toNat_le] at hf; omega)).1) ?_
      refine s_var h_i (ev_pq hpar hr1.n) ?_
      have h_a' : ((loc0.set "_i" (.u32 (UInt32.ofNat es.length))).get? "_a").isSome := by
        rw [Env.get?_set_ne _ (by decide)]; exact h_a
      have hpar' : (loc0.set "_i" (.u32 (UInt32.ofNat es.length))).get? "parent" = some (.ptr o) := by
        rw [Env.get?_set_ne _ (by decide)]; exact hpar
      refine s_var h_a' (ev_pq hpar' (rd_elems hr1 hB1)) ?_
      generalize hl : (loc0.set "_i" (.u32 (UInt32.ofNat es.length))).set "_a" (.ptr ⟨.blk b, []⟩) = loc
      have ha : loc.get? "_a" = some (.ptr ⟨.blk b, []⟩) := by
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h_a'; rw [← hl, Env.get?_set_self, hw]; rfl
      have hx : loc.get? "_i" = some (.u32 (UInt32.ofNat es.length)) := by
        rw [← hl, Env.get?_set_ne _ (by decide)]
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h_i; rw [Env.get?_set_self, hw]; rfl
      have hparL : loc.get? "parent" = some (.ptr o) := by rw [← hl, Env.get?_set_ne _ (by decide)]; exact hpar'
      rw [zeroAt_eq]
      refine ex_writesL (D := elemP b es.length)
        (fun M fs h => by rw [← hlenN] at h ⊢; exact resolve_at_chain fs ha hx h)
        _ m1 hz.1 (fun w hw => (hA1 es.length hlt1).2 w hw) (fun w hw σ => zw_eval structs _ _ w hw σ)
        (fun m2 hv hpw hfr2 hnx2 => ?_)
      -- the element's leaves are cleared; now `n = _i + 1` and the address
      have hob : ∀ s, (⟨.blk b, s⟩ : Path).overlaps (fldPath o (nF c)) = false := fun s =>
        overlaps_of_root_ne (by simpa [fldPath] using Ne.symm hroot1)
      have hDo : ∀ f, rdP m2 o f = rdP m1 o f → True := fun _ _ => trivial
      have hkeepO : ∀ f, (rdP m1 o f).isSome → rdP m2 o f = rdP m1 o f := fun f hf =>
        hpw.2 _ (fun w ⟨w', _, e⟩ => e ▸ overlaps_of_root_ne (by simpa [pathApp, elemP, fldPath] using Ne.symm hroot1)) hf
      have hN2 : rdP m2 o (nF c) = some (.u32 (UInt32.ofNat es.length)) := by
        rw [hkeepO _ (rdP_isSome hr1.n), hr1.n]
      have hsucc := u32_succ (n := es.length) (by omega)
      have hx9 := x_set_pq (p := p) (c := cl p (d + 2)) hparL hN2
        (ev_bin_ok (by decide) (by decide) (ev_var hx) rfl rfl :
          evalExpr (m2.toStore loc) (add (rv "_i") (u32l 1)) = .ok (.u32 (UInt32.ofNat es.length + Nat.toUInt32 1)))
      rw [hsucc] at hx9
      generalize hm3 : wrP m2 o (nF c) (.u32 (UInt32.ofNat (es.length + 1))) = m3 at hx9
      refine ex_cons hx9 ?_
      -- reading `m3`
      have hblk3 : ∀ s, readMem m3 ⟨.blk b, s⟩ = readMem m2 ⟨.blk b, s⟩ := fun s => by
        rw [← hm3, readMem_wrP_of (by rw [overlaps_symm]; exact hob s)]
      have hDdisj : ∀ j, j ≠ es.length → ∀ q, ∀ w ∈ Tpool.Zw structs c.elem,
          (pathApp (elemP b es.length) w.1).overlaps (pathApp (elemP b j) q) = false := by
        intro j hj q w _
        simp only [pathApp, elemP, Path.overlaps]
        simp [List.isPrefixOf, hj, Ne.symm hj]
      have hkeepj : ∀ j, j ≠ es.length → ∀ q, (readMem m1 (pathApp (elemP b j) q)).isSome →
          readMem m2 (pathApp (elemP b j) q) = readMem m1 (pathApp (elemP b j) q) := fun j hj q hq =>
        hpw.2 _ (fun r ⟨w, hw, e⟩ => e ▸ hDdisj j hj q w hw) hq
      have hel3 : (readMem m3 (elemP b es.length)).isSome := by
        have : elemP b es.length = ⟨.blk b, [.idx es.length]⟩ := rfl
        rw [this, hblk3, ← this]
        by_cases hZ : Tpool.Zw structs c.elem = []
        · have e := hpw.2 (elemP b es.length) (fun r ⟨w, hw, _⟩ => by rw [hZ] at hw; cases hw)
            (hA1 es.length hlt1).1
          rw [e]; exact (hA1 es.length hlt1).1
        · obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hZ
          have hl : (readMem m2 (pathApp (elemP b es.length) w.1)).isSome := by rw [hv w hw]; rfl
          have : pathApp (elemP b es.length) w.1 = ⟨.blk b, [.idx es.length] ++ w.1⟩ := rfl
          rw [this] at hl
          exact readMem_prefix hl
      have hx3 : loc.get? "_i" = some (.u32 (UInt32.ofNat es.length)) := hx
      have hev : evalExpr (m3.toStore loc) (.addr (at_ "_a" "_i")) = .ok (.ptr (elemP b es.length)) := by
        have := ev_addr_at ha hx3 (by rw [hlenN]; exact hel3); rwa [hlenN] at this
      refine ex_ret (x_ret_some hev) ?_
      simp only [Mem.toStore_toMem]
      refine ⟨_, rfl, rfl, ?_, ?_, ?_⟩
      · -- the representation
        have hf3 : ∀ f, f ≠ nF c → (rdP m1 o f).isSome → rdP m3 o f = rdP m1 o f := fun f hf hs => by
          rw [← hm3, rdP_wrP_fld _ _ hf, hkeepO f hs]
        refine ⟨?_, ?_, ?_, (by simp; omega), hr1.bound, (fun h => nomatch h), fun b' hb' => ?_, fun b' hb' i hi => ?_⟩
        · rw [← hm3]; simpa using rdP_wrP_self (by rw [hN2]; rfl) _
        · rw [hf3 _ (Ne.symm (nF_ne_mF c)) (rdP_isSome hr1.max)]; exact hr1.max
        · rw [hf3 _ (Ne.symm (nF_ne_eF c)) (rdP_isSome hr1.elems), hr1.elems, hB1]
        · cases hb'
          refine ⟨fun j hj => ⟨?_, fun w hw => ?_⟩, hroot1⟩
          · by_cases e : j = es.length
            · subst e; exact hel3
            · have : elemP b j = ⟨.blk b, [.idx j]⟩ := rfl
              rw [this, hblk3, ← this]
              have h0 := (hA1 j hj).1
              have e2 := hkeepj j e [] (by simpa [pathApp_nil] using h0)
              rw [pathApp_nil] at e2
              rw [e2]; exact h0
          · have : pathApp (elemP b j) w.1 = ⟨.blk b, [.idx j] ++ w.1⟩ := rfl
            rw [this, hblk3, ← this]
            by_cases e : j = es.length
            · subst e; rw [hv w hw]; rfl
            · rw [hkeepj j e _ ((hA1 j hj).2 w hw)]; exact (hA1 j hj).2 w hw
        · cases hb'
          simp only [List.length_append, List.length_singleton] at hi
          by_cases e : i = es.length
          · subst e
            simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton, leaves,
              zrow]
            refine List.map_congr_left (fun w hw => ?_)
            have : pathApp (elemP b es.length) w.1 = ⟨.blk b, [.idx es.length] ++ w.1⟩ := rfl
            rw [this, hblk3, ← this, hv w hw]
          · have hi' : i < es.length := by omega
            rw [List.getElem_append_left hi', ← hr1.rows b hB1 i hi']
            simp only [leaves]
            refine List.map_congr_left (fun w hw => ?_)
            have : pathApp (elemP b i) w.1 = ⟨.blk b, [.idx i] ++ w.1⟩ := rfl
            rw [this, hblk3, ← this]
            exact hkeepj i e _ ((hA1 i (by omega)).2 w hw)
      · -- the footprint
        have hm2 : PWrites (opW c m o) m m2 := by
          refine ⟨by rw [hnx2]; exact hpw1.1, fun r hr' hs => ?_⟩
          have e1 := hpw1.2 r hr' hs
          have hrb : r.root ≠ .blk b := by
            rcases hnew with e | hfreshB
            · rw [e] at hB1
              have := hr' _ (Or.inr (Or.inr (Or.inr ⟨b, by rw [hr.elems, hB1]; rfl, rfl⟩)))
              intro e'; simp [Path.overlaps, e'] at this
            · intro e'
              have hlt := Tpool.root_ne_next hfresh hs
              have hb := hfreshB b hB1
              obtain ⟨rr, st⟩ := r
              simp only at e'; subst e'
              have := hfresh.lt (x := b) (by
                have h0 := readMem_prefix (s := []) (t := st) (r := .blk b) (by simpa using hs)
                rwa [readMem_blk_root] at h0)
              omega
          rw [hpw.2 r (fun w ⟨w', _, e⟩ => e ▸ overlaps_of_root_ne (by simpa [pathApp, elemP] using Ne.symm hrb))
            (by rw [e1]; exact hs), e1]
        rw [← hm3]; exact hm2.wrP (Or.inr (Or.inl rfl)) _
      · rw [← hm3, wrP_eq_wrAt]; exact wrAt_fresh (hfr2 hfr1) _ _)
  refine ⟨m', some b, mx1, hc', hRep, hpw', hfr', hmx1, fun h => ?_, by rw [← hB1]; exact hnew⟩
  obtain ⟨-, e1, e2⟩ := hsame (by omega)
  exact ⟨by rw [← e1, hB1], e2⟩

/-- **`Alloc()` with room cannot trap**: when `|es| < max` (as after a
`Reserve`), it appends without allocating, and the block stays. -/
theorem alloc_room {p : Program} (hlk : lookupFun p (c.fn "Alloc") = .ok (allocDef c structs))
    (hlkR : lookupFun p (c.fn "Reserve") = .ok (reserveDef c))
    (hlkA : lookupFun p (c.fn "AbsReserve") = .ok (absReserveDef c structs)) (hz : Tpool.ZOk c structs p)
    {m : Mem} {o : Path} {B : Option Nat} {mx : Nat} {es : List Row}
    (hown : OwnerAt c o) (hr : RepB c structs m o B mx es) (hfresh : m.Fresh) (hlen : es.length < 2 ^ 29)
    (hroom : es.length < mx) (d : Nat) :
    ∃ m', callAt p (d + 2) m (c.fn "Alloc") (argsV c o) = .ok (m', some (atV B es.length)) ∧
      RepB c structs m' o B mx (es ++ [zrow c structs]) ∧ PWrites (opW c m o) m m' ∧ m'.Fresh := by
  rcases alloc_spec hlk hlkR hlkA hz hown hr hfresh hlen d with ⟨_, _, _, _, h⟩ | ⟨m', B', mx', hc, hr', hpw, hf, -, h, -⟩
  · omega
  · obtain ⟨rfl, rfl⟩ := h hroom
    exact ⟨m', hc, hr', hpw, hf⟩

/-! ## `Release` -/

/-- **`Release()`**: frees the backing block if allocated (`max > 0`) and resets
`elems = NULL`, `n = 0`, `max = 0`. When `max = 0` (`B = none`), it is a no-op.
Preserves `m.al`, `m.next`, and `m.Fresh`; records `.free ob` on `m.ah` iff `B = some ob`. -/
theorem release_spec {p : Program} (hlk : lookupFun p (c.fn "Release") = .ok (releaseDef c))
    {m : Mem} {o : Path} {B : Option Nat} {mx : Nat} {es : List Row}
    (hown : OwnerAt c o) (hr : RepB c structs m o B mx es) (hfresh : m.Fresh)
    (hpos : ∀ ob, B = some ob → 0 < mx) (d : Nat) :
    ∃ m', callAt p d m (c.fn "Release") (argsV c o) = .ok (m', none) ∧
      RepB c structs m' o none 0 [] ∧
      PWrites (opW c m o) m m' ∧ m'.Fresh ∧
      m'.al = m.al ∧ m'.next = m.next ∧
      m'.ah = B.elim m.ah (fun ob => .free ob :: m.ah) := by
  have hg := hr.glob hown
  let relLs : List LocalDef := [u32L "_old", arrL c "_ob"]
  let relSS : List Stmt :=
    [ set (lv "_old") (c.rpf "max")
    , when (lt (u32l 0) (rv "_old"))
      [ set (lv "_ob") (c.rpf "elems")
      , .free "_ob" (arrTy c)
      , set (c.pf "elems") (.null (arrTy c))
      , set (c.pf "n") (u32l 0)
      , set (c.pf "max") (u32l 0) ] ]
  have hfr := frame_fnPV (c := c) (m := m) hown hg (op := "Release") (ps := []) (r := none)
    (ls := relLs) (body := relSS) rfl (by
      intro ld hld
      simp only [relLs, List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := []) rfl
  generalize hloc : frameOfV c o [] [] relLs = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by rw [← hloc]; simp only [relLs, arrL]; frame_get hown
  have hold0 : (loc0.get? "_old").isSome := by rw [← hloc]; simp only [relLs, arrL]; frame_get hown
  have hob0 : (loc0.get? "_ob").isSome := by rw [← hloc]; simp only [relLs, arrL]; frame_get hown
  have hmxN : (UInt32.ofNat mx).toNat = mx := u32_toNat (by have := hr.bound; omega)
  obtain ⟨w0, hw0⟩ := Option.isSome_iff_exists.mp hold0
  have hx1 := x_set_var (p := p) (c := cl p d) hw0 (ev_pq hpar hr.max)
  generalize hl1 : loc0.set "_old" (.u32 (UInt32.ofNat mx)) = loc1 at hx1
  have h1par : loc1.get? "parent" = some (.ptr o) := by rw [← hl1, Env.get?_set_ne _ (by decide)]; exact hpar
  have h1old : loc1.get? "_old" = some (.u32 (UInt32.ofNat mx)) := by rw [← hl1, Env.get?_set_self, hw0]; rfl
  have h1ob : (loc1.get? "_ob").isSome := by rw [← hl1, Env.get?_set_ne _ (by decide)]; exact hob0
  have h0lt : evalExpr (m.toStore loc1) (lt (u32l 0) (rv "_old")) = .ok (.bool (decide (0 < mx))) := by
    refine (ev_bin_ok (by decide) (by decide) rfl (ev_var h1old) rfl).trans ?_
    simp [UInt32.lt_iff_toNat_lt, hmxN]
  rcases Option.eq_none_or_eq_some B with hB | ⟨ob, hB⟩
  · have hmx0 : mx = 0 := hr.none hB
    have hes0 : es = [] := by
      cases es with
      | nil => rfl
      | cons _ _ => have := hr.le; simp [hmx0] at this
    subst hmx0; subst hes0
    obtain ⟨m', hc, hm'⟩ := callAt_none (P := fun m' => m' = m) hlk hfr rfl (by
      refine ex_cons hx1 (ex_when h0lt ?_)
      simp only [Nat.lt_irrefl, decide_false, Bool.false_eq_true, if_false, List.nil_append]
      exact ex_nil ⟨rfl, rfl⟩)
    rw [hm', List.append_nil] at hc
    rw [hB]
    exact ⟨m, hc, by simpa [hB] using hr, PWrites.refl _ _, hfresh, rfl, rfl, rfl⟩
  · have hmxPos : 0 < mx := hpos ob hB
    obtain ⟨wob, hwob⟩ := Option.isSome_iff_exists.mp h1ob
    have hx2 := x_set_var (p := p) (c := cl p d) hwob (ev_pq h1par (rd_elems hr hB))
    generalize hl2 : loc1.set "_ob" (.ptr ⟨.blk ob, []⟩) = loc2 at hx2
    have h2par : loc2.get? "parent" = some (.ptr o) := by rw [← hl2, Env.get?_set_ne _ (by decide)]; exact h1par
    have h2ob : loc2.get? "_ob" = some (.ptr ⟨.blk ob, []⟩) := by rw [← hl2, Env.get?_set_self, hwob]; rfl
    have hblk : ∃ wb, m.hp.get? ob = some wb := by
      have hrd0 := ((hr.arr ob hB).1 0 hmxPos).1
      have hroot0 := readMem_prefix (s := []) (t := [.idx 0]) (r := .blk ob) (by simpa [elemP] using hrd0)
      rw [readMem_blk_root] at hroot0
      exact Option.isSome_iff_exists.mp hroot0
    obtain ⟨wb, hwb⟩ := hblk
    have hoNe : o.root ≠ .blk ob := (hr.arr ob hB).2
    have hfreeRd : ∀ f, rdP (freeM m ob) o f = rdP m o f := fun f =>
      readMem_free_ne (by simpa [fldPath] using hoNe)
    let m1 := freeM m ob
    let m2 := wrP m1 o (eF c) .null
    let m3 := wrP m2 o (nF c) (.u32 (UInt32.ofNat 0))
    let m4 := wrP m3 o (mF c) (.u32 (UInt32.ofNat 0))
    have h1e : rdP m1 o (eF c) = some (.ptr ⟨.blk ob, []⟩) := by rw [hfreeRd]; exact rd_elems hr hB
    have h1n : rdP m1 o (nF c) = some (.u32 (UInt32.ofNat es.length)) := by rw [hfreeRd]; exact hr.n
    have h1m : rdP m1 o (mF c) = some (.u32 (UInt32.ofNat mx)) := by rw [hfreeRd]; exact hr.max
    have h2n : rdP m2 o (nF c) = some (.u32 (UInt32.ofNat es.length)) := by
      rw [rdP_wrP_fld _ _ (nF_ne_eF c)]; exact h1n
    have h2m : rdP m2 o (mF c) = some (.u32 (UInt32.ofNat mx)) := by
      rw [rdP_wrP_fld _ _ (mF_ne_eF c)]; exact h1m
    have h3m : rdP m3 o (mF c) = some (.u32 (UInt32.ofNat mx)) := by
      rw [rdP_wrP_fld _ _ (nF_ne_mF c).symm]; exact h2m
    have hm4_rep : RepB c structs m4 o none 0 [] := by
      refine ⟨?_, ?_, ?_, Nat.le_refl _, by decide, (fun _ => rfl),
        (fun _ h => by cases h), (fun _ h => by cases h)⟩
      · show rdP m4 o (nF c) = some (.u32 (UInt32.ofNat 0))
        rw [rdP_wrP_fld _ _ (nF_ne_mF c)]
        exact rdP_wrP_self (by rw [h2n]; rfl) _
      · exact rdP_wrP_self (by rw [h3m]; rfl) _
      · show rdP m4 o (eF c) = some .null
        rw [rdP_wrP_fld _ _ (mF_ne_eF c).symm, rdP_wrP_fld _ _ (nF_ne_eF c).symm]
        exact rdP_wrP_self (by rw [h1e]; rfl) _
    have hm1_pw : PWrites (opW c m o) m m1 := by
      refine ⟨Nat.le_refl _, fun r hr' _ => ?_⟩
      have hro : r.root ≠ .blk ob := by
        have := hr' _ (Or.inr (Or.inr (Or.inr ⟨ob, by rw [hr.elems, hB]; rfl, rfl⟩)))
        intro e; simp [Path.overlaps, e] at this
      exact readMem_free_ne hro
    have hm4_pw : PWrites (opW c m o) m m4 :=
      ((hm1_pw.wrP (Or.inl rfl) _).wrP (Or.inr (Or.inl rfl)) _).wrP (Or.inr (Or.inr (Or.inl rfl))) _
    have hm4_fresh : m4.Fresh := by
      have h1f : m1.Fresh := free_fresh hfresh ob
      have h2f : m2.Fresh := by rw [show m2 = wrAt m1 (fldPath o (eF c)) .null from wrP_eq_wrAt ..]; exact wrAt_fresh h1f _ _
      have h3f : m3.Fresh := by rw [show m3 = wrAt m2 (fldPath o (nF c)) (.u32 (UInt32.ofNat 0)) from wrP_eq_wrAt ..]; exact wrAt_fresh h2f _ _
      rw [show m4 = wrAt m3 (fldPath o (mF c)) (.u32 (UInt32.ofNat 0)) from wrP_eq_wrAt ..]
      exact wrAt_fresh h3f _ _
    have hwr_meta : ∀ (M : Mem) (f : Ident) (v : Value),
        (wrP M o f v).al = M.al ∧ (wrP M o f v).next = M.next ∧ (wrP M o f v).ah = M.ah := by
      intro M f v
      rw [wrP_eq_wrAt]
      unfold wrAt
      cases h : Store.writePath (M.toStore []) (fldPath o f) v with
      | none => exact ⟨rfl, rfl, rfl⟩
      | some σ' =>
        simp only [Store.writePath] at h
        cases hr0 : (M.toStore []).rootVal (fldPath o f).root with
        | none => rw [hr0] at h; cases h
        | some rv =>
          rw [hr0] at h; dsimp only at h
          cases hs0 : rv.setPath (fldPath o f).steps v with
          | none => rw [hs0] at h; cases h
          | some nv =>
            rw [hs0] at h; dsimp only at h
            cases h
            cases (fldPath o f).root <;> exact ⟨rfl, rfl, rfl⟩
    have hm4_al : m4.al = m.al := (hwr_meta m3 ..).1.trans ((hwr_meta m2 ..).1.trans (hwr_meta m1 ..).1)
    have hm4_nx : m4.next = m.next := (hwr_meta m3 ..).2.1.trans ((hwr_meta m2 ..).2.1.trans (hwr_meta m1 ..).2.1)
    have hm4_ah : m4.ah = .free ob :: m.ah := (hwr_meta m3 ..).2.2.trans ((hwr_meta m2 ..).2.2.trans (hwr_meta m1 ..).2.2)
    obtain ⟨m', hc, hm'⟩ := callAt_none (P := fun m' => m' = m4) hlk hfr rfl (by
      refine ex_cons hx1 (ex_when h0lt ?_)
      simp only [hmxPos, decide_true, if_true, List.cons_append, List.nil_append]
      refine ex_cons hx2 (ex_cons (x_free h2ob hwb) ?_)
      change Ex p _ _ (m1.toStore loc2) _
      refine ex_cons (x_set_pq h2par h1e rfl) ?_
      change Ex p _ _ (m2.toStore loc2) _
      refine ex_cons (x_set_pq h2par h2n rfl) ?_
      change Ex p _ _ (m3.toStore loc2) _
      refine ex_cons (x_set_pq h2par h3m rfl) ?_
      exact ex_nil ⟨rfl, rfl⟩)
    rw [hm', List.append_nil] at hc
    rw [hB]
    exact ⟨m4, hc, hm4_rep, hm4_pw, hm4_fresh, hm4_al, hm4_nx, hm4_ah⟩

end Amcc.Gen.Tary
