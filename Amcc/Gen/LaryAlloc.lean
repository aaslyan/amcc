import Amcc.Gen.LaryRemove

/-!
# `Lary`: `AllocMem`, `AllocMaybe`, `Alloc`

`AllocMem` appends a row: when the new row's level is allocated, it writes
only `n`; when it is not (`lev |es| = |Ls|`), it first asks the allocator for
`2^k` elements and stores the block in `lary[k]` (`RepL.addLevel`: the same
rows over one more level), or returns `NULL` when refused. The earlier
levels never move: `Ls` is a prefix of the new levels, so every row keeps its
address (`atL`). `AllocMaybe` clears the new row (`zrow`); `Alloc` is
`Tpool.allocDef`, trapping on `NULL` (`Tpool.alloc_ok`, `Tpool.alloc_trap`).
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.Lary

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.Tary (Row leaves zrow Arr elemP)
open Amcc.Gen.ThashC (allocM allocM_fresh readMem_alloc_ne)

variable (c) in
/-- What `AllocMem` writes: the owner's `n` and its level pointers. -/
def opW (o : Path) : Path → Prop := fun w => w = fldPath o (nF c) ∨ ∃ k, w = lvP c o k

variable {c : FieldCtx} {structs : List StructDef}

theorem RepL.owner_ne_next {m : Mem} {o : Path} {Ls : List Nat} {es : List Row}
    (hr : RepL c structs m o Ls es) (hf : m.Fresh) : o.root ≠ .blk m.next := by
  have h : (readMem m (fldPath o (nF c))).isSome := by have := hr.n; simp only [rdP] at this; simp [this]
  exact Tpool.root_ne_next (P := fldPath o (nF c)) hf h

theorem RepL.lvl_ne_next {m : Mem} {o : Path} {Ls : List Nat} {es : List Row}
    (hr : RepL c structs m o Ls es) (hf : m.Fresh) {k : Nat} (hk : k < Ls.length) : Ls[k] ≠ m.next := by
  intro e
  have h := hr.elem_rd hk (Nat.two_pow_pos k)
  have := Tpool.root_ne_next hf h
  simp [elemP, e] at this

theorem lvV_append (Ls : List Nat) (b : Nat) {k : Nat} (hk : k ≠ Ls.length) : lvV (Ls ++ [b]) k = lvV Ls k := by
  unfold lvV
  rcases Nat.lt_or_ge k Ls.length with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right h, List.getElem?_eq_none_iff.mpr (by omega : Ls.length ≤ k)]
    rw [List.getElem?_eq_none_iff.mpr (by simp; omega)]

/-- **One more level**: a granted block of `2^k` zeros at the counter, stored
in `lary[k]` for `k = |Ls| ≤ 30`, is level `k`; the rows stay. -/
theorem RepL.addLevel {p : Program} (hz : Tpool.ZOk c structs p) {m : Mem} {o : Path} {Ls : List Nat}
    {es : List Row} (hr : RepL c structs m o Ls es) (hf : m.Fresh) (hk : Ls.length ≤ 30) {z : Value}
    (hz0 : zeroOfTy (zeroTable p.structs) (.strct c.elem) = some z) (r : AllocReq) :
    RepL c structs (wrAt (allocM m (Value.arrOf (2 ^ Ls.length) z) r) (lvP c o Ls.length) (.ptr ⟨.blk m.next, []⟩))
      o (Ls ++ [m.next]) es := by
  obtain ⟨z', hz', hzw⟩ := hz.zero
  rw [hz0] at hz'; cases hz'
  have hown := hr.owner_ne_next hf
  generalize hM1 : allocM m (Value.arrOf (2 ^ Ls.length) z) r = M1
  have hk1 : ∀ P, (readMem m P).isSome → readMem M1 P = readMem m P := fun P h => by
    rw [← hM1]; exact readMem_alloc_ne (Tpool.root_ne_next hf h)
  -- reading a block path: the level-pointer write does not reach it
  have hblk : ∀ b s, o.root ≠ .blk b →
      readMem (wrAt M1 (lvP c o Ls.length) (.ptr ⟨.blk m.next, []⟩)) ⟨.blk b, s⟩ = readMem M1 ⟨.blk b, s⟩ :=
    fun b s h => readMem_wrAt_of (overlaps_of_root_ne (by simpa [Inlary.elemP] using h))
  have hlv0 := hr.lvls Ls.length (by simp [nLevels]; omega)
  refine ⟨?_, hr.bound, by simp; omega, fun k hk' => ?_, fun i hi => by have := hr.cover i hi; simp; omega,
    fun k hk' => ?_, ?_, fun i hi b hb => ?_⟩
  · simp only [rdP]
    rw [readMem_wrAt_of (lvP_nF_disj o _), hk1 _ (by have := hr.n; simp only [rdP] at this; simp [this])]
    exact hr.n
  · by_cases e : k = Ls.length
    · subst e
      rw [readMem_wrAt_self (by rw [hk1 _ (by rw [hlv0]; rfl), hlv0]; rfl)]
      simp [lvV]
    · have hd := Inlary.elem_disj (o := o) (f := lF c) (Ne.symm e) [] []
      simp only [pathApp_nil] at hd
      rw [readMem_wrAt_of hd, hk1 _ (by rw [hr.lvls k hk']; rfl),
        hr.lvls k hk', lvV_append Ls _ e]
  · rcases Nat.lt_or_ge k Ls.length with hlt | hge
    · rw [List.getElem_append_left hlt]
      obtain ⟨hA, hroot⟩ := hr.arr k hlt
      refine ⟨fun j hj => ⟨?_, fun w hw => ?_⟩, hroot⟩
      · have h0 := (hA j hj).1
        simp only [elemP] at h0 ⊢; rw [hblk _ _ hroot, hk1 _ h0]; exact h0
      · have h0 := (hA j hj).2 w hw
        have e : pathApp (elemP Ls[k] j) w.1 = ⟨.blk Ls[k], [.idx j] ++ w.1⟩ := rfl
        rw [e] at h0 ⊢; rw [hblk _ _ hroot, hk1 _ h0]; exact h0
    · have e : k = Ls.length := by simp at hk'; omega
      subst e
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_singleton]
      refine ⟨fun j hj => ⟨?_, fun w hw => ?_⟩, hown⟩
      · simp only [elemP]; rw [hblk _ _ hown]
        have := Tary.readMem_newArr (m := m) (z := z) (r := r) hj []
        simp only [pathApp_nil] at this; rw [← hM1]; simp only [elemP] at this; rw [this]; simp [Value.getPath]
      · have e : pathApp (elemP m.next j) w.1 = ⟨.blk m.next, [.idx j] ++ w.1⟩ := rfl
        rw [e, hblk _ _ hown, ← e, ← hM1, Tary.readMem_newArr hj, hzw w hw]; rfl
  · refine List.nodup_append.mpr ⟨hr.nodup, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun a ha b hb => ?_⟩
    simp at hb; subst hb
    obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem ha
    exact hr.lvl_ne_next hf hk'
  · have hc := hr.cover i hi
    rw [List.getElem?_append_left hc] at hb
    rw [← hr.rows i hi b hb]
    have hbe : b = Ls[lev i] := by rw [List.getElem?_eq_getElem hc] at hb; exact (Option.some.inj hb).symm
    subst hbe
    simp only [leaves]
    refine List.map_congr_left (fun w hw => ?_)
    have e : pathApp (elemP Ls[lev i] (off i)) w.1 = ⟨.blk Ls[lev i], [.idx (off i)] ++ w.1⟩ := rfl
    have h0 := ((hr.arr _ hc).1 _ (off_lt i)).2 w hw
    rw [e] at h0 ⊢; rw [hblk _ _ (hr.arr _ hc).2, hk1 _ h0]

/-- **One more row** on an allocated level: `n` written, the slot's row is
whatever it holds. -/
theorem RepL.push {m : Mem} {o : Path} {Ls : List Nat} {es : List Row}
    (hr : RepL c structs m o Ls es) (hn : es.length < maxRows) (hk : lev es.length < Ls.length) :
    RepL c structs (wrP m o (nF c) (.u32 (UInt32.ofNat (es.length + 1)))) o Ls
      (es ++ [leaves c structs m (elemP Ls[lev es.length] (off es.length))]) := by
  have hb : ∀ k (h : k < Ls.length) s, readMem (wrP m o (nF c) (.u32 (UInt32.ofNat (es.length + 1))))
      ⟨.blk Ls[k], s⟩ = readMem m ⟨.blk Ls[k], s⟩ := fun k h s =>
    readMem_wrP_of (by rw [overlaps_symm]; exact blk_owner_disj (hr.arr k h).2 s _)
  refine ⟨by simpa using rdP_wrP_self (by rw [hr.n]; rfl) _, by simp; omega, hr.nl,
    fun k hk' => ?_, fun i hi => ?_, fun k h => ?_, hr.nodup, fun i hi b hb' => ?_⟩
  · rw [readMem_wrP_of (by rw [overlaps_symm]; exact lvP_nF_disj o k)]; exact hr.lvls k hk'
  · simp at hi
    rcases Nat.lt_or_ge i es.length with h | h
    · exact hr.cover i h
    · rw [show i = es.length by omega]; exact hk
  · obtain ⟨hA, hroot⟩ := hr.arr k h
    refine ⟨fun j hj => ⟨?_, fun w hw => ?_⟩, hroot⟩
    · have := (hA j hj).1; simp only [elemP] at this ⊢; rw [hb k h]; exact this
    · have := (hA j hj).2 w hw
      have e : pathApp (elemP Ls[k] j) w.1 = ⟨.blk Ls[k], [.idx j] ++ w.1⟩ := rfl
      rw [e] at this ⊢; rw [hb k h]; exact this
  · simp only [List.length_append, List.length_singleton] at hi
    have hc : lev i < Ls.length := by
      rcases Nat.lt_or_ge i es.length with h | h
      · exact hr.cover i h
      · rw [show i = es.length by omega]; exact hk
    have hbe : b = Ls[lev i] := by rw [List.getElem?_eq_getElem hc] at hb'; exact (Option.some.inj hb').symm
    subst hbe
    have hL : leaves c structs (wrP m o (nF c) (.u32 (UInt32.ofNat (es.length + 1)))) (elemP Ls[lev i] (off i)) =
        leaves c structs m (elemP Ls[lev i] (off i)) := by
      simp only [leaves]
      refine List.map_congr_left (fun w _ => ?_)
      have e : pathApp (elemP Ls[lev i] (off i)) w.1 = ⟨.blk Ls[lev i], [.idx (off i)] ++ w.1⟩ := rfl
      rw [e, hb _ hc]
    rw [hL]
    rcases Nat.lt_or_ge i es.length with h | h
    · rw [List.getElem_append_left h]; exact hr.rows i h _ (List.getElem?_eq_getElem hc)
    · have e : i = es.length := by omega
      subst e
      simp

theorem leaves_wrN {m : Mem} {o : Path} {b j : Nat} (h : o.root ≠ .blk b) (w : Value) :
    leaves c structs (wrP m o (nF c) w) (elemP b j) = leaves c structs m (elemP b j) := by
  simp only [leaves]
  refine List.map_congr_left (fun x _ => ?_)
  have e : pathApp (elemP b j) x.1 = ⟨.blk b, [.idx j] ++ x.1⟩ := rfl
  rw [e]; exact readMem_wrP_of (by rw [overlaps_symm]; exact blk_owner_disj h _ _)

/-- The level of the next row is allocated, or is the next to allocate. -/
theorem RepL.lev_next {m : Mem} {o : Path} {Ls : List Nat} {es : List Row}
    (hr : RepL c structs m o Ls es) : lev es.length ≤ Ls.length := by
  rcases Nat.eq_zero_or_pos es.length with h | h
  · rw [h, lev_eq (t := 0) (by decide) (by decide)]; omega
  · have h1 := hr.cover (es.length - 1) (by omega)
    have h2 := lev_succ_le (es.length - 1)
    rw [show es.length - 1 + 1 = es.length by omega] at h2
    omega

/-- `AllocMem`'s last two statements: `n = _i + 1`, return the slot. -/
theorem ex_allocTail {prog : Program} {cc : Cl} {m : Mem} {loc : Env} {o : Path} {Ls : List Nat}
    {es : List Row} (hr : RepL c structs m o Ls es) (hn : es.length < maxRows) (hk : lev es.length < Ls.length)
    (hpar : loc.get? "parent" = some (.ptr o)) (hi : loc.get? "_i" = some (.u32 (UInt32.ofNat es.length)))
    (ha : loc.get? "_a" = some (.ptr ⟨.blk Ls[lev es.length], []⟩))
    (hj : loc.get? "_j" = some (.u32 (UInt32.ofNat (off es.length)))) :
    Ex prog cc [set (c.pf "n") (add (rv "_i") (u32l 1)), ret (.addr (Tary.at_ "_a" "_j"))] (m.toStore loc)
      (fun σ out => ∃ v, outV out = some v ∧ v = .ptr (elemP Ls[lev es.length] (off es.length)) ∧
        σ.toMem = wrP m o (nF c) (.u32 (UInt32.ofNat (es.length + 1)))) := by
  have hmx : es.length + 1 < 2 ^ 32 := by simp [maxRows] at hn; omega
  have hadd : evalExpr (m.toStore loc) (add (rv "_i") (u32l 1)) = .ok (.u32 (UInt32.ofNat (es.length + 1))) := by
    refine (ev_bin_ok (by decide) (by decide) (ev_var hi) rfl rfl).trans ?_
    rw [show Nat.toUInt32 1 = UInt32.ofNat 1 from rfl, u32_add hmx]
  refine ex_cons (x_set_pq hpar hr.n hadd) ?_
  have hroot := (hr.arr _ hk).2
  have hoff : (UInt32.ofNat (off es.length)).toNat = off es.length := Tary.u32_toNat (by
    have := off_lt es.length; have : 2 ^ lev es.length ≤ 2 ^ 30 := pow_le_iff.2 (lev_le hn); omega)
  have hrd : (readMem (wrP m o (nF c) (.u32 (UInt32.ofNat (es.length + 1))))
      (elemP Ls[lev es.length] (UInt32.ofNat (off es.length)).toNat)).isSome := by
    rw [hoff]; simp only [elemP]
    rw [readMem_wrP_of (by rw [overlaps_symm]; exact blk_owner_disj hroot _ _)]
    exact hr.elem_rd hk (off_lt _)
  have hev := Tary.ev_addr_at ha hj hrd
  rw [hoff] at hev
  exact ex_ret (x_ret_some hev) ⟨_, rfl, rfl, rfl⟩

/-- What `AllocMem` returns, at `m'`: `NULL` with the rows as they were (full,
or the new level refused), or the new slot `q` with the rows `es` and the
slot's own, the levels `Ls` or `Ls` and one new block. -/
def AllocPost (c : FieldCtx) (structs : List StructDef) (m : Mem) (o : Path) (Ls : List Nat) (es : List Row)
    (m' : Mem) (v : Value) : Prop :=
  (v = .null ∧ RepL c structs m' o Ls es ∧ PWrites (opW c o) m m' ∧ m'.Fresh ∧
    (es.length < maxRows → Ls.length ≤ lev es.length ∧ ∃ r, m.al.grant m.ah r = false)) ∨
  (∃ Ls' q, v = .ptr q ∧ atL Ls' es.length = .ptr q ∧ RepL c structs m' o Ls' (es ++ [leaves c structs m' q]) ∧
    PWrites (opW c o) m m' ∧ m'.Fresh ∧ (Ls' = Ls ∨ Ls' = Ls ++ [m.next]))

theorem allocMem_body : (allocMemDef c).body = Stmt.block
    ([ set (lv "_i") (c.rpf "n"), when (le (u32l maxRows) (rv "_i")) [ret c.enul] ]
     ++ levSS (rv "_i") ++
     [ set (lv "_a") (.rd (lvl c))
     , when (eq (rv "_a") (.null (arrTy c)))
       [ .alloc "_a" (arrTy c) (some (.var "_s"))
       , when (eq (rv "_a") (.null (arrTy c))) [ret c.enul]
       , set (lvl c) (rv "_a") ]
     , set (c.pf "n") (add (rv "_i") (u32l 1))
     , ret (.addr (Tary.at_ "_a" "_j")) ]) := rfl

/-- **`AllocMem()`** (`AllocPost`): it returns `NULL` only when the array
holds `2^31 - 1` rows or the new row's level had to be allocated and the
allocator refused; otherwise the new row's slot, every earlier row where it
was. -/
theorem allocMem_spec {p : Program} (hlk : lookupFun p (c.fn "AllocMem") = .ok (allocMemDef c))
    (hz : Tpool.ZOk c structs p) {m : Mem} {o : Path} {Ls : List Nat} {es : List Row}
    (hown : OwnerAt c o) (hr : RepL c structs m o Ls es) (hf : m.Fresh) (d : Nat) :
    ∃ m' v, callAt p d m (c.fn "AllocMem") (argsV c o) = .ok (m', some v) ∧
      AllocPost c structs m o Ls es m' v := by
  obtain ⟨z, hz0, -⟩ := hz.zero
  have hfr := frame_fnPV (ps := []) (vs := []) (ls := u32L "_i" :: levLs c) (op := "AllocMem") (r := some c.eT)
    (body := [ set (lv "_i") (c.rpf "n"), when (le (u32l maxRows) (rv "_i")) [ret c.enul] ]
     ++ levSS (rv "_i") ++
     [ set (lv "_a") (.rd (lvl c))
     , when (eq (rv "_a") (.null (arrTy c)))
       [ .alloc "_a" (arrTy c) (some (.var "_s"))
       , when (eq (rv "_a") (.null (arrTy c))) [ret c.enul]
       , set (lvl c) (rv "_a") ]
     , set (c.pf "n") (add (rv "_i") (u32l 1))
     , ret (.addr (Tary.at_ "_a" "_j")) ])
    hown (hr.glob hown) rfl (by
      intro ld hld
      rcases List.mem_cons.mp hld with rfl | h
      · exact Or.inl ⟨_, rfl⟩
      · exact levLs_const ld h) rfl
  rw [List.append_nil] at hfr
  generalize hloc : frameOfV c o [] [] (u32L "_i" :: levLs c) = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; simp only [levLs, Tary.arrL]; frame_get hown
  have h_i : (loc.get? "_i").isSome := by rw [← hloc]; simp only [levLs, Tary.arrL]; frame_get hown
  have h_j : (loc.get? "_j").isSome := by rw [← hloc]; simp only [levLs, Tary.arrL]; frame_get hown
  have h_s : (loc.get? "_s").isSome := by rw [← hloc]; simp only [levLs, Tary.arrL]; frame_get hown
  have h_k : (loc.get? "_k").isSome := by rw [← hloc]; simp only [levLs, Tary.arrL]; frame_get hown
  have h_it : (loc.get? "_it").isSome := by rw [← hloc]; simp only [levLs, Tary.arrL]; frame_get hown
  have h_a : (loc.get? "_a").isSome := by rw [← hloc]; simp only [levLs, Tary.arrL]; frame_get hown
  have hlen := hr.len32
  have hpw0 : PWrites (opW c o) m m := PWrites.refl _ m
  refine callAt_some (P := AllocPost c structs m o Ls es) hlk hfr allocMem_body ?_
  simp only [List.cons_append, List.nil_append]
  refine s_var h_i (ev_pq hpar hr.n) ?_
  generalize hl0 : loc.set "_i" (.u32 (UInt32.ofNat es.length)) = l0
  have hi0 : l0.get? "_i" = some (.u32 (UInt32.ofNat es.length)) := by rw [← hl0]; exact get_set_self' h_i
  have hst : ∀ y, y ≠ "_i" → l0.get? y = loc.get? y := fun y hy => by rw [← hl0, Env.get?_set_ne _ hy]
  have hcmp : evalExpr (m.toStore l0) (le (u32l maxRows) (rv "_i")) = .ok (.bool (decide (maxRows ≤ es.length))) := by
    refine (ev_bin_ok (by decide) (by decide) rfl (ev_var hi0) rfl).trans ?_
    congr 2
    exact decide_eq_decide.mpr (by
      rw [show Nat.toUInt32 maxRows = UInt32.ofNat maxRows from rfl, u32_le (by simp [maxRows]) (by
        have := hr.bound; simp [maxRows] at this ⊢; omega)])
  refine ex_when hcmp ?_
  by_cases hfull : maxRows ≤ es.length
  · simp only [hfull, decide_true, if_true, List.cons_append]
    exact ex_ret (x_ret_some rfl) ⟨_, rfl, Or.inl ⟨rfl, hr, hpw0, hf, fun h => by omega⟩⟩
  simp only [hfull, decide_false, Bool.false_eq_true, if_false, List.nil_append]
  have hn : es.length < maxRows := by omega
  refine ex_levSS hn (ev_var hi0) (by rw [hst _ (by decide)]; exact h_j) (by rw [hst _ (by decide)]; exact h_s)
    (by rw [hst _ (by decide)]; exact h_k) (by rw [hst _ (by decide)]; exact h_it) (fun l1 hout => ?_)
  have hfr1 := hout.2.2.2.2
  have hpar1 : l1.get? "parent" = some (.ptr o) := by
    rw [hfr1 _ (by decide) (by decide) (by decide) (by decide), hst _ (by decide)]; exact hpar
  have hi1 : l1.get? "_i" = some (.u32 (UInt32.ofNat es.length)) := by
    rw [hfr1 _ (by decide) (by decide) (by decide) (by decide)]; exact hi0
  have ha1 : (l1.get? "_a").isSome := by
    rw [hfr1 _ (by decide) (by decide) (by decide) (by decide), hst _ (by decide)]; exact h_a
  have hL := lev_le hn
  have hk32 : (UInt32.ofNat (lev es.length)).toNat = lev es.length := Tary.u32_toNat (by omega)
  have hlvr := hr.lvls (lev es.length) (by simp [nLevels]; omega)
  have hres := resolve_lvl (c := c) hpar1 hout.2.2.1 (by rw [hk32, hlvr]; rfl)
  rw [hk32] at hres
  refine s_var ha1 (Tary.ev_rd_path hres hlvr) ?_
  generalize hl2 : l1.set "_a" (lvV Ls (lev es.length)) = l2
  have ha2 : l2.get? "_a" = some (lvV Ls (lev es.length)) := by rw [← hl2]; exact get_set_self' ha1
  have hs2 : ∀ y, y ≠ "_a" → l2.get? y = l1.get? y := fun y hy => by rw [← hl2, Env.get?_set_ne _ hy]
  have hj2 : l2.get? "_j" = some (.u32 (UInt32.ofNat (off es.length))) := by rw [hs2 _ (by decide)]; exact hout.1
  have hi2 : l2.get? "_i" = some (.u32 (UInt32.ofNat es.length)) := by rw [hs2 _ (by decide)]; exact hi1
  have hpar2 : l2.get? "parent" = some (.ptr o) := by rw [hs2 _ (by decide)]; exact hpar1
  rcases Nat.lt_or_ge (lev es.length) Ls.length with hlt | hge
  · -- the level is there
    have hv : lvV Ls (lev es.length) = .ptr ⟨.blk Ls[lev es.length], []⟩ := by
      simp [lvV, List.getElem?_eq_getElem hlt]
    rw [hv] at ha2
    refine ex_when (ev_eq_null ha2 _) ?_
    simp only [Bool.false_eq_true, if_false, List.nil_append]
    refine Tary.ex_mono (ex_allocTail hr hn hlt hpar2 hi2 ha2 hj2) ?_
    rintro σ out ⟨v, hv, rfl, hm⟩
    refine ⟨_, hv, Or.inr ⟨Ls, _, rfl, by simp [atL, List.getElem?_eq_getElem hlt], ?_, ?_, ?_, Or.inl rfl⟩⟩
    · rw [hm, leaves_wrN (hr.arr _ hlt).2]; exact hr.push hn hlt
    · rw [hm]; exact hpw0.wrP (Or.inl rfl) _
    · rw [hm, wrP_eq_wrAt]; exact wrAt_fresh hf _ _
  · -- a new level
    have heq : lev es.length = Ls.length := Nat.le_antisymm hr.lev_next hge
    have hv : lvV Ls (lev es.length) = .null := by
      simp [lvV, List.getElem?_eq_none_iff.mpr hge]
    rw [hv] at ha2
    refine ex_when (ev_eq_null ha2 _) ?_
    simp only [if_true, List.cons_append, List.nil_append]
    have hs2v : l2.get? "_s" = some (.u32 (UInt32.ofNat (2 ^ lev es.length))) := by
      rw [hs2 _ (by decide)]; exact hout.2.1
    have hpw : 2 ^ lev es.length ≤ 2 ^ 30 := pow_le_iff.2 hL
    have hsN : (UInt32.ofNat (2 ^ lev es.length)).toNat = 2 ^ lev es.length := Tary.u32_toNat (by omega)
    have hreq : allocReq p (m.toStore l2) (arrTy c) (some (.var "_s")) =
        .ok (⟨.strct c.elem, some (2 ^ lev es.length)⟩, Value.arrOf (2 ^ lev es.length) z) := by
      have hle : 2 ^ lev es.length ≤ heapBound := by unfold heapBound; omega
      simp only [allocReq, evalIndex, Store.getLocal, Mem.toStore, hs2v, hsN, arrTy, Tary.arrTy, hle, if_true,
        hz0, bind, Except.bind]
    cases hgr : m.al.grant m.ah ⟨.strct c.elem, some (2 ^ lev es.length)⟩
    · -- refused
      refine ex_cons (x_alloc_none ha2 hreq hgr) ?_
      have han : (l2.set "_a" .null).get? "_a" = some .null := by rw [Env.get?_set_self, ha2]; rfl
      refine ex_when (ev_eq_null han _) ?_
      simp only [if_true, List.cons_append, List.nil_append]
      refine ex_ret (x_ret_some rfl) ⟨_, rfl, Or.inl ⟨rfl, ?_, ?_, hf, fun _ => ⟨by omega, _, hgr⟩⟩⟩
      · simp only [Mem.toStore_toMem]
        exact rep_reads hr (by simp only [rdP]; rw [Tpool.readMem_refuse]; exact hr.n) (List.prefix_refl es)
          (fun k _ => Tpool.readMem_refuse _ _) (fun k _ s => Tpool.readMem_refuse _ _)
      · simp only [Mem.toStore_toMem]
        exact ⟨Nat.le_refl _, fun r _ _ => Tpool.readMem_refuse _ _⟩
    · -- granted: store the block in `lary[k]`
      refine ex_cons (x_alloc_some ha2 hreq hgr) ?_
      change Ex p (cl p d) _ ((allocM m (Value.arrOf (2 ^ lev es.length) z)
        ⟨.strct c.elem, some (2 ^ lev es.length)⟩).toStore (l2.set "_a" (.ptr ⟨.blk m.next, []⟩))) _
      generalize hM1 : allocM m (Value.arrOf (2 ^ lev es.length) z) ⟨.strct c.elem, some (2 ^ lev es.length)⟩ = M1
      generalize hl3 : l2.set "_a" (.ptr ⟨.blk m.next, []⟩) = l3
      have ha3 : l3.get? "_a" = some (.ptr ⟨.blk m.next, []⟩) := by rw [← hl3, Env.get?_set_self, ha2]; rfl
      have hs3 : ∀ y, y ≠ "_a" → l3.get? y = l2.get? y := fun y hy => by rw [← hl3, Env.get?_set_ne _ hy]
      refine ex_when (ev_eq_null ha3 _) ?_
      simp only [Bool.false_eq_true, if_false, List.nil_append]
      have hk1 : ∀ P, (readMem m P).isSome → readMem M1 P = readMem m P := fun P h => by
        rw [← hM1]; exact readMem_alloc_ne (Tpool.root_ne_next hf h)
      have hlv1 : readMem M1 (lvP c o (lev es.length)) = some .null := by
        rw [hk1 _ (by rw [hlvr]; rfl), hlvr, hv]
      have hk3 : l3.get? "_k" = some (.u32 (UInt32.ofNat (lev es.length))) := by
        rw [hs3 _ (by decide), hs2 _ (by decide)]; exact hout.2.2.1
      have hpar3 : l3.get? "parent" = some (.ptr o) := by rw [hs3 _ (by decide)]; exact hpar2
      have hres3 := resolve_lvl (c := c) (m := M1) hpar3 hk3 (by rw [hk32, hlv1]; rfl)
      rw [hk32] at hres3
      refine ex_cons (x_assign_path hres3 (by rw [hlv1]; rfl) (ev_var ha3)) ?_
      -- the new level is `Ls ++ [m.next]`
      have hr2 := hr.addLevel hz hf (by omega) hz0 ⟨.strct c.elem, some (2 ^ lev es.length)⟩
      rw [← heq, hM1] at hr2
      have hlt2 : lev es.length < (Ls ++ [m.next]).length := by simp; omega
      have hget : (Ls ++ [m.next])[lev es.length] = m.next := by
        rw [List.getElem_append_right (by omega)]; simp [heq]
      have ha3' : l3.get? "_a" = some (.ptr ⟨.blk (Ls ++ [m.next])[lev es.length], []⟩) := by rw [hget]; exact ha3
      refine Tary.ex_mono (ex_allocTail hr2 hn hlt2 hpar3 (by rw [hs3 _ (by decide)]; exact hi2) ha3'
        (by rw [hs3 _ (by decide)]; exact hj2)) ?_
      rintro σ out ⟨v, hv', rfl, hm⟩
      refine ⟨_, hv', Or.inr ⟨Ls ++ [m.next], _, rfl, by simp [atL, List.getElem?_eq_getElem hlt2], ?_, ?_, ?_,
        Or.inr rfl⟩⟩
      · rw [hm, leaves_wrN (hr2.arr _ hlt2).2]; exact hr2.push hn hlt2
      · rw [hm]
        refine PWrites.wrP ?_ (Or.inl rfl) _
        refine PWrites.wrAt ?_ (Or.inr ⟨_, rfl⟩) _
        rw [← hM1]
        exact ⟨by simp [allocM], fun r _ hs => readMem_alloc_ne (Tpool.root_ne_next hf hs)⟩
      · rw [hm, wrP_eq_wrAt]; exact wrAt_fresh (wrAt_fresh (hM1 ▸ allocM_fresh hf _ _) _ _) _ _

/-! ## `AllocMaybe`, `Alloc` -/

theorem nodup_inj {Ls : List Nat} (h : Ls.Nodup) {i j : Nat} (hi : i < Ls.length) (hj : j < Ls.length)
    (e : Ls[i] = Ls[j]) : i = j := by
  have hp := List.pairwise_iff_getElem.1 (List.nodup_iff_pairwise_ne.1 h)
  rcases Nat.lt_trichotomy i j with hlt | heq | hgt
  · exact absurd e (hp i j hi hj hlt)
  · exact heq
  · exact absurd e.symm (hp j i hj hi hgt)

/-- Paths in one level block, at element `j`, and below the slot of row `n`
(element `off n` of level `lev n`), when the two differ. -/
theorem slot_disj {Ls : List Nat} (hnd : Ls.Nodup) {k n : Nat} (hk : k < Ls.length) (hn : lev n < Ls.length)
    {j : Nat} (hne : ¬ (k = lev n ∧ j = off n)) (s t : List PathStep) :
    (⟨.blk Ls[k], .idx j :: s⟩ : Path).overlaps (pathApp (elemP Ls[lev n] (off n)) t) = false := by
  by_cases hb : Ls[k] = Ls[lev n]
  · have hkk := nodup_inj hnd hk hn hb
    have hj : j ≠ off n := fun e => hne ⟨hkk, e⟩
    rw [hb]
    have e1 : (⟨.blk Ls[lev n], .idx j :: s⟩ : Path) = pathApp ⟨.blk Ls[lev n], []⟩ ([] ++ (.idx j :: s)) := rfl
    have e2 : pathApp (elemP Ls[lev n] (off n)) t = pathApp ⟨.blk Ls[lev n], []⟩ ([] ++ (.idx (off n) :: t)) := rfl
    rw [e1, e2]
    refine overlaps_pathApp ⟨fun ⟨u, hu⟩ => ?_, fun ⟨u, hu⟩ => ?_⟩
    · simp at hu; exact hj hu.1
    · simp at hu; exact hj hu.1.symm
  · exact overlaps_of_root_ne (by simpa [pathApp, elemP] using hb)

/-- **The last row cleared**: after writes of every leaf of row `|es|`'s slot
(and nothing else readable), that row is `zrow`. -/
theorem RepL.zeroLast {m m' : Mem} {o : Path} {Ls : List Nat} {es : List Row} {x : Row}
    (hr : RepL c structs m o Ls (es ++ [x])) (hn : lev es.length < Ls.length)
    (hv : ∀ w ∈ Tpool.Zw structs c.elem,
      readMem m' (pathApp (elemP Ls[lev es.length] (off es.length)) w.1) = some w.2.2)
    (hpw : PWrites (fun r => ∃ w ∈ Tpool.Zw structs c.elem,
      r = pathApp (elemP Ls[lev es.length] (off es.length)) w.1) m m') :
    RepL c structs m' o Ls (es ++ [zrow c structs]) := by
  have hroot := (hr.arr _ hn).2
  -- what the writes leave alone
  have hkeep : ∀ P, (∀ w ∈ Tpool.Zw structs c.elem,
      (pathApp (elemP Ls[lev es.length] (off es.length)) w.1).overlaps P = false) →
      (readMem m P).isSome → readMem m' P = readMem m P := fun P h hs =>
    hpw.2 P (fun r ⟨w, hw, e⟩ => e ▸ h w hw) hs
  have hown : ∀ P : Path, P.root = o.root → ∀ w ∈ Tpool.Zw structs c.elem,
      (pathApp (elemP Ls[lev es.length] (off es.length)) w.1).overlaps P = false := fun P hP w _ =>
    overlaps_of_root_ne (by rw [hP]; simpa [pathApp, elemP] using Ne.symm hroot)
  have hother : ∀ k (hk : k < Ls.length) j, ¬ (k = lev es.length ∧ j = off es.length) → ∀ s,
      (readMem m ⟨.blk Ls[k], .idx j :: s⟩).isSome →
      readMem m' ⟨.blk Ls[k], .idx j :: s⟩ = readMem m ⟨.blk Ls[k], .idx j :: s⟩ :=
    fun k hk j hne s hs => hkeep _ (fun w _ => by rw [overlaps_symm]; exact slot_disj hr.nodup hk hn hne s w.1) hs
  have hlen : (es ++ [zrow c structs]).length = (es ++ [x]).length := by simp
  refine ⟨?_, by rw [hlen]; exact hr.bound, hr.nl, fun k hk => ?_, fun i hi => hr.cover i (by rw [← hlen]; exact hi),
    fun k h => ?_, hr.nodup, fun i hi b hb => ?_⟩
  · rw [hlen]; simp only [rdP] at hr ⊢
    rw [hkeep _ (hown (fldPath o (nF c)) rfl) (by have := hr.n; simp [rdP] at this; simp [this])]; exact hr.n
  · rw [hkeep _ (hown (lvP c o k) rfl) (by rw [hr.lvls k hk]; rfl)]; exact hr.lvls k hk
  · obtain ⟨hA, hroot'⟩ := hr.arr k h
    refine ⟨fun j hj => ⟨?_, fun w hw => ?_⟩, hroot'⟩
    · by_cases hs : k = lev es.length ∧ j = off es.length
      · obtain ⟨rfl, rfl⟩ := hs
        by_cases hZ : Tpool.Zw structs c.elem = []
        · rw [hkeep _ (fun w hw => by rw [hZ] at hw; cases hw) (hA _ hj).1]; exact (hA _ hj).1
        · obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hZ
          have hl : (readMem m' (pathApp (elemP Ls[lev es.length] (off es.length)) w.1)).isSome := by
            rw [hv w hw]; rfl
          have e : pathApp (elemP Ls[lev es.length] (off es.length)) w.1 =
            ⟨.blk Ls[lev es.length], [.idx (off es.length)] ++ w.1⟩ := rfl
          rw [e] at hl; exact readMem_prefix hl
      · have h0 := (hA j hj).1
        have e : elemP Ls[k] j = ⟨.blk Ls[k], .idx j :: []⟩ := rfl
        rw [e] at h0 ⊢; rw [hother k h j hs [] h0]; exact h0
    · by_cases hs : k = lev es.length ∧ j = off es.length
      · obtain ⟨rfl, rfl⟩ := hs
        rw [hv w hw]; rfl
      · have h0 := (hA j hj).2 w hw
        have e : pathApp (elemP Ls[k] j) w.1 = ⟨.blk Ls[k], .idx j :: w.1⟩ := rfl
        rw [e] at h0 ⊢; rw [hother k h j hs _ h0]; exact h0
  · have hi' : i < (es ++ [x]).length := by rw [← hlen]; exact hi
    have hc := hr.cover i hi'
    have hbe : b = Ls[lev i] := by rw [List.getElem?_eq_getElem hc] at hb; exact (Option.some.inj hb).symm
    subst hbe
    simp only [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_or_ge i es.length with hlt | hge
    · rw [List.getElem_append_left hlt]
      have := hr.rows i hi' _ hb
      rw [List.getElem_append_left hlt] at this
      rw [← this]
      simp only [leaves]
      refine List.map_congr_left (fun w hw => ?_)
      have hne : ¬ (lev i = lev es.length ∧ off i = off es.length) := fun ⟨h1, h2⟩ =>
        by have := off_inj h1 h2; omega
      have h0 := ((hr.arr _ hc).1 _ (off_lt i)).2 w hw
      have e : pathApp (elemP Ls[lev i] (off i)) w.1 = ⟨.blk Ls[lev i], .idx (off i) :: w.1⟩ := rfl
      rw [e] at h0 ⊢; exact hother _ hc _ hne _ h0
    · have e : i = es.length := by omega
      subst e
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton, leaves, zrow]
      exact List.map_congr_left (fun w hw => hv w hw)

/-- The frame of a function with one local `_r` and no parameters, whether
or not its body uses `parent`. -/
theorem frame_r {m : Mem} {o : Path} (hown : OwnerAt c o)
    (hg : ∀ g, c.glob = some g → ∃ v, Env.get? m.glb g = some v) {op : String} {r : Option ValTy}
    {body : List Stmt} :
    ∃ loc, buildFrame m (c.fnP op [] r [ptrL "_r" c.elem] body) (argsV c o) = .ok loc ∧
      loc.get? "_r" = some .null ∧ (c.glob = none → loc.get? "parent" = some (.ptr o)) := by
  cases hm : stmtMentions "parent" (blk body)
  · have hown' := hown
    unfold OwnerAt at hown'
    cases hc : c.glob with
    | none =>
      refine ⟨[("parent", .ptr o), ("_r", .null)], ?_, by simp [Env.get?], fun _ => by simp [Env.get?]⟩
      simp [buildFrame, FieldCtx.fnP, FieldCtx.params, hc, hm, argsV, bindParams, ptrL, nul,
        evalExpr, ptrT]
      rfl
    | some g =>
      refine ⟨[("_r", .null)], ?_, by simp [Env.get?], fun h => by cases h⟩
      simp [buildFrame, FieldCtx.fnP, FieldCtx.params, hc, hm, argsV, bindParams, ptrL, nul,
        evalExpr]
      rfl
  · have h := frame_fnP (ps := []) (vs := []) (ls := [ptrL "_r" c.elem]) (op := op) (r := r) (body := body)
      hown hg hm (by simp [ptrL, nul]) rfl
    rw [List.append_nil] at h
    refine ⟨_, h, ?_, fun hc => ?_⟩
    · revert hown; unfold OwnerAt frameOf; cases (FieldCtx.glob _) <;> intro hh <;>
        simp [Env.get?, bp, nl, ptrL, nul]
    · revert hown; unfold OwnerAt frameOf; rw [hc]; intro hh; simp [Env.get?]

/-- What `AllocMaybe` returns, at `m'`: `NULL` as `AllocMem` does, or the
new slot `q` holding a cleared row. -/
def AllocMaybePost (c : FieldCtx) (structs : List StructDef) (m : Mem) (o : Path) (Ls : List Nat) (es : List Row)
    (m' : Mem) (v : Value) : Prop :=
  (v = .null ∧ RepL c structs m' o Ls es ∧ PWrites (opW c o) m m' ∧ m'.Fresh ∧
    (es.length < maxRows → Ls.length ≤ lev es.length ∧ ∃ r, m.al.grant m.ah r = false)) ∨
  (∃ Ls' q, v = .ptr q ∧ atL Ls' es.length = .ptr q ∧ RepL c structs m' o Ls' (es ++ [zrow c structs]) ∧
    PWrites (fun w => opW c o w ∨ ∃ x ∈ Tpool.Zw structs c.elem, w = pathApp q x.1) m m' ∧ m'.Fresh ∧
    (Ls' = Ls ∨ Ls' = Ls ++ [m.next]))

/-- **`AllocMaybe()`** (`AllocMaybePost`): `AllocMem`, the new row cleared. -/
theorem allocMaybe_spec {p : Program} (hlk : lookupFun p (c.fn "AllocMaybe") = .ok (allocMaybeDef c structs))
    (hlkM : lookupFun p (c.fn "AllocMem") = .ok (allocMemDef c))
    (hz : Tpool.ZOk c structs p) {m : Mem} {o : Path} {Ls : List Nat} {es : List Row}
    (hown : OwnerAt c o) (hr : RepL c structs m o Ls es) (hf : m.Fresh) (d : Nat) :
    ∃ m' v, callAt p (d + 1) m (c.fn "AllocMaybe") (argsV c o) = .ok (m', some v) ∧
      AllocMaybePost c structs m o Ls es m' v := by
  obtain ⟨loc, hfr, hr0, hp⟩ := frame_r (c := c) hown (hr.glob hown) (op := "AllocMaybe") (r := some c.eT)
    (body := [ callTo "_r" (c.fn "AllocMem") c.args
             , when (notNull "_r" c.elem) (zeroAt structs (.deref "_r") (.strct c.elem)), ret (rv "_r") ])
  change buildFrame m (allocMaybeDef c structs) (argsV c o) = .ok loc at hfr
  obtain ⟨m1, v, hc, hpost⟩ := allocMem_spec hlkM hz hown hr hf d
  refine callAt_some (P := AllocMaybePost c structs m o Ls es) hlk hfr rfl ?_
  refine ex_call_to (by rw [hr0]; rfl) (Tpool.alloc_args hown hp) hc ?_
  have hr1 : (loc.set "_r" v).get? "_r" = some v := by rw [Env.get?_set_self, hr0]; rfl
  rcases hpost with ⟨rfl, hR, hW, hF, hwhy⟩ | ⟨Ls', q, rfl, hat, hR, hW, hF, hLs⟩
  · refine ex_when (ev_bin_ok (o := .ne) (by decide) (by decide) (ev_var hr1) rfl rfl) ?_
    simp only [Bool.false_eq_true, if_false, List.nil_append]
    exact ex_ret (x_ret_some (ev_var hr1)) ⟨_, rfl, Or.inl ⟨rfl, hR, hW, hF, hwhy⟩⟩
  · refine ex_when (ev_bin_ok (o := .ne) (by decide) (by decide) (ev_var hr1) rfl rfl) ?_
    simp only [if_true]
    have hn : lev es.length < Ls'.length := hR.cover _ (by simp)
    have hq : q = elemP Ls'[lev es.length] (off es.length) := by
      simp [atL, List.getElem?_eq_getElem hn] at hat; exact hat.symm
    subst hq
    obtain ⟨hA, -⟩ := hR.arr _ hn
    rw [Tary.zeroAt_eq]
    refine Tary.ex_writesL (D := elemP Ls'[lev es.length] (off es.length))
      (fun M fs h => by rw [← lvChain_eq]; exact resolve_chain hr1 fs h)
      _ m1 hz.1 (fun w hw => (hA _ (off_lt _)).2 w hw) (fun w hw σ => zw_eval structs _ _ w hw σ)
      (fun m2 hv hpw hfr2 hnx2 => ?_)
    refine ex_ret (x_ret_some (ev_var hr1)) ⟨_, rfl, Or.inr ⟨Ls', _, rfl, hat, ?_, ?_, ?_, hLs⟩⟩
    · simp only [Mem.toStore_toMem]
      exact hR.zeroLast hn hv hpw
    · simp only [Mem.toStore_toMem]
      exact (hW.mono (fun w h => Or.inl h)).trans (hpw.mono (fun w ⟨x, hx, e⟩ => Or.inr ⟨x, hx, e⟩))
    · simp only [Mem.toStore_toMem]; exact hfr2 hF

/-- **`Alloc()`** returns what `AllocMaybe` returns, when that is a row. -/
theorem alloc_ok {p : Program} (hlk : lookupFun p (c.fn "Alloc") = .ok (Tpool.allocDef c)) {m m' : Mem}
    {o : Path} (hown : OwnerAt c o) (hg : ∀ g, c.glob = some g → ∃ v, Env.get? m.glb g = some v) {q : Path}
    {d : Nat} (hm : callAt p d m (c.fn "AllocMaybe") (argsV c o) = .ok (m', some (.ptr q))) :
    callAt p (d + 1) m (c.fn "Alloc") (argsV c o) = .ok (m', some (.ptr q)) := by
  obtain ⟨loc, hfr, hr0, hp⟩ := Tpool.alloc_frame hown hg
  have hr1 : (loc.set "_r" (.ptr q)).get? "_r" = some (.ptr q) := by rw [Env.get?_set_self, hr0]; rfl
  obtain ⟨m'', w, hcall, rfl, rfl⟩ := callAt_some (P := fun m'' w => m'' = m' ∧ w = .ptr q)
    hlk hfr Tpool.alloc_body (by
      refine ex_call_to (d := d) (by simp [hr0]) (Tpool.alloc_args hown hp) hm ?_
      refine ex_when (ev_eq_null hr1 _ |>.trans rfl) ?_
      exact ex_ret (x_ret_some (ev_var hr1)) ⟨_, rfl, rfl, rfl⟩)
  exact hcall

/-- **`Alloc()`** (`AllocMaybePost` without its `NULL`): it traps exactly
when `AllocMaybe` returns `NULL`; otherwise the new, cleared row. -/
theorem alloc_spec {p : Program} (hlk : lookupFun p (c.fn "Alloc") = .ok (Tpool.allocDef c))
    (hlkA : lookupFun p (c.fn "AllocMaybe") = .ok (allocMaybeDef c structs))
    (hlkM : lookupFun p (c.fn "AllocMem") = .ok (allocMemDef c))
    (hz : Tpool.ZOk c structs p) {m : Mem} {o : Path} {Ls : List Nat} {es : List Row}
    (hown : OwnerAt c o) (hr : RepL c structs m o Ls es) (hf : m.Fresh) (d : Nat) :
    (callAt p (d + 2) m (c.fn "Alloc") (argsV c o) = .error (.trap trapNoMem) ∧
      (es.length < maxRows → Ls.length ≤ lev es.length ∧ ∃ r, m.al.grant m.ah r = false)) ∨
    ∃ m' q, callAt p (d + 2) m (c.fn "Alloc") (argsV c o) = .ok (m', some (.ptr q)) ∧
      AllocMaybePost c structs m o Ls es m' (.ptr q) := by
  obtain ⟨m', v, hc, hpost⟩ := allocMaybe_spec hlkA hlkM hz hown hr hf d
  rcases hpost with ⟨rfl, -, -, -, hwhy⟩ | ⟨Ls', q, rfl, h⟩
  · exact Or.inl ⟨Tpool.alloc_trap hlk hown (hr.glob hown) hc, hwhy⟩
  · exact Or.inr ⟨m', q, alloc_ok hlk hown (hr.glob hown) hc, Or.inr ⟨Ls', q, rfl, h⟩⟩

end Amcc.Gen.Lary
