import Amcc.Gen.Lary
import Amcc.Gen.TaryGrow
import Amcc.Gen.InlaryProof

/-!
# `Lary`: the level array on memory, and the functions that read it

A `Lary` field (`Amcc/Gen/Lary.lean`) keeps on its owner `<f>_lary`, 32
level pointers, and `<f>_n`. Level `k` is a heap block of `2^k` elements;
row `i` is element `off i` of level `lev i = log2 (i+1)`.

**The view is the list of rows**, a row being its leaves (`Tary.Row`,
`Tary.leaves`), as for `Tary`.

* `RepL c structs m o Ls es`: `Ls[k]` is level `k`'s block (the allocated
  levels are a prefix, `|Ls| ≤ 31`); `lary[k]` reads it, `NULL` past `|Ls|`;
  each level holds `2^k` elements whose leaves can be read, none is the
  owner's block, and they are distinct; `n` is `|es|`, at most `2^31 - 1`;
  row `i`'s level is allocated and its leaves are `es[i]`.
* `n_spec`, `emptyQ_spec`, `qFind_spec`, `find_spec`, `last_spec`.
* `ex_levSS`: the level loop computes `lev i`, `off i` and `2^(lev i)`.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.Lary

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.Tary (Row leaves zrow Arr elemP)

/-! ## Levels -/

/-- The level of row `i`. -/
def lev (i : Nat) : Nat := Nat.log2 (i + 1)

/-- The index of row `i` on its level. -/
def off (i : Nat) : Nat := i + 1 - 2 ^ lev i

theorem lev_pow_le (i : Nat) : 2 ^ lev i ≤ i + 1 := Nat.log2_self_le (by omega)

theorem lt_lev_pow (i : Nat) : i + 1 < 2 ^ (lev i + 1) := Nat.lt_log2_self

theorem off_lt (i : Nat) : off i < 2 ^ lev i := by
  have := lt_lev_pow i; have := lev_pow_le i; unfold off; rw [Nat.pow_succ] at *; omega

theorem lev_le {i : Nat} (hi : i < maxRows) : lev i ≤ 30 := by
  have : lev i < 31 := (Nat.log2_lt (by omega)).2 (by simp [maxRows] at hi; omega)
  omega

/-- `lev` is the level `t` with `2^t ≤ i+1 < 2^(t+1)`. -/
theorem lev_eq {i t : Nat} (h1 : 2 ^ t ≤ i + 1) (h2 : i + 1 < 2 ^ (t + 1)) : lev i = t :=
  (Nat.log2_eq_iff (by omega)).2 ⟨h1, h2⟩

theorem pow_le_iff {a b : Nat} : 2 ^ a ≤ 2 ^ b ↔ a ≤ b := Nat.pow_le_pow_iff_right (by decide)

theorem lev_mono {i j : Nat} (h : i ≤ j) : lev i ≤ lev j := by
  have := lev_pow_le i; have := lt_lev_pow j
  have : 2 ^ lev i < 2 ^ (lev j + 1) := by omega
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 this
  omega

theorem lev_succ_le (i : Nat) : lev (i + 1) ≤ lev i + 1 := by
  have := lev_pow_le (i + 1); have := lt_lev_pow i
  exact pow_le_iff.1 (by omega)

/-- Two rows on one level are at different indexes. -/
theorem off_inj {i j : Nat} (hl : lev i = lev j) (ho : off i = off j) : i = j := by
  have h1 := lev_pow_le i; have h2 := lev_pow_le j; unfold off at ho; rw [hl] at ho h1; omega

/-! ## The owner's fields -/

variable (c : FieldCtx) (structs : List StructDef)

def lF : Ident := c.pfN "lary"
def nF : Ident := c.pfN "n"

theorem nF_ne_lF : nF c ≠ lF c := Tary.pfN_ne (by decide)

/-- Level pointer `k` on the owner at `o`. -/
abbrev lvP (o : Path) (k : Nat) : Path := Inlary.elemP o (lF c) k

/-- What level pointer `k` holds. -/
def lvV (Ls : List Nat) (k : Nat) : Value :=
  match Ls[k]? with
  | some b => .ptr ⟨.blk b, []⟩
  | none => .null

/-- Row `i`'s address, when its level is allocated. -/
def atL (Ls : List Nat) (i : Nat) : Value :=
  match Ls[lev i]? with
  | some b => .ptr (elemP b (off i))
  | none => .null

/-- **The level array at owner `o`**: levels `Ls`, rows `es`. -/
structure RepL (m : Mem) (o : Path) (Ls : List Nat) (es : List Row) : Prop where
  n : rdP m o (nF c) = some (.u32 (UInt32.ofNat es.length))
  bound : es.length ≤ maxRows
  nl : Ls.length ≤ 31
  lvls : ∀ k < nLevels, readMem m (lvP c o k) = some (lvV Ls k)
  cover : ∀ i < es.length, lev i < Ls.length
  arr : ∀ k (h : k < Ls.length), Arr c structs m Ls[k] (2 ^ k) ∧ o.root ≠ .blk Ls[k]
  nodup : Ls.Nodup
  rows : ∀ i (h : i < es.length) b, Ls[lev i]? = some b → leaves c structs m (elemP b (off i)) = es[i]

/-- The level array at owner `o` holds the rows `es`. -/
def Rep (m : Mem) (o : Path) (es : List Row) : Prop := ∃ Ls, RepL c structs m o Ls es

variable {c structs}

theorem RepL.glob {m : Mem} {o : Path} {Ls : List Nat} {es : List Row} (hown : OwnerAt c o)
    (hr : RepL c structs m o Ls es) : ∀ g, c.glob = some g → ∃ v, Env.get? m.glb g = some v := by
  intro g hg
  have h := hown
  unfold OwnerAt at h; rw [hg] at h; subst h
  exact glob_of_rdP hr.n

theorem RepL.len32 {m : Mem} {o : Path} {Ls : List Nat} {es : List Row} (hr : RepL c structs m o Ls es) :
    (UInt32.ofNat es.length).toNat = es.length :=
  Tary.u32_toNat (by have := hr.bound; simp [maxRows] at this; omega)

/-- **Row `i` is what `atL Ls i` points at.** -/
theorem RepL.atL_row {m : Mem} {o : Path} {Ls : List Nat} {es : List Row}
    (hr : RepL c structs m o Ls es) {i : Nat} (hi : i < es.length) :
    ∃ b, Ls[lev i]? = some b ∧ atL Ls i = .ptr (elemP b (off i)) ∧
      leaves c structs m (elemP b (off i)) = es[i] := by
  have hc := hr.cover i hi
  refine ⟨Ls[lev i], List.getElem?_eq_getElem hc, by simp [atL, List.getElem?_eq_getElem hc], ?_⟩
  exact hr.rows i hi _ (List.getElem?_eq_getElem hc)

theorem RepL.elem_rd {m : Mem} {o : Path} {Ls : List Nat} {es : List Row}
    (hr : RepL c structs m o Ls es) {k : Nat} (hk : k < Ls.length) {j : Nat} (hj : j < 2 ^ k) :
    (readMem m (elemP Ls[k] j)).isSome :=
  ((hr.arr k hk).1 j hj).1

/-! ## `N`, `EmptyQ` -/

theorem n_spec {p : Program} (hlk : lookupFun p (c.fn "N") = .ok (nDef c))
    {m : Mem} {o : Path} {Ls : List Nat} {es : List Row} (hown : OwnerAt c o)
    (hr : RepL c structs m o Ls es) (d : Nat) :
    callAt p d m (c.fn "N") (argsV c o) = .ok (m, some (.u32 (UInt32.ofNat es.length))) := by
  obtain ⟨loc, hfr, hpar⟩ := reader_frame (c := c) hown (hr.glob hown) (op := "N") (r := some (.scalar .u32))
    (body := [ret (c.rpf "n")]) rfl
  exact callAt_ret_read hlk hfr rfl (ev_pq hpar hr.n) d

theorem emptyQ_spec {p : Program} (hlk : lookupFun p (c.fn "EmptyQ") = .ok (emptyQDef c))
    {m : Mem} {o : Path} {Ls : List Nat} {es : List Row} (hown : OwnerAt c o)
    (hr : RepL c structs m o Ls es) (d : Nat) :
    callAt p d m (c.fn "EmptyQ") (argsV c o) = .ok (m, some (.bool (decide (es.length = 0)))) := by
  obtain ⟨loc, hfr, hpar⟩ := reader_frame (c := c) hown (hr.glob hown) (op := "EmptyQ")
    (r := some (.scalar .bool)) (body := [ret (eq (c.rpf "n") (u32l 0))]) rfl
  refine callAt_ret_read hlk hfr rfl ((ev_bin_ok (by decide) (by decide) (ev_pq hpar hr.n) rfl rfl).trans ?_) d
  have h32 := hr.len32
  congr 2
  by_cases h : es.length = 0
  · simp [h]
  · simp only [h, decide_false]
    apply beq_eq_false_iff_ne.mpr
    intro e
    have := congrArg UInt32.toNat e
    rw [h32] at this
    exact h (by simpa using this)

/-! ## The level loop -/

theorem u32_sub {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 32) :
    UInt32.ofNat a - UInt32.ofNat b = UInt32.ofNat (a - b) := by
  apply UInt32.toNat_inj.mp
  have hle : UInt32.ofNat b ≤ UInt32.ofNat a := by
    rw [UInt32.le_iff_toNat_le, Tary.u32_toNat ha, Tary.u32_toNat (by omega)]; exact hb
  rw [UInt32.toNat_sub_of_le _ _ hle, Tary.u32_toNat ha, Tary.u32_toNat (by omega), Tary.u32_toNat (by omega)]

theorem u32_add {a b : Nat} (h : a + b < 2 ^ 32) :
    UInt32.ofNat a + UInt32.ofNat b = UInt32.ofNat (a + b) := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_add, Tary.u32_toNat (by omega), Tary.u32_toNat (by omega), Tary.u32_toNat h]
  exact Nat.mod_eq_of_lt h

theorem u32_le {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (UInt32.ofNat a ≤ UInt32.ofNat b) ↔ a ≤ b := by
  rw [UInt32.le_iff_toNat_le, Tary.u32_toNat ha, Tary.u32_toNat hb]

theorem u32_lt {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (UInt32.ofNat a < UInt32.ofNat b) ↔ a < b := by
  rw [UInt32.lt_iff_toNat_lt, Tary.u32_toNat ha, Tary.u32_toNat hb]

/-- What the level loop leaves: `_j`, `_s`, `_k` set, `_it` there, every
other local as it was. -/
def LevOut (loc loc' : Env) (j s k : Nat) : Prop :=
  loc'.get? "_j" = some (.u32 (UInt32.ofNat j)) ∧ loc'.get? "_s" = some (.u32 (UInt32.ofNat s)) ∧
  loc'.get? "_k" = some (.u32 (UInt32.ofNat k)) ∧ (loc'.get? "_it").isSome ∧
  ∀ y, y ≠ "_j" → y ≠ "_s" → y ≠ "_k" → y ≠ "_it" → loc'.get? y = loc.get? y

theorem frame_set {loc loc' : Env} {x : Ident} {v : Value}
    (hx : x = "_j" ∨ x = "_s" ∨ x = "_k" ∨ x = "_it")
    (h : ∀ y, y ≠ "_j" → y ≠ "_s" → y ≠ "_k" → y ≠ "_it" → loc'.get? y = loc.get? y) :
    ∀ y, y ≠ "_j" → y ≠ "_s" → y ≠ "_k" → y ≠ "_it" → (loc'.set x v).get? y = loc.get? y := by
  intro y h1 h2 h3 h4
  have : y ≠ x := by rcases hx with rfl | rfl | rfl | rfl <;> assumption
  rw [Env.get?_set_ne _ this]; exact h y h1 h2 h3 h4

theorem get_set_self' {e : Env} {x : Ident} {v : Value} (h : (e.get? x).isSome) :
    (e.set x v).get? x = some v := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h; rw [Env.get?_set_self, hw]; rfl

/-- **The level loop**: from row `i < 2^31 - 1` in `src`, it leaves
`_j = off i`, `_s = 2^(lev i)`, `_k = lev i`, writing nothing else. -/
theorem ex_levSS {prog : Program} {cc : Cl} {m : Mem} {loc : Env} {src : Expr} {as : List Stmt}
    {Q : CSubset.Store → Outcome → Prop} {i : Nat} (hi : i < maxRows)
    (hsrc : evalExpr (m.toStore loc) src = .ok (.u32 (UInt32.ofNat i)))
    (hj : (loc.get? "_j").isSome) (hs : (loc.get? "_s").isSome) (hk : (loc.get? "_k").isSome)
    (hit : (loc.get? "_it").isSome)
    (K : ∀ loc', LevOut loc loc' (off i) (2 ^ lev i) (lev i) → Ex prog cc as (m.toStore loc') Q) :
    Ex prog cc (levSS src ++ as) (m.toStore loc) Q := by
  have hL := lev_le hi
  have hmax : i + 1 < 2 ^ 31 := by simp [maxRows] at hi; omega
  have hp1 := lev_pow_le i
  have hp2 := lt_lev_pow i
  simp only [levSS, List.cons_append, List.nil_append]
  refine s_var hj hsrc ?_
  refine s_var (by rw [Env.isSome_get?_set]; exact hs) (ev_lit_u32 _) ?_
  refine s_var (by rw [Env.isSome_get?_set, Env.isSome_get?_set]; exact hk) (ev_lit_u32 _) ?_
  let I (t : Nat) (σ : CSubset.Store) : Prop :=
    ∃ loc', σ = m.toStore loc' ∧ t ≤ lev i ∧ LevOut loc loc' (i + 1 - 2 ^ t) (2 ^ t) t
  let E (σ : CSubset.Store) : Prop := ∃ loc', σ = m.toStore loc' ∧ LevOut loc loc' (off i) (2 ^ lev i) (lev i)
  refine ex_forW_inv (n := nLevels) rfl I E ?_ ?_ ?_ (fun σ' ⟨loc', h1, h2⟩ => h1 ▸ K loc' h2)
  · rintro t σ ht ⟨loc', rfl, htl, hj', hs', hk', hit', hfr⟩
    rw [toStore_setLocal]
    have hpt : 2 ^ t ≤ 2 ^ lev i := pow_le_iff.2 htl
    have h0t := Nat.two_pow_pos t
    have hp30 : 2 ^ lev i ≤ 2 ^ 30 := pow_le_iff.2 hL
    have hj2 : (loc'.set "_it" (.u32 (UInt32.ofNat t))).get? "_j" = some (.u32 (UInt32.ofNat (i + 1 - 2 ^ t))) := by
      rw [Env.get?_set_ne _ (by decide)]; exact hj'
    have hs2 : (loc'.set "_it" (.u32 (UInt32.ofNat t))).get? "_s" = some (.u32 (UInt32.ofNat (2 ^ t))) := by
      rw [Env.get?_set_ne _ (by decide)]; exact hs'
    have hk2 : (loc'.set "_it" (.u32 (UInt32.ofNat t))).get? "_k" = some (.u32 (UInt32.ofNat t)) := by
      rw [Env.get?_set_ne _ (by decide)]; exact hk'
    have hfr2 := frame_set (v := .u32 (UInt32.ofNat t)) (Or.inr (Or.inr (Or.inr rfl))) hfr
    have hcmp : (2 ^ t ≤ i + 1 - 2 ^ t) ↔ t < lev i := by
      have e : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [Nat.pow_succ]; omega
      constructor
      · intro h
        have : 2 ^ (t + 1) < 2 ^ (lev i + 1) := by omega
        have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 this
        omega
      · intro h
        have : 2 ^ (t + 1) ≤ 2 ^ lev i := pow_le_iff.2 h
        omega
    have hg : evalExpr (m.toStore (loc'.set "_it" (.u32 (UInt32.ofNat t)))) (le (rv "_s") (rv "_j")) =
        .ok (.bool (decide (t < lev i))) := by
      refine (ev_bin_ok (by decide) (by decide) (ev_var hs2) (ev_var hj2) rfl).trans ?_
      congr 2
      exact decide_eq_decide.mpr ((u32_le (by omega) (by omega)).trans hcmp)
    by_cases hlt : t < lev i
    · refine Or.inr ⟨by rw [hg]; simp [hlt], ?_⟩
      have e : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [Nat.pow_succ]; omega
      have hle1 : 2 ^ (t + 1) ≤ 2 ^ lev i := pow_le_iff.2 hlt
      refine s_var (by rw [hj2]; rfl) (ev_bin_ok (by decide) (by decide) (ev_var hj2) (ev_var hs2) rfl) ?_
      have hj3 : ((loc'.set "_it" (.u32 (UInt32.ofNat t))).set "_j"
          (.u32 (UInt32.ofNat (i + 1 - 2 ^ t) - UInt32.ofNat (2 ^ t)))).get? "_s" = some (.u32 (UInt32.ofNat (2 ^ t))) := by
        rw [Env.get?_set_ne _ (by decide)]; exact hs2
      refine s_var (by rw [hj3]; rfl) (ev_bin_ok (by decide) (by decide) (ev_var hj3) (ev_var hj3) rfl) ?_
      have hk3 : (((loc'.set "_it" (.u32 (UInt32.ofNat t))).set "_j"
          (.u32 (UInt32.ofNat (i + 1 - 2 ^ t) - UInt32.ofNat (2 ^ t)))).set "_s"
          (.u32 (UInt32.ofNat (2 ^ t) + UInt32.ofNat (2 ^ t)))).get? "_k" = some (.u32 (UInt32.ofNat t)) := by
        rw [Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide)]; exact hk2
      refine s_var (by rw [hk3]; rfl) (ev_bin_ok (by decide) (by decide) (ev_var hk3) (ev_lit_u32 _) rfl) ?_
      refine ex_nil ⟨rfl, _, rfl, by omega, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide), Env.get?_set_self, hj2]
        simp only [Option.map_some]
        rw [u32_sub (by omega) (by omega)]
        congr 3; omega
      · rw [Env.get?_set_ne _ (by decide), Env.get?_set_self, Env.get?_set_ne _ (by decide), hs2]
        simp only [Option.map_some]
        rw [u32_add (by omega), ← e]
      · rw [Env.get?_set_self, hk3]
        simp only [Option.map_some]
        rw [show Nat.toUInt32 1 = UInt32.ofNat 1 from rfl, u32_add (by omega)]
      · rw [Env.isSome_get?_set, Env.isSome_get?_set, Env.isSome_get?_set, Env.isSome_get?_set]; exact hit'
      · exact frame_set (Or.inr (Or.inr (Or.inl rfl))) (frame_set (Or.inr (Or.inl rfl))
          (frame_set (Or.inl rfl) hfr2))
    · have ht' : t = lev i := by omega
      subst ht'
      refine Or.inl ⟨by rw [hg]; simp, _, rfl, hj2, hs2, hk2, ?_, hfr2⟩
      rw [Env.isSome_get?_set]; exact hit'
  · rintro σ ⟨loc', rfl, htl, -⟩
    simp [nLevels] at htl; omega
  · refine ⟨_, rfl, Nat.zero_le _, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide), Env.get?_set_self]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hj; rw [hw]; simp
    · rw [Env.get?_set_ne _ (by decide), Env.get?_set_self]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (show ((loc.set "_j" (.u32 (UInt32.ofNat i))).get? "_s").isSome by
        rw [Env.isSome_get?_set]; exact hs)
      rw [hw]; rfl
    · rw [Env.get?_set_self]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (show (((loc.set "_j" (.u32 (UInt32.ofNat i))).set "_s"
        (.u32 (Nat.toUInt32 1))).get? "_k").isSome by rw [Env.isSome_get?_set, Env.isSome_get?_set]; exact hk)
      rw [hw]; rfl
    · rw [Env.isSome_get?_set, Env.isSome_get?_set, Env.isSome_get?_set]; exact hit
    · exact frame_set (Or.inr (Or.inr (Or.inl rfl))) (frame_set (Or.inr (Or.inl rfl))
          (frame_set (Or.inl rfl) (fun _ _ _ _ _ => rfl)))

/-! ## `qFind`, `Find`, `Last` -/

/-- `parent->lary[_k]`, when the level pointer can be read. -/
theorem resolve_lvl {m : Mem} {loc : Env} {o : Path} {u : UInt32}
    (hpar : loc.get? "parent" = some (.ptr o)) (hk : loc.get? "_k" = some (.u32 u))
    (h : (readMem m (lvP c o u.toNat)).isSome) :
    resolve (m.toStore loc) (lvl c) = .ok (.glb (lvP c o u.toNat)) := by
  have e : lvP c o u.toNat = ⟨o.root, (o.steps ++ [.fld (lF c)]) ++ [.idx u.toNat]⟩ := by
    simp [Inlary.elemP]
  rw [e] at h ⊢
  have h1 : resolve (m.toStore loc) (c.pf "lary") = .ok (.glb (pathApp o [.fld (lF c)])) :=
    resolve_chain hpar [.fld (lF c)] (readMem_prefix h)
  have hs := resolve_step (s := .idx u.toNat) h1 (by simpa [pathApp] using h)
  have e2 : resolve (m.toStore loc) (lvl c) = resolve (m.toStore loc) (.idx (c.pf "lary") (.lit u.toNat)) := by
    simp only [lvl, resolve, evalIndex, Store.getLocal, Mem.toStore, hk, bind, Except.bind]
  rw [e2]; simpa [stepLV, pathApp] using hs

theorem levLs_const : ∀ ld ∈ levLs c, ConstInit ld.init := by
  intro ld hld
  simp only [levLs, List.mem_cons, List.not_mem_nil, or_false] at hld
  rcases hld with rfl | rfl | rfl | rfl | rfl <;>
    first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩

/-- After the level loop on row `i`: `_a = lary[lev i]` and the slot is `&(*_a)[off i]`. -/
theorem ex_slot {prog : Program} {cc : Cl} {m : Mem} {loc : Env} {o : Path} {Ls : List Nat} {es : List Row}
    {Q : CSubset.Store → Outcome → Prop} {as : List Stmt}
    (hr : RepL c structs m o Ls es) {i : Nat} (hi : lev i < Ls.length)
    (hpar : loc.get? "parent" = some (.ptr o)) (ha : (loc.get? "_a").isSome)
    (hout : LevOut loc0 loc (off i) (2 ^ lev i) (lev i))
    (K : ∀ loc', loc'.get? "_a" = some (.ptr ⟨.blk Ls[lev i], []⟩) → loc'.get? "_j" = loc.get? "_j" →
      (∀ y, y ≠ "_a" → loc'.get? y = loc.get? y) →
      evalExpr (m.toStore loc') (.addr (Tary.at_ "_a" "_j")) = .ok (.ptr (elemP Ls[lev i] (off i))) →
      Ex prog cc as (m.toStore loc') Q) :
    Ex prog cc (set (lv "_a") (.rd (lvl c)) :: as) (m.toStore loc) Q := by
  have hL : lev i < nLevels := by have := hr.nl; simp [nLevels]; omega
  have hk32 : (UInt32.ofNat (lev i)).toNat = lev i := Tary.u32_toNat (by simp [nLevels] at hL; omega)
  have hlv := hr.lvls (lev i) hL
  have hv : lvV Ls (lev i) = .ptr ⟨.blk Ls[lev i], []⟩ := by simp [lvV, List.getElem?_eq_getElem hi]
  rw [hv] at hlv
  have hres := resolve_lvl (c := c) hpar hout.2.2.1 (by rw [hk32, hlv]; rfl)
  rw [hk32] at hres
  refine s_var ha (Tary.ev_rd_path hres hlv) ?_
  have ha' := get_set_self' (v := .ptr ⟨.blk Ls[lev i], []⟩) ha
  have hj' : (loc.set "_a" (.ptr ⟨.blk Ls[lev i], []⟩)).get? "_j" = some (.u32 (UInt32.ofNat (off i))) := by
    rw [Env.get?_set_ne _ (by decide)]; exact hout.1
  have hoff : (UInt32.ofNat (off i)).toNat = off i := Tary.u32_toNat (by
    have := off_lt i; have : 2 ^ lev i ≤ 2 ^ 30 := pow_le_iff.2 (by have := hr.nl; omega); omega)
  have hrd := hr.elem_rd hi (off_lt i)
  rw [← hoff] at hrd
  have hev := Tary.ev_addr_at ha' hj' hrd
  rw [hoff] at hev
  exact K _ ha' (by rw [Env.get?_set_ne _ (by decide)]) (fun y hy => Env.get?_set_ne _ hy _) hev

/-- **`qFind(i)`**, `i < |es|`: row `i`'s address (`RepL.atL_row`); memory unchanged. -/
theorem qFind_spec {p : Program} (hlk : lookupFun p (c.fn "qFind") = .ok (qFindDef c))
    {m : Mem} {o : Path} {Ls : List Nat} {es : List Row} (hown : OwnerAt c o)
    (hr : RepL c structs m o Ls es) (i : UInt32) (hi : i.toNat < es.length) (d : Nat) :
    callAt p d m (c.fn "qFind") (argsV c o ++ [.u32 i]) = .ok (m, some (atL Ls i.toNat)) := by
  have hfr := frame_fnPV (ps := [("i", .scalar .u32)]) (vs := [.u32 i]) (ls := levLs c)
    (op := "qFind") (r := some c.eT)
    (body := levSS (rv "i") ++ [set (lv "_a") (.rd (lvl c)), ret (.addr (Tary.at_ "_a" "_j"))])
    hown (hr.glob hown) (by simp [levSS, blk, Stmt.block, stmtMentions, exprMentions, lvalMentions, lvl,
      FieldCtx.pf, fx, set, lv]) levLs_const rfl
  generalize hloc : frameOfV c o [("i", .scalar .u32)] [.u32 i] (levLs c) = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; simp only [levLs, Tary.arrL]; frame_get hown
  have hiv : loc.get? "i" = some (.u32 (UInt32.ofNat i.toNat)) := by
    rw [← hloc, UInt32.ofNat_toNat]; simp only [levLs, Tary.arrL]; frame_get hown
  have h_j : (loc.get? "_j").isSome := by rw [← hloc]; simp only [levLs, Tary.arrL]; frame_get hown
  have h_s : (loc.get? "_s").isSome := by rw [← hloc]; simp only [levLs, Tary.arrL]; frame_get hown
  have h_k : (loc.get? "_k").isSome := by rw [← hloc]; simp only [levLs, Tary.arrL]; frame_get hown
  have h_it : (loc.get? "_it").isSome := by rw [← hloc]; simp only [levLs, Tary.arrL]; frame_get hown
  have h_a : (loc.get? "_a").isSome := by rw [← hloc]; simp only [levLs, Tary.arrL]; frame_get hown
  have hmx := hr.bound
  refine callAt_val hlk hfr rfl ?_
  refine ex_levSS (by omega) (ev_var hiv) h_j h_s h_k h_it (fun loc1 hout => ?_)
  have hpar1 : loc1.get? "parent" = some (.ptr o) := by rw [hout.2.2.2.2 _ (by decide) (by decide) (by decide) (by decide)]; exact hpar
  have ha1 : (loc1.get? "_a").isSome := by rw [hout.2.2.2.2 _ (by decide) (by decide) (by decide) (by decide)]; exact h_a
  have hc := hr.cover _ hi
  refine ex_slot hr hc hpar1 ha1 hout (fun loc2 _ _ _ hev => ex_ret (x_ret_some hev) ⟨rfl, ?_⟩)
  simp [outV, atL, List.getElem?_eq_getElem hc]

/-- **`Find(i)`**: row `i`'s address when `i < |es|`, else `NULL`; memory unchanged. -/
theorem find_spec {p : Program} (hlk : lookupFun p (c.fn "Find") = .ok (findDef c))
    (hlkQ : lookupFun p (c.fn "qFind") = .ok (qFindDef c))
    {m : Mem} {o : Path} {Ls : List Nat} {es : List Row} (hown : OwnerAt c o)
    (hr : RepL c structs m o Ls es) (i : UInt32) (d : Nat) :
    callAt p (d + 1) m (c.fn "Find") (argsV c o ++ [.u32 i]) =
      .ok (m, some (if i.toNat < es.length then atL Ls i.toNat else .null)) := by
  have hfr := frame_fnPV (ps := [("i", .scalar .u32)]) (vs := [.u32 i]) (ls := [ptrL "_r" c.elem])
    (op := "Find") (r := some c.eT)
    (body := [ when (le (c.rpf "n") (rv "i")) [ret c.enul]
             , callTo "_r" (c.fn "qFind") (c.args ++ [rv "i"]), ret (rv "_r") ])
    hown (hr.glob hown) rfl (by simp [ptrL, nul, ConstInit]) rfl
  generalize hloc : frameOfV c o [("i", .scalar .u32)] [.u32 i] [ptrL "_r" c.elem] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have hiv : loc.get? "i" = some (.u32 i) := by rw [← hloc]; frame_get hown
  have h_r : (loc.get? "_r").isSome := by rw [← hloc]; frame_get hown
  have hlen := hr.len32
  have hle : evalExpr (m.toStore loc) (le (c.rpf "n") (rv "i")) = .ok (.bool (decide (es.length ≤ i.toNat))) := by
    refine (ev_bin_ok (by decide) (by decide) (ev_pq hpar hr.n) (ev_var hiv) rfl).trans ?_
    simp [UInt32.le_iff_toNat_le, hlen]
  refine callAt_val hlk hfr rfl ?_
  by_cases hlt : i.toNat < es.length
  · simp only [hlt, if_true]
    refine ex_when hle ?_
    simp only [show decide (es.length ≤ i.toNat) = false by simp; omega, if_false, Bool.false_eq_true,
      List.nil_append]
    refine ex_call_to h_r (args_eval hown hpar hiv) (qFind_spec hlkQ hown hr i hlt d) ?_
    exact ex_ret (x_ret_some (ev_var (get_set_self' h_r))) ⟨rfl, rfl⟩
  · simp only [hlt, if_false]
    refine ex_when hle ?_
    simp only [show decide (es.length ≤ i.toNat) = true by simp; omega, if_true, List.cons_append,
      List.nil_append]
    exact ex_ret (x_ret_some rfl) ⟨rfl, rfl⟩

/-- **`Last()`**: the last row's address, `NULL` when empty; memory unchanged. -/
theorem last_spec {p : Program} (hlk : lookupFun p (c.fn "Last") = .ok (lastDef c))
    (hlkF : lookupFun p (c.fn "Find") = .ok (findDef c))
    (hlkQ : lookupFun p (c.fn "qFind") = .ok (qFindDef c))
    {m : Mem} {o : Path} {Ls : List Nat} {es : List Row} (hown : OwnerAt c o)
    (hr : RepL c structs m o Ls es) (d : Nat) :
    callAt p (d + 2) m (c.fn "Last") (argsV c o) =
      .ok (m, some (if es.length = 0 then .null else atL Ls (es.length - 1))) := by
  have hfr := frame_fnPV (ps := []) (vs := []) (ls := [ptrL "_r" c.elem])
    (op := "Last") (r := some c.eT)
    (body := [callTo "_r" (c.fn "Find") (c.args ++ [sub (c.rpf "n") (u32l 1)]), ret (rv "_r")])
    hown (hr.glob hown) (by simp [blk, Stmt.block, stmtMentions, exprMentions, lvalMentions, FieldCtx.rpf,
      FieldCtx.pf, fx, sub, callTo]) (by simp [ptrL, nul, ConstInit]) rfl
  rw [List.append_nil] at hfr
  generalize hloc : frameOfV c o [] [] [ptrL "_r" c.elem] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have h_r : (loc.get? "_r").isSome := by rw [← hloc]; frame_get hown
  have hlen := hr.len32
  have hsub : evalExpr (m.toStore loc) (sub (c.rpf "n") (u32l 1)) =
      .ok (.u32 (UInt32.ofNat es.length - Nat.toUInt32 1)) :=
    ev_bin_ok (by decide) (by decide) (ev_pq hpar hr.n) rfl rfl
  refine callAt_val hlk hfr rfl ?_
  refine ex_call_to h_r (Tary.args_eval_e (c := c) hpar hsub) (find_spec hlkF hlkQ hown hr _ d) ?_
  refine ex_ret (x_ret_some (ev_var (get_set_self' h_r))) ⟨rfl, ?_⟩
  simp only [outV, Option.some.injEq]
  by_cases he : es.length = 0
  · simp only [he, if_true]
    rfl
  · have hl : 0 < es.length := by omega
    have e1 : UInt32.ofNat es.length - Nat.toUInt32 1 = UInt32.ofNat (es.length - 1) :=
      u32_sub hl (by have := hr.bound; simp [maxRows] at this; omega)
    rw [e1, Tary.u32_toNat (by have := hr.bound; simp [maxRows] at this; omega)]
    simp [he]; omega

/-! ## What the array depends on -/

/-- **`RepL` depends only on** the owner's `n`, its level pointers and the
level blocks: where those read as before, the rows (or a prefix of them,
with `n` set to its length) are still there. -/
theorem rep_reads {m m' : Mem} {o : Path} {Ls : List Nat} {es es' : List Row}
    (hr : RepL c structs m o Ls es)
    (hn : rdP m' o (nF c) = some (.u32 (UInt32.ofNat es'.length))) (hpre : es' <+: es)
    (hl : ∀ k < nLevels, readMem m' (lvP c o k) = readMem m (lvP c o k))
    (hb : ∀ k (h : k < Ls.length) s, readMem m' ⟨.blk Ls[k], s⟩ = readMem m ⟨.blk Ls[k], s⟩) :
    RepL c structs m' o Ls es' where
  n := hn
  bound := Nat.le_trans hpre.length_le hr.bound
  nl := hr.nl
  lvls k hk := by rw [hl k hk]; exact hr.lvls k hk
  cover i hi := hr.cover i (Nat.lt_of_lt_of_le hi hpre.length_le)
  arr k h := by
    obtain ⟨hA, hroot⟩ := hr.arr k h
    refine ⟨fun j hj => ⟨?_, fun w hw => ?_⟩, hroot⟩
    · have := (hA j hj).1; simp only [elemP] at this ⊢; rw [hb k h]; exact this
    · have := (hA j hj).2 w hw
      have e : pathApp (elemP Ls[k] j) w.1 = ⟨.blk Ls[k], [.idx j] ++ w.1⟩ := rfl
      rw [e] at this ⊢; rw [hb k h]; exact this
  nodup := hr.nodup
  rows i hi b hb' := by
    have hi' := Nat.lt_of_lt_of_le hi hpre.length_le
    rw [hpre.getElem hi, ← hr.rows i hi' b hb']
    have hc := hr.cover i hi'
    have hbe : b = Ls[lev i] := by rw [List.getElem?_eq_getElem hc] at hb'; exact (Option.some.inj hb').symm
    subst hbe
    simp only [leaves]
    refine List.map_congr_left (fun w _ => ?_)
    have e : pathApp (elemP Ls[lev i] (off i)) w.1 = ⟨.blk Ls[lev i], [.idx (off i)] ++ w.1⟩ := rfl
    rw [e, hb _ hc]

/-- Level pointers and the owner's `n` are apart. -/
theorem lvP_nF_disj (o : Path) (k : Nat) : (lvP c o k).overlaps (fldPath o (nF c)) = false := by
  have e1 : lvP c o k = pathApp o ([] ++ [.fld (lF c), .idx k]) := by simp [Inlary.elemP, pathApp]
  have e2 : fldPath o (nF c) = pathApp o ([] ++ [.fld (nF c)]) := by simp [fldPath, pathApp]
  rw [e1, e2]
  refine overlaps_pathApp ⟨fun ⟨u, hu⟩ => ?_, fun ⟨u, hu⟩ => ?_⟩
  · simp at hu; try exact nF_ne_lF c hu.1.symm
  · simp at hu; try exact nF_ne_lF c hu.1

theorem blk_owner_disj {o : Path} {b : Nat} (h : o.root ≠ .blk b) (s : List PathStep) (f : Ident) :
    (⟨.blk b, s⟩ : Path).overlaps (fldPath o f) = false :=
  overlaps_of_root_ne (by simpa [fldPath] using Ne.symm h)

/-- **Writing `n` alone**: the array is the prefix of that length. -/
theorem RepL.wrN {m : Mem} {o : Path} {Ls : List Nat} {es es' : List Row}
    (hr : RepL c structs m o Ls es) (hpre : es' <+: es) :
    RepL c structs (wrP m o (nF c) (.u32 (UInt32.ofNat es'.length))) o Ls es' :=
  rep_reads hr (rdP_wrP_self (by rw [hr.n]; rfl) _) hpre
    (fun k _ => readMem_wrP_of (by rw [overlaps_symm]; exact lvP_nF_disj o k))
    (fun k h s => readMem_wrP_of (by rw [overlaps_symm]; exact blk_owner_disj (hr.arr k h).2 s _))

end Amcc.Gen.Lary
