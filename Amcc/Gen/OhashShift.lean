import Amcc.Gen.OhashC

/-!
# The open `Thash`'s `Remove`: the slot array under writes, and the two loops

`Remove(row)` (`Amcc/Gen/Ohash.lean`) probes from the row's home slot to its
slot (`Ohash.slotF`), then closes the gap by backward shift (`Ohash.shiftF`),
moving each later slot of the cluster (row and cached hash together) into the
hole unless that would put it before its home slot. This module proves that
the C does what the model does, on the slot array:

* `TabF M b T hf`: `OhashC.Oh.Tab` with the rows' hashes a fixed function
  `hf` (the stored hashes before the call): the loops write only the slot
  array, so the rows' stored hashes do not move while they run, and fixing
  `hf` keeps the table's statement free of the memory being written.
* `tabF_set`, `tabF_clear`: writing a slot's row and hash, or clearing its
  row, is setting that slot of the table.
* the `u32` values the C computes for the next slot, the mask and the
  distance (`nextV`, `maskV`, `distV`);
* `search_loop`: the slot search ends at the slot holding the row
  (`Ohash.slotF`); `shift_loop`: the shift ends with the table
  `Ohash.shiftF` returns, before its hole is cleared.

Every name here is in `OhashC.Rem`, apart from the specification in
`OhashRemove.lean`.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.OhashC.Rem

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.RbtreeC (encPtr)
open Amcc.Gen.Ohash (wrap dist slot HashOK)

/-! ## Values -/

theorem toNat_ofNat {n : Nat} (h : n < 2 ^ 32) : (UInt32.ofNat n).toNat = n := toNat_ofNat_lt h

theorem pow_le {k : Nat} (hk : k ≤ 30) : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hk

/-- The mask, `S - 1`, as the C computes it from `slots_n`. -/
abbrev mk (k : Nat) : UInt32 := UInt32.ofNat (2 ^ k) - Nat.toUInt32 1

/-- `(i + 1) & (S - 1)`. -/
theorem nextV {k i : Nat} (hk : k ≤ 30) (hi : i < 2 ^ k) :
    (UInt32.ofNat i + Nat.toUInt32 1) &&& mk k = UInt32.ofNat (wrap (2 ^ k) i 1) := by
  have hp := pow_le hk
  have hS : 1 < 2 ^ k ∨ 2 ^ k = 1 := by
    rcases Nat.lt_or_ge 1 (2 ^ k) with h | h
    · exact Or.inl h
    · exact Or.inr (by have := Nat.two_pow_pos k; omega)
  apply UInt32.toNat_inj.mp
  have h1 := step_mask (i := UInt32.ofNat i) hk (by rw [toNat_ofNat (by omega)]; exact hi)
  rw [toNat_ofNat (by omega)] at h1
  rw [show mk k = UInt32.ofNat (2 ^ k) - 1 from rfl, show Nat.toUInt32 1 = (1 : UInt32) from rfl, h1]
  have hw : wrap (2 ^ k) i 1 < 2 ^ k := by
    unfold wrap; split <;> omega
  rw [toNat_ofNat (by omega)]

/-- `h & (S - 1)`. -/
theorem maskV {k : Nat} (hk : k ≤ 30) (h : UInt32) : h &&& mk k = UInt32.ofNat (h.toNat % 2 ^ k) := by
  have hp := pow_le hk
  apply UInt32.toNat_inj.mp
  rw [show mk k = UInt32.ofNat (2 ^ k) - 1 from rfl, ThashC.band_mask _ hk,
    toNat_ofNat (by have := Nat.mod_lt h.toNat (Nat.two_pow_pos k); omega)]

/-- `(y - x) & (S - 1)`. -/
theorem distV {k x y : Nat} (hk : k ≤ 30) (hx : x < 2 ^ k) (hy : y < 2 ^ k) :
    (UInt32.ofNat y - UInt32.ofNat x) &&& mk k = UInt32.ofNat (dist (2 ^ k) x y) := by
  have hp := pow_le hk
  apply UInt32.toNat_inj.mp
  have h1 := sub_mask (x := UInt32.ofNat x) (y := UInt32.ofNat y) hk (by rw [toNat_ofNat (by omega)]; exact hx)
    (by rw [toNat_ofNat (by omega)]; exact hy)
  rw [toNat_ofNat (by omega), toNat_ofNat (by omega)] at h1
  rw [show mk k = UInt32.ofNat (2 ^ k) - 1 from rfl, h1]
  have := Ohash.dist_lt (S := 2 ^ k) hx hy
  rw [toNat_ofNat (by omega)]

/-! ## The slot array under writes -/

/-- `Oh.Tab`, with the rows' hashes the function `hf`. -/
def TabF (M : Mem) (b : Nat) (T : List (Option Path)) (hf : Path → Nat) : Prop :=
  ∀ i < T.length, (readMem M (Tary.elemP b i)).isSome ∧ rdP M (Tary.elemP b i) Ohash.rowF = some (encPtr (slot T i)) ∧
    ∃ h : UInt32, rdP M (Tary.elemP b i) Ohash.hcF = some (.u32 h) ∧ ∀ a, slot T i = some a → h.toNat = hf a

theorem tab_iff (t : Oh) (M : Mem) (b : Nat) (T : List (Option Path)) : t.Tab M b T ↔ TabF M b T (t.hvN M) := Iff.rfl

theorem elem_ov {b i j : Nat} (h : i ≠ j) (f : Ident) : (fldPath (Tary.elemP b i) f).overlaps (Tary.elemP b j) = false := by
  simp [Path.overlaps, fldPath, Tary.elemP, List.isPrefixOf, Ne.symm h]

theorem elem_ov' {b i j : Nat} (h : i ≠ j) : (Tary.elemP b i).overlaps (Tary.elemP b j) = false := by
  simp [Path.overlaps, Tary.elemP, List.isPrefixOf, h, Ne.symm h]

theorem blk_ov {b i : Nat} {P : Path} (h : P.root ≠ .blk b) (f : Ident) :
    (fldPath (Tary.elemP b i) f).overlaps P = false :=
  ThashC.overlaps_root_ne (by simpa [fldPath, Tary.elemP] using Ne.symm h)

/-- After a write to field `f` of slot `i`, slot `i` can still be read. -/
theorem elem_rd_wrP {M : Mem} {b i : Nat} {f : Ident} (h : (rdP M (Tary.elemP b i) f).isSome) (w : Value) :
    (readMem (wrP M (Tary.elemP b i) f w) (Tary.elemP b i)).isSome := by
  have := rdP_wrP_self h w
  have h2 : (readMem (wrP M (Tary.elemP b i) f w) ⟨.blk b, [.idx i] ++ [.fld f]⟩).isSome := by
    show (rdP (wrP M (Tary.elemP b i) f w) (Tary.elemP b i) f).isSome
    rw [this]; rfl
  exact readMem_prefix h2

/-- A write to field `f` of slot `i`, read at slot `j` (`j = i` with another field, or `j ≠ i`). -/
theorem rd_slot_wrP {M : Mem} {b i j : Nat} {f g : Ident} (h : j ≠ i ∨ g ≠ f) (w : Value) :
    rdP (wrP M (Tary.elemP b i) f w) (Tary.elemP b j) g = rdP M (Tary.elemP b j) g := by
  rcases h with h | h
  · exact rdP_wrP_sep _ (elem_ov' (Ne.symm h)) _ _ _
  · by_cases e : j = i
    · subst e; exact rdP_wrP_fld _ _ h _
    · exact rdP_wrP_sep _ (elem_ov' (Ne.symm e)) _ _ _

theorem rd_elem_wrP {M : Mem} {b i j : Nat} {f : Ident} (h : j ≠ i) (w : Value) :
    readMem (wrP M (Tary.elemP b i) f w) (Tary.elemP b j) = readMem M (Tary.elemP b j) :=
  readMem_wrP_of (elem_ov (Ne.symm h) f)

theorem row_ne_hc : Ohash.rowF ≠ Ohash.hcF := by decide

/-- **Moving a row into slot `i`**: its row and hash fields written. -/
theorem tabF_set {M : Mem} {b : Nat} {T : List (Option Path)} {hf : Path → Nat} (ht : TabF M b T hf)
    {i : Nat} (hi : i < T.length) (v : Option Path) (h : UInt32) (hv : ∀ a, v = some a → h.toNat = hf a) :
    TabF (wrP (wrP M (Tary.elemP b i) Ohash.rowF (encPtr v)) (Tary.elemP b i) Ohash.hcF (.u32 h)) b (T.set i v) hf := by
  intro j hj
  rw [List.length_set] at hj
  obtain ⟨hr0, hrow0, h0, hh0, hhv0⟩ := ht j hj
  by_cases e : j = i
  · subst e
    obtain ⟨-, hrowi, hi0, hhi, -⟩ := ht j hi
    have hrw : (rdP M (Tary.elemP b j) Ohash.rowF).isSome := by rw [hrowi]; rfl
    have hhw : (rdP (wrP M (Tary.elemP b j) Ohash.rowF (encPtr v)) (Tary.elemP b j) Ohash.hcF).isSome := by
      rw [rd_slot_wrP (Or.inr row_ne_hc.symm), hhi]; rfl
    refine ⟨elem_rd_wrP hhw _, ?_, h, rdP_wrP_self hhw _, fun a ha => hv a (by rwa [Ohash.slot_set_self hi] at ha)⟩
    rw [rd_slot_wrP (Or.inr row_ne_hc), rdP_wrP_self hrw, Ohash.slot_set_self hi]
  · refine ⟨by rw [rd_elem_wrP e, rd_elem_wrP e]; exact hr0, ?_, h0, ?_, ?_⟩
    · rw [rd_slot_wrP (Or.inl e), rd_slot_wrP (Or.inl e), Ohash.slot_set_ne (Ne.symm e)]; exact hrow0
    · rw [rd_slot_wrP (Or.inl e), rd_slot_wrP (Or.inl e)]; exact hh0
    · intro a ha; rw [Ohash.slot_set_ne (Ne.symm e)] at ha; exact hhv0 a ha

/-- **Clearing slot `i`**: its row field `NULL`. -/
theorem tabF_clear {M : Mem} {b : Nat} {T : List (Option Path)} {hf : Path → Nat} (ht : TabF M b T hf)
    {i : Nat} (hi : i < T.length) :
    TabF (wrP M (Tary.elemP b i) Ohash.rowF .null) b (T.set i none) hf := by
  intro j hj
  rw [List.length_set] at hj
  obtain ⟨hr0, hrow0, h0, hh0, hhv0⟩ := ht j hj
  by_cases e : j = i
  · subst e
    have hrw : (rdP M (Tary.elemP b j) Ohash.rowF).isSome := by rw [hrow0]; rfl
    refine ⟨elem_rd_wrP hrw _, ?_, h0, by rw [rd_slot_wrP (Or.inr row_ne_hc.symm)]; exact hh0,
      fun a ha => by rw [Ohash.slot_set_self hi] at ha; cases ha⟩
    rw [rdP_wrP_self hrw, Ohash.slot_set_self hi]; rfl
  · refine ⟨by rw [rd_elem_wrP e]; exact hr0, ?_, h0, by rw [rd_slot_wrP (Or.inl e)]; exact hh0, ?_⟩
    · rw [rd_slot_wrP (Or.inl e), Ohash.slot_set_ne (Ne.symm e)]; exact hrow0
    · intro a ha; rw [Ohash.slot_set_ne (Ne.symm e)] at ha; exact hhv0 a ha

/-- A slot write leaves everything outside the block. -/
theorem out_wrP {M : Mem} {b i : Nat} {f : Ident} (w : Value) {P : Path} (h : P.root ≠ .blk b) :
    readMem (wrP M (Tary.elemP b i) f w) P = readMem M P :=
  readMem_wrP_of (blk_ov h f)

/-! ## The frame's locals -/

theorem set_self {e : Env} {x : Ident} {v : Value} (h : (e.get? x).isSome) : (e.set x v).get? x = some v := by
  rw [Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h; rw [hw]; rfl

/-- The locals `Remove`'s loops change. -/
def scratch : List Ident := ["_h", "_i", "_j", "_hole", "_it", "_bd", "_e"]

/-- What stays put in `Remove`'s frame while it runs: the owner, the row, the
slot array and the mask; and every scratch local is bound. -/
def Fix (o q : Path) (b k : Nat) (loc : Env) : Prop :=
  loc.get? "parent" = some (.ptr o) ∧ loc.get? "row" = some (.ptr q) ∧ loc.get? "_s" = some (.ptr ⟨.blk b, []⟩) ∧
    loc.get? "_m" = some (.u32 (mk k)) ∧ ∀ y ∈ scratch, (loc.get? y).isSome

theorem Fix.set {o q : Path} {b k : Nat} {loc : Env} (h : Fix o q b k loc) {x : Ident} (hx : x ∈ scratch) (v : Value) :
    Fix o q b k (loc.set x v) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hp : "parent" ≠ x ∧ "row" ≠ x ∧ "_s" ≠ x ∧ "_m" ≠ x := by
    simp only [scratch, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact ⟨by rw [Env.get?_set_ne _ hp.1]; exact h1, by rw [Env.get?_set_ne _ hp.2.1]; exact h2,
    by rw [Env.get?_set_ne _ hp.2.2.1]; exact h3, by rw [Env.get?_set_ne _ hp.2.2.2]; exact h4,
    fun y hy => by rw [Env.isSome_get?_set]; exact h5 y hy⟩

theorem Fix.get {o q : Path} {b k : Nat} {loc : Env} (h : Fix o q b k loc) {x : Ident} (hx : x ∈ scratch) {v : Value} :
    (loc.set x v).get? x = some v := set_self (h.2.2.2.2 x hx)

/-! ## Reading slots by number -/

theorem ev_slotN {m : Mem} {loc : Env} {s i : Ident} {b n : Nat} (f : Ident) {v : Value} (hn : n < 2 ^ 32)
    (hs : loc.get? s = some (.ptr ⟨.blk b, []⟩)) (hi : loc.get? i = some (.u32 (UInt32.ofNat n)))
    (h : rdP m (Tary.elemP b n) f = some v) :
    evalExpr (m.toStore loc) (.rd (.fld (Ohash.at_ s i) f)) = .ok v :=
  ev_slot f hs hi (by rw [toNat_ofNat hn]; exact h)

theorem x_set_slotN {p : Program} {c : Cl} {m : Mem} {loc : Env} {s i : Ident} {b n : Nat} (f : Ident) {e : Expr}
    {w : Value} (hn : n < 2 ^ 32) (hs : loc.get? s = some (.ptr ⟨.blk b, []⟩))
    (hi : loc.get? i = some (.u32 (UInt32.ofNat n)))
    (h : (rdP m (Tary.elemP b n) f).isSome) (he : evalExpr (m.toStore loc) e = .ok w) :
    execAt p c (.assign (.fld (Ohash.at_ s i) f) e) (m.toStore loc) =
      .ok ((wrP m (Tary.elemP b n) f w).toStore loc, .normal) := by
  have := x_set_slot (p := p) (c := c) f hs hi (by rw [toNat_ofNat hn]; exact h) he
  rwa [toNat_ofNat hn] at this

/-- `(x + 1) & _m`, for `x` a slot. -/
theorem ev_next {m : Mem} {loc : Env} {o q : Path} {b k i : Nat} {x : Ident} (hk : k ≤ 30) (hfx : Fix o q b k loc)
    (hi : i < 2 ^ k) (hx : loc.get? x = some (.u32 (UInt32.ofNat i))) :
    evalExpr (m.toStore loc) (Ohash.nextE x) = .ok (.u32 (UInt32.ofNat (wrap (2 ^ k) i 1))) :=
  ev_bin_ok (by decide) (by decide) (ev_bin_ok (by decide) (by decide) (ev_var hx) rfl rfl) (ev_var hfx.2.2.2.1)
    (by rw [← nextV hk hi]; rfl)

theorem bin_le_ofNat {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    evalBin .le (.u32 (UInt32.ofNat x)) (.u32 (UInt32.ofNat y)) = .ok (.bool (decide (x ≤ y))) := by
  have : (UInt32.ofNat x ≤ UInt32.ofNat y) ↔ x ≤ y := by
    rw [UInt32.le_iff_toNat_le, toNat_ofNat hx, toNat_ofNat hy]
  simp only [evalBin]
  simp [this]

/-! ## The slot search -/

/-- **The slot search** (`Remove`'s first loop) ends at the slot the model's
`Ohash.slotF` returns, the memory untouched. -/
theorem search_loop {p : Program} {cc : Cl} {as : List Stmt} {Q : CSubset.Store → Outcome → Prop}
    {m : Mem} {loc : Env} {o q : Path} {b k : Nat} {T : List (Option Path)} {hf : Path → Nat}
    (hk : k ≤ 30) (hT : T.length = 2 ^ k) (ht : TabF m b T hf) (hfix : Fix o q b k loc)
    {N : UInt32} (hbd : loc.get? "_bd" = some (.u32 N))
    {i0 n r : Nat} (hl : loopN (Ohash.slotBody T q) (fun _ => none) n i0 = some r) (hn : n ≤ N.toNat)
    (hi0 : i0 < 2 ^ k) (hloci : loc.get? "_i" = some (.u32 (UInt32.ofNat i0)))
    (hloce : loc.get? "_e" = some (encPtr (slot T i0)))
    (kk : ∀ loc', Fix o q b k loc' → loc'.get? "_i" = some (.u32 (UInt32.ofNat r)) → r < 2 ^ k →
      slot T r = some q → loc'.get? "_bd" = some (.u32 N) → Ex p cc as (m.toStore loc') Q) :
    Ex p cc (loopW "_it" (.var "_bd") (ne (rv "_e") (rv "row")) Ohash.stepSS :: as) (m.toStore loc) Q := by
  have hp := pow_le hk
  refine ex_forW_sim (evalIndex_var hbd) (Ohash.slotBody T q)
    (fun i σ => ∃ loc', σ = m.toStore loc' ∧ Fix o q b k loc' ∧ loc'.get? "_i" = some (.u32 (UInt32.ofNat i)) ∧
      loc'.get? "_e" = some (encPtr (slot T i)) ∧ i < 2 ^ k ∧ loc'.get? "_bd" = some (.u32 N))
    (fun r σ => ∃ loc', σ = m.toStore loc' ∧ Fix o q b k loc' ∧ loc'.get? "_i" = some (.u32 (UInt32.ofNat r)) ∧
      r < 2 ^ k ∧ slot T r = some q ∧ loc'.get? "_bd" = some (.u32 N))
    ?_ hl hn ⟨loc, rfl, hfix, hloci, hloce, hi0, hbd⟩ (fun σ' ⟨loc', e, h1, h2, h3, h4, h5⟩ => e ▸ kk loc' h1 h2 h3 h4 h5)
  rintro i σ j ⟨loc', rfl, hfx, hi, he, hil, hb⟩
  rw [toStore_setLocal]
  have hit : "_it" ∈ scratch := by decide
  have hfx' := hfx.set hit (.u32 (UInt32.ofNat j))
  have hi' : (loc'.set "_it" (.u32 (UInt32.ofNat j))).get? "_i" = some (.u32 (UInt32.ofNat i)) := by
    rw [Env.get?_set_ne _ (by decide)]; exact hi
  have he' : (loc'.set "_it" (.u32 (UInt32.ofNat j))).get? "_e" = some (encPtr (slot T i)) := by
    rw [Env.get?_set_ne _ (by decide)]; exact he
  have hb' : (loc'.set "_it" (.u32 (UInt32.ofNat j))).get? "_bd" = some (.u32 N) := by
    rw [Env.get?_set_ne _ (by decide)]; exact hb
  have hg : evalExpr (m.toStore (loc'.set "_it" (.u32 (UInt32.ofNat j)))) (ne (rv "_e") (rv "row")) =
      .ok (.bool (decide (slot T i ≠ some q))) :=
    ev_bin_ok (by decide) (by decide) (ev_var he') (ev_var hfx'.2.1) (ThashC.bin_ne_encPtr _ (some q))
  have hgs : T[i]? = some (slot T i) := Ohash.getElem?_slot (by rw [hT]; exact hil)
  refine ⟨fun r' hr' => ?_, fun s' hs' => ?_⟩
  · simp only [Ohash.slotBody, hgs] at hr'
    split at hr'
    · rename_i hsq
      cases hr'
      refine ⟨by rw [hg]; simp [hsq], _, rfl, hfx', hi', hil, hsq, hb'⟩
    · cases hr'
  · simp only [Ohash.slotBody, hgs] at hs'
    split at hs'
    · cases hs'
    · rename_i hsq
      cases hs'
      refine ⟨by rw [hg]; simp [hsq], ?_⟩
      rw [hT]
      have hw : wrap (2 ^ k) i 1 < 2 ^ k := by
        have := Nat.two_pow_pos k
        unfold wrap; split <;> omega
      have hx1 := ev_next (m := m) hk hfx' hil hi'
      refine s_var (hfx'.2.2.2.2 "_i" (by decide)) hx1 ?_
      have hfx2 := hfx'.set (x := "_i") (by decide) (.u32 (UInt32.ofNat (wrap (2 ^ k) i 1)))
      have hi2 := hfx'.get (x := "_i") (by decide) (v := .u32 (UInt32.ofNat (wrap (2 ^ k) i 1)))
      obtain ⟨-, hrow, -⟩ := ht _ (by rw [hT]; exact hw)
      refine s_var (hfx2.2.2.2.2 "_e" (by decide))
        (ev_slotN Ohash.rowF (by omega) hfx2.2.2.1 hi2 hrow) (ex_nil ⟨rfl, _, rfl, hfx2.set (by decide) _, ?_, ?_, hw, ?_⟩)
      · rw [Env.get?_set_ne _ (by decide)]; exact hi2
      · exact set_self (hfx2.2.2.2.2 "_e" (by decide))
      · rw [Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide)]; exact hb'

/-! ## The backward shift -/

open Ohash in
/-- The shift's body, as `Remove` writes it. -/
def shiftSS : List Stmt :=
  [ set (lv "_h") (.rd (hcAt "_s" "_j"))
  , when (le (.bin .band (sub (rv "_j") (rv "_hole")) (rv "_m"))
             (.bin .band (sub (rv "_j") (.bin .band (rv "_h") (rv "_m"))) (rv "_m")))
    [ set (rowAt "_s" "_hole") (rv "_e")
    , set (hcAt "_s" "_hole") (rv "_h")
    , set (lv "_hole") (rv "_j") ]
  , set (lv "_j") (nextE "_j")
  , set (lv "_e") (.rd (rowAt "_s" "_j")) ]

/-- The end of each shift step: the next slot and its row. -/
theorem shift_tail {p : Program} {cc : Cl} {Q : CSubset.Store → Outcome → Prop} {M : Mem} {L : Env}
    {o q : Path} {b k j : Nat} {T : List (Option Path)} {hf : Path → Nat}
    (hk : k ≤ 30) (hT : T.length = 2 ^ k) (ht : TabF M b T hf) (hfx : Fix o q b k L) (hj : j < 2 ^ k)
    (hjl : L.get? "_j" = some (.u32 (UInt32.ofNat j)))
    (kk : ∀ loc', Fix o q b k loc' → loc'.get? "_j" = some (.u32 (UInt32.ofNat (wrap (2 ^ k) j 1))) →
      loc'.get? "_e" = some (encPtr (slot T (wrap (2 ^ k) j 1))) →
      (∀ y, y ≠ "_j" → y ≠ "_e" → loc'.get? y = L.get? y) → Q (M.toStore loc') .normal) :
    Ex p cc [set (lv "_j") (Ohash.nextE "_j"), set (lv "_e") (.rd (Ohash.rowAt "_s" "_j"))] (M.toStore L) Q := by
  have hp := pow_le hk
  have hw : wrap (2 ^ k) j 1 < 2 ^ k := by
    have := Nat.two_pow_pos k
    unfold wrap; split <;> omega
  refine s_var (hfx.2.2.2.2 "_j" (by decide)) (ev_next hk hfx hj hjl) ?_
  have hfx2 := hfx.set (x := "_j") (by decide) (.u32 (UInt32.ofNat (wrap (2 ^ k) j 1)))
  have hj2 := hfx.get (x := "_j") (by decide) (v := .u32 (UInt32.ofNat (wrap (2 ^ k) j 1)))
  obtain ⟨-, hrow, -⟩ := ht _ (by rw [hT]; exact hw)
  refine s_var (hfx2.2.2.2.2 "_e" (by decide)) (ev_slotN Ohash.rowF (by omega) hfx2.2.2.1 hj2 hrow)
    (ex_nil (kk _ (hfx2.set (by decide) _) (by rw [Env.get?_set_ne _ (by decide)]; exact hj2)
      (set_self (hfx2.2.2.2.2 "_e" (by decide))) (fun y h1 h2 => by
        rw [Env.get?_set_ne _ h2, Env.get?_set_ne _ h1])))

/-- **The backward shift** (`Remove`'s second loop, and the clearing of the
hole after it) ends with the table the model's `Ohash.shiftF` returns,
having written only the slot array (which stays an array of slot records). -/
theorem shift_loop {p : Program} {cc : Cl} {as : List Stmt} {Q : CSubset.Store → Outcome → Prop}
    {m : Mem} {loc : Env} {o q : Path} {b k : Nat} {T0 : List (Option Path)} {hf : Path → Nat} (e : Ident)
    (hk : k ≤ 30) (hT : T0.length = 2 ^ k) (ht : TabF m b T0 hf) (hsl0 : Slots m b (2 ^ k))
    (hfix : Fix o q b k loc) {N : UInt32} (hbd : loc.get? "_bd" = some (.u32 N))
    {i0 n : Nat} {r : List (Option Path)} (hl : loopN (Ohash.shiftBody hf) (fun _ => none) n (T0, i0, i0) = some r)
    (hn : n ≤ N.toNat) (hi0 : i0 < 2 ^ k) (hhole : loc.get? "_hole" = some (.u32 (UInt32.ofNat i0)))
    (hj : loc.get? "_j" = some (.u32 (UInt32.ofNat (wrap (2 ^ k) i0 1))))
    (he : loc.get? "_e" = some (encPtr (slot T0 (wrap (2 ^ k) i0 1))))
    (kk : ∀ M loc', Fix o q b k loc' → TabF M b r hf → r.length = 2 ^ k → Slots M b (2 ^ k) →
      (∀ P, P.root ≠ .blk b → readMem M P = readMem m P) → M.next = m.next → Ex p cc as (M.toStore loc') Q) :
    Ex p cc (loopW "_it" (.var "_bd") (notNull "_e" e) shiftSS :: set (Ohash.rowAt "_s" "_hole") (nul e) :: as)
      (m.toStore loc) Q := by
  have hp := pow_le hk
  have hw : ∀ j, j < 2 ^ k → wrap (2 ^ k) j 1 < 2 ^ k := fun j hj => by
    have := Nat.two_pow_pos k
    unfold wrap; split <;> omega
  refine ex_forW_sim (evalIndex_var hbd) (Ohash.shiftBody hf)
    (fun s σ => ∃ M loc', σ = M.toStore loc' ∧ Fix o q b k loc' ∧ TabF M b s.1 hf ∧ s.1.length = 2 ^ k ∧
      Slots M b (2 ^ k) ∧ s.2.1 < 2 ^ k ∧ s.2.2 < 2 ^ k ∧ loc'.get? "_hole" = some (.u32 (UInt32.ofNat s.2.1)) ∧
      loc'.get? "_j" = some (.u32 (UInt32.ofNat (wrap (2 ^ k) s.2.2 1))) ∧
      loc'.get? "_e" = some (encPtr (slot s.1 (wrap (2 ^ k) s.2.2 1))) ∧
      (∀ P, P.root ≠ .blk b → readMem M P = readMem m P) ∧ M.next = m.next ∧ loc'.get? "_bd" = some (.u32 N))
    (fun r σ => ∃ M loc' T h, σ = M.toStore loc' ∧ Fix o q b k loc' ∧ TabF M b T hf ∧ T.length = 2 ^ k ∧
      Slots M b (2 ^ k) ∧ h < 2 ^ k ∧ r = T.set h none ∧ loc'.get? "_hole" = some (.u32 (UInt32.ofNat h)) ∧
      (∀ P, P.root ≠ .blk b → readMem M P = readMem m P) ∧ M.next = m.next)
    ?_ hl hn ⟨m, loc, rfl, hfix, ht, hT, hsl0, hi0, hi0, hhole, hj, he, fun _ _ => rfl, rfl, hbd⟩ ?_
  · rintro ⟨T, hole, j⟩ σ jj ⟨M, loc', rfl, hfx, ht', hTl, hsl, hhl, hjl, hho, hjj, hee, hin, hnx, hb⟩
    simp only at ht' hTl hhl hjl hho hjj hee
    rw [toStore_setLocal]
    have hfx' := hfx.set (x := "_it") (by decide) (.u32 (UInt32.ofNat jj))
    generalize hL : loc'.set "_it" (.u32 (UInt32.ofNat jj)) = L at hfx'
    have hLo : ∀ y, y ≠ "_it" → L.get? y = loc'.get? y := fun y hy => by rw [← hL, Env.get?_set_ne _ hy]
    have hho' := (hLo "_hole" (by decide)).trans hho
    have hjj' := (hLo "_j" (by decide)).trans hjj
    have hee' := (hLo "_e" (by decide)).trans hee
    have hb' := (hLo "_bd" (by decide)).trans hb
    have hj' := hw j hjl
    have hgs : T[wrap (2 ^ k) j 1]? = some (slot T (wrap (2 ^ k) j 1)) :=
      Ohash.getElem?_slot (by rw [hTl]; exact hj')
    have hg : evalExpr (M.toStore L) (notNull "_e" e) = .ok (.bool (slot T (wrap (2 ^ k) j 1)).isSome) :=
      ev_bin_ok (by decide) (by decide) (ev_var hee') rfl (RbtreeC.bin_ne_encPtr_null _)
    refine ⟨fun r' hr' => ?_, fun s' hs' => ?_⟩
    · simp only [Ohash.shiftBody, hTl, hgs] at hr'
      cases hsl' : slot T (wrap (2 ^ k) j 1) with
      | some _ => rw [hsl'] at hr'; simp only at hr'; split at hr' <;> cases hr'
      | none =>
        rw [hsl'] at hr'
        cases hr'
        exact ⟨by rw [hg, hsl']; rfl, M, L, T, hole, rfl, hfx', ht', hTl, hsl, hhl, rfl, hho', hin, hnx⟩
    · simp only [Ohash.shiftBody, hTl, hgs] at hs'
      cases hsl' : slot T (wrap (2 ^ k) j 1) with
      | none => rw [hsl'] at hs'; cases hs'
      | some q' =>
        rw [hsl'] at hs'
        simp only at hs'
        refine ⟨by rw [hg, hsl']; rfl, ?_⟩
        -- the slot's cached hash
        obtain ⟨-, -, h', hh', hhv⟩ := ht' _ (by rw [hTl]; exact hj')
        have hq' : h'.toNat = hf q' := hhv q' hsl'
        refine s_var (hfx'.2.2.2.2 "_h" (by decide)) (ev_slotN Ohash.hcF (by omega) hfx'.2.2.1 hjj' hh') ?_
        have hfx2 := hfx'.set (x := "_h") (by decide) (.u32 h')
        have hh2 := hfx'.get (x := "_h") (by decide) (v := .u32 h')
        have hL2 : ∀ y, y ≠ "_h" → (L.set "_h" (.u32 h')).get? y = L.get? y := fun y hy => Env.get?_set_ne _ hy _
        have hm2 := hfx2.2.2.2.1
        have hho2 := (hL2 "_hole" (by decide)).trans hho'
        have hjj2 := (hL2 "_j" (by decide)).trans hjj'
        have hee2 := (hL2 "_e" (by decide)).trans hee'
        have hb2 := (hL2 "_bd" (by decide)).trans hb'
        have hmod : h'.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
        have hA : evalExpr (M.toStore (L.set "_h" (.u32 h')))
            (.bin .band (sub (rv "_j") (rv "_hole")) (rv "_m")) =
            .ok (.u32 (UInt32.ofNat (dist (2 ^ k) hole (wrap (2 ^ k) j 1)))) :=
          ev_bin_ok (by decide) (by decide) (ev_bin_ok (by decide) (by decide) (ev_var hjj2) (ev_var hho2) rfl)
            (ev_var hm2) (by rw [← distV hk hhl hj']; rfl)
        have hM : evalExpr (M.toStore (L.set "_h" (.u32 h'))) (.bin .band (rv "_h") (rv "_m")) =
            .ok (.u32 (UInt32.ofNat (h'.toNat % 2 ^ k))) :=
          ev_bin_ok (by decide) (by decide) (ev_var hh2) (ev_var hm2) (by rw [← maskV hk]; rfl)
        have hB : evalExpr (M.toStore (L.set "_h" (.u32 h')))
            (.bin .band (sub (rv "_j") (.bin .band (rv "_h") (rv "_m"))) (rv "_m")) =
            .ok (.u32 (UInt32.ofNat (dist (2 ^ k) (h'.toNat % 2 ^ k) (wrap (2 ^ k) j 1)))) :=
          ev_bin_ok (by decide) (by decide) (ev_bin_ok (by decide) (by decide) (ev_var hjj2) hM rfl)
            (ev_var hm2) (by rw [← distV hk hmod hj']; rfl)
        have hd1 := Ohash.dist_lt (S := 2 ^ k) hhl hj'
        have hd2 := Ohash.dist_lt (S := 2 ^ k) hmod hj'
        have hhome : Ohash.home T hf q' = h'.toNat % 2 ^ k := by simp [Ohash.home, hTl, hq']
        have hC : evalExpr (M.toStore (L.set "_h" (.u32 h')))
            (le (.bin .band (sub (rv "_j") (rv "_hole")) (rv "_m"))
              (.bin .band (sub (rv "_j") (.bin .band (rv "_h") (rv "_m"))) (rv "_m"))) =
            .ok (.bool (decide (dist (2 ^ k) hole (wrap (2 ^ k) j 1) ≤
              dist (2 ^ k) (Ohash.home T hf q') (wrap (2 ^ k) j 1)))) := by
          rw [hhome]
          exact ev_bin_ok (by decide) (by decide) hA hB (bin_le_ofNat (by omega) (by omega))
        refine ex_whenB hC (fun hc => ?_) (fun hc => ?_)
        · -- the row moves into the hole
          have hc' : dist (2 ^ k) hole (wrap (2 ^ k) j 1) ≤
              dist (2 ^ k) (Ohash.home T hf q') (wrap (2 ^ k) j 1) := by simpa using hc
          rw [if_pos hc'] at hs'
          cases hs'
          obtain ⟨-, hrowh, hh0, hhh, -⟩ := ht' _ (by rw [hTl]; exact hhl)
          rw [hsl'] at hee2
          have hrr : (rdP M (Tary.elemP b hole) Ohash.rowF).isSome := by rw [hrowh]; rfl
          refine ex_cons (x_set_slotN Ohash.rowF (by omega) hfx2.2.2.1 hho2 hrr (ev_var hee2)) ?_
          have hhr : (rdP (wrP M (Tary.elemP b hole) Ohash.rowF (encPtr (some q'))) (Tary.elemP b hole)
              Ohash.hcF).isSome := by
            rw [rd_slot_wrP (Or.inr row_ne_hc.symm), hhh]; rfl
          refine ex_cons (x_set_slotN Ohash.hcF (by omega) hfx2.2.2.1 hho2 hhr (ev_var hh2)) ?_
          have ht2 := tabF_set ht' (by rw [hTl]; exact hhl) (some q') h' (fun a ha => by cases ha; exact hq')
          have hsl2 : Slots (wrP (wrP M (Tary.elemP b hole) Ohash.rowF (encPtr (some q'))) (Tary.elemP b hole)
              Ohash.hcF (.u32 h')) b (2 ^ k) :=
            (hsl.wrP_slot (by decide) (by simp [LeafV, RbtreeC.encPtr])).wrP_slot (by decide) (by simp [LeafV])
          refine s_var (hfx2.2.2.2.2 "_hole" (by decide)) (ev_var hjj2) ?_
          have hfx3 := hfx2.set (x := "_hole") (by decide) (.u32 (UInt32.ofNat (wrap (2 ^ k) j 1)))
          refine shift_tail hk (by rw [List.length_set, hTl]) ht2 hfx3 hj'
            (by rw [Env.get?_set_ne _ (by decide)]; exact hjj2) (fun loc'' hf4 hj4 he4 hfr => ?_)
          refine ⟨rfl, _, loc'', rfl, hf4, ht2, by rw [List.length_set, hTl], hsl2, hj', hj', ?_, hj4, he4,
            fun P hP => by rw [out_wrP _ hP, out_wrP _ hP]; exact hin P hP, by simp [wrP_next, hnx], ?_⟩
          · rw [hfr _ (by decide) (by decide)]; exact hfx2.get (x := "_hole") (by decide)
          · rw [hfr _ (by decide) (by decide), Env.get?_set_ne _ (by decide)]; exact hb2
        · -- it stays
          have hc' : ¬ dist (2 ^ k) hole (wrap (2 ^ k) j 1) ≤
              dist (2 ^ k) (Ohash.home T hf q') (wrap (2 ^ k) j 1) := by simpa using hc
          rw [if_neg hc'] at hs'
          cases hs'
          refine shift_tail hk hTl ht' hfx2 hj' hjj2 (fun loc'' hf4 hj4 he4 hfr => ?_)
          refine ⟨rfl, _, loc'', rfl, hf4, ht', hTl, hsl, hhl, hj', ?_, hj4, he4, hin, hnx, ?_⟩
          · rw [hfr _ (by decide) (by decide)]; exact hho2
          · rw [hfr _ (by decide) (by decide)]; exact hb2
  · rintro σ' ⟨M, loc', T, h, rfl, hfx, ht', hTl, hsl, hhl, rfl, hho, hin, hnx⟩
    obtain ⟨-, hrowh, -⟩ := ht' _ (by rw [hTl]; exact hhl)
    have hrr : (rdP M (Tary.elemP b h) Ohash.rowF).isSome := by rw [hrowh]; rfl
    refine ex_cons (x_set_slotN Ohash.rowF (by omega) hfx.2.2.1 hho hrr rfl) ?_
    exact kk _ _ hfx (tabF_clear ht' (by rw [hTl]; exact hhl)) (by rw [List.length_set, hTl])
      (hsl.wrP_slot (by decide) (by simp [LeafV])) (fun P hP => by rw [out_wrP _ hP]; exact hin P hP)
      (by rw [wrP_next]; exact hnx)

end Amcc.Gen.OhashC.Rem
