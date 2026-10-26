import Amcc.Gen.OhashShift

/-!
# The open `Thash`'s `Remove`

`Remove(o, q)`, `q` in the set: the slot search finds `q`'s slot
(`Rem.search_loop`, the model's `Ohash.slot_spec`), the backward shift closes
the gap (`Rem.shift_loop`, `Ohash.shift_spec`), then `q`'s flag is cleared
and the count goes down. The memory then holds `rs.erase q`; only the slot
array, `q`'s flag and the owner's count are written, so the slot array, its
length and `q`'s stored hash and key are as they were — what `XrefIx` needs
to put `q` back in.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.OhashC

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.RbtreeC (encPtr)
open Amcc.Gen.Rbtree (SepOn)
open Amcc.Gen.ThashC (hashV)
open Amcc.Gen.Ohash (wrap dist slot HashOK)

namespace Rem

/-- The names `Remove` writes are apart from those it keeps (from `Valid`). -/
structure Distinct (t : Oh) : Prop where
  inl_cnt : t.inl ≠ t.cnt
  sE_cnt : t.sE ≠ t.cnt
  sN_cnt : t.sN ≠ t.cnt
  sE_inl : t.sE ≠ t.inl
  sN_inl : t.sN ≠ t.inl
  hv_inl : t.hv ≠ t.inl
  key_inl : t.key ≠ t.inl
  hv_cnt : t.hv ≠ t.cnt
  key_cnt : t.key ≠ t.cnt

theorem distinct {t : Oh} (hv : t.Valid) : Distinct t := by
  unfold Oh.Valid Oh.rowFields Oh.parFields at hv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> rw [e] at hv <;> simp at hv

/-- The statements under `if (row->in)`. -/
def innerSS (t : Oh) : List Stmt :=
  [ set (lv "_m") (sub (t.c.rpf "slots_n") (u32l 1))
  , set (lv "_s") (t.c.rpf "slots")
  , set (lv "_i") (.bin .band (rf "row" (Ohash.hashF t.c)) (rv "_m"))
  , set (lv "_e") (.rd (Ohash.rowAt "_s" "_i"))
  , set (lv "_bd") (add (t.c.rpf "n") (u32l 1))
  , loopW "_it" (.var "_bd") (ne (rv "_e") (rv "row")) Ohash.stepSS
  , set (lv "_hole") (rv "_i")
  , set (lv "_j") (Ohash.nextE "_i")
  , set (lv "_e") (.rd (Ohash.rowAt "_s" "_j"))
  , set (lv "_bd") (t.c.rpf "n")
  , loopW "_it" (.var "_bd") (notNull "_e" t.c.elem) shiftSS
  , set (Ohash.rowAt "_s" "_hole") (nul t.c.elem)
  , set (fx "row" (Ohash.inF t.c)) (bl false)
  , set (t.c.pf "n") (sub (t.c.rpf "n") (u32l 1)) ]

def removeLs (t : Oh) : List LocalDef :=
  [u32L "_h", u32L "_m", u32L "_i", u32L "_j", u32L "_hole", u32L "_it", u32L "_bd", Ohash.slotsL t.c "_s",
   ptrL "_e" t.c.elem]

theorem remove_body (t : Oh) :
    (Ohash.removeDef t.c).body = Stmt.block [when (rf "row" (Ohash.inF t.c)) (innerSS t)] := rfl

/-- A path outside the block, after writes outside it. -/
theorem ov_out {x : Path} {b : Nat} (h : x.root ≠ .blk b) (f : Ident) (i : Nat) :
    (fldPath x f).overlaps (Tary.elemP b i) = false :=
  ThashC.overlaps_root_ne (by simpa [fldPath, Tary.elemP] using h)

theorem ov_out' {x : Path} {b : Nat} (h : x.root ≠ .blk b) (f g : Ident) (i : Nat) :
    (fldPath x f).overlaps (fldPath (Tary.elemP b i) g) = false :=
  ThashC.overlaps_root_ne (by simpa [fldPath, Tary.elemP] using h)

/-- A field read over a write to another field of a separated object. -/
theorem rd_sep {m : Mem} {o x : Path} {f g : Ident} {w : Value} (hs : Sep o x) (h : o = x → g ≠ f) :
    rdP (wrP m o f w) x g = rdP m x g :=
  readMem_wrP_of (ThashC.fld_nov hs (fun e h' => h e h'.symm))

/-- The model erases with `Path`'s decidable equality, the representation
with its derived `==`; both are lawful, so they erase alike. -/
theorem erase_eq (rs : List Path) (q : Path) :
    @List.erase Path instBEqOfDecidableEq rs q = rs.erase q := by
  induction rs with
  | nil => rfl
  | cons x xs ih =>
    have h1 : (@BEq.beq Path instBEqOfDecidableEq x q) = decide (x = q) := rfl
    have h2 : (x == q) = decide (x = q) := by by_cases e : x = q <;> simp [e]
    simp only [List.erase, h1, h2, ih]

end Rem

namespace Oh

variable (t : Oh)

/-- **`Remove(o, q)`, `q` in the set**: the memory holds `rs.erase q`, `q`'s
flag is clear; only the owner's count, `q`'s flag and the slot array are
written; the slot array and its length, and `q`'s stored hash and key, are
as they were. -/
theorem remove_spec (hv : t.Valid) {p : Program} (hlk : lookupFun p (t.c.fn "Remove") = .ok (Ohash.removeDef t.c))
    {m : Mem} {o : Path} {rs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs) {q : Path} (hq : q ∈ rs)
    (d : Nat) :
    ∃ m', callAt p d m (t.c.fn "Remove") (argsV t.c o ++ [.ptr q]) = .ok (m', none) ∧ t.Rep m' o (rs.erase q) ∧
      rdP m' q t.inl = some (.bool false) ∧ PWrites (t.opW m o (· ∈ rs)) m m' ∧ rdP m' o t.sE = rdP m o t.sE ∧
      rdP m' o t.sN = rdP m o t.sN ∧ rdP m' q t.hv = rdP m q t.hv ∧ rdP m' q t.key = rdP m q t.key := by
  have hd := Rem.distinct hv
  have hg := t.rep_glob hr hown
  obtain ⟨S, T, hsN, hcnt, hcase, hrows, hkeys, hsep, hlen⟩ := hr
  rcases hcase with ⟨-, -, rfl⟩ | ⟨⟨k, hk2, hk30, rfl⟩, b, hsE, hTl, htab, hsl, hob, hrb, hok⟩
  · exact absurd hq (by simp)
  have hp := Rem.pow_le hk30
  obtain ⟨hqin, kvq, hqk, hqd, hqhv⟩ := hrows q hq
  have hqb := hrb q hq
  have hSoq : Sep o q := hsep o q (Or.inl rfl) (Or.inr hq)
  -- the model
  obtain ⟨i, hsF, hsi⟩ := Ohash.slot_spec hok hq
  obtain ⟨T', hshF, hT'l, hok'⟩ := Ohash.shift_spec hok hsi
  rw [Rem.erase_eq] at hok'
  have hhvq : t.hvN m q = (hashV kvq).toNat := by unfold Oh.hvN; rw [hqhv]
  -- the frame
  have hfr := frame_fnPV (c := t.c) (m := m) hown hg (op := "Remove") (ps := [("row", t.c.eT)])
    (r := none) (ls := Rem.removeLs t) (body := [when (rf "row" (Ohash.inF t.c)) (Rem.innerSS t)]) rfl (by
      intro ld hld
      simp only [Rem.removeLs, List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := [.ptr q]) rfl
  generalize hloc : frameOfV t.c o [("row", t.c.eT)] [.ptr q] (Rem.removeLs t) = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by rw [← hloc]; simp only [Rem.removeLs]; oh_get hown
  have hrow : loc0.get? "row" = some (.ptr q) := by rw [← hloc]; simp only [Rem.removeLs]; oh_get hown
  have hsome : ∀ y ∈ ["_h", "_m", "_i", "_j", "_hole", "_it", "_bd", "_s", "_e"], (loc0.get? y).isSome := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rw [← hloc]; simp only [Rem.removeLs]
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> oh_get hown
  -- what the end leaves
  let P : Mem → Prop := fun m' => t.Rep m' o (rs.erase q) ∧
      rdP m' q t.inl = some (.bool false) ∧ PWrites (t.opW m o (· ∈ rs)) m m' ∧ rdP m' o t.sE = rdP m o t.sE ∧
      rdP m' o t.sN = rdP m o t.sN ∧ rdP m' q t.hv = rdP m q t.hv ∧ rdP m' q t.key = rdP m q t.key
  suffices hx : Ex p (cl p d) [when (rf "row" (Ohash.inF t.c)) (Rem.innerSS t)] (m.toStore loc0)
      (fun σ o' => outV o' = none ∧ P σ.toMem) by
    obtain ⟨m', hc, hP⟩ := callAt_none hlk hfr (Rem.remove_body t) hx
    exact ⟨m', hc, hP⟩
  refine ex_when (ev_pq hrow hqin) ?_
  simp only [if_true, List.append_nil, Rem.innerSS]
  -- `_m`, `_s`
  refine s_var (hsome "_m" (by simp)) (w := .u32 (Rem.mk k)) (ev_bin_ok (by decide) (by decide) (ev_pq hpar hsN) rfl rfl) ?_
  generalize hl1 : loc0.set "_m" (.u32 (Rem.mk k)) = loc1
  have hs1 : (loc1.get? "_s").isSome := by rw [← hl1, Env.isSome_get?_set]; exact hsome "_s" (by simp)
  have hp1 : loc1.get? "parent" = some (.ptr o) := by rw [← hl1, Env.get?_set_ne _ (by decide)]; exact hpar
  refine s_var hs1 (ev_pq hp1 hsE) ?_
  generalize hl2 : loc1.set "_s" (.ptr ⟨.blk b, []⟩) = loc2
  have hfix : Rem.Fix o q b k loc2 := by
    refine ⟨?_, ?_, ?_, ?_, fun y hy => ?_⟩
    · rw [← hl2, ← hl1, Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide)]; exact hpar
    · rw [← hl2, ← hl1, Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide)]; exact hrow
    · rw [← hl2, ← hl1]; exact Rem.set_self (by rw [Env.isSome_get?_set]; exact hsome "_s" (by simp))
    · rw [← hl2, ← hl1, Env.get?_set_ne _ (by decide)]; exact Rem.set_self (hsome "_m" (by simp))
    · rw [← hl2, ← hl1, Env.isSome_get?_set, Env.isSome_get?_set]
      simp only [Rem.scratch, List.mem_cons, List.not_mem_nil, or_false] at hy
      exact hsome y (by rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  -- `_i`: the home slot
  let i0 := (hashV kvq).toNat % 2 ^ k
  have hi0 : i0 < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  refine s_var (hfix.2.2.2.2 "_i" (by decide)) (w := .u32 (UInt32.ofNat i0))
    (ev_bin_ok (by decide) (by decide) (ev_pq hfix.2.1 hqhv) (ev_var hfix.2.2.2.1) (by rw [← Rem.maskV hk30]; rfl)) ?_
  have hfx3 := hfix.set (x := "_i") (by decide) (.u32 (UInt32.ofNat i0))
  have hi3 := hfix.get (x := "_i") (by decide) (v := .u32 (UInt32.ofNat i0))
  have htF : Rem.TabF m b T (t.hvN m) := htab
  obtain ⟨-, hrow0, -⟩ := htF i0 (by rw [hTl]; exact hi0)
  refine s_var (hfx3.2.2.2.2 "_e" (by decide)) (Rem.ev_slotN Ohash.rowF (by omega) hfx3.2.2.1 hi3 hrow0) ?_
  have hfx4 := hfx3.set (x := "_e") (by decide) (encPtr (slot T i0))
  have he4 := hfx3.get (x := "_e") (by decide) (v := encPtr (slot T i0))
  have hi4 := (Env.get?_set_ne _ (show "_i" ≠ "_e" by decide) (encPtr (slot T i0))).trans hi3
  -- `_bd = n + 1`
  have hlen32 : rs.length + 1 < 2 ^ 32 := by omega
  refine s_var (hfx4.2.2.2.2 "_bd" (by decide)) (ev_bin_ok (by decide) (by decide) (ev_pq hfx4.1 hcnt) rfl rfl) ?_
  have hfx5 := hfx4.set (x := "_bd") (by decide) (.u32 (UInt32.ofNat rs.length + Nat.toUInt32 1))
  have hb5 := hfx4.get (x := "_bd") (by decide) (v := .u32 (UInt32.ofNat rs.length + Nat.toUInt32 1))
  have hN5 : (UInt32.ofNat rs.length + Nat.toUInt32 1).toNat = rs.length + 1 := by
    rw [UInt32.toNat_add, Rem.toNat_ofNat (by omega)]; exact Nat.mod_eq_of_lt (by simp; omega)
  -- the slot search
  have hsl' : loopN (Ohash.slotBody T q) (fun _ => none) (rs.length + 1) i0 = some i := by
    have := hsF
    simp only [Ohash.slotF, hTl, hhvq] at this
    exact this
  refine Rem.search_loop hk30 hTl htF hfx5 hb5 hsl' (by rw [hN5]; omega) hi0
    (by rw [Env.get?_set_ne _ (by decide)]; exact hi4) (by rw [Env.get?_set_ne _ (by decide)]; exact he4)
    (fun loc6 hfx6 hi6 hil hsq hb6 => ?_)
  -- `_hole`, `_j`, `_e`, `_bd = n`
  refine s_var (hfx6.2.2.2.2 "_hole" (by decide)) (ev_var hi6) ?_
  have hfx7 := hfx6.set (x := "_hole") (by decide) (.u32 (UInt32.ofNat i))
  have hh7 := hfx6.get (x := "_hole") (by decide) (v := .u32 (UInt32.ofNat i))
  have hi7 := (Env.get?_set_ne _ (show "_i" ≠ "_hole" by decide) (.u32 (UInt32.ofNat i))).trans hi6
  have hw : wrap (2 ^ k) i 1 < 2 ^ k := by
    have := Nat.two_pow_pos k
    unfold wrap; split <;> omega
  refine s_var (hfx7.2.2.2.2 "_j" (by decide)) (Rem.ev_next hk30 hfx7 hil hi7) ?_
  have hfx8 := hfx7.set (x := "_j") (by decide) (.u32 (UInt32.ofNat (wrap (2 ^ k) i 1)))
  have hj8 := hfx7.get (x := "_j") (by decide) (v := .u32 (UInt32.ofNat (wrap (2 ^ k) i 1)))
  have hh8 := (Env.get?_set_ne _ (show "_hole" ≠ "_j" by decide) (.u32 (UInt32.ofNat (wrap (2 ^ k) i 1)))).trans hh7
  obtain ⟨-, hrowj, -⟩ := htF _ (by rw [hTl]; exact hw)
  refine s_var (hfx8.2.2.2.2 "_e" (by decide)) (Rem.ev_slotN Ohash.rowF (by omega) hfx8.2.2.1 hj8 hrowj) ?_
  have hfx9 := hfx8.set (x := "_e") (by decide) (encPtr (slot T (wrap (2 ^ k) i 1)))
  have he9 := hfx8.get (x := "_e") (by decide) (v := encPtr (slot T (wrap (2 ^ k) i 1)))
  have hh9 := (Env.get?_set_ne _ (show "_hole" ≠ "_e" by decide) (encPtr (slot T (wrap (2 ^ k) i 1)))).trans hh8
  have hj9 := (Env.get?_set_ne _ (show "_j" ≠ "_e" by decide) (encPtr (slot T (wrap (2 ^ k) i 1)))).trans hj8
  refine s_var (hfx9.2.2.2.2 "_bd" (by decide)) (ev_pq hfx9.1 hcnt) ?_
  have hfx10 := hfx9.set (x := "_bd") (by decide) (.u32 (UInt32.ofNat rs.length))
  have hb10 := hfx9.get (x := "_bd") (by decide) (v := .u32 (UInt32.ofNat rs.length))
  -- the backward shift
  have hshl : loopN (Ohash.shiftBody (t.hvN m)) (fun _ => none) rs.length (T, i, i) = some T' := hshF
  refine Rem.shift_loop t.c.elem hk30 hTl htF hsl hfx10 hb10 hshl (by rw [Rem.toNat_ofNat (by omega)]; omega) hil
    (by rw [Env.get?_set_ne _ (by decide)]; exact hh9) (by rw [Env.get?_set_ne _ (by decide)]; exact hj9)
    (by rw [Env.get?_set_ne _ (by decide)]; exact he9) (fun M loc11 hfx11 htM hT'l' hslM hin hnx => ?_)
  -- the flag and the count
  have hinM : rdP M q t.inl = some (.bool true) := by
    rw [show rdP M q t.inl = readMem M (fldPath q t.inl) from rfl, hin _ (by simpa [fldPath] using hqb)]; exact hqin
  refine ex_cons (x_set_pq hfx11.2.1 hinM (rfl : evalExpr _ (bl false) = .ok (.bool false))) ?_
  have hoc : o.root ≠ .blk b := hob
  have hcntM : rdP (wrP M q t.inl (.bool false)) o t.cnt = some (.u32 (UInt32.ofNat rs.length)) := by
    rw [Rem.rd_sep hSoq.symm (fun _ => hd.inl_cnt.symm),
      show rdP M o t.cnt = readMem M (fldPath o t.cnt) from rfl, hin _ (by simpa [fldPath] using hoc)]
    exact hcnt
  refine ex_cons (x_set_pq hfx11.1 hcntM (ev_bin_ok (by decide) (by decide) (ev_pq hfx11.1 hcntM) rfl rfl)) ?_
  refine ex_nil ⟨rfl, ?_⟩
  simp only [Mem.toStore_toMem]
  generalize hm' : wrP (wrP M q t.inl (.bool false)) o t.cnt
    (.u32 (UInt32.ofNat rs.length - Nat.toUInt32 1)) = m'
  -- what the two writes and the shift keep
  have keep : ∀ x f, Sep o x → Sep q x → x.root ≠ .blk b → (o = x → f ≠ t.cnt) → (q = x → f ≠ t.inl) →
      rdP m' x f = rdP m x f := by
    intro x f h1 h2 h3 h4 h5
    rw [← hm', Rem.rd_sep h1 (fun e => (h4 e)), Rem.rd_sep h2 (fun e => (h5 e)),
      show rdP M x f = readMem M (fldPath x f) from rfl, hin _ (by simpa [fldPath] using h3)]
    rfl
  have hSr : ∀ x ∈ rs, Sep o x ∧ Sep q x := fun x hx =>
    ⟨hsep o x (Or.inl rfl) (Or.inr hx), hsep q x (Or.inr hq) (Or.inr hx)⟩
  have hnd : rs.Nodup := hok.nodup
  have hmemE : ∀ x, x ∈ rs.erase q ↔ x ≠ q ∧ x ∈ rs := fun x => hnd.mem_erase_iff
  have hrowk : ∀ x ∈ rs, ∀ f, f = t.key ∨ f = t.hv → rdP m' x f = rdP m x f := by
    intro x hx f hf
    refine keep x f (hSr x hx).1 (hSr x hx).2 (hrb x hx) (fun _ e => ?_) (fun _ e => ?_)
    · rcases hf with rfl | rfl
      · exact hd.key_cnt e
      · exact hd.hv_cnt e
    · rcases hf with rfl | rfl
      · exact hd.key_inl e
      · exact hd.hv_inl e
  have hown' : ∀ f, f = t.sE ∨ f = t.sN → rdP m' o f = rdP m o f := by
    intro f hf
    refine keep o f (Sep.refl o) hSoq.symm hob (fun _ e => ?_) (fun _ e => ?_)
    · rcases hf with rfl | rfl
      · exact hd.sE_cnt e
      · exact hd.sN_cnt e
    · rcases hf with rfl | rfl
      · exact hd.sE_inl e
      · exact hd.sN_inl e
  have hhvN : ∀ x ∈ rs, t.hvN m' x = t.hvN m x := fun x hx => by
    unfold Oh.hvN; rw [hrowk x hx t.hv (Or.inr rfl)]
  have hkeyN : ∀ x ∈ rs, t.keyN m' x = t.keyN m x := fun x hx => by
    unfold Oh.keyN; rw [hrowk x hx t.key (Or.inl rfl)]
  have hslot' : ∀ (i : Nat) (f : Ident), rdP m' (Tary.elemP b i) f = rdP M (Tary.elemP b i) f := fun i f => by
    rw [← hm', rdP_wrP_sep _ (ThashC.overlaps_root_ne (by simpa [Tary.elemP] using hoc)),
      rdP_wrP_sep _ (ThashC.overlaps_root_ne (by simpa [Tary.elemP] using hqb))]
  have hrd' : ∀ i, readMem m' (Tary.elemP b i) = readMem M (Tary.elemP b i) := fun i => by
    rw [← hm', readMem_wrP_of (Rem.ov_out hoc _ i), readMem_wrP_of (Rem.ov_out hqb _ i)]
  have hlenE : (rs.erase q).length = rs.length - 1 := List.length_erase_of_mem hq
  have hpos : 1 ≤ rs.length := List.length_pos_of_mem hq
  -- the count
  have hcnt' : rdP m' o t.cnt = some (.u32 (UInt32.ofNat (rs.erase q).length)) := by
    rw [← hm', rdP_wrP_self (by rw [hcntM]; rfl), hlenE, ← ThashC.ofNat_sub_one hpos (by omega)]; rfl
  -- `q`'s flag
  have hqinl : rdP m' q t.inl = some (.bool false) := by
    rw [← hm', Rem.rd_sep hSoq (fun _ => hd.inl_cnt)]; exact rdP_wrP_self (by rw [hinM]; rfl) _
  -- the table
  have hinT : ∀ a i, slot T' i = some a → a ∈ rs := fun a i h => ((hmemE a).1 (hok'.mem.mpr ⟨i, h⟩)).2
  have htab' : t.Tab m' b T' := by
    intro i hi
    obtain ⟨h1, h2, h, h3, h4⟩ := htM i hi
    exact ⟨by rw [hrd']; exact h1, by rw [hslot']; exact h2, h, by rw [hslot']; exact h3,
      fun a ha => by rw [h4 a ha, hhvN a (hinT a i ha)]⟩
  have hsl' : Slots m' b (2 ^ k) := by
    rw [← hm']; exact (hslM.wrP_other hqb _ _).wrP_other hoc _ _
  have hok'' : HashOK T' (rs.erase q).length (t.hvN m') (rs.erase q) := by
    rw [hlenE]; exact hok'.congr (fun a ha => hhvN a ((hmemE a).1 ha).2)
  -- the rows
  have hrows' : ∀ r ∈ rs.erase q, t.Row m' r := by
    intro r hr'
    obtain ⟨hne, hrs⟩ := (hmemE r).1 hr'
    obtain ⟨hin_r, kv, hk, hdk, hh⟩ := hrows r hrs
    refine ⟨?_, kv, by rw [hrowk r hrs _ (Or.inl rfl)]; exact hk, hdk, by rw [hrowk r hrs _ (Or.inr rfl)]; exact hh⟩
    rw [keep r t.inl (hSr r hrs).1 (hSr r hrs).2 (hrb r hrs) (fun _ => hd.inl_cnt) (fun e => absurd e.symm hne)]
    exact hin_r
  have hkeys' : (rs.erase q).Pairwise (fun a b => t.keyN m' a ≠ t.keyN m' b) :=
    (hkeys.sublist (List.erase_sublist ..)).imp_of_mem (fun {a b} ha hb hne => by
      rw [hkeyN a (List.mem_of_mem_erase ha), hkeyN b (List.mem_of_mem_erase hb)]; exact hne)
  refine ⟨⟨2 ^ k, T', by rw [hown' _ (Or.inr rfl)]; exact hsN, hcnt',
      Or.inr ⟨⟨k, hk2, hk30, rfl⟩, b, by rw [hown' _ (Or.inl rfl)]; exact hsE, by rw [hT'l, hTl], htab', hsl',
        hob, fun r hr' => hrb r ((hmemE r).1 hr').2, hok''⟩,
      hrows', hkeys', ThashC.sepOn_mono hsep (fun x hx => List.mem_of_mem_erase hx), by rw [hlenE]; omega⟩,
    hqinl, ?_, hown' _ (Or.inl rfl), hown' _ (Or.inr rfl), hrowk q hq _ (Or.inr rfl), hrowk q hq _ (Or.inl rfl)⟩
  -- the footprint: the count, `q`'s flag, the slot array
  refine ⟨Nat.le_of_eq (by rw [← hm', wrP_next, wrP_next, hnx]), fun r hr hs => ?_⟩
  have hrb' : r.root ≠ .blk b := fun e => by
    have := hr ⟨.blk b, []⟩ (Or.inr (Or.inr ⟨b, hsE, rfl⟩))
    simp [Path.overlaps, e] at this
  rw [← hm', readMem_wrP_of (hr _ (Or.inl ⟨t.cnt, by simp [Oh.parFields], rfl⟩)),
    readMem_wrP_of (hr _ (Or.inr (Or.inl ⟨q, t.inl, hq, by simp [Oh.wFields], rfl⟩))), hin r hrb']

end Oh

end Amcc.Gen.OhashC
