import Amcc.Gen.OhashC

/-!
# The open-addressing `Thash`: the rehash inside `AbsReserve`

`AbsReserve` grows by allocating a fresh slot array and putting every row of
the old one back, each at the first empty slot of its probe in the new array
(`Ohash.emptyF`), with its cached hash. This module proves the pieces:

* the fresh array is the empty table (`tab_new`), given that the program's
  zero slot is a `NULL` row with hash `0` (`Oh.SlotZero`, checked per schema
  by `rfl`);
* writing a row and its hash into an empty slot keeps the table, now with
  the row (`tab_set`);
* the inner loop computes `emptyF` (`empty_loop`, an instance of
  `ex_forW_sim`), and so, by the model's `insert_spec`, one old slot's
  reinsertion keeps the model's invariant for the rows moved so far
  (`move_slot`).

All writes are into the new array, which no path readable before the call
reaches: the rows and the owner are untouched until the final writes
(`Out`).
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.OhashC

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.RbtreeC (encPtr decKey)
open Amcc.Gen.Rbtree (SepOn)
open Amcc.Gen.ThashC (hashV band_mask allocM)
open Amcc.Gen.Ohash (wrap dist slot HashOK emptyF emptyBody)

namespace Oh

variable (t : Oh)

/-- **The program's zero slot** is a `NULL` row with hash `0`: what a fresh
slot array holds. Per schema by `rfl`. -/
def SlotZero (p : Program) : Prop :=
  zeroOfTy (zeroTable p.structs) (.strct (Ohash.slotS t.c)) =
    some (.strct [(Ohash.rowF, .null), (Ohash.hcF, .u32 0)])

end Oh

namespace Grow

/-! ## Lists -/

theorem slot_eq_getD {α : Type} (T : List (Option α)) (i : Nat) : slot T i = (T[i]?).getD none := rfl

theorem filterMap_take_succ {α : Type} : ∀ (T : List (Option α)) (i : Nat), i < T.length →
    (T.take (i + 1)).filterMap id = (T.take i).filterMap id ++ (slot T i).toList
  | [], _, h => by simp at h
  | x :: T, 0, _ => by cases x <;> simp [slot]
  | x :: T, i + 1, h => by
    have ih := filterMap_take_succ T i (by simpa using h)
    cases x <;> simp [List.take_succ_cons, slot] at ih ⊢ <;> simp [ih]

theorem slot_replicate {α : Type} (S i : Nat) : slot (List.replicate S (none : Option α)) i = none := by
  simp only [slot, List.getElem?_replicate]; split <;> rfl

/-- The invariant, for a permutation of the ghost index. -/
theorem hashOK_perm {α : Type} [DecidableEq α] {T : List (Option α)} {n : Nat} {hv : α → Nat} {idx idx' : List α}
    (h : HashOK T n hv idx) (hp : idx.Perm idx') : HashOK T idx'.length hv idx' where
  len := by rw [← hp.length_eq, ← h.cnt]; exact h.len
  cnt := rfl
  perm := h.perm.trans hp
  nodup := hp.nodup_iff.mp h.nodup
  pc := h.pc

/-! ## Paths in the new array -/

theorem slot_fld_apart {N i j : Nat} (hij : i ≠ j) (f : Ident) (s : List PathStep) :
    (fldPath (Tary.elemP N i) f).overlaps ⟨.blk N, .idx j :: s⟩ = false := by
  simp [Path.overlaps, fldPath, Tary.elemP, List.isPrefixOf, hij, Ne.symm hij]

theorem slot_fld_fld {N i : Nat} {f g : Ident} (hfg : f ≠ g) :
    (fldPath (Tary.elemP N i) f).overlaps (fldPath (Tary.elemP N i) g) = false := by
  simp [Path.overlaps, fldPath, Tary.elemP, List.isPrefixOf, hfg, Ne.symm hfg]

/-- The memory `M` agrees with `m` on every path outside block `N`. -/
def Out (N : Nat) (m M : Mem) : Prop := ∀ P : Path, P.root ≠ .blk N → readMem M P = readMem m P

theorem Out.wrP {N : Nat} {m M : Mem} (h : Out N m M) (i : Nat) (f : Ident) (w : Value) :
    Out N m (wrP M (Tary.elemP N i) f w) := fun P hP => by
  rw [readMem_wrP_of (by simp [Path.overlaps, fldPath, Tary.elemP, Ne.symm hP])]; exact h P hP

theorem Out.rdP {N : Nat} {m M : Mem} (h : Out N m M) {x : Path} (hx : x.root ≠ .blk N) (f : Ident) :
    rdP M x f = rdP m x f := h (fldPath x f) (by simpa [fldPath] using hx)

end Grow

open Grow

namespace Oh

variable (t : Oh)

theorem hvN_out {N : Nat} {m M : Mem} (h : Out N m M) {x : Path} (hx : x.root ≠ .blk N) : t.hvN M x = t.hvN m x := by
  unfold hvN; rw [h.rdP hx]

/-- **The fresh array is the empty table.** -/
theorem tab_new {p : Program} (hz : t.SlotZero p) (m : Mem) (S : Nat) (r : AllocReq) :
    t.Tab (allocM m (Value.arrOf S (.strct [(Ohash.rowF, .null), (Ohash.hcF, .u32 0)])) r) m.next
      (List.replicate S none) := by
  intro i hi
  rw [List.length_replicate] at hi
  have h0 := Tary.readMem_newArr (m := m) (r := r) (z := .strct [(Ohash.rowF, .null), (Ohash.hcF, .u32 0)]) hi
  refine ⟨by show (readMem _ (pathApp (Tary.elemP m.next i) [])).isSome; rw [h0]; rfl,
    ?_, 0, ?_, fun a ha => by rw [slot_replicate] at ha; cases ha⟩
  · show readMem _ (pathApp (Tary.elemP m.next i) [.fld Ohash.rowF]) = _
    rw [h0, slot_replicate]; rfl
  · show readMem _ (pathApp (Tary.elemP m.next i) [.fld Ohash.hcF]) = _
    rw [h0]; rfl

/-- **A row put in an empty slot**, with its hash: the table with the row. -/
theorem tab_set {M : Mem} {N : Nat} {T : List (Option Path)} (htab : t.Tab M N T) {q : Nat} (hq : q < T.length)
    {a : Path} (ha : a.root ≠ .blk N) {h : UInt32} (hh : h.toNat = t.hvN M a)
    (hrt : ∀ j b, slot T j = some b → b.root ≠ .blk N) :
    t.Tab (wrP (wrP M (Tary.elemP N q) Ohash.rowF (.ptr a)) (Tary.elemP N q) Ohash.hcF (.u32 h)) N
      (T.set q (some a)) := by
  have hrc : Ohash.rowF ≠ Ohash.hcF := by decide
  generalize hM' : wrP (wrP M (Tary.elemP N q) Ohash.rowF (.ptr a)) (Tary.elemP N q) Ohash.hcF (.u32 h) = M'
  have hout : Out N M M' := hM' ▸ (Out.wrP (Out.wrP (fun _ _ => rfl) q _ _) q _ _)
  have hhv : ∀ x, x.root ≠ .blk N → t.hvN M' x = t.hvN M x := fun x hx => t.hvN_out hout hx
  intro i hi
  rw [List.length_set] at hi
  obtain ⟨hrd, hrow, hc, hhc, hcs⟩ := htab i hi
  by_cases e : i = q
  · subst e
    have hrowS : (rdP M (Tary.elemP N i) Ohash.rowF).isSome := by rw [hrow]; rfl
    have hhcS : (rdP M (Tary.elemP N i) Ohash.hcF).isSome := by rw [hhc]; rfl
    have h1 : rdP M' (Tary.elemP N i) Ohash.hcF = some (.u32 h) := hM' ▸
      rdP_wrP_self (by rw [rdP_wrP_fld _ _ hrc.symm]; exact hhcS) _
    refine ⟨?_, ?_, h, h1, fun b hb => ?_⟩
    · exact readMem_prefix (s := [.idx i]) (t := [.fld Ohash.hcF])
        (show (readMem M' (fldPath (Tary.elemP N i) Ohash.hcF)).isSome by
          show (rdP M' (Tary.elemP N i) Ohash.hcF).isSome; rw [h1]; rfl)
    · rw [← hM', rdP_wrP_fld _ _ hrc, rdP_wrP_self hrowS, Ohash.slot_set_self hq]; rfl
    · rw [Ohash.slot_set_self hq, Option.some.injEq] at hb; subst hb
      rw [hhv _ ha]; exact hh
  · have hk : ∀ s, readMem M' ⟨.blk N, .idx i :: s⟩ = readMem M ⟨.blk N, .idx i :: s⟩ := fun s => by
      rw [← hM', readMem_wrP_of (slot_fld_apart (Ne.symm e) _ _), readMem_wrP_of (slot_fld_apart (Ne.symm e) _ _)]
    refine ⟨by show (readMem M' ⟨.blk N, [.idx i]⟩).isSome; rw [hk]; exact hrd, ?_, hc, ?_, fun b hb => ?_⟩
    · rw [show rdP M' (Tary.elemP N i) Ohash.rowF = readMem M' ⟨.blk N, [.idx i, .fld Ohash.rowF]⟩ from rfl, hk,
        Ohash.slot_set_ne (Ne.symm e)]
      exact hrow
    · rw [show rdP M' (Tary.elemP N i) Ohash.hcF = readMem M' ⟨.blk N, [.idx i, .fld Ohash.hcF]⟩ from rfl, hk]
      exact hhc
    · rw [Ohash.slot_set_ne (Ne.symm e)] at hb
      rw [hhv _ (hrt i b hb)]; exact hcs b hb

/-- `(j + 1) & m`, evaluated: the next slot. -/
theorem ev_next {M : Mem} {loc : Env} {x : Ident} {kk : Nat} (hk : kk ≤ 30) {jv : UInt32}
    (hj : loc.get? x = some (.u32 jv)) (hm : loc.get? "_m" = some (.u32 (UInt32.ofNat (2 ^ kk) - 1)))
    (hjl : jv.toNat < 2 ^ kk) :
    ∃ jv' : UInt32, evalExpr (M.toStore loc) (Ohash.nextE x) = .ok (.u32 jv') ∧
      jv'.toNat = wrap (2 ^ kk) jv.toNat 1 :=
  ⟨_, ev_bin_ok (by decide) (by decide) (ev_bin_ok (by decide) (by decide) (ev_var hj) rfl rfl) (ev_var hm) rfl,
    step_mask hk hjl⟩

/-- **The inner loop of the rehash**: from the slot `h & m` it walks past
occupied slots of the new table to the first empty one — `emptyF`'s answer
`q` — within the bound `B ≥ cnt + 1`. -/
theorem empty_loop {p : Program} {c : Cl} {Q : CSubset.Store → Outcome → Prop} {as : List Stmt} {M : Mem}
    {loc : Env} {N kk : Nat} (hk2 : 2 ≤ kk) (hk : kk ≤ 30) {T : List (Option Path)} (hT : T.length = 2 ^ kk)
    (htab : t.Tab M N T) {h : UInt32} {cnt q : Nat} (he : emptyF T h.toNat cnt = some q) {B : UInt32}
    (hB : cnt + 1 ≤ B.toNat)
    (hns : loc.get? "_ns" = some (.ptr ⟨.blk N, []⟩)) (hm : loc.get? "_m" = some (.u32 (UInt32.ofNat (2 ^ kk) - 1)))
    (hj : loc.get? "_j" = some (.u32 (h &&& (UInt32.ofNat (2 ^ kk) - 1)))) (hbd : loc.get? "_bd" = some (.u32 B))
    (hit : (loc.get? "_it").isSome)
    (k : ∀ (jv : UInt32) loc', jv.toNat = q → loc'.get? "_j" = some (.u32 jv) →
      (∀ y, y ≠ "_j" → y ≠ "_it" → loc'.get? y = loc.get? y) → (loc'.get? "_it").isSome →
      Ex p c as (M.toStore loc') Q) :
    Ex p c (loopW "_it" (.var "_bd") (ne (.rd (Ohash.rowAt "_ns" "_j")) (nul t.c.elem))
      [set (lv "_j") (Ohash.nextE "_j")] :: as) (M.toStore loc) Q := by
  have hpos : 0 < T.length := by rw [hT]; exact Nat.two_pow_pos kk
  let R : Nat → CSubset.Store → Prop := fun s σ => ∃ (jv : UInt32) (loc' : Env), σ = M.toStore loc' ∧ jv.toNat = s ∧
    s < T.length ∧ loc'.get? "_j" = some (.u32 jv) ∧ (∀ y, y ≠ "_j" → y ≠ "_it" → loc'.get? y = loc.get? y) ∧
    (loc'.get? "_it").isSome
  let P : Nat → CSubset.Store → Prop := fun r σ => ∃ (jv : UInt32) (loc' : Env), σ = M.toStore loc' ∧ jv.toNat = r ∧
    loc'.get? "_j" = some (.u32 jv) ∧ (∀ y, y ≠ "_j" → y ≠ "_it" → loc'.get? y = loc.get? y) ∧
    (loc'.get? "_it").isSome
  refine ex_forW_sim (evalIndex_var hbd) (emptyBody T) R P ?_ (s0 := h.toNat % T.length) he (by omega)
    ⟨_, loc, rfl, by rw [band_mask _ hk, hT], Nat.mod_lt _ hpos, hj, fun _ _ _ => rfl, hit⟩
    (fun σ' ⟨jv, loc', hσ, hjv, hl, hfr, hit'⟩ => hσ ▸ k jv loc' hjv hl hfr hit')
  rintro s σ j ⟨jv, loc', rfl, hjv, hsl, hl, hfr, hit'⟩
  rw [toStore_setLocal]
  have hl' : (loc'.set "_it" (.u32 (UInt32.ofNat j))).get? "_j" = some (.u32 jv) := by
    rw [Env.get?_set_ne _ (by decide)]; exact hl
  have hfr' : ∀ y, y ≠ "_j" → y ≠ "_it" → (loc'.set "_it" (.u32 (UInt32.ofNat j))).get? y = loc.get? y :=
    fun y a b => by rw [Env.get?_set_ne _ b]; exact hfr y a b
  have hit'' : ((loc'.set "_it" (.u32 (UInt32.ofNat j))).get? "_it").isSome := by
    rw [Env.isSome_get?_set]; exact hit'
  obtain ⟨-, hrow, -⟩ := htab s hsl
  have hg : evalExpr (M.toStore (loc'.set "_it" (.u32 (UInt32.ofNat j))))
      (ne (.rd (Ohash.rowAt "_ns" "_j")) (nul t.c.elem)) = .ok (.bool (decide (slot T s ≠ none))) := by
    refine ev_bin_ok (by decide) (by decide)
      (ev_slot Ohash.rowF (by rw [hfr' _ (by decide) (by decide)]; exact hns) hl' (by rw [hjv]; exact hrow))
      (rfl : evalExpr _ (nul t.c.elem) = .ok (encPtr none)) ?_
    exact ThashC.bin_ne_encPtr (slot T s) none
  unfold emptyBody
  rw [Ohash.getElem?_slot hsl]
  cases hs : slot T s with
  | none =>
    refine ⟨fun r hr => ?_, fun s' hs' => by simp at hs'⟩
    simp only [Option.some.injEq, Exec.Ctl.ret.injEq] at hr
    subst hr
    exact ⟨by rw [hg, hs]; rfl, jv, _, rfl, hjv, hl', hfr', hit''⟩
  | some a =>
    refine ⟨fun r hr => by simp at hr, fun s' hs' => ?_⟩
    simp only [Option.some.injEq, Exec.Ctl.next.injEq] at hs'
    subst hs'
    refine ⟨by rw [hg, hs]; simp, ?_⟩
    obtain ⟨jv', hev, hjv'⟩ := ev_next (M := M) hk hl'
      (by rw [hfr' _ (by decide) (by decide)]; exact hm) (by rw [hjv, ← hT]; exact hsl)
    refine s_var (by rw [hl']; rfl) hev (ex_nil ⟨rfl, jv', _, rfl, (by rw [hjv', hjv, hT]), ?_,
      (by rw [Env.get?_set_self, hl']; rfl), (fun y a b => by rw [Env.get?_set_ne _ a]; exact hfr' y a b),
      (by rw [Env.isSome_get?_set]; exact hit'')⟩)
    have h4 : 2 ^ 2 ≤ 2 ^ kk := Nat.pow_le_pow_right (by decide) hk2
    exact Ohash.wrap_lt hsl (by rw [hT]; omega)

/-- What `Rep` gives of the old table, when there is one. -/
structure OldT (m : Mem) (rs : List Path) (b : Nat) (T : List (Option Path)) (N : Nat) : Prop where
  tab : t.Tab m b T
  ok : HashOK T rs.length (t.hvN m) rs
  bN : b ≠ N
  rows : ∀ r ∈ rs, r.root ≠ .blk N

/-- **The rehash's state** after the first `i` old slots: the new table `T'`
in block `N` (an array of slot records) holds the rows of those slots under
the model's invariant, its rows are old rows, and nothing outside `N` was
written. -/
def RI (m : Mem) (rs : List Path) (T : List (Option Path)) (N kk i : Nat) (M : Mem) (T' : List (Option Path)) :
    Prop :=
  Out N m M ∧ M.next = N + 1 ∧ M.Fresh ∧ T'.length = 2 ^ kk ∧ t.Tab M N T' ∧ Slots M N (2 ^ kk) ∧
    HashOK T' ((T.take i).filterMap id).length (t.hvN m) ((T.take i).filterMap id) ∧
    (∀ j b, slot T' j = some b → b ∈ rs)

/-- The statements of one old slot. -/
def moveSS : List Stmt :=
  [ set (lv "_e") (.rd (Ohash.rowAt "_os" "_i"))
  , when (notNull "_e" t.c.elem)
    [ set (lv "_h") (.rd (Ohash.hcAt "_os" "_i"))
    , set (lv "_j") (.bin .band (rv "_h") (rv "_m"))
    , loopW "_it" (.var "_bd") (ne (.rd (Ohash.rowAt "_ns" "_j")) (nul t.c.elem))
      [ set (lv "_j") (Ohash.nextE "_j") ]
    , set (Ohash.rowAt "_ns" "_j") (rv "_e")
    , set (Ohash.hcAt "_ns" "_j") (rv "_h") ] ]

theorem filterMap_take_sub {α : Type} (T : List (Option α)) (i : Nat) :
    ((T.take i).filterMap id).Sublist (T.filterMap id) := (List.take_sublist i T).filterMap _

/-- **One old slot.** Its row, if any, goes to the first empty slot of its
probe in the new table, with its cached hash; the state moves on to `i + 1`. -/
theorem move_slot {p : Program} {c : Cl} {m : Mem} {rs : List Path} {b : Nat} {T : List (Option Path)} {N kk : Nat}
    (hold : t.OldT m rs b T N) (hk2 : 2 ≤ kk) (hk : kk ≤ 30) (hroom : 2 * rs.length ≤ 2 ^ kk)
    {i : Nat} (hi : i < T.length) (hT32 : T.length < 2 ^ 32) {M : Mem} {T' : List (Option Path)}
    (hri : t.RI m rs T N kk i M T') {loc : Env} {B : UInt32} (hB : rs.length + 1 ≤ B.toNat)
    (hos : loc.get? "_os" = some (.ptr ⟨.blk b, []⟩)) (hns : loc.get? "_ns" = some (.ptr ⟨.blk N, []⟩))
    (hm : loc.get? "_m" = some (.u32 (UInt32.ofNat (2 ^ kk) - 1))) (hbd : loc.get? "_bd" = some (.u32 B))
    (hil : loc.get? "_i" = some (.u32 (UInt32.ofNat i)))
    (he : (loc.get? "_e").isSome) (hh : (loc.get? "_h").isSome) (hj : (loc.get? "_j").isSome)
    (hit : (loc.get? "_it").isSome) :
    Ex p c t.moveSS (M.toStore loc) (fun σ o => o = .normal ∧ ∃ M' T'' loc', σ = M'.toStore loc' ∧
      t.RI m rs T N kk (i + 1) M' T'' ∧ M'.al = M.al ∧ M'.ah = M.ah ∧
      (∀ y, y ≠ "_e" → y ≠ "_h" → y ≠ "_j" → y ≠ "_it" → loc'.get? y = loc.get? y) ∧
      (loc'.get? "_e").isSome ∧ (loc'.get? "_h").isSome ∧ (loc'.get? "_j").isSome ∧ (loc'.get? "_it").isSome) := by
  obtain ⟨hout, hnext, hfr, hlen', htab', hsl', hok', hrows'⟩ := hri
  have hiN : (UInt32.ofNat i).toNat = i := toNat_ofNat_lt (by omega)
  obtain ⟨-, hrowO, hc, hhcO, hcsO⟩ := hold.tab i hi
  have hrowM : rdP M (Tary.elemP b (UInt32.ofNat i).toNat) Ohash.rowF = some (encPtr (slot T i)) := by
    rw [hiN, hout.rdP (by simp [Tary.elemP, hold.bN])]; exact hrowO
  have hhcM : rdP M (Tary.elemP b (UInt32.ofNat i).toNat) Ohash.hcF = some (.u32 hc) := by
    rw [hiN, hout.rdP (by simp [Tary.elemP, hold.bN])]; exact hhcO
  have hperm := hold.ok.perm
  have hsub := filterMap_take_sub T (i + 1)
  rw [filterMap_take_succ T i hi] at hsub
  refine s_var he (ev_slot Ohash.rowF hos hil hrowM) ?_
  have h1e : (loc.set "_e" (encPtr (slot T i))).get? "_e" = some (encPtr (slot T i)) := by
    rw [Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp he; rw [hw]; rfl
  have h1 : ∀ y, y ≠ "_e" → (loc.set "_e" (encPtr (slot T i))).get? y = loc.get? y :=
    fun y hy => Env.get?_set_ne _ hy _
  have hnn : evalExpr (M.toStore (loc.set "_e" (encPtr (slot T i)))) (notNull "_e" t.c.elem) =
      .ok (.bool (decide (slot T i ≠ none))) :=
    ev_bin_ok (by decide) (by decide) (ev_var h1e) (rfl : evalExpr _ (nul t.c.elem) = .ok (encPtr none))
      (ThashC.bin_ne_encPtr (slot T i) none)
  refine ex_when hnn ?_
  cases hs : slot T i with
  | none =>
    simp only [hs] at h1
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false, List.nil_append]
    refine ex_nil ⟨rfl, M, T', _, rfl, ⟨hout, hnext, hfr, hlen', htab', hsl', ?_, hrows'⟩, rfl, rfl,
      (fun y a _ _ _ => h1 y a), (by rw [Env.isSome_get?_set]; exact he), (by rw [h1 _ (by decide)]; exact hh),
      (by rw [h1 _ (by decide)]; exact hj), (by rw [h1 _ (by decide)]; exact hit)⟩
    rw [filterMap_take_succ T i hi, hs]; simpa using hok'
  | some a =>
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, decide_true, if_true, List.cons_append,
      List.nil_append]
    simp only [hs] at h1 h1e hsub
    have hars : a ∈ rs := hperm.mem_iff.mp (Ohash.mem_filterMap_slot.mpr ⟨i, hs⟩)
    have haN : a.root ≠ .blk N := hold.rows a hars
    have hnd : ((T.take i).filterMap id ++ [a]).Nodup := (hperm.nodup_iff.mpr hold.ok.nodup).sublist hsub
    have hanot : a ∉ (T.take i).filterMap id := fun h' => by
      rw [List.nodup_append] at hnd; exact hnd.2.2 a h' a (by simp) rfl
    have hcnt : ((T.take i).filterMap id).length + 1 ≤ rs.length := by
      have := hsub.length_le; rw [hperm.length_eq] at this; simpa using this
    have hcntS : ((T.take i).filterMap id).length + 1 < T'.length := by
      rw [hlen']; omega
    obtain ⟨q, heq, hql, -, hok2⟩ := Ohash.insert_spec hok' hanot hcntS
    have hha : hc.toNat = t.hvN m a := hcsO a hs
    rw [← hha] at heq
    -- `_h`, `_j`
    refine s_var (by rw [h1 _ (by decide)]; exact hh) (ev_slot Ohash.hcF (by rw [h1 _ (by decide)]; exact hos)
      (by rw [h1 _ (by decide)]; exact hil) hhcM) ?_
    generalize hl2 : (loc.set "_e" (encPtr (some a))).set "_h" (.u32 hc) = loc2
    have h2 : ∀ y, y ≠ "_e" → y ≠ "_h" → loc2.get? y = loc.get? y := fun y a' b' => by
      rw [← hl2, Env.get?_set_ne _ b', h1 y a']
    have h2h : loc2.get? "_h" = some (.u32 hc) := by
      rw [← hl2, Env.get?_set_self, Env.get?_set_ne _ (by decide)]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hh; rw [hw]; rfl
    have h2e : loc2.get? "_e" = some (.ptr a) := by rw [← hl2, Env.get?_set_ne _ (by decide)]; exact h1e
    refine s_var (by rw [h2 _ (by decide) (by decide)]; exact hj)
      (ev_bin_ok (by decide) (by decide) (ev_var h2h) (ev_var (by rw [h2 _ (by decide) (by decide)]; exact hm)) rfl) ?_
    generalize hl3 : loc2.set "_j" (.u32 (hc &&& (UInt32.ofNat (2 ^ kk) - 1))) = loc3
    have h3 : ∀ y, y ≠ "_j" → loc3.get? y = loc2.get? y := fun y hy => by rw [← hl3, Env.get?_set_ne _ hy]
    have h3j : loc3.get? "_j" = some (.u32 (hc &&& (UInt32.ofNat (2 ^ kk) - 1))) := by
      rw [← hl3, Env.get?_set_self, h2 _ (by decide) (by decide)]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hj; rw [hw]; rfl
    refine t.empty_loop hk2 hk hlen' htab' heq (B := B) (by omega)
      (by rw [h3 _ (by decide), h2 _ (by decide) (by decide)]; exact hns)
      (by rw [h3 _ (by decide), h2 _ (by decide) (by decide)]; exact hm) h3j
      (by rw [h3 _ (by decide), h2 _ (by decide) (by decide)]; exact hbd)
      (by rw [h3 _ (by decide), h2 _ (by decide) (by decide)]; exact hit) ?_
    intro jv loc4 hjv h4j h4fr h4it
    have h4 : ∀ y, y ≠ "_j" → y ≠ "_it" → y ≠ "_e" → y ≠ "_h" → loc4.get? y = loc.get? y := fun y a' b' c' d' => by
      rw [h4fr y a' b', h3 y a', h2 y c' d']
    have h4ns : loc4.get? "_ns" = some (.ptr ⟨.blk N, []⟩) := by
      rw [h4 _ (by decide) (by decide) (by decide) (by decide)]; exact hns
    have h4e : loc4.get? "_e" = some (.ptr a) := by
      rw [h4fr _ (by decide) (by decide), h3 _ (by decide)]; exact h2e
    have h4h : loc4.get? "_h" = some (.u32 hc) := by
      rw [h4fr _ (by decide) (by decide), h3 _ (by decide)]; exact h2h
    obtain ⟨-, hqrow, hqc, hqhc, -⟩ := htab' q hql
    rw [← hjv] at hqrow hqhc
    refine ex_cons (x_set_slot Ohash.rowF h4ns h4j (by rw [hqrow]; rfl) (ev_var h4e)) ?_
    refine ex_cons (x_set_slot Ohash.hcF h4ns h4j
      (by rw [rdP_wrP_fld _ _ (by decide), hqhc]; rfl) (ev_var h4h)) ?_
    rw [hjv]
    have hrt : ∀ j b', slot T' j = some b' → b'.root ≠ .blk N := fun j b' hb => hold.rows b' (hrows' j b' hb)
    refine ex_nil ⟨rfl, _, T'.set q (some a), loc4, rfl, ⟨(hout.wrP q _ _).wrP q _ _,
      (by rw [wrP_next, wrP_next]; exact hnext), ThashC.wrP_fresh (ThashC.wrP_fresh hfr _ _ _) _ _ _,
      (by rw [List.length_set]; exact hlen'),
      t.tab_set htab' hql haN (by rw [t.hvN_out hout haN]; exact hha) hrt,
      (hsl'.wrP_slot (w := .ptr a) (by simp [slotNames]) trivial).wrP_slot (w := .u32 hc) (by simp [slotNames]) trivial, ?_, ?_⟩,
      by rw [wrP_al_eq, wrP_al_eq], by rw [wrP_ah_eq, wrP_ah_eq],
      (fun y a' b' c' d' => h4 y c' d' a' b'), (by rw [h4e]; rfl),
      (by rw [h4h]; rfl), (by rw [h4j]; rfl), h4it⟩
    · rw [filterMap_take_succ T i hi, hs]
      simpa using hok2
    · intro j b' hb'
      by_cases e : j = q
      · subst e; rw [Ohash.slot_set_self hql, Option.some.injEq] at hb'; subst hb'; exact hars
      · rw [Ohash.slot_set_ne (Ne.symm e)] at hb'; exact hrows' j b' hb'

end Oh

end Amcc.Gen.OhashC
