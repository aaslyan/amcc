import Amcc.Containers.HashIdx.Model
import Amcc.Containers.HashIdx.Template
import Amcc.Containers.OrdList.TreeC

/-!
# `HashIdx`: the template meets the model

AMCC's evaluator, run on each index function, computes the model's loop
(`Amcc/Containers/HashIdx/Model.lean`) on the table the parent points at.
The state is read off memory: the table block `tb` that `db->tab` points at
holds the slots `T` (each `NULL` or a row), `db->mask` and `db->n` hold the
mask and the count (`Shp`), and a row's key and stored hash are its fields
(`keyM`, `hvM`).

* `find_sim`, `slot_sim`: the probes compute the model's, memory unchanged;
* `insert_sim`: the insert stores the hash and the flag, counts, and fills
  the slot the model's probe finds;
* `remove_sim`: the remove clears the flag, uncounts, and runs the model's
  backward shift.

Moved from the multi-asset exchange's `Store/C/HashC.lean`: the simulation
proofs are its, with its record heap replaced by facts about memory.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Amcc.Containers.HashIdx

open CSubset Amcc.Logic Amcc.Lens Amcc.Containers
open Amcc.Containers.OrdList.TreeC (Ptr encPtr DB Cl Ex ex_nil ex_cons ex_ret ex_forN_sim callAt_val
  callAt_none callAt_ex ex_call_to s_var ex_whenNull ex_whenB args2 bin_eq_encPtr bin_eq_encPtr_null outV)
open Amcc.Containers.Hash (wrap dist slot HashOK findF slotF emptyF shiftF findBody slotBody emptyBody
  shiftBody home)
open Amcc.Containers.Tree (Ctl loopN)

variable {prog : Program}

/-! ## The index read off memory -/

namespace Layout

variable (L : Layout)

/-- A row's key, as the model's. -/
def keyM (m : Mem) (a : Nat) : Nat :=
  match rdB m a L.key with
  | some (.u64 k) => k.toNat
  | _ => 0

/-- A row's stored hash, as the model's. -/
def hvM (m : Mem) (a : Nat) : Nat :=
  match rdB m a L.hash with
  | some (.u32 h) => h.toNat
  | _ => 0

/-- **The table's shape.** `db->tab` points at block `tb`, which holds the
slots `T`; there are `S = 2^k ≤ 2^31` of them; `db->mask` is `S - 1` and
`db->n`, `n`, is below `S`. -/
structure Shp (m : Mem) (db tb S : Nat) (T : List Ptr) (mk n : UInt32) : Prop where
  tab : rdB m db L.tab = some (.ptr ⟨.blk tb, []⟩)
  blk : m.hp.get? tb = some (.arr (T.map encPtr))
  mask : rdB m db L.mask = some (.u32 mk)
  cnt : rdB m db L.n = some (.u32 n)
  pow : ∃ k, k ≤ 31 ∧ S = 2 ^ k
  len : T.length = S
  maskv : mk.toNat + 1 = S
  nlt : n.toNat < S

end Layout

/-! ## `u32` positions (moved as they stand) -/

section arith
variable {S : Nat}

theorem pow_le {k : Nat} (hk : k ≤ 31) : 2 ^ k ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hk

/-- Masking by `S - 1` is the remainder by `S`. -/
theorem mask_toNat {x mk : UInt32} (hp : ∃ k, k ≤ 31 ∧ S = 2 ^ k) (hm : mk.toNat + 1 = S) :
    (x &&& mk).toNat = x.toNat % S := by
  obtain ⟨k, -, rfl⟩ := hp
  exact u32_band_mask hm

/-- `(i + 1) & mask` is one slot on. -/
theorem step_toNat {i mk : UInt32} (hp : ∃ k, k ≤ 31 ∧ S = 2 ^ k) (hm : mk.toNat + 1 = S)
    (hi : i.toNat < S) : ((i + Nat.toUInt32 1) &&& mk).toNat = wrap S i.toNat 1 := by
  obtain ⟨k, hk, hS⟩ := hp
  have h31 := pow_le hk
  rw [mask_toNat ⟨k, hk, hS⟩ hm, u32_add_toNat (by simp; omega)]
  rw [show (Nat.toUInt32 1).toNat = 1 from rfl]; simp only [wrap]
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [show i.toNat + 1 = S by omega, Nat.mod_self]; omega

/-- `(j - h) & mask` is the distance from `h` to `j`. -/
theorem sub_toNat {j h mk : UInt32} (hp : ∃ k, k ≤ 31 ∧ S = 2 ^ k) (hm : mk.toNat + 1 = S)
    (hj : j.toNat < S) (hh : h.toNat < S) : ((j - h) &&& mk).toNat = dist S h.toNat j.toNat := by
  obtain ⟨k, hk, hS⟩ := hp
  have h31 := pow_le hk
  rw [mask_toNat ⟨k, hk, hS⟩ hm, UInt32.toNat_sub]
  have hd : S ∣ 2 ^ 32 := by rw [hS]; exact Nat.pow_dvd_pow 2 (by omega)
  rw [Nat.mod_mod_of_dvd _ hd]
  obtain ⟨q, hq⟩ := hd
  have hq1 : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with e | e
    · subst e; simp at hq
    · exact e
  have e1 : 2 ^ 32 - h.toNat + j.toNat = (S - h.toNat + j.toNat) + S * (q - 1) := by
    rw [Nat.mul_sub_one]; omega
  rw [e1, Nat.add_mul_mod_self_left]
  unfold dist
  split
  · rw [show S - h.toNat + j.toNat = (j.toNat - h.toNat) + S * 1 by omega, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [show S - h.toNat + j.toNat = j.toNat + S - h.toNat by omega]; exact Nat.mod_eq_of_lt (by omega)

theorem bound_toNat {n : UInt32} (h : n.toNat < 2 ^ 31) : (n + Nat.toUInt32 1).toNat = n.toNat + 1 := by
  rw [u32_add_toNat (by simp; omega)]; simp

end arith

theorem Layout.Shp.le {L : Layout} {m : Mem} {db tb S : Nat} {T : List Ptr} {mk n : UInt32}
    (h : L.Shp m db tb S T mk n) : S ≤ 2 ^ 31 := by
  obtain ⟨k, hk, rfl⟩ := h.pow; exact pow_le hk

theorem slot_of {T : List Ptr} {y a : Nat} (h : T[y]? = some (some a)) : slot T y = some a := by
  simp [slot, h]

theorem bin_eq_u64 (a b : UInt64) : evalBin .eq (.u64 a) (.u64 b) = .ok (.bool (a == b)) := rfl

theorem u64_beq (a b : UInt64) : (a == b) = decide (a.toNat = b.toNat) := by
  by_cases h : a = b
  · subst h; simp
  · have : a.toNat ≠ b.toNat := fun e => h (UInt64.toNat.inj e)
    simp [h, this]

/-- The simp set unfolding an index function's body. -/
macro "unfold_ix" : tactic =>
  `(tactic| simp only [Layout.fnD, Layout.dbA, Layout.parVar, Layout.tabLocals, Layout.setBoundI,
    Layout.maskE, Layout.stepS, Layout.rvx, Layout.slotAt, Layout.set, Layout.var, Layout.rd, Layout.g,
    Layout.pf, Layout.when, Layout.blk, Layout.eq, Layout.nullO, Layout.lu32, Layout.lb, Layout.inc,
    Layout.dec, List.cons_append, List.nil_append, List.append_assoc])

/-! ## Find -/

/-- `<pfx>_find`'s frame. -/
def frFind (db k hv t mk i bd it p : Value) : Env :=
  [(DB, db), ("k", k), ("hv", hv), ("t", t), ("mk", mk), ("i", i), ("bound", bd), ("it", it), ("p", p)]

/-- **`<pfx>_find` computes the model's probe.** It reads only. -/
theorem find_sim {L : Layout} (hlk : lookupFun prog (L.f "find") = .ok L.findFn)
    {m : Mem} {db tb S : Nat} {T : List Ptr} {mk n : UInt32} (hs : L.Shp m db tb S T mk n)
    (hrow : ∀ y a, slot T y = some a → ∃ k : UInt64, rdB m a L.key = some (.u64 k))
    {k : UInt64} {hv : UInt32} {r : Option Nat}
    (h : findF T (L.keyM m) k.toNat hv.toNat n.toNat = some r) (dd : Nat) :
    callAt prog dd m (L.f "find") [encPtr (some db), .u64 k, .u32 hv] = .ok (m, some (encPtr r)) := by
  have hle := hs.le
  have hn := hs.nlt
  have hb := hs.blk
  refine callAt_val (fr := frFind (encPtr (some db)) (.u64 k) (.u32 hv) .null (.u32 0) (.u32 0) (.u32 0) (.u32 0) .null)
    hlk rfl rfl ?_
  unfold_ix
  refine s_var (by rfl) (ev_g hs.tab) ?_
  refine s_var (by rfl) (ev_g hs.mask) ?_
  refine s_var (by rfl) (ev_bin_ok (by decide) (by decide) (ev_var (by rfl)) (ev_var (by rfl)) rfl) ?_
  refine s_var (by rfl) (ev_bin_ok (by decide) (by decide) (ev_g hs.cnt) (ev_lit_u32 _) rfl) ?_
  have hl : loopN (findBody T (L.keyM m) k.toNat) (fun _ => some none)
      (n + Nat.toUInt32 1).toNat (hv &&& mk).toNat = some r := by
    rw [bound_toNat (by omega), mask_toNat hs.pow hs.maskv, ← hs.len]; exact h
  refine ex_forN_sim (findBody T (L.keyM m) k.toNat) (fun _ => some none)
    (fun s σ => ∃ iv it p, iv.toNat = s ∧ σ = m.toStore (frFind (encPtr (some db)) (.u64 k) (.u32 hv)
      (.ptr ⟨.blk tb, []⟩) (.u32 mk) (.u32 iv) (.u32 (n + Nat.toUInt32 1)) it p))
    (fun r σ v => σ.toMem = m ∧ v = some (encPtr r))
    (evalIndex_var (by rfl)) (fun _ _ w h => by obtain ⟨iv, _, p, e1, e2⟩ := h; exact ⟨iv, w, p, e1, by subst e2; rfl⟩) ?_
    ⟨_, _, _, rfl, rfl⟩ hl (fun σ' v ⟨e1, e2⟩ => ⟨e1, e2⟩) ?_
  · rintro s _ cr ⟨iv, it, p, rfl, rfl⟩ hm
    unfold findBody at hm
    cases hT : T[iv.toNat]? with
    | none => rw [hT] at hm; cases hm
    | some v =>
      have hil : iv.toNat < S := by rw [← hs.len]; exact (List.getElem?_eq_some_iff.mp hT).1
      refine s_var (by rfl) (ev_idx (b := tb) rfl (by rfl) hb
        (by rw [List.getElem?_map, hT]; rfl)) ?_
      rw [hT] at hm
      refine ex_whenNull (x := "p") (p := v) (by rfl) (fun hv0 => ?_) (fun a ha => ?_)
      · subst hv0
        simp only [Option.some.injEq] at hm
        subst hm
        exact ex_ret (x_ret_some (ev_null _)) ⟨_, rfl, rfl, rfl⟩
      · subst ha
        obtain ⟨ka, hka⟩ := hrow _ a (slot_of hT)
        have hkey : L.keyM m a = ka.toNat := by simp [Layout.keyM, hka]
        refine ex_whenB (ev_bin_ok (by decide) (by decide) (ev_pf (by rfl) hka)
          (ev_var (by rfl)) (bin_eq_u64 _ _)) (fun hk => ?_) (fun hk => ?_)
        · rw [u64_beq, decide_eq_true_iff] at hk
          dsimp only at hm; rw [hkey, if_pos hk, Option.some.injEq] at hm
          subst hm
          exact ex_ret (x_ret_some (ev_var (by rfl))) ⟨_, rfl, rfl, rfl⟩
        · rw [u64_beq, decide_eq_false_iff_not] at hk
          dsimp only at hm; rw [hkey, if_neg hk, Option.some.injEq] at hm
          subst hm
          refine s_var (by rfl) (ev_bin_ok (by decide) (by decide)
            (ev_bin_ok (by decide) (by decide) (ev_var (by rfl)) (ev_lit_u32 _) rfl) (ev_var (by rfl)) rfl) ?_
          exact ex_nil ⟨rfl, _, _, _, by rw [step_toNat hs.pow hs.maskv hil, hs.len], rfl⟩
  · rintro s σ hf ⟨iv, it, p, -, rfl⟩
    simp only [Option.some.injEq] at hf
    subst hf
    exact ex_ret (x_ret_some (ev_null _)) ⟨rfl, rfl⟩

/-! ## Layout facts -/

namespace Layout

/-- **A usable index layout**: its six fields are distinct. -/
def Valid (L : Layout) : Prop := [L.key, L.hash, L.inl, L.tab, L.mask, L.n].Nodup

instance (L : Layout) : Decidable L.Valid := by unfold Valid; exact inferInstance

/-- The distinctness facts the proofs use. -/
structure Distinct (L : Layout) : Prop where
  key_hash : L.key ≠ L.hash
  key_inl : L.key ≠ L.inl
  key_tab : L.key ≠ L.tab
  key_mask : L.key ≠ L.mask
  key_n : L.key ≠ L.n
  hash_inl : L.hash ≠ L.inl
  hash_tab : L.hash ≠ L.tab
  hash_mask : L.hash ≠ L.mask
  hash_n : L.hash ≠ L.n
  inl_tab : L.inl ≠ L.tab
  inl_mask : L.inl ≠ L.mask
  inl_n : L.inl ≠ L.n
  tab_mask : L.tab ≠ L.mask
  tab_n : L.tab ≠ L.n
  mask_n : L.mask ≠ L.n

theorem Valid.distinct {L : Layout} (hv : L.Valid) : L.Distinct := by
  unfold Valid at hv
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hv
  exact { key_hash := by grind, key_inl := by grind, key_tab := by grind, key_mask := by grind,
          key_n := by grind, hash_inl := by grind, hash_tab := by grind, hash_mask := by grind,
          hash_n := by grind, inl_tab := by grind, inl_mask := by grind, inl_n := by grind,
          tab_mask := by grind, tab_n := by grind, mask_n := by grind }

end Layout

/-- A field write leaves an array block as it was. -/
theorem get?_wrB_arr {m : Mem} {b tb : Nat} {f : Ident} {w : Value} {vs : List Value}
    (h : m.hp.get? tb = some (.arr vs)) : (wrB m b f w).hp.get? tb = some (.arr vs) := by
  show (m.hp.set b _).get? tb = _
  by_cases e : tb = b
  · subst e; rw [Heap.get?_set_self, h]; rfl
  · rw [Heap.get?_set_ne _ e]; exact h

/-! ## Slot -/

/-- `<pfx>_slot`'s frame. -/
def frSlot (db o t mk i bd it : Value) : Env :=
  [(DB, db), ("o", o), ("t", t), ("mk", mk), ("i", i), ("bound", bd), ("it", it)]

/-- `(*t)[i] == p` for a slot holding `v` and a pointer local holding `w`. -/
theorem ev_slot_eq {m : Mem} {loc : Env} {tb : Nat} {vs : List Ptr} {iv : UInt32} {v w : Ptr}
    {i x : Ident} (ht : loc.get? "t" = some (.ptr ⟨.blk tb, []⟩)) (hi : loc.get? i = some (.u32 iv))
    (hb : m.hp.get? tb = some (.arr (vs.map encPtr))) (hv : vs[iv.toNat]? = some v)
    (hx : loc.get? x = some (encPtr w)) :
    evalExpr (m.toStore loc) (.bin .eq (.rd (.idx (.deref "t") (.var i))) (.rd (.var x))) =
      .ok (.bool (decide (v = w))) :=
  ev_bin_ok (by decide) (by decide) (ev_idx ht hi hb (by rw [List.getElem?_map, hv]; rfl))
    (ev_var hx) (bin_eq_encPtr v w)

/-- `(*t)[i] == NULL`. -/
theorem ev_slot_null {m : Mem} {loc : Env} {tb : Nat} {vs : List Ptr} {iv : UInt32} {v : Ptr}
    {i : Ident} {τ : Ty} (ht : loc.get? "t" = some (.ptr ⟨.blk tb, []⟩)) (hi : loc.get? i = some (.u32 iv))
    (hb : m.hp.get? tb = some (.arr (vs.map encPtr))) (hv : vs[iv.toNat]? = some v) :
    evalExpr (m.toStore loc) (.bin .eq (.rd (.idx (.deref "t") (.var i))) (.null τ)) =
      .ok (.bool v.isNone) :=
  ev_bin_ok (by decide) (by decide) (ev_idx ht hi hb (by rw [List.getElem?_map, hv]; rfl))
    (ev_null _) (bin_eq_encPtr_null v)

/-- **`<pfx>_slot` computes the model's search for a row.** It reads only. -/
theorem slot_sim {L : Layout} (hlk : lookupFun prog (L.f "slot") = .ok L.slotFn)
    {m : Mem} {db tb S : Nat} {T : List Ptr} {mk n : UInt32} (hs : L.Shp m db tb S T mk n) {o : Nat}
    {ho : UInt32} (hho : rdB m o L.hash = some (.u32 ho)) {i : Nat}
    (h : slotF T o (L.hvM m o) n.toNat = some i) (dd : Nat) :
    ∃ iv : UInt32, iv.toNat = i ∧
      callAt prog dd m (L.f "slot") [encPtr (some db), encPtr (some o)] = .ok (m, some (.u32 iv)) := by
  have hle := hs.le
  have hn := hs.nlt
  have hb := hs.blk
  have hhv : L.hvM m o = ho.toNat := by simp [Layout.hvM, hho]
  obtain ⟨m', r, hc, rfl, iv, hiv, rfl⟩ := callAt_ex
    (R := fun m' r => m' = m ∧ ∃ iv : UInt32, iv.toNat = i ∧ r = some (.u32 iv)) (d := dd) (m := m)
    (f := L.f "slot") (args := [encPtr (some db), encPtr (some o)])
    (fr := frSlot (encPtr (some db)) (encPtr (some o)) .null (.u32 0) (.u32 0) (.u32 0) (.u32 0)) hlk rfl rfl (by
    unfold_ix
    refine s_var (by rfl) (ev_g hs.tab) ?_
    refine s_var (by rfl) (ev_g hs.mask) ?_
    refine s_var (by rfl) (ev_bin_ok (by decide) (by decide) (ev_pf (by rfl) hho)
      (ev_var (by rfl)) rfl) ?_
    refine s_var (by rfl) (ev_bin_ok (by decide) (by decide) (ev_g hs.cnt) (ev_lit_u32 _) rfl) ?_
    have hl : loopN (slotBody T o) (fun i => some i)
        (n + Nat.toUInt32 1).toNat (ho &&& mk).toNat = some i := by
      rw [bound_toNat (by omega), mask_toNat hs.pow hs.maskv, ← hs.len, ← hhv]; exact h
    refine ex_forN_sim (slotBody T o) (fun i => some i)
      (fun s σ => ∃ iv it, iv.toNat = s ∧ σ = m.toStore (frSlot (encPtr (some db)) (encPtr (some o))
        (.ptr ⟨.blk tb, []⟩) (.u32 mk) (.u32 iv) (.u32 (n + Nat.toUInt32 1)) it))
      (fun r σ v => σ.toMem = m ∧ ∃ iv : UInt32, iv.toNat = r ∧ v = some (.u32 iv))
      (evalIndex_var (by rfl))
      (fun _ _ w h => by obtain ⟨iv, _, e1, e2⟩ := h; exact ⟨iv, w, e1, by subst e2; rfl⟩) ?_
      ⟨_, _, rfl, rfl⟩ hl (fun σ' v ⟨e1, e2⟩ => ⟨e1, e2⟩) ?_
    · rintro s _ cr ⟨iv, it, rfl, rfl⟩ hm
      unfold slotBody at hm
      cases hT : T[iv.toNat]? with
      | none => rw [hT] at hm; cases hm
      | some v =>
        have hil : iv.toNat < S := by rw [← hs.len]; exact (List.getElem?_eq_some_iff.mp hT).1
        rw [hT] at hm
        dsimp only at hm
        refine ex_whenB (ev_slot_eq rfl (by rfl) hb hT (by rfl)) (fun hk => ?_) (fun hk => ?_)
        · rw [decide_eq_true_iff] at hk
          rw [if_pos hk, Option.some.injEq] at hm
          subst hm
          exact ex_ret (x_ret_some (ev_var (by rfl))) ⟨_, rfl, rfl, iv, rfl, rfl⟩
        · rw [decide_eq_false_iff_not] at hk
          rw [if_neg hk, Option.some.injEq] at hm
          subst hm
          refine s_var (by rfl) (ev_bin_ok (by decide) (by decide)
            (ev_bin_ok (by decide) (by decide) (ev_var (by rfl)) (ev_lit_u32 _) rfl) (ev_var (by rfl)) rfl) ?_
          exact ex_nil ⟨rfl, _, _, by rw [step_toNat hs.pow hs.maskv hil, hs.len], rfl⟩
    · rintro s σ hf ⟨iv, it, e, rfl⟩
      simp only [Option.some.injEq] at hf
      subst hf
      exact ex_ret (x_ret_some (ev_var (by rfl))) ⟨rfl, iv, e, rfl⟩)
  exact ⟨iv, hiv, hc⟩

/-! ## Insert -/

/-- `<pfx>_insert`'s frame. -/
def frIns (db o hv t mk i bd it : Value) : Env :=
  [(DB, db), ("o", o), ("hv", hv), ("t", t), ("mk", mk), ("i", i), ("bound", bd), ("it", it)]

/-- The memory `<pfx>_insert(db, o, hv)` leaves before its probe. -/
def insPre (L : Layout) (m : Mem) (db o : Nat) (hv n : UInt32) : Mem :=
  wrB (wrB (wrB m o L.hash (.u32 hv)) o L.inl (.bool true)) db L.n (.u32 (n + Nat.toUInt32 1))

/-- **`<pfx>_insert` computes the model's insert**: it stores the hash and
the flag, counts, and fills the free slot the model's probe finds. -/
theorem insert_sim {L : Layout} (hd : L.Distinct) {nm : String}
    (hlk : lookupFun prog nm = .ok { L.insertFn with name := nm })
    {m : Mem} {db tb S : Nat} {T : List Ptr} {mk n : UInt32} (hs : L.Shp m db tb S T mk n) {o : Nat}
    (hoh : (rdB m o L.hash).isSome) (hoi : (rdB m o L.inl).isSome) {hv : UInt32} {p : Nat}
    (h : emptyF T hv.toNat n.toNat = some p) (dd : Nat) :
    ∃ m', callAt prog dd m nm [encPtr (some db), encPtr (some o), .u32 hv] = .ok (m', none) ∧
      m' = wrA (insPre L m db o hv n) tb (T.map encPtr) p (encPtr (some o)) := by
  have hle := hs.le
  have hn := hs.nlt
  obtain ⟨w0, hw0⟩ := Option.isSome_iff_exists.mp hoh
  obtain ⟨w1, hw1⟩ := Option.isSome_iff_exists.mp hoi
  refine callAt_none (fr := frIns (encPtr (some db)) (encPtr (some o)) (.u32 hv) .null (.u32 0) (.u32 0) (.u32 0) (.u32 0))
    hlk rfl rfl ?_
  unfold_ix
  refine ex_cons (x_set_pf (by rfl) hw0 (ev_var (by rfl))) ?_
  have hw1' : rdB (wrB m o L.hash (.u32 hv)) o L.inl = some w1 := by
    rw [rdB_wrB_ne_fld _ _ _ hd.hash_inl.symm]; exact hw1
  refine ex_cons (x_set_pf (by rfl) hw1' (ev_lit_bool _)) ?_
  -- the reads of the parent, past the two row writes
  have hr : ∀ f, f ≠ L.hash → f ≠ L.inl →
      rdB (wrB (wrB m o L.hash (.u32 hv)) o L.inl (.bool true)) db f = rdB m db f := by
    intro f h1 h2; rw [rdB_wrB_ne_fld _ _ _ h2, rdB_wrB_ne_fld _ _ _ h1]
  refine s_var (by rfl) (ev_g ((hr _ hd.hash_tab.symm hd.inl_tab.symm).trans hs.tab)) ?_
  refine s_var (by rfl) (ev_g ((hr _ hd.hash_mask.symm hd.inl_mask.symm).trans hs.mask)) ?_
  refine s_var (by rfl) (ev_bin_ok (by decide) (by decide) (ev_var (by rfl)) (ev_var (by rfl)) rfl) ?_
  have hcnt2 := (hr _ hd.hash_n.symm hd.inl_n.symm).trans hs.cnt
  refine s_var (by rfl) (ev_bin_ok (by decide) (by decide) (ev_g hcnt2) (ev_lit_u32 _) rfl) ?_
  refine ex_cons (x_set_pf (by rfl) hcnt2 (ev_bin_ok (by decide) (by decide) (ev_pf (by rfl) hcnt2)
    (ev_lit_u32 _) rfl)) ?_
  have hb : (insPre L m db o hv n).hp.get? tb = some (.arr (T.map encPtr)) :=
    get?_wrB_arr (get?_wrB_arr (get?_wrB_arr hs.blk))
  have hl : loopN (emptyBody T) (fun _ => none)
      (n + Nat.toUInt32 1).toNat (hv &&& mk).toNat = some p := by
    rw [bound_toNat (by omega), mask_toNat hs.pow hs.maskv, ← hs.len]; exact h
  refine ex_forN_sim (emptyBody T) (fun _ => none)
    (fun s σ => ∃ iv it, iv.toNat = s ∧ σ = (insPre L m db o hv n).toStore (frIns (encPtr (some db))
      (encPtr (some o)) (.u32 hv) (.ptr ⟨.blk tb, []⟩) (.u32 mk) (.u32 iv) (.u32 (n + Nat.toUInt32 1)) it))
    (fun p σ v => v = none ∧ σ.toMem = wrA (insPre L m db o hv n) tb (T.map encPtr) p (encPtr (some o)))
    (evalIndex_var (by rfl))
    (fun _ _ w h => by obtain ⟨iv, _, e1, e2⟩ := h; exact ⟨iv, w, e1, by subst e2; rfl⟩) ?_
    ⟨_, _, rfl, rfl⟩ hl (fun σ' v ⟨e1, e2⟩ => ⟨e1, e2⟩) (fun _ _ hf => by cases hf)
  rintro s _ cr ⟨iv, it, rfl, rfl⟩ hm
  unfold emptyBody at hm
  cases hTi : T[iv.toNat]? with
  | none => rw [hTi] at hm; cases hm
  | some v =>
    have hil : iv.toNat < S := by rw [← hs.len]; exact (List.getElem?_eq_some_iff.mp hTi).1
    rw [hTi] at hm
    refine ex_whenB (ev_slot_null rfl (by rfl) hb hTi) (fun hk => ?_) (fun hk => ?_)
    · cases v with
      | some _ => cases hk
      | none =>
        simp only [Option.some.injEq] at hm
        subst hm
        refine ex_cons (x_set_idx rfl (by rfl) hb (by simp [hs.len, hil]) (ev_var (by rfl))) ?_
        exact ex_ret (x_ret_none _) ⟨none, rfl, rfl, rfl⟩
    · cases v with
      | none => cases hk
      | some _ =>
        simp only [Option.some.injEq] at hm
        subst hm
        refine s_var (by rfl) (ev_bin_ok (by decide) (by decide)
          (ev_bin_ok (by decide) (by decide) (ev_var (by rfl)) (ev_lit_u32 _) rfl) (ev_var (by rfl)) rfl) ?_
        exact ex_nil ⟨rfl, _, _, by rw [step_toNat hs.pow hs.maskv hil, hs.len], rfl⟩

/-! ## Remove -/

/-- Memory `m` with the table block `tb` holding `T`. -/
def withTab (m : Mem) (tb : Nat) (T : List Ptr) : Mem := { m with hp := m.hp.set tb (.arr (T.map encPtr)) }

theorem heap_set_same : ∀ {h : Heap} {b : Nat} {v : Value}, h.get? b = some v → h.set b v = h
  | [], _, _, hh => by cases hh
  | (k, w) :: t, b, v, hh => by
    simp only [Heap.get?] at hh
    simp only [Heap.set]
    split
    · rename_i e; rw [if_pos e] at hh; cases hh; rfl
    · rename_i e; rw [if_neg e] at hh; rw [heap_set_same hh]

theorem withTab_self {m : Mem} {tb : Nat} {T : List Ptr} (h : m.hp.get? tb = some (.arr (T.map encPtr))) :
    withTab m tb T = m := by
  unfold withTab; rw [heap_set_same h]

theorem withTab_get {m : Mem} {tb : Nat} {T T' : List Ptr} (h : m.hp.get? tb = some (.arr (T.map encPtr))) :
    (withTab m tb T').hp.get? tb = some (.arr (T'.map encPtr)) := by
  show (m.hp.set tb _).get? tb = _
  rw [Heap.get?_set_self, h]; rfl

theorem heap_set_set : ∀ (h : Heap) (b : Nat) (v w : Value), (h.set b v).set b w = h.set b w
  | [], _, _, _ => rfl
  | (k, u) :: t, b, v, w => by
    simp only [Heap.set]
    split
    · rename_i e; simp only [Heap.set, if_pos e]
    · rename_i e; simp only [Heap.set, if_neg e, heap_set_set t b v w]

theorem wrA_withTab (m : Mem) (tb : Nat) (T : List Ptr) (i : Nat) (v : Ptr) :
    wrA (withTab m tb T) tb (T.map encPtr) i (encPtr v) = withTab m tb (T.set i v) := by
  simp only [wrA, withTab, heap_set_set, List.map_set]

theorem rdB_withTab {m : Mem} {tb a : Nat} {T T0 : List Ptr} {f : Ident}
    (hb : m.hp.get? tb = some (.arr (T0.map encPtr))) : rdB (withTab m tb T) a f = rdB m a f := by
  unfold rdB withTab
  by_cases e : a = tb
  · subst e; rw [Heap.get?_set_self, hb]; rfl
  · rw [Heap.get?_set_ne _ e]

/-- `<pfx>_remove`'s frame. -/
def frRem (db o t mk hole j h bd it q : Value) : Env :=
  [(DB, db), ("o", o), ("t", t), ("mk", mk), ("hole", hole), ("j", j), ("h", h), ("bound", bd), ("it", it),
   ("q", q)]

/-- The memory `<pfx>_remove(db, o)` leaves before its shift. -/
def remPre (L : Layout) (m : Mem) (db o : Nat) (n : UInt32) : Mem :=
  wrB (wrB m o L.inl (.bool false)) db L.n (.u32 (n - Nat.toUInt32 1))

/-- **`<pfx>_remove` computes the model's remove**: the slot of `o`
(`<pfx>_slot`), the flag and the count, then the backward shift. -/
theorem remove_sim {L : Layout} (hd : L.Distinct) (hlk : lookupFun prog (L.f "remove") = .ok L.removeFn)
    (hlks : lookupFun prog (L.f "slot") = .ok L.slotFn)
    {m : Mem} {db tb S : Nat} {T : List Ptr} {mk n : UInt32} (hs : L.Shp m db tb S T mk n) {o : Nat}
    {ho : UInt32} (hho : rdB m o L.hash = some (.u32 ho)) (hoi : (rdB m o L.inl).isSome)
    (hrow : ∀ y a, slot T y = some a → ∃ h : UInt32, rdB m a L.hash = some (.u32 h))
    (hn1 : 1 ≤ n.toNat) {i0 : Nat} (hi0 : i0 < S)
    (hi : slotF T o (L.hvM m o) n.toNat = some i0) {T' : List Ptr}
    (h : shiftF (L.hvM m) T i0 n.toNat = some T') (dd : Nat) :
    ∃ m', callAt prog (dd + 1) m (L.f "remove") [encPtr (some db), encPtr (some o)] = .ok (m', none) ∧
      m' = withTab (remPre L m db o n) tb T' := by
  have hle := hs.le
  have hn := hs.nlt
  obtain ⟨iv0, hiv0, hc⟩ := slot_sim hlks hs hho hi dd
  obtain ⟨w1, hw1⟩ := Option.isSome_iff_exists.mp hoi
  refine callAt_none (fr := frRem (encPtr (some db)) (encPtr (some o)) .null (.u32 0) (.u32 0) (.u32 0) (.u32 0) (.u32 0)
    (.u32 0) .null) hlk rfl rfl ?_
  unfold_ix
  refine ex_call_to (by rfl) (args2 (ev_var (by rfl)) (ev_var (by rfl))) hc ?_
  refine ex_cons (x_set_pf (by rfl) hw1 (ev_lit_bool _)) ?_
  have hcnt1 : rdB (wrB m o L.inl (.bool false)) db L.n = some (.u32 n) := by
    rw [rdB_wrB_ne_fld _ _ _ hd.inl_n.symm]; exact hs.cnt
  refine ex_cons (x_set_pf (by rfl) hcnt1 (ev_bin_ok (by decide) (by decide) (ev_pf (by rfl) hcnt1)
    (ev_lit_u32 _) rfl)) ?_
  have hr2 : ∀ f, f ≠ L.inl → f ≠ L.n → rdB (remPre L m db o n) db f = rdB m db f := by
    intro f h1 h2; simp only [remPre]; rw [rdB_wrB_ne_fld _ _ _ h2, rdB_wrB_ne_fld _ _ _ h1]
  have hcnt2 : rdB (remPre L m db o n) db L.n = some (.u32 (n - Nat.toUInt32 1)) := rdB_wrB_self hcnt1 _
  refine s_var (by rfl) (ev_g ((hr2 _ hd.inl_tab.symm hd.tab_n).trans hs.tab)) ?_
  refine s_var (by rfl) (ev_g ((hr2 _ hd.inl_mask.symm hd.mask_n).trans hs.mask)) ?_
  refine s_var (by rfl) (ev_var (by rfl)) ?_
  refine s_var (by rfl) (ev_bin_ok (by decide) (by decide) (ev_g hcnt2) (ev_lit_u32 _) rfl) ?_
  have hbd : ((n - Nat.toUInt32 1) + Nat.toUInt32 1).toNat = n.toNat := by
    rw [u32_add_toNat (by rw [u32_sub_toNat (by simp; omega)]; simp; omega),
      u32_sub_toNat (by simp; omega)]
    simp; omega
  have hb2 : (remPre L m db o n).hp.get? tb = some (.arr (T.map encPtr)) :=
    get?_wrB_arr (get?_wrB_arr hs.blk)
  have hl : loopN (shiftBody (L.hvM m)) (fun _ => none) ((n - Nat.toUInt32 1) + Nat.toUInt32 1).toNat
      (T, iv0.toNat, iv0.toNat) = some T' := by rw [hbd, hiv0]; exact h
  -- a row's stored hash survives every write of the remove
  have hhash : ∀ (T1 : List Ptr) a (h : UInt32), rdB m a L.hash = some (.u32 h) →
      rdB (withTab (remPre L m db o n) tb T1) a L.hash = some (.u32 h) := by
    intro T1 a h ha
    rw [rdB_withTab hb2]; simp only [remPre]
    rw [rdB_wrB_ne_fld _ _ _ hd.hash_n, rdB_wrB_ne_fld _ _ _ hd.hash_inl]; exact ha
  refine ex_forN_sim (shiftBody (L.hvM m)) (fun _ => none)
    (fun s σ => ∃ hv jv it hq qv, hv.toNat = s.2.1 ∧ jv.toNat = s.2.2 ∧
      σ = (withTab (remPre L m db o n) tb s.1).toStore (frRem (encPtr (some db)) (encPtr (some o))
        (.ptr ⟨.blk tb, []⟩) (.u32 mk) (.u32 hv) (.u32 jv) hq (.u32 ((n - Nat.toUInt32 1) + Nat.toUInt32 1)) it qv) ∧
      s.1.length = S ∧ (∀ y a, slot s.1 y = some a → ∃ h : UInt32, rdB m a L.hash = some (.u32 h)) ∧
      s.2.1 < S ∧ s.2.2 < S)
    (fun T σ v => v = none ∧ σ.toMem = withTab (remPre L m db o n) tb T)
    (evalIndex_var (by rfl))
    (fun _ _ w hr => by
      obtain ⟨hv, jv, _, hq, qv, e1, e2, e3, rest⟩ := hr
      exact ⟨hv, jv, w, hq, qv, e1, e2, by subst e3; rfl, rest⟩) ?_
    ⟨iv0, iv0, _, _, _, rfl, rfl, by rw [withTab_self hb2]; rfl, hs.len, hrow, by show iv0.toNat < S; omega,
      by show iv0.toNat < S; omega⟩ hl
    (fun σ' v ⟨e1, e2⟩ => ⟨e1, e2⟩) (fun _ _ hf => by cases hf)
  rintro ⟨T1, hole, j⟩ _ cr ⟨hv, jv, it, hq, qv, rfl, rfl, rfl, hlen, hrows, hhl, hjl⟩ hm
  have hb : (withTab (remPre L m db o n) tb T1).hp.get? tb = some (.arr (T1.map encPtr)) := withTab_get hb2
  have hjv := step_toNat (i := jv) hs.pow hs.maskv hjl
  have hj'l : wrap S jv.toNat 1 < S := Hash.wrap_lt hjl (by omega)
  simp only [shiftBody] at hm
  rw [hlen] at hm
  refine s_var (by rfl) (ev_bin_ok (by decide) (by decide)
    (ev_bin_ok (by decide) (by decide) (ev_var (by rfl)) (ev_lit_u32 _) rfl) (ev_var (by rfl)) rfl) ?_
  cases hT : T1[wrap S jv.toNat 1]? with
  | none => rw [hT] at hm; cases hm
  | some v =>
    rw [hT] at hm
    refine s_var (by rfl) (ev_idx (b := tb) rfl (by rfl) hb
      (by rw [List.getElem?_map, hjv, hT]; rfl)) ?_
    refine ex_whenNull (x := "q") (p := v) (by rfl) (fun hv0 => ?_) (fun q hq0 => ?_)
    · subst hv0
      simp only [Option.some.injEq] at hm
      subst hm
      refine ex_cons (x_set_idx rfl (by rfl) hb (by simp [hlen, hhl]) (ev_null _)) ?_
      refine ex_ret (x_ret_none _) ⟨none, rfl, rfl, ?_⟩
      simp only [Mem.toStore_toMem]
      exact wrA_withTab _ tb T1 hv.toNat none
    · subst hq0
      have hq1 : slot T1 (wrap S jv.toNat 1) = some q := slot_of hT
      obtain ⟨rq, hrq⟩ := hrows _ q hq1
      have hhvq : L.hvM m q = rq.toNat := by simp [Layout.hvM, hrq]
      refine s_var (by rfl) (ev_bin_ok (by decide) (by decide) (ev_pf (by rfl) (hhash T1 q rq hrq))
        (ev_var (by rfl)) rfl) ?_
      have hhm : (rq &&& mk).toNat = L.hvM m q % S := by
        rw [mask_toNat hs.pow hs.maskv, hhvq]
      have hhS : (rq &&& mk).toNat < S := by
        rw [hhm]; exact Nat.mod_lt _ (by omega)
      have hjv'S : ((jv + Nat.toUInt32 1) &&& mk).toNat < S := by rw [hjv]; exact hj'l
      have hhome : Hash.home T1 (L.hvM m) q = L.hvM m q % S := by simp [Hash.home, hlen]
      dsimp only at hm
      rw [hhome] at hm
      refine ex_whenB (ev_bin_ok (by decide) (by decide)
        (ev_bin_ok (by decide) (by decide) (ev_bin_ok (by decide) (by decide) (ev_var (by rfl))
          (ev_var (by rfl)) rfl) (ev_var (by rfl)) rfl)
        (ev_bin_ok (by decide) (by decide) (ev_bin_ok (by decide) (by decide) (ev_var (by rfl))
          (ev_var (by rfl)) rfl) (ev_var (by rfl)) rfl) (bin_le_u32 _ _)) (fun hk => ?_) (fun hk => ?_)
      · rw [decide_eq_true_iff, UInt32.le_iff_toNat_le, sub_toNat hs.pow hs.maskv hjv'S hhl,
          sub_toNat hs.pow hs.maskv hjv'S hhS, hjv, hhm] at hk
        rw [if_pos hk, Option.some.injEq] at hm
        subst hm
        refine ex_cons (x_set_idx rfl (by rfl) hb (by simp [hlen, hhl]) (ev_var (by rfl))) ?_
        refine s_var (by rfl) (ev_var (by rfl)) ?_
        refine OrdList.TreeC.ex_nil ⟨rfl, _, _, it, .u32 (rq &&& mk), encPtr (some q), hjv, hjv, ?_,
          by simp [hlen], ?_, hj'l, hj'l⟩
        · rw [wrA_withTab]; rfl
        · intro y a hy
          by_cases e : hv.toNat = y
          · subst e; rw [Hash.slot_set_self (by rw [hlen]; exact hhl), Option.some.injEq] at hy
            subst hy; exact hrows _ _ hq1
          · rw [Hash.slot_set_ne e] at hy; exact hrows y a hy
      · rw [decide_eq_false_iff_not, UInt32.le_iff_toNat_le, sub_toNat hs.pow hs.maskv hjv'S hhl,
          sub_toNat hs.pow hs.maskv hjv'S hhS, hjv, hhm] at hk
        rw [if_neg hk, Option.some.injEq] at hm
        subst hm
        exact OrdList.TreeC.ex_nil ⟨rfl, _, _, _, _, _, rfl, hjv, rfl, hlen, hrows, hhl, hj'l⟩

/-! ## The index a memory holds -/

namespace Layout

/-- **Memory `m` holds the index `idx`**, parent block `db`, a table of `S`
slots, every indexed row's stored hash `hf` of its key. -/
def Rep (L : Layout) (hf : UInt64 → UInt32) (m : Mem) (db S : Nat) (idx : List Nat) : Prop :=
  ∃ tb T mk n, L.Shp m db tb S T mk n ∧ HashOK T n.toNat (L.hvM m) idx ∧
    (∀ a ∈ idx, ∃ k : UInt64, rdB m a L.key = some (.u64 k) ∧ rdB m a L.hash = some (.u32 (hf k))) ∧
    (∀ a ∈ idx, (rdB m a L.inl).isSome)

end Layout

theorem isSome_wrB' {m : Mem} {a b : Nat} {f g : Ident} {w : Value} (h : (rdB m a f).isSome) :
    (rdB (wrB m b g w) a f).isSome := by
  rw [rdB_wrB]; split
  · rfl
  · exact h

/-- A block with a field is not the table block. -/
theorem ne_tab_of_rdB {m : Mem} {a tb : Nat} {f : Ident} {w : Value} {vs : List Value}
    (ha : rdB m a f = some w) (hb : m.hp.get? tb = some (.arr vs)) : a ≠ tb := by
  intro e; subst e; simp [rdB, hb, getF, Value.getStep] at ha

theorem get?_wrA_self {m : Mem} {tb : Nat} {vs : List Value} (h : m.hp.get? tb = some (.arr vs))
    (i : Nat) (w : Value) : (wrA m tb vs i w).hp.get? tb = some (.arr (vs.set i w)) := by
  show (m.hp.set tb _).get? tb = _
  rw [Heap.get?_set_self, h]; rfl

/-- **`<pfx>_find`.** With distinct keys, the probe from `hf k` answers
`find?` on the index by key; memory is unchanged. -/
theorem find_spec {L : Layout} {hf : UInt64 → UInt32} (hlk : lookupFun prog (L.f "find") = .ok L.findFn)
    {m : Mem} {db S : Nat} {idx : List Nat} (hr : L.Rep hf m db S idx)
    (hu : ∀ a ∈ idx, ∀ b ∈ idx, L.keyM m a = L.keyM m b → a = b) (k : UInt64) (dd : Nat) :
    callAt prog dd m (L.f "find") [encPtr (some db), .u64 k, .u32 (hf k)] =
      .ok (m, some (encPtr (idx.find? (fun a => L.keyM m a == k.toNat)))) := by
  obtain ⟨tb, T, mk, n, hs, hok, hrows, -⟩ := hr
  have hH : ∀ a ∈ idx, L.hvM m a = (fun x => (hf (UInt64.ofNat x)).toNat) (L.keyM m a) := by
    intro a ha
    obtain ⟨ka, hk, hh⟩ := hrows a ha
    simp only [Layout.hvM, Layout.keyM, hk, hh, UInt64.ofNat_toNat]
  have hf' := Hash.find_spec hok (L.keyM m) (fun x => (hf (UInt64.ofNat x)).toNat) hH hu k.toNat
  simp only [UInt64.ofNat_toNat] at hf'
  exact find_sim hlk hs (fun y a hy => by
    obtain ⟨ka, hk, -⟩ := hrows a (hok.mem.mpr ⟨y, hy⟩); exact ⟨ka, hk⟩) hf' dd

/-- **`<pfx>_insert`.** A row `o` not indexed, with key `ko`, room for one
more (`|idx| + 1 < S`): the index becomes `idx ++ [o]`. The call writes
`o`'s hash and flag, the count, and the table block only. -/
theorem insert_spec {L : Layout} {hf : UInt64 → UInt32} (hd : L.Distinct)
    {nm : String} (hlk : lookupFun prog nm = .ok { L.insertFn with name := nm })
    {m : Mem} {db S : Nat} {idx : List Nat} (hr : L.Rep hf m db S idx) {o : Nat} {ko : UInt64}
    (hoi : o ∉ idx) (hko : rdB m o L.key = some (.u64 ko)) (hoh : (rdB m o L.hash).isSome)
    (hol : (rdB m o L.inl).isSome) (hroom : idx.length + 1 < S) (dd : Nat) :
    ∃ m', callAt prog dd m nm [encPtr (some db), encPtr (some o), .u32 (hf ko)] = .ok (m', none) ∧
      L.Rep hf m' db S (idx ++ [o]) ∧
      (∀ a f, a ≠ o → a ≠ db → (∀ vs, m.hp.get? a ≠ some (.arr vs)) → rdB m' a f = rdB m a f) := by
  obtain ⟨tb, T, mk, n, hs, hok, hrows, hinl⟩ := hr
  let hv' : Nat → Nat := fun a => if a = o then (hf ko).toNat else L.hvM m a
  have hok' : HashOK T n.toNat hv' idx := hok.congr (fun a ha => by
    simp only [hv', if_neg (fun e : a = o => hoi (e ▸ ha))])
  have hnl : n.toNat + 1 < T.length := by rw [hok.cnt, hs.len]; exact hroom
  obtain ⟨p, hp, hpl, -, hok2⟩ := Hash.insert_spec hok' hoi hnl
  simp only [hv', if_pos rfl] at hp
  obtain ⟨m', hc, rfl⟩ := insert_sim hd hlk hs hoh hol hp dd
  have hb0 := hs.blk
  have hle := hs.le
  have hnS := hs.nlt
  -- what the pre-probe writes leave, field by field
  have rKey : ∀ a, rdB (insPre L m db o (hf ko) n) a L.key = rdB m a L.key := fun a => by
    simp only [insPre]; rw [rdB_wrB_ne_fld _ _ _ hd.key_n, rdB_wrB_ne_fld _ _ _ hd.key_inl,
      rdB_wrB_ne_fld _ _ _ hd.key_hash]
  have rHash : ∀ a, a ≠ o → rdB (insPre L m db o (hf ko) n) a L.hash = rdB m a L.hash := fun a e => by
    simp only [insPre]; rw [rdB_wrB_ne_fld _ _ _ hd.hash_n, rdB_wrB_ne_fld _ _ _ hd.hash_inl,
      rdB_wrB_ne_blk _ e]
  have rHashO : rdB (insPre L m db o (hf ko) n) o L.hash = some (.u32 (hf ko)) := by
    obtain ⟨w0, hw0⟩ := Option.isSome_iff_exists.mp hoh
    simp only [insPre]; rw [rdB_wrB_ne_fld _ _ _ hd.hash_n, rdB_wrB_ne_fld _ _ _ hd.hash_inl]
    exact rdB_wrB_self hw0 _
  have rInl : ∀ a, (rdB m a L.inl).isSome → (rdB (insPre L m db o (hf ko) n) a L.inl).isSome := fun a h => by
    simp only [insPre]; rw [rdB_wrB_ne_fld _ _ _ hd.inl_n]
    exact isSome_wrB' (isSome_wrB' h)
  have rPar : ∀ f, f ≠ L.hash → f ≠ L.inl → f ≠ L.n →
      rdB (insPre L m db o (hf ko) n) db f = rdB m db f := fun f h1 h2 h3 => by
    simp only [insPre]; rw [rdB_wrB_ne_fld _ _ _ h3, rdB_wrB_ne_fld _ _ _ h2, rdB_wrB_ne_fld _ _ _ h1]
  have rN : rdB (insPre L m db o (hf ko) n) db L.n = some (.u32 (n + Nat.toUInt32 1)) := by
    have : rdB (wrB (wrB m o L.hash (.u32 (hf ko))) o L.inl (.bool true)) db L.n = some (.u32 n) := by
      rw [rdB_wrB_ne_fld _ _ _ hd.inl_n.symm, rdB_wrB_ne_fld _ _ _ hd.hash_n.symm]; exact hs.cnt
    exact rdB_wrB_self this _
  have rOther : ∀ a f, a ≠ o → a ≠ db → rdB (insPre L m db o (hf ko) n) a f = rdB m a f := fun a f e1 e2 => by
    simp only [insPre]; rw [rdB_wrB_ne_blk _ e2, rdB_wrB_ne_blk _ e1, rdB_wrB_ne_blk _ e1]
  have hbP : (insPre L m db o (hf ko) n).hp.get? tb = some (.arr (T.map encPtr)) :=
    get?_wrB_arr (get?_wrB_arr (get?_wrB_arr hb0))
  have hwA : ∀ a f, a ≠ tb → rdB (wrA (insPre L m db o (hf ko) n) tb (T.map encPtr) p (encPtr (some o))) a f =
      rdB (insPre L m db o (hf ko) n) a f := fun a f e => rdB_wrA_ne _ e _ _ _ _
  have hdbtb : db ≠ tb := ne_tab_of_rdB hs.tab hb0
  have hotb : o ≠ tb := ne_tab_of_rdB hko hb0
  have hn1 : (n + Nat.toUInt32 1).toNat = n.toNat + 1 := bound_toNat (by omega)
  refine ⟨_, hc, ⟨tb, T.set p (some o), mk, n + Nat.toUInt32 1, ⟨?_, ?_, ?_, ?_, hs.pow, ?_, hs.maskv, ?_⟩,
    ?_, ?_, ?_⟩, ?_⟩
  · rw [hwA _ _ hdbtb, rPar _ hd.hash_tab.symm hd.inl_tab.symm hd.tab_n]; exact hs.tab
  · rw [get?_wrA_self hbP, List.map_set]
  · rw [hwA _ _ hdbtb, rPar _ hd.hash_mask.symm hd.inl_mask.symm hd.mask_n]; exact hs.mask
  · rw [hwA _ _ hdbtb]; exact rN
  · rw [List.length_set, hs.len]
  · rw [hn1, hok.cnt]; omega
  · rw [hn1]
    refine hok2.congr (fun a ha => ?_)
    have hat : a ≠ tb := by
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨ka, hka, -⟩ := hrows a ha; exact ne_tab_of_rdB hka hb0
      · simp at ha; subst ha; exact hotb
    simp only [Layout.hvM, hwA _ _ hat, hv']
    by_cases e : a = o
    · subst e; rw [rHashO, if_pos rfl]
    · rw [rHash a e, if_neg e]
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · have hao : a ≠ o := fun e => hoi (e ▸ ha)
      obtain ⟨ka, hka, hha⟩ := hrows a ha
      have hat := ne_tab_of_rdB hka hb0
      exact ⟨ka, by rw [hwA _ _ hat, rKey]; exact hka, by rw [hwA _ _ hat, rHash a hao]; exact hha⟩
    · simp at ha; subst ha
      exact ⟨ko, by rw [hwA _ _ hotb, rKey]; exact hko, by rw [hwA _ _ hotb]; exact rHashO⟩
  · intro a ha
    have hat : a ≠ tb := by
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨ka, hka, -⟩ := hrows a ha; exact ne_tab_of_rdB hka hb0
      · simp at ha; subst ha; exact hotb
    rw [hwA _ _ hat]
    rcases List.mem_append.mp ha with ha | ha
    · exact rInl a (hinl a ha)
    · simp at ha; subst ha; exact rInl _ hol
  · intro a f hao had harr
    have hat : a ≠ tb := fun e => harr _ (e ▸ hb0)
    rw [hwA _ _ hat, rOther a f hao had]

/-- **`<pfx>_remove`.** An indexed row `o` leaves: the index becomes
`idx.erase o` and `o`'s flag is false. The call writes `o`'s flag, the
count, and the table block only. -/
theorem remove_spec {L : Layout} {hf : UInt64 → UInt32} (hd : L.Distinct)
    (hlk : lookupFun prog (L.f "remove") = .ok L.removeFn) (hlks : lookupFun prog (L.f "slot") = .ok L.slotFn)
    {m : Mem} {db S : Nat} {idx : List Nat} (hr : L.Rep hf m db S idx) {o : Nat} (hoi : o ∈ idx) (dd : Nat) :
    ∃ m', callAt prog (dd + 1) m (L.f "remove") [encPtr (some db), encPtr (some o)] = .ok (m', none) ∧
      L.Rep hf m' db S (idx.erase o) ∧ rdB m' o L.inl = some (.bool false) ∧
      (∀ a f, a ≠ o → a ≠ db → (∀ vs, m.hp.get? a ≠ some (.arr vs)) → rdB m' a f = rdB m a f) := by
  obtain ⟨tb, T, mk, n, hs, hok, hrows, hinl⟩ := hr
  have hb0 := hs.blk
  have hle := hs.le
  have hnS := hs.nlt
  have hn1 : 1 ≤ n.toNat := by rw [hok.cnt]; exact List.length_pos_of_mem hoi
  obtain ⟨i0, hi, hsl⟩ := Hash.slot_spec hok hoi
  obtain ⟨T', hT', hlen', hok2⟩ := Hash.shift_spec hok hsl
  have hi0 : i0 < S := by rw [← hs.len]; exact Hash.slot_some hsl
  obtain ⟨ko, hko, hho⟩ := hrows o hoi
  obtain ⟨m', hc, rfl⟩ := remove_sim hd hlk hlks hs hho (hinl o hoi)
    (fun y a hy => by obtain ⟨k, -, h⟩ := hrows a (hok.mem.mpr ⟨y, hy⟩); exact ⟨_, h⟩) hn1 hi0 hi hT' dd
  have hbP : (remPre L m db o n).hp.get? tb = some (.arr (T.map encPtr)) := get?_wrB_arr (get?_wrB_arr hb0)
  have hdbtb : db ≠ tb := ne_tab_of_rdB hs.tab hb0
  have rW : ∀ a f, rdB (withTab (remPre L m db o n) tb T') a f = rdB (remPre L m db o n) a f :=
    fun a f => rdB_withTab hbP
  have rNotN : ∀ a f, f ≠ L.inl → f ≠ L.n → rdB (remPre L m db o n) a f = rdB m a f := fun a f h1 h2 => by
    simp only [remPre]; rw [rdB_wrB_ne_fld _ _ _ h2, rdB_wrB_ne_fld _ _ _ h1]
  have hnm : (n - Nat.toUInt32 1).toNat = n.toNat - 1 := u32_sub_toNat (by simp; omega)
  have hhv : L.hvM (withTab (remPre L m db o n) tb T') = L.hvM m := by
    funext a; simp only [Layout.hvM, rW, rNotN _ _ hd.hash_inl hd.hash_n]
  refine ⟨_, hc, ⟨tb, T', mk, n - Nat.toUInt32 1, ⟨?_, ?_, ?_, ?_, hs.pow, ?_, hs.maskv, ?_⟩, ?_, ?_, ?_⟩,
    ?_, ?_⟩
  · rw [rW, rNotN _ _ hd.inl_tab.symm hd.tab_n]; exact hs.tab
  · exact withTab_get hbP
  · rw [rW, rNotN _ _ hd.inl_mask.symm hd.mask_n]; exact hs.mask
  · rw [rW]
    have : rdB (wrB m o L.inl (.bool false)) db L.n = some (.u32 n) := by
      rw [rdB_wrB_ne_fld _ _ _ hd.inl_n.symm]; exact hs.cnt
    exact rdB_wrB_self this _
  · rw [hlen', hs.len]
  · rw [hnm]; omega
  · rw [hhv, hnm]; exact hok2
  · intro a ha
    obtain ⟨ka, hka, hha⟩ := hrows a (List.mem_of_mem_erase ha)
    exact ⟨ka, by rw [rW, rNotN _ _ hd.key_inl hd.key_n]; exact hka,
      by rw [rW, rNotN _ _ hd.hash_inl hd.hash_n]; exact hha⟩
  · intro a ha
    rw [rW]; simp only [remPre]; rw [rdB_wrB_ne_fld _ _ _ hd.inl_n]
    exact isSome_wrB' (hinl a (List.mem_of_mem_erase ha))
  · rw [rW]; simp only [remPre]; rw [rdB_wrB_ne_fld _ _ _ hd.inl_n]
    obtain ⟨w1, hw1⟩ := Option.isSome_iff_exists.mp (hinl o hoi)
    exact rdB_wrB_self hw1 _
  · intro a f hao had harr
    rw [rW]; simp only [remPre]; rw [rdB_wrB_ne_blk _ had, rdB_wrB_ne_blk _ hao]


/-! ## Put (the rehash's probe) -/

/-- `<pfx>_put`'s frame. -/
def frPut (db o t mk i bd it : Value) : Env :=
  [(DB, db), ("o", o), ("t", t), ("mk", mk), ("i", i), ("bound", bd), ("it", it)]

/-- **`<pfx>_put` fills the free slot the model's probe finds** from the
row's stored hash; it writes the table block only. -/
theorem put_sim {L : Layout} (hlk : lookupFun prog (L.f "put") = .ok L.putFn)
    {m : Mem} {db tb S : Nat} {T : List Ptr} {mk n : UInt32} (hs : L.Shp m db tb S T mk n) {o : Nat}
    {ho : UInt32} (hho : rdB m o L.hash = some (.u32 ho)) {p : Nat}
    (h : emptyF T ho.toNat n.toNat = some p) (dd : Nat) :
    ∃ m', callAt prog dd m (L.f "put") [encPtr (some db), encPtr (some o)] = .ok (m', none) ∧
      m' = wrA m tb (T.map encPtr) p (encPtr (some o)) := by
  have hle := hs.le
  have hn := hs.nlt
  have hb := hs.blk
  refine callAt_none (fr := frPut (encPtr (some db)) (encPtr (some o)) .null (.u32 0) (.u32 0) (.u32 0) (.u32 0))
    hlk rfl rfl ?_
  unfold_ix
  refine s_var (by rfl) (ev_g hs.tab) ?_
  refine s_var (by rfl) (ev_g hs.mask) ?_
  refine s_var (by rfl) (ev_bin_ok (by decide) (by decide) (ev_pf (by rfl) hho) (ev_var (by rfl)) rfl) ?_
  refine s_var (by rfl) (ev_bin_ok (by decide) (by decide) (ev_g hs.cnt) (ev_lit_u32 _) rfl) ?_
  have hl : loopN (emptyBody T) (fun _ => none)
      (n + Nat.toUInt32 1).toNat (ho &&& mk).toNat = some p := by
    rw [bound_toNat (by omega), mask_toNat hs.pow hs.maskv, ← hs.len]; exact h
  refine ex_forN_sim (emptyBody T) (fun _ => none)
    (fun s σ => ∃ iv it, iv.toNat = s ∧ σ = m.toStore (frPut (encPtr (some db))
      (encPtr (some o)) (.ptr ⟨.blk tb, []⟩) (.u32 mk) (.u32 iv) (.u32 (n + Nat.toUInt32 1)) it))
    (fun p σ v => v = none ∧ σ.toMem = wrA m tb (T.map encPtr) p (encPtr (some o)))
    (evalIndex_var (by rfl))
    (fun _ _ w h => by obtain ⟨iv, _, e1, e2⟩ := h; exact ⟨iv, w, e1, by subst e2; rfl⟩) ?_
    ⟨_, _, rfl, rfl⟩ hl (fun σ' v ⟨e1, e2⟩ => ⟨e1, e2⟩) (fun _ _ hf => by cases hf)
  rintro s _ cr ⟨iv, it, rfl, rfl⟩ hm
  unfold emptyBody at hm
  cases hTi : T[iv.toNat]? with
  | none => rw [hTi] at hm; cases hm
  | some v =>
    have hil : iv.toNat < S := by rw [← hs.len]; exact (List.getElem?_eq_some_iff.mp hTi).1
    rw [hTi] at hm
    refine ex_whenB (ev_slot_null rfl (by rfl) hb hTi) (fun hk => ?_) (fun hk => ?_)
    · cases v with
      | some _ => cases hk
      | none =>
        simp only [Option.some.injEq] at hm
        subst hm
        refine ex_cons (x_set_idx rfl (by rfl) hb (by simp [hs.len, hil]) (ev_var (by rfl))) ?_
        exact ex_ret (x_ret_none _) ⟨none, rfl, rfl, rfl⟩
    · cases v with
      | none => cases hk
      | some _ =>
        simp only [Option.some.injEq] at hm
        subst hm
        refine s_var (by rfl) (ev_bin_ok (by decide) (by decide)
          (ev_bin_ok (by decide) (by decide) (ev_var (by rfl)) (ev_lit_u32 _) rfl) (ev_var (by rfl)) rfl) ?_
        exact OrdList.TreeC.ex_nil ⟨rfl, _, _, by rw [step_toNat hs.pow hs.maskv hil, hs.len], rfl⟩

end Amcc.Containers.HashIdx