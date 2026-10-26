import Amcc.Gen.OhashC

/-!
# The open `Thash`'s probe, run by AMCC's semantics

`Find` and `InsertMaybe` run the same loop (`Ohash.probeG`, `Ohash.stepSS`):
from the home slot of the key's hash, past slots holding rows of other keys,
to a row of the key or to an empty slot. This module proves that loop once,
as a step of a block (`probe_loop`): it is `Ohash.probeF` (the model's
loop, `ex_forW_sim`), so `Ohash.probe_post` says where it stops.

The slot's cached hash is what the C compares first; a row of the key has
the key's hash cached (the table's invariant `Tab`, and each row's stored
hash being its key's), so the test is false exactly at a row of the key or
at an empty slot, as the model's.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.OhashC

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.RbtreeC (encPtr decKey key_eq)
open Amcc.Gen.ThashC (hashV band_mask decKey_inj)
open Amcc.Gen.Ohash (wrap dist slot HashOK probeF probeBody probe_post getElem?_slot wrap_lt)

/-- The locals the probe leaves alone: all but `_i`, `_e` and the counter. -/
def Probe.Keep (loc loc0 : Env) : Prop := ∀ y, y ≠ "_i" → y ≠ "_e" → y ≠ "_it" → loc.get? y = loc0.get? y

theorem Probe.Keep.set {loc loc0 : Env} (h : Probe.Keep loc loc0) {x : Ident}
    (hx : x = "_i" ∨ x = "_e" ∨ x = "_it") (v : Value) : Probe.Keep (loc.set x v) loc0 := by
  intro y h1 h2 h3
  have : y ≠ x := by rcases hx with rfl | rfl | rfl <;> assumption
  rw [Env.get?_set_ne _ this]; exact h y h1 h2 h3

namespace Oh

variable (t : Oh)

/-- A row's key as the model's key: its number (`0` off the set). -/
def kN (m : Mem) (r : Path) : Nat := (t.keyN m r).getD 0

theorem keyN_row {m : Mem} {r : Path} (h : t.Row m r) : t.keyN m r = some (t.kN m r) := by
  obtain ⟨k, hk, -⟩ := t.row_hv h
  simp [kN, hk]

theorem H_key {kv : Value} {k : Nat} (hk : decKey t.kt (some kv) = some k) : t.H k = (hashV kv).toNat := by
  unfold H; rw [keyVal_dec hk]

theorem bin_eq_u32 (a b : UInt32) : evalBin .eq (.u32 a) (.u32 b) = .ok (.bool (decide (a = b))) := by
  have := key_eq (kt := .u32) (v := .u32 a) (w := .u32 b) (a := a.toNat) (b := b.toNat) rfl rfl
  rw [this]; simp [UInt32.toNat_inj]

/-- **The probe loop.** From the home slot `i0` of `kv`'s hash, with `_e` the
row there, the loop stops at slot `u`: `_e` is the row of `rs` with key `k`
there, or `NULL` — no row of `rs` has the key, slot `u` is empty and every
slot before it on the probe is occupied. Memory unchanged; locals but `_i`,
`_e` and the counter unchanged. -/
theorem probe_loop {prog : Program} {c : Cl} {as : List Stmt} {Q : CSubset.Store → Outcome → Prop}
    {m : Mem} {rs : List Path} {T : List (Option Path)} {b j : Nat} {loc0 : Env} {kE : Expr} {kv : Value} {k : Nat}
    {i0 : UInt32}
    (hT : t.Tab m b T) (hlen : T.length = 2 ^ j) (hj1 : 1 ≤ j) (hj : j ≤ 30) (hok : HashOK T rs.length (t.hvN m) rs)
    (hrows : ∀ r ∈ rs, t.Row m r) (hk : decKey t.kt (some kv) = some k)
    (hs : loc0.get? "_s" = some (.ptr ⟨.blk b, []⟩)) (hm : loc0.get? "_m" = some (.u32 (UInt32.ofNat (2 ^ j) - 1)))
    (hh : loc0.get? "_h" = some (.u32 (hashV kv))) (hi : loc0.get? "_i" = some (.u32 i0))
    (hi0 : i0.toNat = (hashV kv).toNat % 2 ^ j) (he : loc0.get? "_e" = some (encPtr (slot T i0.toNat)))
    (hbd : loc0.get? "_bd" = some (.u32 (UInt32.ofNat rs.length + 1)))
    (hkE : ∀ loc, Probe.Keep loc loc0 → evalExpr (m.toStore loc) kE = .ok kv)
    (kont : ∀ (loc : Env) (u : UInt32) (r : Option Path), Probe.Keep loc loc0 → loc.get? "_i" = some (.u32 u) →
      u.toNat < 2 ^ j → loc.get? "_e" = some (encPtr r) →
      (∀ a, r = some a → a ∈ rs ∧ t.keyN m a = some k ∧ slot T u.toNat = some a) →
      (r = none → (∀ a ∈ rs, t.keyN m a ≠ some k) ∧ slot T u.toNat = none ∧
        ∀ d < dist (2 ^ j) ((hashV kv).toNat % 2 ^ j) u.toNat,
          (slot T (wrap (2 ^ j) ((hashV kv).toNat % 2 ^ j) d)).isSome) →
      Ex prog c as (m.toStore loc) Q) :
    Ex prog c (loopW "_it" (.var "_bd") (Ohash.probeG t.c t.key "_h" kE) Ohash.stepSS :: as) (m.toStore loc0) Q := by
  have hpj : 2 ^ j ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hj
  have hp1 : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj1
  have hH : ∀ a ∈ rs, t.hvN m a = t.H (t.kN m a) := fun a ha => by
    obtain ⟨k', hk', hh'⟩ := t.row_hv (hrows a ha)
    rw [hh']; simp [kN, hk']
  obtain ⟨p, r, hpr, -, hP1, hP2⟩ := probe_post hok (t.kN m) t.H hH k
  rw [t.H_key hk, hlen] at hP2
  have hlenN : rs.length + 2 < 2 ^ 32 := by
    have := hok.len; omega
  have hbdN : (UInt32.ofNat rs.length + 1).toNat = rs.length + 1 := by
    rw [UInt32.toNat_add, UInt32.toNat_ofNat']; simp; omega
  have hmL : ∀ loc, Probe.Keep loc loc0 → loc.get? "_m" = some (.u32 (UInt32.ofNat (2 ^ j) - 1)) :=
    fun loc h => by rw [h _ (by decide) (by decide) (by decide)]; exact hm
  have hsL : ∀ loc, Probe.Keep loc loc0 → loc.get? "_s" = some (.ptr ⟨.blk b, []⟩) :=
    fun loc h => by rw [h _ (by decide) (by decide) (by decide)]; exact hs
  have hhL : ∀ loc, Probe.Keep loc loc0 → loc.get? "_h" = some (.u32 (hashV kv)) :=
    fun loc h => by rw [h _ (by decide) (by decide) (by decide)]; exact hh
  let R : Nat → CSubset.Store → Prop := fun i σ => ∃ loc u, σ = m.toStore loc ∧ Probe.Keep loc loc0 ∧
    loc.get? "_i" = some (.u32 u) ∧ u.toNat = i ∧ i < 2 ^ j ∧ loc.get? "_e" = some (encPtr (slot T i))
  let P : Nat × Option Path → CSubset.Store → Prop := fun pr σ => ∃ loc u, σ = m.toStore loc ∧
    Probe.Keep loc loc0 ∧ loc.get? "_i" = some (.u32 u) ∧ u.toNat = pr.1 ∧ pr.1 < 2 ^ j ∧
    loc.get? "_e" = some (encPtr pr.2)
  have hstart : i0.toNat = t.H k % T.length := by rw [hi0, t.H_key hk, hlen]
  have hpr' : loopN (probeBody T (t.kN m) k) (fun _ => none) (rs.length + 1) i0.toNat = some (p, r) := by
    rw [hstart]; exact hpr
  refine ex_forW_sim (evalIndex_var hbd) (probeBody T (t.kN m) k) R P ?_ hpr' (by rw [hbdN]; exact Nat.le_refl _)
    ⟨loc0, i0, rfl, fun _ _ _ _ => rfl, hi, rfl, by rw [hi0]; exact Nat.mod_lt _ (by omega), he⟩ ?_
  · rintro i σ jj ⟨loc, u, rfl, hkeep, hiL, hu, hij, heL⟩
    rw [toStore_setLocal]
    have hkeep' := hkeep.set (x := "_it") (Or.inr (Or.inr rfl)) (.u32 (UInt32.ofNat jj))
    generalize hL : loc.set "_it" (.u32 (UInt32.ofNat jj)) = L at hkeep'
    have hiL' : L.get? "_i" = some (.u32 u) := by rw [← hL, Env.get?_set_ne _ (by decide)]; exact hiL
    have heL' : L.get? "_e" = some (encPtr (slot T i)) := by rw [← hL, Env.get?_set_ne _ (by decide)]; exact heL
    have hiT : i < T.length := by rw [hlen]; exact hij
    obtain ⟨hrd, hrow, hc, hcv, hca⟩ := hT i hiT
    rw [← hu] at hrd hrow hcv
    cases hsl : slot T i with
    | none =>
      rw [hsl] at heL'
      simp only [probeBody, getElem?_slot hiT, hsl]
      refine ⟨fun r' hr' => ?_, fun s' hs' => by cases hs'⟩
      cases hr'
      exact ⟨ev_land_false (RbtreeC.ev_ne_null_ptr heL' _), L, u, rfl, hkeep', hiL', hu, hij, heL'⟩
    | some a =>
      rw [hsl] at heL' hca
      have haR : a ∈ rs := hok.mem.mpr ⟨i, hsl⟩
      obtain ⟨-, kva, hka, hda, hha⟩ := hrows a haR
      obtain ⟨ka, hka'⟩ := Option.isSome_iff_exists.mp hda
      have hkN : t.kN m a = ka := by simp [kN, keyN, hka, hka']
      have hcN : hc = hashV kva := by
        apply UInt32.toNat_inj.mp; rw [hca a rfl]; simp [hvN, hha]
      subst hcN
      have heP : L.get? "_e" = some (.ptr a) := heL'
      have hhc : evalExpr (m.toStore L) (.rd (Ohash.hcAt "_s" "_i")) = .ok (.u32 (hashV kva)) :=
        ev_slot Ohash.hcF (hsL L hkeep') hiL' hcv
      have hkey : evalExpr (m.toStore L) (rf "_e" t.key) = .ok kva := ev_pq heP hka
      have hnn : evalExpr (m.toStore L) (notNull "_e" t.c.elem) = .ok (.bool true) :=
        RbtreeC.ev_ne_null_ptr heL' _
      by_cases hkk : ka = k
      · subst hkk
        have hkv : kva = kv := decKey_inj hka' hk
        subst hkv
        simp only [probeBody, getElem?_slot hiT, hsl, hkN, if_true]
        refine ⟨fun r' hr' => ?_, fun s' hs' => by cases hs'⟩
        cases hr'
        refine ⟨?_, L, u, rfl, hkeep', hiL', hu, hij, heL'⟩
        have hin : evalExpr (m.toStore L) (land (eq (.rd (Ohash.hcAt "_s" "_i")) (rv "_h")) (eq (rf "_e" t.key) kE)) =
            .ok (.bool true) :=
          ev_land_true (ev_bin_ok (by decide) (by decide) hhc (ev_var (hhL L hkeep')) (by rw [bin_eq_u32]; simp))
            (ev_bin_ok (by decide) (by decide) hkey (hkE L hkeep') (by rw [key_eq hka' hka']; simp))
        exact ev_land_true hnn (ev_lnot hin)
      · simp only [probeBody, getElem?_slot hiT, hsl, hkN, if_neg hkk]
        refine ⟨(fun r' hr' => by cases hr'), fun s' hs' => ?_⟩
        cases hs'
        have hin : evalExpr (m.toStore L) (land (eq (.rd (Ohash.hcAt "_s" "_i")) (rv "_h")) (eq (rf "_e" t.key) kE)) =
            .ok (.bool false) := by
          by_cases hhe : hashV kva = hashV kv
          · exact ev_land_true (ev_bin_ok (by decide) (by decide) hhc (ev_var (hhL L hkeep')) (by rw [bin_eq_u32]; simp [hhe]))
              (ev_bin_ok (by decide) (by decide) hkey (hkE L hkeep') (by rw [key_eq hka' hk]; simp [hkk]))
          · exact ev_land_false (ev_bin_ok (by decide) (by decide) hhc (ev_var (hhL L hkeep')) (by rw [bin_eq_u32]; simp [hhe]))
        refine ⟨ev_land_true hnn (ev_lnot hin), ?_⟩
        -- the step
        let u' : UInt32 := (u + 1) &&& (UInt32.ofNat (2 ^ j) - 1)
        have hu' : u'.toNat = wrap (2 ^ j) i 1 := by rw [← hu]; exact step_mask hj (by rw [hu]; exact hij)
        have hwl : wrap (2 ^ j) i 1 < 2 ^ j := wrap_lt hij (by omega)
        refine s_var (w := .u32 u') (by rw [hiL']; rfl)
          (ev_bin_ok (by decide) (by decide) (ev_bin_ok (by decide) (by decide) (ev_var hiL') rfl rfl)
            (ev_var (hmL L hkeep')) rfl) ?_
        have hk1 := hkeep'.set (x := "_i") (Or.inl rfl) (.u32 u')
        generalize hL1 : L.set "_i" (.u32 u') = L1 at hk1
        have hiL1 : L1.get? "_i" = some (.u32 u') := by rw [← hL1, Env.get?_set_self, hiL']; rfl
        have hT' := hT (wrap (2 ^ j) i 1) (by rw [hlen]; exact hwl)
        obtain ⟨-, hrow', -⟩ := hT'
        have hrow'' : rdP m (Tary.elemP b u'.toNat) Ohash.rowF = some (encPtr (slot T (wrap (2 ^ j) i 1))) := by
          rw [hu']; exact hrow'
        refine s_var (w := encPtr (slot T (wrap (2 ^ j) i 1))) (by rw [← hL1, Env.get?_set_ne _ (by decide), heL']; rfl)
          (ev_slot Ohash.rowF (hsL L1 hk1) hiL1 hrow'') (ex_nil ⟨rfl, ?_⟩)
        refine ⟨_, u', rfl, hk1.set (Or.inr (Or.inl rfl)) _, by rw [Env.get?_set_ne _ (by decide)]; exact hiL1,
          by rw [hu', hlen], by rw [hlen]; exact hwl, by rw [Env.get?_set_self, ← hL1, Env.get?_set_ne _ (by decide), heL', hlen]; rfl⟩
  · rintro σ' ⟨loc, u, rfl, hkeep, hiL, hu, hpj', heL⟩
    refine kont loc u r hkeep hiL (by rw [hu]; exact hpj') heL (fun a ha => ?_) (fun hr => ?_)
    · obtain ⟨haR, hka, hsl⟩ := hP1 a ha
      exact ⟨haR, by rw [t.keyN_row (hrows a haR), hka], by rw [hu]; exact hsl⟩
    · obtain ⟨hno, hsl, hpre⟩ := hP2 hr
      refine ⟨fun a ha e => hno a ha ?_, by rw [hu]; exact hsl, by rw [hu]; exact hpre⟩
      rw [t.keyN_row (hrows a ha)] at e; exact Option.some.inj e

end Oh

end Amcc.Gen.OhashC
