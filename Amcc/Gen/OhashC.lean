import Amcc.Gen.Ohash
import Amcc.Gen.OhashModel
import Amcc.Gen.ThashGrow
import Amcc.Gen.TaryGrow

/-!
# The open-addressing `Thash` in memory

What the memory of an open-addressed `Thash` field holds
(`Amcc/Gen/Ohash.lean`), and the facts every operation's proof uses.

* `Oh`: a field, its key and the key's type (as `ThashC.Th`).
* `Tab m b T`: block `b` holds the table `T` (`Ohash.slot T i` the row in slot
  `i`, or `NULL`): every slot readable, its row field encoding `T`'s, its hash
  field a `u32` that, for a row, is the row's stored hash.
* `Rep m o rs`: at owner `o` the set `rs` of rows: `slots_n` is `0` (no array
  yet, no rows) or a power of two `S` with the array `Tab` of a table `T`
  of `S` slots on which the model's invariant holds (`Ohash.HashOK T |rs|
  hv rs`, `hv` the rows' stored hashes); every row's flag set, its key
  decodable, its stored hash its key's; no two rows have one key; the owner,
  the rows and the array separate.
* The `u32` arithmetic of the C: masking is the remainder by `S`
  (`band_mask`), `(i + 1) & m` is `Ohash.wrap S i 1` (`step_mask`), and
  `(j - h) & m` is `Ohash.dist S h j` (`sub_mask`).
* Reading and writing a slot's two fields through `s[i]` (`ev_row`, `ev_hc`,
  `x_set_slot`).
* `ex_forW_sim`: a C probe loop that does what a model loop's body does, step
  by step, ends where the model's `loopN` returns — the one loop rule every
  probe here is an instance of.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.OhashC

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.RbtreeC (encPtr decKey key_eq)
open Amcc.Gen.Rbtree (SepOn)
open Amcc.Gen.ThashC (hashV band_mask)
open Amcc.Gen.Ohash (wrap dist slot HashOK)

/-- One open-addressed `Thash` field: its context, its key (a field of the
element) and the key's type. -/
structure Oh where
  c : FieldCtx
  key : Ident
  kt : ScalarTy
  deriving Repr

namespace Oh

variable (t : Oh)

abbrev sE : Ident := t.c.pfN "slots"
abbrev sN : Ident := t.c.pfN "slots_n"
abbrev cnt : Ident := t.c.pfN "n"
abbrev hv : Ident := Ohash.hashF t.c
abbrev inl : Ident := Ohash.inF t.c

/-- A row's fields the index reads: the key and its two. -/
def rowFields : List Ident := [t.key, t.hv, t.inl]
/-- The row fields it writes. -/
def wFields : List Ident := [t.hv, t.inl]
/-- The owner's three. -/
def parFields : List Ident := [t.sE, t.sN, t.cnt]

/-- **A usable field**: its names are distinct. Decidable, checked per schema. -/
def Valid : Prop := (t.rowFields ++ t.parFields).Nodup

instance : Decidable t.Valid := by unfold Valid; exact inferInstance

/-- A row's key, as a number. -/
def keyN (m : Mem) (r : Path) : Option Nat := decKey t.kt (rdP m r t.key)

/-- A row's stored hash, as a number (`0` where there is none). -/
def hvN (m : Mem) (r : Path) : Nat :=
  match rdP m r t.hv with
  | some (.u32 h) => h.toNat
  | _ => 0

/-- Slot `i` of block `b`. -/
abbrev slotP (b i : Nat) : Path := Tary.elemP b i

/-- **Block `b` holds the table `T`.** -/
def Tab (m : Mem) (b : Nat) (T : List (Option Path)) : Prop :=
  ∀ i < T.length, (readMem m (slotP b i)).isSome ∧ rdP m (slotP b i) Ohash.rowF = some (encPtr (slot T i)) ∧
    ∃ h : UInt32, rdP m (slotP b i) Ohash.hcF = some (.u32 h) ∧ ∀ a, slot T i = some a → h.toNat = t.hvN m a

/-- A row of the set: flag set, key decodable, stored hash its key's. -/
def Row (m : Mem) (r : Path) : Prop :=
  rdP m r t.inl = some (.bool true) ∧
    ∃ kv, rdP m r t.key = some kv ∧ (decKey t.kt (some kv)).isSome ∧ rdP m r t.hv = some (.u32 (hashV kv))

/-- **Memory `m` holds the set `rs` at owner `o`.** -/
def Rep (m : Mem) (o : Path) (rs : List Path) : Prop :=
  ∃ S T, rdP m o t.sN = some (.u32 (UInt32.ofNat S)) ∧
    rdP m o t.cnt = some (.u32 (UInt32.ofNat rs.length)) ∧
    ((S = 0 ∧ rdP m o t.sE = some .null ∧ rs = []) ∨
     (ThashC.Th.IsPow S ∧ ∃ b, rdP m o t.sE = some (.ptr ⟨.blk b, []⟩) ∧ T.length = S ∧ t.Tab m b T ∧
        o.root ≠ .blk b ∧ (∀ r ∈ rs, r.root ≠ .blk b) ∧ HashOK T rs.length (t.hvN m) rs)) ∧
    (∀ r ∈ rs, t.Row m r) ∧ rs.Pairwise (fun a b => t.keyN m a ≠ t.keyN m b) ∧ SepOn o rs ∧
    rs.length + 2 < 2 ^ 29

/-- The slot array the owner points at. -/
def blkW (m : Mem) (o : Path) : Path → Prop := fun w =>
  ∃ b, rdP m o t.sE = some (.ptr ⟨.blk b, []⟩) ∧ w = ⟨.blk b, []⟩

/-- **What an operation writes**: the owner's three fields, the rows' stored
hash and flag, and the slot array the owner points at (whole). -/
def opW (m : Mem) (o : Path) (S : Path → Prop) : Path → Prop := fun w =>
  (∃ f, f ∈ t.parFields ∧ w = fldPath o f) ∨ (∃ a f, S a ∧ f ∈ t.wFields ∧ w = fldPath a f) ∨ t.blkW m o w

/-- A row ready to go in: flag clear, stored hash readable, key decodable. -/
def Ready (m : Mem) (q : Path) : Prop :=
  rdP m q t.inl = some (.bool false) ∧ (rdP m q t.hv).isSome ∧
    ∃ kv, rdP m q t.key = some kv ∧ (decKey t.kt (some kv)).isSome

/-- What `Rep` reads: the owner's three fields, the rows' key, stored hash and
flag, and the slot array (whole). -/
def repFp (m : Mem) (o : Path) (rs : List Path) : Path → Prop := fun r =>
  (∃ f, f ∈ t.parFields ∧ r = fldPath o f) ∨ (∃ x f, x ∈ rs ∧ f ∈ t.rowFields ∧ r = fldPath x f) ∨
    (∃ b, rdP m o t.sE = some (.ptr ⟨.blk b, []⟩) ∧ ∃ s, r = ⟨.blk b, s⟩)

/-! ## Keys and hashes -/

/-- The key of type `kt` with value `k`. -/
def keyVal : ScalarTy → Nat → Value
  | .u8, k => .u8 k.toUInt8
  | .u32, k => .u32 k.toUInt32
  | .u64, k => .u64 k.toUInt64
  | .bool, _ => .bool false

theorem keyVal_dec {kt : ScalarTy} {v : Value} {k : Nat} (h : decKey kt (some v) = some k) : keyVal kt k = v := by
  cases kt <;> cases v <;> simp [decKey] at h <;> subst h <;> simp [keyVal]

/-- The model's hash of a key: the generated hash of its value. -/
def H (k : Nat) : Nat := (hashV (keyVal t.kt k)).toNat

/-- A row's stored hash is `H` of its key. -/
theorem row_hv {m : Mem} {r : Path} (h : t.Row m r) : ∃ k, t.keyN m r = some k ∧ t.hvN m r = t.H k := by
  obtain ⟨-, kv, hk, hd, hh⟩ := h
  obtain ⟨k, hk'⟩ := Option.isSome_iff_exists.mp hd
  refine ⟨k, by unfold keyN; rw [hk]; exact hk', ?_⟩
  unfold hvN H; rw [hh, keyVal_dec hk']

end Oh

/-- Under the root, the owner's global exists. -/
theorem Oh.rep_glob (t : Oh) {m : Mem} {o : Path} {rs : List Path} (hr : t.Rep m o rs) (hown : OwnerAt t.c o) :
    ∀ g, t.c.glob = some g → ∃ v, Env.get? m.glb g = some v := by
  intro g hg
  obtain ⟨S, -, hsN, -⟩ := hr
  unfold OwnerAt at hown; rw [hg] at hown; subst hown
  exact glob_of_rdP hsN

/-- The frame of an open `Thash` function, looked up. -/
macro "oh_get" hown:term : tactic => `(tactic| (
  revert $hown; unfold OwnerAt; (try unfold frameOf); (try unfold frameOfV);
    cases (FieldCtx.glob _) <;> intro hh <;> (try subst hh) <;>
    simp [Env.get?, bp, nl, nlv, initV, ptrL, u32L, u64L, boolL, nul, LocalDef.zeroed, Ohash.slotsL]))

/-! ## `u32` positions -/

theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 32) : (UInt32.ofNat n).toNat = n := by
  rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt h

/-- `S - 1` as a `u32`, for `S = 2^j`. -/
theorem mask_toNat {j : Nat} (hj : j ≤ 30) : (UInt32.ofNat (2 ^ j) - 1).toNat = 2 ^ j - 1 := by
  have hp : 2 ^ j ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hj
  have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
  rw [UInt32.toNat_sub, toNat_ofNat_lt (by omega)]; simp; omega

/-- `(i + 1) & (S - 1)` is the next slot. -/
theorem step_mask {i : UInt32} {j : Nat} (hj : j ≤ 30) (hi : i.toNat < 2 ^ j) :
    ((i + 1) &&& (UInt32.ofNat (2 ^ j) - 1)).toNat = wrap (2 ^ j) i.toNat 1 := by
  have hp : 2 ^ j ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hj
  have h1 : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by simp; omega)
  rw [band_mask _ hj, h1]
  unfold wrap
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [show i.toNat + 1 = 2 ^ j by omega, Nat.mod_self]; omega

/-- `(y - x) & (S - 1)` is the distance from `x` to `y`. -/
theorem sub_mask {x y : UInt32} {j : Nat} (hj : j ≤ 30) (hx : x.toNat < 2 ^ j) (hy : y.toNat < 2 ^ j) :
    ((y - x) &&& (UInt32.ofNat (2 ^ j) - 1)).toNat = dist (2 ^ j) x.toNat y.toNat := by
  have hp : 2 ^ j ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hj
  rw [band_mask _ hj, UInt32.toNat_sub]
  have hd : 2 ^ j ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 (by omega)
  rw [Nat.mod_mod_of_dvd _ hd]
  obtain ⟨q, hq⟩ := hd
  have hq1 : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with e | e
    · subst e; simp at hq
    · exact e
  unfold dist
  split
  · have e1 : 2 ^ 32 - x.toNat + y.toNat = (y.toNat - x.toNat) + 2 ^ j * q := by omega
    rw [e1, Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt (by omega)
  · have e1 : 2 ^ 32 - x.toNat + y.toNat = (y.toNat + 2 ^ j - x.toNat) + 2 ^ j * (q - 1) := by
      rw [Nat.mul_sub_one]; omega
    rw [e1, Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt (by omega)

/-! ## Slots through `s[i]` -/

section slots
variable {m : Mem} {loc : Env} {s i : Ident} {b : Nat} {k : UInt32}

theorem resolve_slot (f : Ident) (hs : loc.get? s = some (.ptr ⟨.blk b, []⟩)) (hi : loc.get? i = some (.u32 k))
    (h : (rdP m (Tary.elemP b k.toNat) f).isSome) :
    resolve (m.toStore loc) (.fld (Ohash.at_ s i) f) = .ok (.glb (fldPath (Tary.elemP b k.toNat) f)) :=
  Tary.resolve_at_chain (fs := [.fld f]) hs hi h

/-- `s[i].f`, read. -/
theorem ev_slot (f : Ident) {v : Value} (hs : loc.get? s = some (.ptr ⟨.blk b, []⟩))
    (hi : loc.get? i = some (.u32 k)) (h : rdP m (Tary.elemP b k.toNat) f = some v) :
    evalExpr (m.toStore loc) (.rd (.fld (Ohash.at_ s i) f)) = .ok v :=
  Tary.ev_rd_path (resolve_slot f hs hi (by rw [h]; rfl)) h

/-- `s[i].f = e`: the field written. -/
theorem x_set_slot {p : Program} {c : Cl} (f : Ident) {e : Expr} {w : Value}
    (hs : loc.get? s = some (.ptr ⟨.blk b, []⟩)) (hi : loc.get? i = some (.u32 k))
    (h : (rdP m (Tary.elemP b k.toNat) f).isSome) (he : evalExpr (m.toStore loc) e = .ok w) :
    execAt p c (.assign (.fld (Ohash.at_ s i) f) e) (m.toStore loc) =
      .ok ((wrP m (Tary.elemP b k.toNat) f w).toStore loc, .normal) :=
  x_assign_path (resolve_slot f hs hi h) h he

end slots

/-! ## The probe loop rule -/

/-- **A C loop that simulates a model loop.** `R s σ` relates the model's
state to the store before an iteration's test. Where the model's body
returns `r`, the test is false and the store satisfies `P r`; where it goes
on to `s'`, the test is true and the C body runs into `R s'`. Then, when the
model's `loopN` (with fuel `n` at most the C's bound) returns `r`, the C loop
ends in a store satisfying `P r`. -/
theorem ex_forW_sim {σm ρ : Type} {prog : Program} {c : Cl} {σ : CSubset.Store} {as : List Stmt}
    {Q : CSubset.Store → Outcome → Prop} {x : Ident} {bd : Index} {g : Expr} {ss : List Stmt} {N : Nat}
    (hb : evalIndex σ bd = .ok N) (body : σm → Option (Ctl σm ρ))
    (R : σm → CSubset.Store → Prop) (P : ρ → CSubset.Store → Prop)
    (hstep : ∀ s σ (j : Nat), R s σ →
      (∀ r, body s = some (.ret r) →
        evalExpr (σ.setLocal x (.u32 (UInt32.ofNat j))) g = .ok (.bool false) ∧
          P r (σ.setLocal x (.u32 (UInt32.ofNat j)))) ∧
      (∀ s', body s = some (.next s') →
        evalExpr (σ.setLocal x (.u32 (UInt32.ofNat j))) g = .ok (.bool true) ∧
          Ex prog c ss (σ.setLocal x (.u32 (UInt32.ofNat j))) (fun σ₁ o => o = .normal ∧ R s' σ₁)))
    {n : Nat} {s0 : σm} {r : ρ} (hl : loopN body (fun _ => none) n s0 = some r) (hn : n ≤ N)
    (h0 : R s0 σ) (k : ∀ σ', P r σ' → Ex prog c as σ' Q) :
    Ex prog c (.forW x bd g (Stmt.block ss) :: as) σ Q := by
  refine ex_forW_inv hb (fun j σ => j ≤ n ∧ ∃ s, R s σ ∧ loopN body (fun _ => none) (n - j) s = some r)
    (P r) ?_ ?_ ⟨Nat.zero_le _, s0, h0, by simpa using hl⟩ k
  · rintro j σ hj ⟨hjn, s, hR, hL⟩
    obtain ⟨hret, hnext⟩ := hstep s σ j hR
    have hpos : 0 < n - j := by
      rcases Nat.eq_zero_or_pos (n - j) with e | e
      · rw [e] at hL; simp [loopN] at hL
      · exact e
    obtain ⟨n', hn'⟩ : ∃ n', n - j = n' + 1 := ⟨n - j - 1, by omega⟩
    rw [hn'] at hL
    simp only [loopN] at hL
    cases hbs : body s with
    | none => rw [hbs] at hL; cases hL
    | some ctl =>
      rw [hbs] at hL
      cases ctl with
      | ret r' =>
        simp only [Option.some.injEq] at hL
        subst hL
        exact Or.inl (hret r' hbs)
      | next s' =>
        obtain ⟨hg, hx⟩ := hnext s' hbs
        refine Or.inr ⟨hg, Tary.ex_mono hx (fun σ₁ o ⟨ho, hR'⟩ => ⟨ho, by omega, s', hR', ?_⟩)⟩
        rw [show n - (j + 1) = n' by omega]; exact hL
  · rintro σ ⟨hNn, s, -, hL⟩
    rw [show n - N = 0 by omega] at hL
    simp [loopN] at hL

end Amcc.Gen.OhashC
