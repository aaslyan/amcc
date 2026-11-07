import Amcc.Gen.Seq
import Amcc.Gen.Calls
import Amcc.Gen.BheapModel
import Amcc.Gen.ThashGrow

/-!
# `Bheap` in memory

What the memory of a `Bheap` field holds (`Amcc/Gen/Seq.lean`), and the
memory step every walk makes.

* `Bh`: a field, its sort key and the key's type (as `RbtreeC.Tr`).
* `Cons m b L A hole`: block `b` holds an array of `L` pointers; at every
  position of `A` but the hole it points at `A`'s row, and that row's
  `idx` is its position. A walk keeps this with the hole moving.
* `Rep m o rs`: at owner `o` the set `rs` of rows (a list without
  duplicates; its order means nothing): an array `hs` of them in heap order
  by key (`BheapModel.Heap`), `n` its length, `max` the block's length (`0`
  with no block yet), every row's flag set and key decodable, the owner and
  the rows separate.
* `cons_move`: moving the row at `j` into the hole `i` — its `idx` written,
  the array slot written — moves the hole to `j`.

The view is a set because the heap's order is not the client's. That the
memory has no block at or past its counter (`Mem.Fresh`) is not the
index's: the operations that allocate take it.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.BheapC

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.RbtreeC (encPtr decKey key_lt)
open Amcc.Gen.Rbtree (SepOn)

/-- One `Bheap` field: its context, its sort key (a field of the element)
and the key's type. -/
structure Bh where
  c : FieldCtx
  key : Ident
  kt : ScalarTy
  /-- The field's `inscond` on `row` (card `bheap-rest`: `Set` reads it). -/
  cond : Expr := .lit (.bool true)
  deriving Repr

/-- The array's rows away from the hole are among `R`. -/
def InR (R : List Path) (A : List Path) (hole : Nat) : Prop := ∀ i (h : i < A.length), i ≠ hole → A[i] ∈ R

/-- A move keeps `InR`, the hole moving. -/
theorem InR.move {R : List Path} {A : List Path} {i j : Nat} (h : InR R A i) (hj : j < A.length)
    (hij : i ≠ j) : InR R (A.set i A[j]) j := by
  have hjR := h j hj (Ne.symm hij)
  intro t ht htj
  simp only [List.length_set] at ht
  rw [List.getElem_set]
  split
  · exact hjR
  · rename_i hti; exact h t ht (Ne.symm hti)

/-- An entry of the array with `y` put in the hole is `y` or among `R`. -/
theorem InR.mem_set {R A : List Path} {i : Nat} {x y : Path} (h : InR R A i) (hx : x ∈ A.set i y) : x = y ∨ x ∈ R := by
  obtain ⟨s, hs, e⟩ := List.getElem_of_mem hx
  simp only [List.length_set] at hs
  rw [List.getElem_set] at e
  split at e
  · exact Or.inl e.symm
  · rename_i hsi; exact Or.inr (e ▸ h s hs (Ne.symm hsi))

namespace Bh

variable (t : Bh)

abbrev eE : Ident := t.c.pfN "elems"
abbrev nN : Ident := t.c.pfN "n"
abbrev mX : Ident := t.c.pfN "max"
abbrev ix : Ident := Bheap.idxF t.c
abbrev inl : Ident := Bheap.inF t.c

/-- A row's fields the index reads: the key and its two. -/
def rowFields : List Ident := [t.key, t.ix, t.inl]
/-- The row fields it writes: all but the key. -/
def wFields : List Ident := [t.ix, t.inl]
/-- The owner's three. -/
def parFields : List Ident := [t.eE, t.nN, t.mX]

/-- **A usable field**: its names are distinct. Decidable, checked per schema. -/
def Valid : Prop := (t.rowFields ++ t.parFields).Nodup

instance : Decidable t.Valid := by unfold Valid; exact inferInstance

/-- A row's key, as a number (`none` if the field is missing or of another type). -/
def keyN (m : Mem) (r : Path) : Option Nat := decKey t.kt (rdP m r t.key)

/-- A row's key as the model's key function (`0` when it does not decode). -/
def kf (m : Mem) (r : Path) : Nat := (t.keyN m r).getD 0

/-- **The array**: block `b` holds `L` pointers; every position of `A` but
`hole` points at `A`'s row there, whose `idx` is the position. -/
def Cons (m : Mem) (b L : Nat) (A : List Path) (hole : Nat) : Prop :=
  ∃ vs, readMem m ⟨.blk b, []⟩ = some (.arr vs) ∧ vs.length = L ∧ (∀ v ∈ vs, IsPtrV v) ∧ A.length ≤ L ∧
    ∀ i (h : i < A.length), i ≠ hole → vs[i]? = some (.ptr A[i]) ∧ rdP m A[i] t.ix = some (.u32 (UInt32.ofNat i))

/-- **Memory `m` holds the set `rs` at owner `o`.** -/
def Rep (m : Mem) (o : Path) (rs : List Path) : Prop :=
  ∃ hs mx, rdP m o t.nN = some (.u32 (UInt32.ofNat hs.length)) ∧ rdP m o t.mX = some (.u32 (UInt32.ofNat mx)) ∧
    ((mx = 0 ∧ rdP m o t.eE = some .null) ∨
     (0 < mx ∧ ∃ b, rdP m o t.eE = some (.ptr ⟨.blk b, []⟩) ∧ t.Cons m b mx hs hs.length ∧ o.root ≠ .blk b)) ∧
    hs.length ≤ mx ∧ mx ≤ 2 ^ 30 ∧ hs.Perm rs ∧ hs.Nodup ∧
    (∀ r ∈ hs, rdP m r t.inl = some (.bool true)) ∧ (∀ r ∈ hs, (t.keyN m r).isSome) ∧
    BheapModel.Heap (t.kf m) hs ∧ SepOn o rs ∧ rs.length + 2 < 2 ^ 29

/-- The block the owner points at. -/
def blkW (m : Mem) (o : Path) (w : Path) : Prop := ∃ b, rdP m o t.eE = some (.ptr ⟨.blk b, []⟩) ∧ w = ⟨.blk b, []⟩

/-- **What an operation writes**: the owner's fields, the rows' `idx` and
flag, and the block the owner points at. -/
def opW (m : Mem) (o : Path) (R : Path → Prop) (w : Path) : Prop :=
  (∃ f ∈ t.parFields, w = fldPath o f) ∨ (∃ x f, R x ∧ f ∈ t.wFields ∧ w = fldPath x f) ∨ t.blkW m o w

/-! ## Names -/

theorem Valid.key_ix (hv : t.Valid) : t.key ≠ t.ix := by
  intro e; unfold Valid rowFields at hv; rw [e] at hv; simp at hv

theorem Valid.key_inl (hv : t.Valid) : t.key ≠ t.inl := by
  intro e; unfold Valid rowFields at hv; rw [e] at hv; simp at hv

theorem Valid.ix_inl (hv : t.Valid) : t.ix ≠ t.inl := by
  intro e; unfold Valid rowFields at hv; rw [e] at hv; simp at hv

theorem Valid.row_par (hv : t.Valid) {f g : Ident} (hf : f ∈ t.rowFields) (hg : g ∈ t.parFields) : f ≠ g := by
  intro e; subst e
  unfold Valid at hv
  exact (List.nodup_append.mp hv).2.2 f hf f hg rfl

/-- A key that decodes is its number. -/
theorem keyN_kf {m : Mem} {r : Path} (h : (t.keyN m r).isSome) : t.keyN m r = some (t.kf m r) := by
  unfold kf; cases e : t.keyN m r with
  | none => rw [e] at h; cases h
  | some k => rfl

/-- The key as read: a value that decodes to `kf`. -/
theorem key_val {m : Mem} {r : Path} (h : (t.keyN m r).isSome) :
    ∃ kv, rdP m r t.key = some kv ∧ decKey t.kt (some kv) = some (t.kf m r) := by
  have e := t.keyN_kf h
  unfold keyN at e
  cases hr : rdP m r t.key with
  | none => rw [hr] at e; cases t.kt <;> simp [decKey] at e
  | some kv => exact ⟨kv, rfl, by rw [hr] at e; exact e⟩

/-! ## Memory facts -/

theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : UInt32.ofNat a = UInt32.ofNat b) : a = b := by
  have := congrArg UInt32.toNat h
  rwa [UInt32.toNat_ofNat', UInt32.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem toNat_ofNat {a : Nat} (ha : a < 2 ^ 32) : (UInt32.ofNat a).toNat = a := by
  rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt ha

/-- The parent index, as the C computes it: `(i - 1) >> 1`. -/
theorem shr_par {i : Nat} (h0 : 0 < i) (hi : i < 2 ^ 32) :
    (UInt32.ofNat i - (1 : Nat).toUInt32) >>> (1 : Nat).toUInt32 = UInt32.ofNat ((i - 1) / 2) := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_shiftRight, toNat_ofNat (by omega), UInt32.toNat_sub_of_le]
  · rw [toNat_ofNat hi]
    simp [Nat.shiftRight_eq_div_pow]; omega
  · rw [UInt32.le_iff_toNat_le, toNat_ofNat hi]; simp; omega

/-- A field of a row is not in the block. -/
theorem fld_blk_ne {r : Path} {b : Nat} {f : Ident} (h : r.root ≠ .blk b) :
    (fldPath r f).overlaps ⟨.blk b, []⟩ = false := by
  simp [Path.overlaps, fldPath, h]

theorem readMem_blk_wrP {m : Mem} {r : Path} {b : Nat} {f : Ident} (h : r.root ≠ .blk b) (w : Value) :
    readMem (wrP m r f w) ⟨.blk b, []⟩ = readMem m ⟨.blk b, []⟩ :=
  readMem_wrP_of (fld_blk_ne h)

theorem rdP_wrA_ne {m : Mem} {b : Nat} {vs : List Value} {n : Nat} {w : Value} {r : Path} {f : Ident}
    (h : r.root ≠ .blk b) : rdP (wrA m b vs n w) r f = rdP m r f :=
  ThashC.readMem_wrA_ne (P := fldPath r f) (by simpa [fldPath] using h)

theorem readMem_wrA_self {m : Mem} {b : Nat} {vs : List Value} (hb : readMem m ⟨.blk b, []⟩ = some (.arr vs))
    (n : Nat) (w : Value) : readMem (wrA m b vs n w) ⟨.blk b, []⟩ = some (.arr (vs.set n w)) := by
  rw [ThashC.readMem_root] at hb ⊢
  simp only [wrA, Heap.get?_set_self, hb, Option.map_some]

/-- Two rows whose `idx` read differently are different rows. -/
theorem ne_of_idx {m : Mem} {a c : Path} {i j : Nat} (ha : rdP m a t.ix = some (.u32 (UInt32.ofNat i)))
    (hc : rdP m c t.ix = some (.u32 (UInt32.ofNat j))) (hi : i < 2 ^ 32) (hj : j < 2 ^ 32) (hij : i ≠ j) : a ≠ c := by
  rintro rfl
  rw [ha] at hc
  exact hij (ofNat_inj hi hj (by injection hc with h; injection h))

/-- Writing a row's `idx` leaves every other field of every row (separate
from it) as it was. -/
theorem rdP_wrP_other {m : Mem} {a r : Path} {f g : Ident} {w : Value} (hs : Sep a r) (h : a ≠ r ∨ g ≠ f) :
    rdP (wrP m a f w) r g = rdP m r g := by
  rcases hs with rfl | hs
  · rcases h with h | h
    · exact absurd rfl h
    · exact rdP_wrP_fld m a h w
  · exact rdP_wrP_sep m hs f g w

/-- **One move of a walk**: the row at `j` into the hole `i` (its `idx`
written, then the slot) moves the hole to `j`. -/
theorem cons_move {m : Mem} {b L : Nat} {A : List Path} {i j : Nat} {vs : List Value}
    (hb : readMem m ⟨.blk b, []⟩ = some (.arr vs)) (hc : t.Cons m b L A i) (hi : i < A.length) (hj : j < A.length)
    (hij : i ≠ j) (hL : L < 2 ^ 32) (hroot : ∀ s (h : s < A.length), s ≠ i → A[s].root ≠ .blk b)
    (hsep : ∀ s (h : s < A.length), s ≠ i → ∀ s' (h' : s' < A.length), s' ≠ i → Sep A[s] A[s']) :
    t.Cons (wrA (wrP m A[j] t.ix (.u32 (UInt32.ofNat i))) b vs i (.ptr A[j])) b L (A.set i A[j]) j := by
  obtain ⟨vs0, hb0, hlen, hptr, hAL, hcs⟩ := hc
  rw [hb] at hb0; cases hb0
  have hjr := hroot j hj (Ne.symm hij)
  have hjc := hcs j hj (Ne.symm hij)
  refine ⟨vs.set i (.ptr A[j]), ?_, by simp [hlen], fun v hv => ?_, by simp [hAL], fun t' ht' htj => ?_⟩
  · rw [readMem_wrA_self (by rw [readMem_blk_wrP hjr]; exact hb)]
  · rcases List.mem_or_eq_of_mem_set hv with hv | rfl
    · exact hptr v hv
    · trivial
  · simp only [List.length_set] at ht'
    by_cases hti : t' = i
    · subst hti
      refine ⟨by rw [List.getElem?_set_self (by omega)]; simp, ?_⟩
      simp only [List.getElem_set_self]
      rw [rdP_wrA_ne hjr]
      exact rdP_wrP_self (by rw [hjc.2]; rfl) _
    · have htc := hcs t' ht' hti
      refine ⟨by rw [List.getElem?_set_ne (Ne.symm hti)]; simp only [List.getElem_set_ne (Ne.symm hti)]; exact htc.1, ?_⟩
      simp only [List.getElem_set_ne (Ne.symm hti)]
      have htr := hroot t' ht' hti
      rw [rdP_wrA_ne htr]
      have hne : A[j] ≠ A[t'] := t.ne_of_idx hjc.2 htc.2 (by omega) (by omega) (Ne.symm htj)
      rw [rdP_wrP_other (hsep j hj (Ne.symm hij) t' ht' hti) (Or.inl hne)]
      exact htc.2

end Bh

end Amcc.Gen.BheapC
