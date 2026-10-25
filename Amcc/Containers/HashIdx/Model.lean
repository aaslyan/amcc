import Amcc.Containers.OrdList.Tree

/-!
# `HashIdx`: an open-addressing hash index, as a model

A `HashIdx` is a table of `S` slots (`S` a power of two), each holding a
row or `NULL`, with linear probing and backward-shift deletion. A row's home
slot is its stored hash (computed by the caller from the key) masked by
`S - 1`. Moved from the multi-asset exchange's `Store/C/Hash.lean`. This file is the functional model and its invariant, over an
abstract table `T : List (Option α)` with `S = T.length`:

* `wrap S a d` (the slot `d` steps after `a`, cyclically) and `dist S a b`
  (the steps from `a` to `b`), with the arithmetic the proofs need;
* `findF`, `slotF`, `emptyF`, `shiftF`: the C loops of `db_index_find`,
  `db_index_slot`, `db_index_insert` and `db_index_remove`, statement by
  statement, as `Tree.loopN` loops with the C's bound;
* `HashOK T n hv idx`: the table holds a permutation of the ghost index
  `idx`, the count `n` is its length and below `S`, and every row's probe
  path is occupied (`PC`: the cyclic interval from its home slot to its slot);
* `find_spec`, `insert_spec`, `slot_spec`, `shift_spec`: under `HashOK`, the
  loops return (never exhaust their bound) and compute the contract's find,
  insert (`idx ++ [o]`) and remove (`idx.erase o`), keeping `HashOK`.

`HashC.lean` proves that AMCC's semantics of the C functions computes these
models on the table block.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Containers.Hash

open Amcc.Containers.Tree (Ctl loopN loopN_inv loopN_measure)

/-! ## Cyclic positions -/

/-- The slot `d` steps after `a` in a table of `S` slots. -/
def wrap (S a d : Nat) : Nat := if a + d < S then a + d else a + d - S

/-- The number of steps from `a` to `b`. -/
def dist (S a b : Nat) : Nat := if a ≤ b then b - a else b + S - a

section cyc
variable {S : Nat}

theorem wrap_cases {a d : Nat} : (a + d < S ∧ wrap S a d = a + d) ∨ (S ≤ a + d ∧ wrap S a d + S = a + d) := by
  unfold wrap; split
  · exact Or.inl ⟨by omega, rfl⟩
  · exact Or.inr ⟨by omega, by omega⟩

theorem dist_cases {a b : Nat} (ha : a < S) : (a ≤ b ∧ dist S a b + a = b) ∨ (b < a ∧ dist S a b + a = b + S) := by
  unfold dist; split
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

theorem wrap_lt {a d : Nat} (ha : a < S) (hd : d < S) : wrap S a d < S := by
  rcases (wrap_cases (S := S) (a := a) (d := d)) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

theorem dist_lt {a b : Nat} (ha : a < S) (hb : b < S) : dist S a b < S := by
  rcases (dist_cases (S := S) (a := a) (b := b) ha) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

theorem dist_wrap {a d : Nat} (ha : a < S) (hd : d < S) : dist S a (wrap S a d) = d := by
  rcases (wrap_cases (S := S) (a := a) (d := d)) with ⟨_, h1⟩ | ⟨_, h1⟩ <;>
  rcases (dist_cases (S := S) (a := a) (b := wrap S a d) ha) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

theorem wrap_dist {a b : Nat} (ha : a < S) (hb : b < S) : wrap S a (dist S a b) = b := by
  rcases (dist_cases (S := S) (a := a) (b := b) ha) with ⟨_, _⟩ | ⟨_, _⟩ <;>
  rcases (wrap_cases (S := S) (a := a) (d := dist S a b)) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

theorem wrap_inj {a d e : Nat} (ha : a < S) (hd : d < S) (he : e < S) (h : wrap S a d = wrap S a e) :
    d = e := by
  have := congrArg (dist S a) h
  rwa [dist_wrap ha hd, dist_wrap ha he] at this

theorem wrap_wrap {a d e : Nat} (ha : a < S) (h : d + e < S) : wrap S (wrap S a d) e = wrap S a (d + e) := by
  rcases (wrap_cases (S := S) (a := a) (d := d)) with ⟨_, h1⟩ | ⟨_, h1⟩ <;>
  rcases (wrap_cases (S := S) (a := wrap S a d) (d := e)) with ⟨_, _⟩ | ⟨_, _⟩ <;>
  rcases (wrap_cases (S := S) (a := a) (d := d + e)) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

theorem wrap_zero {a : Nat} (ha : a < S) : wrap S a 0 = a := by
  unfold wrap; split <;> omega

theorem dist_self (a : Nat) : dist S a a = 0 := by unfold dist; simp

theorem dist_eq_zero {a b : Nat} (ha : a < S) (hb : b < S) (h : dist S a b = 0) : a = b := by
  rcases (dist_cases (S := S) (a := a) (b := b) ha) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- **Additivity.** When `y` lies on the way from `h` to `x`, the distance
splits at `y`. -/
theorem dist_split {h y x : Nat} (hh : h < S) (hy : y < S) (hx : x < S)
    (hle : dist S h y ≤ dist S h x) : dist S h x = dist S h y + dist S y x := by
  rcases (dist_cases (S := S) (a := h) (b := y) hh) with ⟨_, _⟩ | ⟨_, _⟩ <;>
  rcases (dist_cases (S := S) (a := h) (b := x) hh) with ⟨_, _⟩ | ⟨_, _⟩ <;>
  rcases (dist_cases (S := S) (a := y) (b := x) hy) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- The distance to a point further along. -/
theorem dist_wrap_add {h y e : Nat} (hh : h < S) (hy : y < S) (he : dist S h y + e < S) :
    dist S h (wrap S y e) = dist S h y + e := by
  have hw : wrap S y e = wrap S h (dist S h y + e) := by
    rw [← wrap_wrap hh he, wrap_dist hh hy]
  rw [hw, dist_wrap hh he]

/-- One step on. -/
theorem dist_succ {h y : Nat} (hh : h < S) (hy : y < S) (he : dist S h y + 1 < S) :
    dist S h (wrap S y 1) = dist S h y + 1 := dist_wrap_add hh hy he

/-- Additivity, from the other end. -/
theorem dist_split' {h y x : Nat} (hh : h < S) (hy : y < S) (hx : x < S)
    (hle : dist S y x ≤ dist S h x) : dist S h x = dist S h y + dist S y x := by
  rcases (dist_cases (S := S) (a := h) (b := y) hh) with ⟨_, _⟩ | ⟨_, _⟩ <;>
  rcases (dist_cases (S := S) (a := h) (b := x) hh) with ⟨_, _⟩ | ⟨_, _⟩ <;>
  rcases (dist_cases (S := S) (a := y) (b := x) hy) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- The distance between two points of one probe. -/
theorem dist_wrap_wrap {a e d : Nat} (ha : a < S) (hed : e ≤ d) (hd : d < S) :
    dist S (wrap S a e) (wrap S a d) = d - e := by
  have hw : wrap S a d = wrap S (wrap S a e) (d - e) := by
    rw [wrap_wrap ha (by omega)]; congr 1; omega
  rw [hw, dist_wrap (wrap_lt ha (by omega)) (by omega)]

theorem dist_pos {y x : Nat} (hy : y < S) (hx : x < S) (h : x ≠ y) : 0 < dist S y x := by
  rcases Nat.eq_zero_or_pos (dist S y x) with e | e
  · exact absurd (dist_eq_zero hy hx e).symm h
  · exact e

end cyc

/-! ## Slots -/

section slots
variable {α : Type} [DecidableEq α]

/-- The row in slot `y` (`NULL` out of range). -/
def slot (T : List (Option α)) (y : Nat) : Option α := (T[y]?).getD none

theorem slot_some {T : List (Option α)} {y : Nat} {a : α} (h : slot T y = some a) : y < T.length := by
  unfold slot at h
  cases e : T[y]? with
  | none => rw [e] at h; cases h
  | some v => exact (List.getElem?_eq_some_iff.mp e).1

theorem getElem?_slot {T : List (Option α)} {y : Nat} (hy : y < T.length) : T[y]? = some (slot T y) := by
  simp [slot, List.getElem?_eq_getElem hy]

theorem slot_set_self {T : List (Option α)} {y : Nat} (hy : y < T.length) (v : Option α) :
    slot (T.set y v) y = v := by
  simp [slot, List.getElem?_set_self hy]

theorem slot_set_ne {T : List (Option α)} {y z : Nat} (h : y ≠ z) (v : Option α) :
    slot (T.set y v) z = slot T z := by
  simp [slot, List.getElem?_set_ne h]

theorem mem_filterMap_slot {T : List (Option α)} {a : α} : a ∈ T.filterMap id ↔ ∃ x, slot T x = some a := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨b, hb, e⟩
    obtain ⟨x, hx⟩ := List.mem_iff_getElem?.mp hb
    exact ⟨x, by simp [slot, hx, show b = some a from e]⟩
  · rintro ⟨x, hx⟩
    have hl := slot_some hx
    refine ⟨some a, ?_, rfl⟩
    rw [List.mem_iff_getElem?]
    exact ⟨x, by rw [getElem?_slot hl, hx]⟩

/-- Writing one slot: the rows change by what left and what came in. -/
theorem filterMap_set : ∀ (T : List (Option α)) (p : Nat) (v w : Option α), T[p]? = some v →
    ((T.set p w).filterMap id ++ v.toList).Perm (T.filterMap id ++ w.toList)
  | [], _, _, _, h => by cases h
  | x :: T, 0, v, w, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    cases x <;> cases w <;> simp
    · exact (List.perm_append_singleton _ _).symm
    · exact ((List.perm_append_singleton _ _).cons _).trans ((List.Perm.swap _ _ _).trans
        ((List.perm_append_singleton _ _).symm.cons _))
  | x :: T, p + 1, v, w, h => by
    simp only [List.getElem?_cons_succ] at h
    have ih := filterMap_set T p v w h
    cases x <;> simpa using ih

/-- A slot that was empty receives `a`. -/
theorem filterMap_set_none {T : List (Option α)} {p : Nat} {a : α} (h : slot T p = none)
    (hp : p < T.length) : ((T.set p (some a)).filterMap id).Perm (a :: T.filterMap id) := by
  have := filterMap_set T p none (some a) (by rw [getElem?_slot hp, h])
  simp only [Option.toList_none, List.append_nil, Option.toList_some] at this
  exact this.trans (List.perm_append_singleton _ _)

/-- A slot holding `a` is cleared. -/
theorem filterMap_set_some {T : List (Option α)} {p : Nat} {a : α} (h : slot T p = some a) :
    ((T.set p none).filterMap id ++ [a]).Perm (T.filterMap id) := by
  have := filterMap_set T p (some a) none (by rw [getElem?_slot (slot_some h), h])
  simpa using this

/-- The occupied slots, as positions. -/
theorem occ_len : ∀ T : List (Option α),
    ((List.range T.length).filter (fun y => (slot T y).isSome)).length = (T.filterMap id).length
  | [] => rfl
  | x :: T => by
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
    have e : (List.filter ((fun y => (slot (x :: T) y).isSome) ∘ Nat.succ) (List.range T.length)) =
        List.filter (fun y => (slot T y).isSome) (List.range T.length) := by
      apply List.filter_congr; intro y _; simp [slot]
    rw [e]
    have ih := occ_len T
    cases x <;> simpa [slot] using ih

theorem nodup_length_le : ∀ {P Q : List Nat}, P.Nodup → P ⊆ Q → P.length ≤ Q.length
  | [], _, _, _ => Nat.zero_le _
  | a :: P, Q, hn, hs => by
    rw [List.nodup_cons] at hn
    have ha : a ∈ Q := hs (List.mem_cons_self ..)
    have h1 : P ⊆ Q.erase a := fun y hy =>
      (List.mem_erase_of_ne (fun e => hn.1 (by rw [← e]; exact hy))).mpr (hs (List.mem_cons_of_mem _ hy))
    have := nodup_length_le hn.2 h1
    rw [List.length_erase_of_mem ha] at this
    have : 0 < Q.length := List.length_pos_of_mem ha
    simp only [List.length_cons]; omega

theorem nodup_map_of_inj {f : Nat → Nat} : ∀ {l : List Nat}, l.Nodup →
    (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, hn, hf => by
    rw [List.nodup_cons] at hn
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_of_inj hn.2 (fun x hx y hy => hf x (List.mem_cons_of_mem _ hx) y
      (List.mem_cons_of_mem _ hy))⟩
    obtain ⟨b, hb, e⟩ := List.mem_map.mp hm
    exact hn.1 (hf a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ hb) e.symm ▸ hb)

/-- **Counting.** Distinct occupied positions are at most as many as the rows. -/
theorem count_occ {T : List (Option α)} {P : List Nat} (hP : P.Nodup)
    (hocc : ∀ y ∈ P, (slot T y).isSome) : P.length ≤ (T.filterMap id).length := by
  rw [← occ_len]
  apply nodup_length_le hP
  intro y hy
  have h := hocc y hy
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h
  simp [List.mem_filter, slot_some ha, h]

/-- The first `D` positions of a probe from `h` are distinct. -/
theorem probe_nodup {S h D : Nat} (hh : h < S) (hD : D ≤ S) :
    ((List.range D).map (wrap S h)).Nodup := by
  apply nodup_map_of_inj List.nodup_range
  intro d hd e he hde
  simp only [List.mem_range] at hd he
  exact wrap_inj hh (by omega) (by omega) hde

/-- A probe of `D` occupied positions has `D` at most the number of rows. -/
theorem probe_count {T : List (Option α)} {h D : Nat} (hh : h < T.length) (hD : D ≤ T.length)
    (hocc : ∀ d < D, (slot T (wrap T.length h d)).isSome) : D ≤ (T.filterMap id).length := by
  have := count_occ (probe_nodup hh hD) (fun y hy => by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hy
    exact hocc d (List.mem_range.mp hd))
  simpa using this

end slots


/-! ## The invariant -/

section ok
variable {α : Type} [DecidableEq α]

/-- The home slot of a row with stored hash `hv a`: `hv a & (S - 1)`. -/
def home (T : List (Option α)) (hv : α → Nat) (a : α) : Nat := hv a % T.length

/-- **Probe contiguity**: every slot from a row's home slot to its own slot
is occupied. -/
def PC (T : List (Option α)) (hv : α → Nat) : Prop :=
  ∀ x a, slot T x = some a → ∀ d ≤ dist T.length (home T hv a) x,
    (slot T (wrap T.length (home T hv a) d)).isSome

/-- **The hash invariant**: the table holds a permutation of the ghost index
`idx` (without repetition), its count `n` is the index's length and below the
number of slots, and every probe path is occupied. -/
structure HashOK (T : List (Option α)) (n : Nat) (hv : α → Nat) (idx : List α) : Prop where
  len : n < T.length
  cnt : n = idx.length
  perm : (T.filterMap id).Perm idx
  nodup : idx.Nodup
  pc : PC T hv

theorem home_lt {T : List (Option α)} (hT : 0 < T.length) (hv : α → Nat) (a : α) :
    home T hv a < T.length := Nat.mod_lt _ hT

theorem HashOK.pos {T : List (Option α)} {n : Nat} {hv : α → Nat} {idx : List α}
    (h : HashOK T n hv idx) : 0 < T.length := by have := h.len; omega

theorem HashOK.mem {T : List (Option α)} {n : Nat} {hv : α → Nat} {idx : List α}
    (h : HashOK T n hv idx) {a : α} : a ∈ idx ↔ ∃ x, slot T x = some a := by
  rw [← h.perm.mem_iff, mem_filterMap_slot]

theorem HashOK.rows {T : List (Option α)} {n : Nat} {hv : α → Nat} {idx : List α}
    (h : HashOK T n hv idx) : (T.filterMap id).length = n := by rw [h.perm.length_eq, h.cnt]

/-- The empty table. -/
theorem hashOK_empty {S : Nat} (hS : 0 < S) (hv : α → Nat) :
    HashOK (List.replicate S (none : Option α)) 0 hv [] where
  len := by simp [hS]
  cnt := rfl
  perm := by
    have : (List.replicate S (none : Option α)).filterMap id = [] := by
      induction S with
      | zero => rfl
      | succ k ih => simp [List.replicate_succ]
    rw [this]
  nodup := List.nodup_nil
  pc := by
    intro x a h
    simp only [slot, List.getElem?_replicate] at h
    split at h <;> simp at h

/-- The invariant reads the stored hashes of the indexed rows only. -/
theorem HashOK.congr {T : List (Option α)} {n : Nat} {hv hv' : α → Nat} {idx : List α}
    (h : HashOK T n hv idx) (he : ∀ a ∈ idx, hv' a = hv a) : HashOK T n hv' idx where
  len := h.len
  cnt := h.cnt
  perm := h.perm
  nodup := h.nodup
  pc := by
    intro x a hx
    have e : home T hv' a = home T hv a := by
      simp only [home, he a (h.mem.mpr ⟨x, hx⟩)]
    rw [e]
    exact h.pc x a hx

end ok

/-! ## The models of the C loops -/

section models
variable {α : Type} [DecidableEq α]

/-- One probe of `db_index_find(k, hv)`: `p = t[i]; if (p == NULL) return
NULL; if (p->id == k) return p; i = (i + 1) & mask;`. -/
def findBody (T : List (Option α)) (key : α → Nat) (k : Nat) (i : Nat) : Option (Ctl Nat (Option α)) :=
  match T[i]? with
  | none => none
  | some none => some (.ret none)
  | some (some a) => if key a = k then some (.ret (some a)) else some (.next (wrap T.length i 1))

/-- `db_index_find(k, hv)`: from slot `hv & mask`, at most `index_n + 1`
probes, then `return NULL`. -/
def findF (T : List (Option α)) (key : α → Nat) (k h n : Nat) : Option (Option α) :=
  loopN (findBody T key k) (fun _ => some none) (n + 1) (h % T.length)

/-- One probe of `db_index_slot(o)`: `if (t[i] == o) return i; i = (i + 1) & mask;`. -/
def slotBody (T : List (Option α)) (o : α) (i : Nat) : Option (Ctl Nat Nat) :=
  match T[i]? with
  | none => none
  | some p => if p = some o then some (.ret i) else some (.next (wrap T.length i 1))

/-- `db_index_slot(o)`: the slot holding `o`, probing from its home slot. -/
def slotF (T : List (Option α)) (o : α) (h n : Nat) : Option Nat :=
  loopN (slotBody T o) (fun i => some i) (n + 1) (h % T.length)

/-- One probe of `db_index_insert`: `if (t[i] == NULL) { t[i] = o; return; }
i = (i + 1) & mask;` (the model returns the slot written). -/
def emptyBody (T : List (Option α)) (i : Nat) : Option (Ctl Nat Nat) :=
  match T[i]? with
  | none => none
  | some none => some (.ret i)
  | some (some _) => some (.next (wrap T.length i 1))

/-- The free slot `db_index_insert` fills: at most `n + 1` probes (`n` the
count before the insert). -/
def emptyF (T : List (Option α)) (h n : Nat) : Option Nat :=
  loopN (emptyBody T) (fun _ => none) (n + 1) (h % T.length)

/-- One step of `db_index_remove`'s backward shift, on the table, the hole
and the scan position:
`j = (j + 1) & mask; q = t[j]; if (q == NULL) { t[hole] = NULL; return; }
if (((j - hole) & mask) <= ((j - (q->ix_hash & mask)) & mask)) { t[hole] = q; hole = j; }`. -/
def shiftBody (hv : α → Nat) (s : List (Option α) × Nat × Nat) :
    Option (Ctl (List (Option α) × Nat × Nat) (List (Option α))) :=
  let T := s.1
  let hole := s.2.1
  let j' := wrap T.length s.2.2 1
  match T[j']? with
  | none => none
  | some none => some (.ret (T.set hole none))
  | some (some q) =>
    if dist T.length hole j' ≤ dist T.length (home T hv q) j' then
      some (.next (T.set hole (some q), j', j'))
    else some (.next (T, hole, j'))

/-- The backward shift from the slot `i` of the removed row, at most `n`
steps (`n` the count before the remove). -/
def shiftF (hv : α → Nat) (T : List (Option α)) (i n : Nat) : Option (List (Option α)) :=
  loopN (shiftBody hv) (fun _ => none) n (T, i, i)

end models

/-! ## The loops meet the contract -/

section specs
variable {α : Type} [DecidableEq α] {T : List (Option α)} {n : Nat} {hv : α → Nat} {idx : List α}

theorem occ_set {T : List (Option α)} {p y : Nat} (hp : p < T.length) (a : α)
    (h : (slot T y).isSome) : (slot (T.set p (some a)) y).isSome := by
  by_cases e : p = y
  · subst e; rw [slot_set_self hp]; rfl
  · rw [slot_set_ne e]; exact h

/-- The probe loops' measure: `D` occupied slots from the home slot, and the
`D + 1`-th occupied, means `D + 1` rows. -/
theorem probe_step {T : List (Option α)} {h i D : Nat} (hh : h < T.length) (hD : D + 1 ≤ T.length)
    (hi : wrap T.length h D = i) (hprev : ∀ d < D, (slot T (wrap T.length h d)).isSome)
    (hcur : (slot T i).isSome) : D + 1 ≤ (T.filterMap id).length :=
  probe_count hh hD (fun d hd => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hd | rfl
    · exact hprev d hd
    · rw [hi]; exact hcur)

/-- **Find.** The probe from `H k` returns the indexed row of key `k`, or
`NULL` if there is none, given that every indexed row's stored hash is `H`
of its key. -/
theorem find_post (hok : HashOK T n hv idx) (key : α → Nat) (H : Nat → Nat)
    (hH : ∀ a ∈ idx, hv a = H (key a)) (k : Nat) :
    ∃ r, findF T key k (H k) n = some r ∧ (∀ a, r = some a → a ∈ idx ∧ key a = k) ∧
      (r = none → ∀ a ∈ idx, key a ≠ k) := by
  have hT := hok.pos
  have hlen := hok.len
  have h0 : H k % T.length < T.length := Nat.mod_lt _ hT
  refine loopN_measure (findBody T key k) (fun _ => some none)
    (fun i => i < T.length ∧ dist T.length (H k % T.length) i ≤ n ∧
      ∀ d < dist T.length (H k % T.length) i,
        ∃ a, slot T (wrap T.length (H k % T.length) d) = some a ∧ key a ≠ k)
    (fun r => (∀ a, r = some a → a ∈ idx ∧ key a = k) ∧ (r = none → ∀ a ∈ idx, key a ≠ k))
    (fun i => n - dist T.length (H k % T.length) i) ?_ (n + 1) (H k % T.length)
    ⟨h0, by rw [dist_self]; omega, by simp [dist_self]⟩ (by dsimp only; omega)
  rintro i ⟨hi, hd, hprev⟩
  unfold findBody
  rw [getElem?_slot hi]
  cases hs : slot T i with
  | none =>
    refine Or.inl ⟨none, rfl, ⟨fun a e => Option.noConfusion e, fun _ a ha hka => ?_⟩⟩
    obtain ⟨x, hx⟩ := hok.mem.mp ha
    have hhome : home T hv a = H k % T.length := by simp [home, hH a ha, hka]
    have hpc := hok.pc x a hx
    rw [hhome] at hpc
    have hxl := slot_some hx
    by_cases hlt : dist T.length (H k % T.length) x < dist T.length (H k % T.length) i
    · obtain ⟨b, hb, hkb⟩ := hprev _ hlt
      rw [wrap_dist h0 hxl, hx, Option.some.injEq] at hb
      subst hb
      exact hkb hka
    · have := hpc (dist T.length (H k % T.length) i) (by omega)
      rw [wrap_dist h0 hi, hs] at this
      cases this
  | some a =>
    by_cases hk : key a = k
    · simp only [hk, if_true]
      exact Or.inl ⟨some a, rfl, fun b e => by cases e; exact ⟨hok.mem.mpr ⟨i, hs⟩, hk⟩,
        fun e => by cases e⟩
    · simp only [hk, if_false]
      have hc := probe_step h0 (by omega) (wrap_dist h0 hi)
        (fun d hd => by obtain ⟨b, hb, -⟩ := hprev d hd; rw [hb]; rfl) (by rw [hs]; rfl)
      rw [hok.rows] at hc
      have hds := dist_succ h0 hi (show dist T.length (H k % T.length) i + 1 < T.length by omega)
      refine Or.inr ⟨_, rfl, ⟨wrap_lt hi (by omega), by rw [hds]; omega, fun d hd' => ?_⟩,
        by (try dsimp only); rw [hds]; omega⟩
      rw [hds] at hd'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hd' with hd' | rfl
      · exact hprev d hd'
      · exact ⟨a, by rw [wrap_dist h0 hi, hs], hk⟩

/-- **Find, against the contract**: with unique keys, the probe answers
`find?` on the ghost index. -/
theorem find_spec (hok : HashOK T n hv idx) (key : α → Nat) (H : Nat → Nat)
    (hH : ∀ a ∈ idx, hv a = H (key a))
    (hu : ∀ a ∈ idx, ∀ b ∈ idx, key a = key b → a = b) (k : Nat) :
    findF T key k (H k) n = some (idx.find? (fun a => key a == k)) := by
  obtain ⟨r, hr, h1, h2⟩ := find_post hok key H hH k
  rw [hr]
  congr 1
  cases r with
  | none =>
    symm; rw [List.find?_eq_none]
    intro a ha; simpa using h2 rfl a ha
  | some a =>
    obtain ⟨ha, hka⟩ := h1 a rfl
    cases hf : idx.find? (fun a => key a == k) with
    | none =>
      rw [List.find?_eq_none] at hf
      exact absurd (by simpa using hka) (hf a ha)
    | some b =>
      have hb := List.mem_of_find?_eq_some hf
      have hkb : key b = k := by simpa using List.find?_some hf
      rw [hu a ha b hb (by rw [hka, hkb])]

/-- **Insert.** A row not indexed goes into the first free slot of its
probe; the table then holds `idx ++ [o]`. -/
theorem insert_spec (hok : HashOK T n hv idx) {o : α} (ho : o ∉ idx) (hn : n + 1 < T.length) :
    ∃ p, emptyF T (hv o) n = some p ∧ p < T.length ∧ slot T p = none ∧
      HashOK (T.set p (some o)) (n + 1) hv (idx ++ [o]) := by
  have hT := hok.pos
  have h0 : hv o % T.length < T.length := Nat.mod_lt _ hT
  obtain ⟨p, hp, hpl, hps, hpre⟩ := loopN_measure (emptyBody T) (fun _ => none)
    (fun i => i < T.length ∧ dist T.length (hv o % T.length) i ≤ n ∧
      ∀ d < dist T.length (hv o % T.length) i, (slot T (wrap T.length (hv o % T.length) d)).isSome)
    (fun p => p < T.length ∧ slot T p = none ∧
      ∀ d < dist T.length (hv o % T.length) p, (slot T (wrap T.length (hv o % T.length) d)).isSome)
    (fun i => n - dist T.length (hv o % T.length) i) (by
      rintro i ⟨hi, hd, hprev⟩
      unfold emptyBody
      rw [getElem?_slot hi]
      cases hs : slot T i with
      | none => exact Or.inl ⟨i, rfl, hi, hs, hprev⟩
      | some a =>
        have hc := probe_step h0 (by omega) (wrap_dist h0 hi) hprev (by rw [hs]; rfl)
        rw [hok.rows] at hc
        have hds := dist_succ h0 hi (show dist T.length (hv o % T.length) i + 1 < T.length by omega)
        refine Or.inr ⟨_, rfl, ⟨wrap_lt hi (by omega), by rw [hds]; omega, fun d hd' => ?_⟩,
          by (try dsimp only); rw [hds]; omega⟩
        rw [hds] at hd'
        rcases Nat.lt_succ_iff_lt_or_eq.mp hd' with hd' | rfl
        · exact hprev d hd'
        · rw [wrap_dist h0 hi, hs]; rfl)
    (n + 1) (hv o % T.length) ⟨h0, by rw [dist_self]; omega, by simp [dist_self]⟩ (by dsimp only; omega)
  refine ⟨p, hp, hpl, hps, ?_⟩
  have hlen : (T.set p (some o)).length = T.length := List.length_set ..
  exact {
    len := by rw [hlen]; omega
    cnt := by simp [hok.cnt]
    perm := (filterMap_set_none hps hpl).trans
      ((hok.perm.cons o).trans (List.perm_append_singleton o idx).symm)
    nodup := (List.perm_append_singleton o idx).nodup_iff.mpr (List.nodup_cons.mpr ⟨ho, hok.nodup⟩)
    pc := by
      intro x a hx d hd
      simp only [home, hlen] at hd ⊢
      by_cases e : x = p
      · subst e
        rw [slot_set_self hpl, Option.some.injEq] at hx
        subst hx
        rcases Nat.lt_or_eq_of_le hd with hd | rfl
        · exact occ_set hpl _ (hpre d hd)
        · rw [wrap_dist h0 hpl, slot_set_self hpl]; rfl
      · rw [slot_set_ne (Ne.symm e)] at hx
        exact occ_set hpl _ (hok.pc x a hx d (by simpa [home] using hd)) }

/-- **The slot of an indexed row.** -/
theorem slot_spec (hok : HashOK T n hv idx) {o : α} (ho : o ∈ idx) :
    ∃ i, slotF T o (hv o) n = some i ∧ slot T i = some o := by
  have hT := hok.pos
  have h0 : hv o % T.length < T.length := Nat.mod_lt _ hT
  obtain ⟨x0, hx0⟩ := hok.mem.mp ho
  have hxl := slot_some hx0
  have hpc : ∀ d ≤ dist T.length (hv o % T.length) x0,
      (slot T (wrap T.length (hv o % T.length) d)).isSome := hok.pc x0 o hx0
  have hdl := dist_lt (S := T.length) h0 hxl
  have hE : dist T.length (hv o % T.length) x0 + 1 ≤ n := by
    have := probe_count (D := dist T.length (hv o % T.length) x0 + 1) h0 (by omega)
      (fun d hd => hpc d (by omega))
    rwa [hok.rows] at this
  obtain ⟨i, hi, -, his⟩ := loopN_measure (slotBody T o) (fun i => some i)
    (fun i => i < T.length ∧ dist T.length (hv o % T.length) i ≤ dist T.length (hv o % T.length) x0)
    (fun i => i < T.length ∧ slot T i = some o)
    (fun i => dist T.length (hv o % T.length) x0 - dist T.length (hv o % T.length) i) (by
      rintro i ⟨hi, hd⟩
      unfold slotBody
      rw [getElem?_slot hi]
      by_cases hs : slot T i = some o
      · simp only [hs, if_true]; exact Or.inl ⟨i, rfl, hi, hs⟩
      · simp only [hs, if_false]
        have hne : dist T.length (hv o % T.length) i ≠ dist T.length (hv o % T.length) x0 := fun e => by
          have := congrArg (wrap T.length (hv o % T.length)) e
          rw [wrap_dist h0 hi, wrap_dist h0 hxl] at this
          subst this; exact hs hx0
        have hds := dist_succ h0 hi (show dist T.length (hv o % T.length) i + 1 < T.length by omega)
        exact Or.inr ⟨_, rfl, ⟨wrap_lt hi (by omega), by rw [hds]; omega⟩, by (try dsimp only); rw [hds]; omega⟩)
    (n + 1) (hv o % T.length) ⟨h0, by rw [dist_self]; omega⟩ (by dsimp only; omega)
  exact ⟨i, hi, his⟩

end specs

/-! ### The backward shift -/

section shift
variable {α : Type} [DecidableEq α]

/-- The invariant of the backward shift after the row `o` left slot `i0` of
`T0`: the state is the table `T`, the hole `wrap i0 e` and the scan position
`wrap i0 d`. With the hole cleared, `T` holds the index without `o`; every
probe path is occupied except possibly at the hole; a row scanned since the
hole (in `(hole, j]`) does not need it; past `j` the table is `T0`'s. -/
structure ShInv (T0 : List (Option α)) (i0 n : Nat) (hv : α → Nat) (idx : List α) (o : α)
    (T : List (Option α)) (e d : Nat) : Prop where
  len : T.length = T0.length
  ed : e ≤ d
  dn : d + 1 ≤ n
  scan0 : ∀ d', 1 ≤ d' → d' ≤ d → (slot T0 (wrap T0.length i0 d')).isSome
  beyond : ∀ d', d < d' → d' < T0.length →
    slot T (wrap T0.length i0 d') = slot T0 (wrap T0.length i0 d')
  perm : ((T.set (wrap T0.length i0 e) none).filterMap id).Perm (idx.erase o)
  pc : ∀ x a, slot (T.set (wrap T0.length i0 e) none) x = some a →
    ∀ f ≤ dist T0.length (home T0 hv a) x, wrap T0.length (home T0 hv a) f ≠ wrap T0.length i0 e →
      (slot (T.set (wrap T0.length i0 e) none) (wrap T0.length (home T0 hv a) f)).isSome
  scan : ∀ x a, slot (T.set (wrap T0.length i0 e) none) x = some a →
    0 < dist T0.length (wrap T0.length i0 e) x → dist T0.length (wrap T0.length i0 e) x ≤ d - e →
    dist T0.length (home T0 hv a) x < dist T0.length (wrap T0.length i0 e) x

/-- **Remove's backward shift.** From the slot of an indexed row, the shift
returns within `n` steps a table that holds `idx.erase o` under `HashOK`. -/
theorem shift_spec {T0 : List (Option α)} {n : Nat} {hv : α → Nat} {idx : List α} {i0 : Nat}
    {o : α} (hok : HashOK T0 n hv idx) (hi : slot T0 i0 = some o) :
    ∃ T', shiftF hv T0 i0 n = some T' ∧ T'.length = T0.length ∧ HashOK T' (n - 1) hv (idx.erase o) := by
  have hT := hok.pos
  have hlen := hok.len
  have hi0 := slot_some hi
  have hoi : o ∈ idx := hok.mem.mpr ⟨i0, hi⟩
  have hn1 : 1 ≤ n := by rw [hok.cnt]; exact List.length_pos_of_mem hoi
  have init : ShInv T0 i0 n hv idx o T0 0 0 := by
    have hL0 : ∀ y, slot (T0.set i0 none) y = if y = i0 then none else slot T0 y := fun y => by
      by_cases e : y = i0
      · subst e; rw [slot_set_self hi0, if_pos rfl]
      · rw [slot_set_ne (Ne.symm e), if_neg e]
    refine ⟨rfl, Nat.le_refl _, by omega, fun d' h1 h2 => by omega, fun _ _ _ => rfl, ?_, ?_, ?_⟩
    · rw [wrap_zero hi0]
      have h1 := filterMap_set_some hi
      have h2 : (T0.filterMap id).Perm (idx.erase o ++ [o]) :=
        hok.perm.trans ((List.perm_cons_erase hoi).trans (List.perm_append_singleton _ _).symm)
      exact (List.perm_append_right_iff _).mp (h1.trans h2)
    · rw [wrap_zero hi0]
      intro x a hx f hf hy
      rw [hL0] at hx ⊢
      split at hx
      · cases hx
      · rw [if_neg hy]; exact hok.pc x a hx f hf
    · intro x a hx hpos hle; omega
  refine loopN_measure (shiftBody hv) (fun _ => none)
    (fun s => ∃ T e d, s = (T, wrap T0.length i0 e, wrap T0.length i0 d) ∧ ShInv T0 i0 n hv idx o T e d)
    (fun T' => T'.length = T0.length ∧ HashOK T' (n - 1) hv (idx.erase o))
    (fun s => n - 1 - dist T0.length i0 s.2.2) ?_ n (T0, i0, i0)
    ⟨T0, 0, 0, by rw [wrap_zero hi0], init⟩ (by dsimp only; rw [dist_self]; omega)
  rintro _ ⟨T, e, d, rfl, I⟩
  have hd1 : d + 1 < T0.length := by have := I.dn; omega
  have hed := I.ed
  have hhl : wrap T0.length i0 e < T0.length := wrap_lt hi0 (by omega)
  have hj'l : wrap T0.length i0 (d + 1) < T0.length := wrap_lt hi0 hd1
  have hne : wrap T0.length i0 e ≠ wrap T0.length i0 (d + 1) := fun h => by
    have := wrap_inj hi0 (by omega) hd1 h; omega
  have hbe := I.beyond (d + 1) (by omega) hd1
  have hLj : slot (T.set (wrap T0.length i0 e) none) (wrap T0.length i0 (d + 1)) =
      slot T (wrap T0.length i0 (d + 1)) := slot_set_ne hne _
  have hμ : ∀ d', d' < T0.length → dist T0.length i0 (wrap T0.length i0 d') = d' :=
    fun d' h => dist_wrap hi0 h
  simp only [shiftBody]
  rw [I.len, wrap_wrap hi0 hd1, getElem?_slot (by rw [I.len]; exact hj'l)]
  cases hq : slot T (wrap T0.length i0 (d + 1)) with
  | none =>
    refine Or.inl ⟨_, rfl, by simp [I.len], ?_⟩
    have hLl : (T.set (wrap T0.length i0 e) none).length = T0.length := by simp [I.len]
    refine ⟨by rw [hLl]; omega, by rw [List.length_erase_of_mem hoi, hok.cnt], I.perm,
      hok.nodup.erase o, ?_⟩
    intro x a hx f hf
    have ha : home T0 hv a < T0.length := home_lt hT hv a
    have hhome : home (T.set (wrap T0.length i0 e) none) hv a = home T0 hv a := by simp [home, hLl]
    rw [hhome, hLl] at hf ⊢
    have hxl : x < T0.length := by have := slot_some hx; rwa [hLl] at this
    by_cases hy : wrap T0.length (home T0 hv a) f = wrap T0.length i0 e
    · exfalso
      have hfS : f < T0.length := by have := dist_lt (S := T0.length) ha hxl; omega
      have hxh : x ≠ wrap T0.length i0 e := fun h => by
        rw [h, slot_set_self (by rw [I.len]; exact hhl)] at hx; cases hx
      have hdh : dist T0.length (home T0 hv a) (wrap T0.length i0 e) = f := by
        rw [← hy, dist_wrap ha hfS]
      have hsplit := dist_split ha hhl hxl (by rw [hdh]; exact hf)
      rw [hdh] at hsplit
      have hpos := dist_pos hhl hxl hxh
      by_cases hsc : dist T0.length (wrap T0.length i0 e) x ≤ d - e
      · have := I.scan x a hx hpos hsc; omega
      · have hg : f + (d - e + 1) ≤ dist T0.length (home T0 hv a) x := by omega
        have hgS : f + (d - e + 1) < T0.length := by have := dist_lt (S := T0.length) ha hxl; omega
        have hw : wrap T0.length (home T0 hv a) (f + (d - e + 1)) = wrap T0.length i0 (d + 1) := by
          rw [← wrap_wrap ha hgS, hy, wrap_wrap hi0 (by omega)]; congr 1; omega
        have := I.pc x a hx _ hg (by rw [hw]; exact hne.symm)
        rw [hw, hLj, hq] at this; cases this
    · exact I.pc x a hx f hf hy
  | some q =>
    have hq0 : slot T0 (wrap T0.length i0 (d + 1)) = some q := hbe ▸ hq
    have hc : d + 2 ≤ n := by
      have := probe_count (h := i0) (D := d + 2) hi0 (by omega) (fun d' hd' => by
        rcases Nat.eq_zero_or_pos d' with rfl | hp
        · rw [wrap_zero hi0, hi]; rfl
        · rcases Nat.lt_or_eq_of_le (show d' ≤ d + 1 by omega) with hl | rfl
          · exact I.scan0 d' hp (by omega)
          · rw [hq0]; rfl)
      rwa [hok.rows] at this
    have hhome : home T hv q = home T0 hv q := by simp [home, I.len]
    have hhq : home T0 hv q < T0.length := home_lt hT hv q
    have hdj : dist T0.length (wrap T0.length i0 e) (wrap T0.length i0 (d + 1)) = d + 1 - e :=
      dist_wrap_wrap hi0 (by omega) hd1
    have hscan0 : ∀ d', 1 ≤ d' → d' ≤ d + 1 → (slot T0 (wrap T0.length i0 d')).isSome := fun d' h1 h2 => by
      rcases Nat.lt_or_eq_of_le h2 with hl | rfl
      · exact I.scan0 d' h1 (by omega)
      · rw [hq0]; rfl
    dsimp only
    rw [hhome, hdj]
    by_cases hm : d + 1 - e ≤ dist T0.length (home T0 hv q) (wrap T0.length i0 (d + 1))
    · rw [if_pos hm]
      refine Or.inr ⟨_, rfl, ⟨_, d + 1, d + 1, rfl, ?_⟩, by
        dsimp only; rw [hμ _ hd1, hμ d (by omega)]; omega⟩
      have hTl : (T.set (wrap T0.length i0 e) (some q)).length = T0.length := by simp [I.len]
      have sL'j : slot ((T.set (wrap T0.length i0 e) (some q)).set (wrap T0.length i0 (d + 1)) none)
          (wrap T0.length i0 (d + 1)) = none := slot_set_self (by rw [hTl]; exact hj'l) _
      have sL'h : slot ((T.set (wrap T0.length i0 e) (some q)).set (wrap T0.length i0 (d + 1)) none)
          (wrap T0.length i0 e) = some q := by
        rw [slot_set_ne hne.symm, slot_set_self (by rw [I.len]; exact hhl)]
      have sL'o : ∀ y, y ≠ wrap T0.length i0 (d + 1) → y ≠ wrap T0.length i0 e →
          slot ((T.set (wrap T0.length i0 e) (some q)).set (wrap T0.length i0 (d + 1)) none) y =
            slot (T.set (wrap T0.length i0 e) none) y := fun y h1 h2 => by
        rw [slot_set_ne (Ne.symm h1), slot_set_ne (Ne.symm h2), slot_set_ne (Ne.symm h2)]
      refine ⟨hTl, Nat.le_refl _, by omega, hscan0, fun d' h1 h2 => ?_, ?_, ?_, ?_⟩
      · have : wrap T0.length i0 d' ≠ wrap T0.length i0 e := fun h => by
          have := wrap_inj hi0 h2 (by omega) h; omega
        rw [slot_set_ne (Ne.symm this)]
        exact I.beyond d' (by omega) h2
      · -- the rows: `q` moved from the scan position into the hole
        have hT'j : (T.set (wrap T0.length i0 e) (some q))[wrap T0.length i0 (d + 1)]? = some (some q) := by
          rw [List.getElem?_set_ne hne, getElem?_slot (by rw [I.len]; exact hj'l), hq]
        have A := filterMap_set _ _ _ none hT'j
        have B := filterMap_set T (wrap T0.length i0 e) _ (some q)
          (getElem?_slot (by rw [I.len]; exact hhl))
        have C := filterMap_set T (wrap T0.length i0 e) _ none
          (getElem?_slot (by rw [I.len]; exact hhl))
        simp only [Option.toList_none, Option.toList_some, List.append_nil] at A B C
        refine List.Perm.trans ?_ I.perm
        refine (List.perm_append_right_iff (Option.toList (slot T (wrap T0.length i0 e)) ++ [q])).mp ?_
        refine ((List.perm_append_left_iff _).mpr List.perm_append_comm).trans ?_
        rw [← List.append_assoc]
        refine (A.append_right _).trans (B.trans ?_)
        rw [← List.append_assoc]
        exact C.symm.append_right _
      · intro x a hx f hf hy
        have ha : home T0 hv a < T0.length := home_lt hT hv a
        by_cases hyh : wrap T0.length (home T0 hv a) f = wrap T0.length i0 e
        · rw [hyh, sL'h]; rfl
        rw [sL'o _ hy hyh]
        by_cases hxh : x = wrap T0.length i0 e
        · subst hxh
          rw [sL'h, Option.some.injEq] at hx
          subst hx
          have hsp := dist_split' hhq hhl hj'l (by rw [hdj]; exact hm)
          rw [hdj] at hsp
          exact I.pc _ _ (hLj.trans hq) f (by omega) hyh
        · have hxj : x ≠ wrap T0.length i0 (d + 1) := fun h => by rw [h, sL'j] at hx; cases hx
          rw [sL'o x hxj hxh] at hx
          exact I.pc x a hx f hf hyh
      · intro x a hx hpos hle; omega
    · rw [if_neg hm]
      refine Or.inr ⟨_, rfl, ⟨T, e, d + 1, rfl, ?_⟩, by
        dsimp only; rw [hμ _ hd1, hμ d (by omega)]; omega⟩
      refine ⟨I.len, by omega, by omega, hscan0, fun d' h1 h2 => I.beyond d' (by omega) h2, I.perm,
        I.pc, ?_⟩
      intro x a hx hpos hle
      have hxl : x < T0.length := by
        have := slot_some hx; simpa [I.len] using this
      by_cases hle' : dist T0.length (wrap T0.length i0 e) x ≤ d - e
      · exact I.scan x a hx hpos hle'
      · have hx' : x = wrap T0.length i0 (d + 1) := by
          have e1 : dist T0.length (wrap T0.length i0 e) x =
              dist T0.length (wrap T0.length i0 e) (wrap T0.length i0 (d + 1)) := by rw [hdj]; omega
          have := congrArg (wrap T0.length (wrap T0.length i0 e)) e1
          rwa [wrap_dist hhl hxl, wrap_dist hhl hj'l] at this
        subst hx'
        rw [hLj, hq, Option.some.injEq] at hx
        subst hx
        rw [hdj]; omega

end shift

end Amcc.Containers.Hash
