/-!
# `Bheap`: the binary heap, as lists

The model the generated `Bheap` (`Amcc/Gen/Seq.lean`) is proved against: the
element array as a list `A`, a row's key `k`, and the two walks in the C's
own steps.

* `up k x A i`: `Upheap(x, i)` — while `i > 0` and `x`'s key is below its
  parent's, the parent moves down into `i` and `i` becomes the parent. The
  array has a *hole* at `i` (its value is ignored): the C never writes `x`
  inside the walk, its caller does.
* `down k x A i`: `Downheap(x, i)` — while `i` has a child, take the smaller
  child (the right one only when strictly smaller), and while it is below
  `x` it moves up into `i`.
* `Heap k A`: every element's key is at least its parent's.

`up_spec` and `down_spec` state, under the walks' invariants (`UpInv`,
`DownInv`), that the array with `x` put at the final index is a heap and a
permutation of the array with `x` at the starting hole. `insert_heap` and
`remove_heap` are the two uses: `Insert` (the hole one past the end) and
`Remove` (the last element into the removed one's place, up, and down if
it did not move). `heap_min`: the first element of a heap has the least key.
-/

namespace Amcc.Gen.BheapModel

open scoped List

variable {α : Type} (k : α → Nat)

/-- Positions `p` and `c` are in order (or not both there). -/
def Ord2 (A : List α) (p c : Nat) : Prop := ∀ a b, A[p]? = some a → A[c]? = some b → k a ≤ k b

/-- **The heap order**: every element's key is at least its parent's. -/
def Heap (A : List α) : Prop := ∀ c, 0 < c → Ord2 k A ((c - 1) / 2) c

/-- `Upheap(x, i)`. -/
def up (x : α) : List α → Nat → List α × Nat
  | A, 0 => (A, 0)
  | A, i + 1 =>
    match A[i / 2]? with
    | some y => if k x < k y then up x (A.set (i + 1) y) (i / 2) else (A, i + 1)
    | none => (A, i + 1)
termination_by _ i => i
decreasing_by omega

/-- The key at an optional position (`0` when absent). -/
def kk (o : Option α) : Nat := (o.map k).getD 0

/-- The child `Downheap` takes: the right one when it is there and strictly smaller. -/
def pick (A : List α) (i : Nat) : Nat :=
  if 2 * i + 2 < A.length ∧ kk k A[2 * i + 2]? < kk k A[2 * i + 1]? then 2 * i + 2 else 2 * i + 1

theorem pick_ge (A : List α) (i : Nat) : 2 * i + 1 ≤ pick k A i := by
  unfold pick; split <;> omega

theorem pick_le (A : List α) (i : Nat) : pick k A i ≤ 2 * i + 2 := by
  unfold pick; split <;> omega

/-- `Downheap(x, i)`. -/
def down (x : α) (A : List α) (i : Nat) : List α × Nat :=
  if _h : 2 * i + 1 < A.length then
    match A[pick k A i]? with
    | some y => if k y < k x then down x (A.set i y) (pick k A i) else (A, i)
    | none => (A, i)
  else (A, i)
termination_by A.length - i
decreasing_by simp only [List.length_set]; have := pick_ge k A i; omega

/-! ## Swapping a moved element and the hole -/

theorem count_pos_of_getElem [BEq α] [LawfulBEq α] {A : List α} {i : Nat} (h : i < A.length) (b : α) :
    (if A[i] == b then 1 else 0) ≤ A.count b := by
  split
  · rename_i e
    have : A[i] = b := by simpa using e
    exact List.count_pos_iff.mpr (this ▸ List.getElem_mem h)
  · omega

/-- Moving `A[j]` into the hole `i` and the hole to `j`: the same elements. -/
theorem perm_move {A : List α} {i j : Nat} {y x : α} (hi : i < A.length) (hj : A[j]? = some y) (hij : i ≠ j) :
    (A.set i y).set j x ~ A.set i x := by
  classical
  have hjl : j < A.length := (List.getElem?_eq_some_iff.mp hj).1
  have hjy : A[j] = y := (List.getElem?_eq_some_iff.mp hj).2
  rw [List.perm_iff_count]
  intro b
  rw [List.count_set (by simpa using hjl), List.count_set hi, List.count_set hi]
  have h1 : ∀ h, (A.set i y)[j]'h = y := fun h => by rw [List.getElem_set]; simp [hij, hjy]
  simp only [h1]
  have h2 := count_pos_of_getElem hi b
  split <;> split <;> omega

/-! ## Reading through a write -/

theorem get_set_eq {A : List α} {i : Nat} {y : α} (hi : i < A.length) : (A.set i y)[i]? = some y := by simp [hi]

theorem get_set_ne {A : List α} {i j : Nat} {y : α} (h : i ≠ j) : (A.set i y)[j]? = A[j]? :=
  List.getElem?_set_ne h

theorem par_lt {c : Nat} (h : 0 < c) : (c - 1) / 2 < c := by omega

/-! ## `Upheap` -/

/-- What `Upheap` keeps, `x` at the hole `i`: the order away from the hole;
`x` at most the hole's children; the hole's parent at most its children. -/
structure UpInv (A : List α) (i : Nat) (x : α) : Prop where
  lt : i < A.length
  away : ∀ c, 0 < c → c ≠ i → (c - 1) / 2 ≠ i → Ord2 k A ((c - 1) / 2) c
  kids : ∀ c, 0 < c → (c - 1) / 2 = i → ∀ b, A[c]? = some b → k x ≤ k b
  gp : 0 < i → ∀ c, 0 < c → (c - 1) / 2 = i → Ord2 k A ((i - 1) / 2) c

theorem up_zero (x : α) (A : List α) : up k x A 0 = (A, 0) := by rw [up]

theorem up_succ (x : α) (A : List α) (i : Nat) :
    up k x A (i + 1) = match A[i / 2]? with
      | some y => if k x < k y then up k x (A.set (i + 1) y) (i / 2) else (A, i + 1)
      | none => (A, i + 1) := by rw [up]

/-- Stopping at `i` (its parent's key is at most `x`'s, or `i` is the root):
`x` at `i` makes a heap. -/
theorem heap_of_stop {A : List α} {i : Nat} {x : α} (hu : UpInv k A i x)
    (hstop : 0 < i → ∀ y, A[(i - 1) / 2]? = some y → k y ≤ k x) : Heap k (A.set i x) := by
  intro c hc a b ha hb
  by_cases hci : c = i
  · subst hci
    rw [get_set_ne (by omega)] at ha
    rw [get_set_eq hu.lt] at hb
    cases hb
    exact hstop hc a ha
  · rw [get_set_ne (Ne.symm hci)] at hb
    by_cases hpi : (c - 1) / 2 = i
    · rw [hpi, get_set_eq hu.lt] at ha
      cases ha
      exact hu.kids c hc hpi b hb
    · rw [get_set_ne (Ne.symm hpi)] at ha
      exact hu.away c hc hci hpi a b ha hb

/-- **`Upheap`**: `x` at the index it returns makes a heap, of the same
elements as `x` at the hole; the index is at most the hole. -/
theorem up_spec (x : α) : ∀ (i : Nat) (A : List α), UpInv k A i x →
    Heap k ((up k x A i).1.set (up k x A i).2 x) ∧ (up k x A i).1.set (up k x A i).2 x ~ A.set i x ∧
      (up k x A i).1.length = A.length ∧ (up k x A i).2 ≤ i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
  intro A hu
  cases i with
  | zero =>
    rw [up_zero]
    exact ⟨heap_of_stop k hu (fun h => absurd h (by omega)), List.Perm.refl _, rfl, Nat.le_refl _⟩
  | succ i =>
    have hj : i / 2 < A.length := by have := hu.lt; omega
    obtain ⟨y, hy⟩ : ∃ y, A[i / 2]? = some y := ⟨A[i / 2], List.getElem?_eq_getElem hj⟩
    rw [up_succ, hy]
    simp only
    by_cases hlt : k x < k y
    · rw [if_pos hlt]
      have hne : i + 1 ≠ i / 2 := by omega
      have hu' : UpInv k (A.set (i + 1) y) (i / 2) x := by
        refine ⟨by simpa using hj, ?_, ?_, ?_⟩
        · intro c hc hcj hpj a b ha hb
          have hci : c ≠ i + 1 := fun e => hpj (by subst e; omega)
          rw [get_set_ne (Ne.symm hci)] at hb
          by_cases hpi : (c - 1) / 2 = i + 1
          · rw [hpi, get_set_eq hu.lt] at ha
            cases ha
            exact hu.gp (by omega) c hc hpi y b (by simpa using hy) hb
          · rw [get_set_ne (Ne.symm hpi)] at ha
            exact hu.away c hc hci hpi a b ha hb
        · intro c hc hpj b hb
          by_cases hci : c = i + 1
          · subst hci
            rw [get_set_eq hu.lt] at hb
            cases hb
            exact Nat.le_of_lt hlt
          · rw [get_set_ne (Ne.symm hci)] at hb
            have := hu.away c hc hci (by omega) y b (by rw [hpj]; exact hy) hb
            omega
        · intro hj0 c hc hpj a b ha hb
          have hpp : (i / 2 - 1) / 2 ≠ i + 1 := by omega
          rw [get_set_ne (Ne.symm hpp)] at ha
          have hay : k a ≤ k y := hu.away (i / 2) hj0 (by omega) (by omega) a y ha hy
          by_cases hci : c = i + 1
          · subst hci
            rw [get_set_eq hu.lt] at hb
            cases hb
            exact hay
          · rw [get_set_ne (Ne.symm hci)] at hb
            have := hu.away c hc hci (by omega) y b (by rw [hpj]; exact hy) hb
            omega
      obtain ⟨h1, h2, h3, h4⟩ := ih (i / 2) (by omega) _ hu'
      refine ⟨h1, h2.trans (perm_move hu.lt hy hne), by rw [h3]; simp, by omega⟩
    · rw [if_neg hlt]
      exact ⟨heap_of_stop k hu (fun _ y' hy' => by
        rw [show (i + 1 - 1) / 2 = i / 2 by omega, hy] at hy'
        cases hy'; omega), List.Perm.refl _, rfl, Nat.le_refl _⟩

/-- `Upheap` returns at most the hole it was given. -/
theorem up_le {x : α} : ∀ {i : Nat} {A : List α}, (up k x A i).2 ≤ i
  | 0, A => by simp [up_zero]
  | i + 1, A => by
    rw [up_succ]
    cases A[i / 2]? with
    | none => exact Nat.le_refl _
    | some y =>
      simp only
      split
      · have := up_le (x := x) (i := i / 2) (A := A.set (i + 1) y); omega
      · exact Nat.le_refl _

/-- `Upheap` keeps the array's length. -/
theorem up_length {x : α} : ∀ {i : Nat} {A : List α}, (up k x A i).1.length = A.length
  | 0, A => by simp [up_zero]
  | i + 1, A => by
    rw [up_succ]
    cases A[i / 2]? with
    | none => rfl
    | some y =>
      simp only
      split
      · rw [up_length (x := x) (i := i / 2) (A := A.set (i + 1) y)]; simp
      · rfl

/-- `Upheap` returning the hole it was given changed nothing. -/
theorem up_same {x : α} : ∀ {i : Nat} {A : List α}, (up k x A i).2 = i → (up k x A i).1 = A
  | 0, A, _ => by rw [up_zero]
  | i + 1, A, h => by
    rw [up_succ] at h ⊢
    cases hy : A[i / 2]? with
    | none => rfl
    | some y =>
      rw [hy] at h
      simp only at h ⊢
      by_cases hlt : k x < k y
      · rw [if_pos hlt] at h
        exfalso
        have := up_le k (x := x) (i := i / 2) (A := A.set (i + 1) y)
        omega
      · rw [if_neg hlt]

/-! ## `Downheap` -/

/-- What `Downheap` keeps, `x` at the hole `i`: the order away from the
hole; the hole's parent at most `x` and at most the hole's children. -/
structure DownInv (A : List α) (i : Nat) (x : α) : Prop where
  lt : i < A.length
  away : ∀ c, 0 < c → c ≠ i → (c - 1) / 2 ≠ i → Ord2 k A ((c - 1) / 2) c
  par : 0 < i → ∀ a, A[(i - 1) / 2]? = some a → k a ≤ k x
  gp : 0 < i → ∀ c, 0 < c → (c - 1) / 2 = i → Ord2 k A ((i - 1) / 2) c

/-- The child picked has the least key of `i`'s children. -/
theorem pick_min {A : List α} {i : Nat} (hc : 2 * i + 1 < A.length) {y : α} (hy : A[pick k A i]? = some y) :
    ∀ c, 0 < c → (c - 1) / 2 = i → ∀ b, A[c]? = some b → k y ≤ k b := by
  intro c hc0 hpc b hb
  have hcs : c = 2 * i + 1 ∨ c = 2 * i + 2 := by omega
  have e1 : A[2 * i + 1]? = some A[2 * i + 1] := List.getElem?_eq_getElem hc
  unfold pick at hy
  split at hy
  · rename_i hp
    obtain ⟨h2, hlt⟩ := hp
    have e2 : A[2 * i + 2]? = some A[2 * i + 2] := List.getElem?_eq_getElem h2
    rw [e2] at hy; cases hy
    rw [e1, e2] at hlt
    simp only [kk, Option.map_some, Option.getD_some] at hlt
    rcases hcs with rfl | rfl
    · rw [e1] at hb; cases hb; omega
    · rw [e2] at hb; cases hb; exact Nat.le_refl _
  · rename_i hp
    rw [e1] at hy; cases hy
    rcases hcs with rfl | rfl
    · rw [e1] at hb; cases hb; exact Nat.le_refl _
    · have h2 : 2 * i + 2 < A.length := (List.getElem?_eq_some_iff.mp hb).1
      have e2 : A[2 * i + 2]? = some A[2 * i + 2] := List.getElem?_eq_getElem h2
      rw [e2] at hb; cases hb
      have : ¬ (kk k A[2 * i + 2]? < kk k A[2 * i + 1]?) := fun h => hp ⟨h2, h⟩
      rw [e1, e2] at this
      simp only [kk, Option.map_some, Option.getD_some] at this
      omega

/-- Stopping at `i`: `x` at `i` makes a heap, when `x` is at most `i`'s children. -/
theorem heap_of_dstop {A : List α} {i : Nat} {x : α} (hd : DownInv k A i x)
    (hkids : ∀ c, 0 < c → (c - 1) / 2 = i → ∀ b, A[c]? = some b → k x ≤ k b) : Heap k (A.set i x) := by
  intro c hc a b ha hb
  by_cases hci : c = i
  · subst hci
    rw [get_set_ne (by omega)] at ha
    rw [get_set_eq hd.lt] at hb
    cases hb
    exact hd.par hc a ha
  · rw [get_set_ne (Ne.symm hci)] at hb
    by_cases hpi : (c - 1) / 2 = i
    · rw [hpi, get_set_eq hd.lt] at ha
      cases ha
      exact hkids c hc hpi b hb
    · rw [get_set_ne (Ne.symm hpi)] at ha
      exact hd.away c hc hci hpi a b ha hb

theorem down_eq (x : α) (A : List α) (i : Nat) :
    down k x A i = if 2 * i + 1 < A.length then
      (match A[pick k A i]? with
      | some y => if k y < k x then down k x (A.set i y) (pick k A i) else (A, i)
      | none => (A, i))
    else (A, i) := by
  rw [down]; simp only [dite_eq_ite]

/-- **`Downheap`**: `x` at the index it returns makes a heap, of the same
elements as `x` at the hole; the index is at least the hole. -/
theorem down_spec (x : α) : ∀ (n i : Nat) (A : List α), A.length - i = n → DownInv k A i x →
    Heap k ((down k x A i).1.set (down k x A i).2 x) ∧ (down k x A i).1.set (down k x A i).2 x ~ A.set i x ∧
      (down k x A i).1.length = A.length ∧ i ≤ (down k x A i).2 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro i A hn hd
  rw [down_eq]
  by_cases hc : 2 * i + 1 < A.length
  · rw [if_pos hc]
    have hpl : pick k A i < A.length := by
      have := pick_le k A i
      unfold pick at this ⊢
      split
      · rename_i h; exact h.1
      · exact hc
    obtain ⟨y, hy⟩ : ∃ y, A[pick k A i]? = some y := ⟨_, List.getElem?_eq_getElem hpl⟩
    rw [hy]
    simp only
    have hmin := pick_min k hc hy
    have hpp : (pick k A i - 1) / 2 = i := by have := pick_ge k A i; have := pick_le k A i; omega
    by_cases hlt : k y < k x
    · rw [if_pos hlt]
      have hne : i ≠ pick k A i := by have := pick_ge k A i; omega
      have hd' : DownInv k (A.set i y) (pick k A i) x := by
        refine ⟨by simpa using hpl, ?_, ?_, ?_⟩
        · intro c hc0 hcc hpc a b ha hb
          by_cases hci : c = i
          · rw [hci, get_set_eq hd.lt] at hb; cases hb
            rw [hci] at ha hc0
            rw [get_set_ne (by omega)] at ha
            exact hd.gp hc0 (pick k A i) (by have := pick_ge k A i; omega) hpp a y ha hy
          · rw [get_set_ne (Ne.symm hci)] at hb
            by_cases hpi : (c - 1) / 2 = i
            · rw [hpi, get_set_eq hd.lt] at ha; cases ha
              exact hmin c hc0 hpi b hb
            · rw [get_set_ne (Ne.symm hpi)] at ha
              exact hd.away c hc0 hci hpi a b ha hb
        · intro _ a ha
          rw [hpp, get_set_eq hd.lt] at ha; cases ha
          exact Nat.le_of_lt hlt
        · intro _ c hc0 hpc a b ha hb
          rw [hpp, get_set_eq hd.lt] at ha; cases ha
          have hci : c ≠ i := by have := pick_ge k A i; omega
          rw [get_set_ne (Ne.symm hci)] at hb
          exact hd.away c hc0 hci (by omega) y b (by rw [hpc]; exact hy) hb
      obtain ⟨h1, h2, h3, h4⟩ := ih (A.length - pick k A i) (by have := pick_ge k A i; omega)
        (pick k A i) (A.set i y) (by simp) hd'
      refine ⟨h1, h2.trans (perm_move hd.lt hy hne), by rw [h3]; simp, by omega⟩
    · rw [if_neg hlt]
      exact ⟨heap_of_dstop k hd (fun c hc0 hpc b hb => by have := hmin c hc0 hpc b hb; omega),
        List.Perm.refl _, rfl, Nat.le_refl _⟩
  · rw [if_neg hc]
    refine ⟨heap_of_dstop k hd (fun c hc0 hpc b hb => ?_), List.Perm.refl _, rfl, Nat.le_refl _⟩
    have := (List.getElem?_eq_some_iff.mp hb).1
    dsimp only at this
    omega

/-- `Downheap` keeps the array's length. -/
theorem down_length (x : α) : ∀ (n i : Nat) (A : List α), A.length - i = n → (down k x A i).1.length = A.length := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro i A hn
  rw [down_eq]
  split
  · cases A[pick k A i]? with
    | none => rfl
    | some y =>
      simp only
      split
      · rw [ih (A.length - pick k A i) (by have := pick_ge k A i; omega) _ _ (by simp)]; simp
      · rfl
  · rfl

/-- `Downheap` returns a position of the array. -/
theorem down_lt (x : α) : ∀ (n i : Nat) (A : List α), A.length - i = n → i < A.length → (down k x A i).2 < A.length := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro i A hn hi
  rw [down_eq]
  split
  · rename_i hc
    have hpl : pick k A i < A.length := by
      unfold pick; split
      · rename_i h; exact h.1
      · exact hc
    cases A[pick k A i]? with
    | none => exact hi
    | some y =>
      simp only
      split
      · have := ih (A.length - pick k A i) (by have := pick_ge k A i; omega) (pick k A i) (A.set i y) (by simp) (by simpa using hpl)
        simpa using this
      · exact hi
  · exact hi

/-! ## The two uses -/

/-- **`Insert`**: `Upheap` from one past the end of a heap; `x` at the index
it returns makes a heap of `x` and the heap's elements. -/
theorem insert_heap {H : List α} (hh : Heap k H) (x : α) :
    Heap k ((up k x (H ++ [x]) H.length).1.set (up k x (H ++ [x]) H.length).2 x) ∧
      (up k x (H ++ [x]) H.length).1.set (up k x (H ++ [x]) H.length).2 x ~ x :: H ∧
      (up k x (H ++ [x]) H.length).1.length = H.length + 1 ∧ (up k x (H ++ [x]) H.length).2 ≤ H.length := by
  have hu : UpInv k (H ++ [x]) H.length x := by
    refine ⟨by simp, ?_, ?_, ?_⟩
    · intro c hc hci _ a b ha hb
      have hcl : c < H.length + 1 := by have := (List.getElem?_eq_some_iff.mp hb).1; simpa using this
      have hcl' : c < H.length := by omega
      rw [List.getElem?_append_left hcl'] at hb
      rw [List.getElem?_append_left (by omega)] at ha
      exact hh c hc a b ha hb
    · intro c hc hpc b hb
      have := (List.getElem?_eq_some_iff.mp hb).1; simp at this; omega
    · intro _ c hc hpc a b _ hb
      have := (List.getElem?_eq_some_iff.mp hb).1; simp at this; omega
  obtain ⟨h1, h2, h3, h4⟩ := up_spec k x _ _ hu
  have hset : (H ++ [x]).set H.length x = H ++ [x] := by
    rw [List.set_append_right _ _ (by omega)]; simp
  refine ⟨h1, ?_, by rw [h3]; simp, h4⟩
  rw [hset] at h2
  exact h2.trans (List.perm_append_singleton x H)

/-- A prefix of a heap is a heap. -/
theorem heap_take {H : List α} (hh : Heap k H) (n : Nat) : Heap k (H.take n) := by
  intro c hc a b ha hb
  rw [List.getElem?_take] at ha hb
  split at hb
  · split at ha
    · exact hh c hc a b ha hb
    · omega
  · cases hb

/-- Taking out position `old`: the last element in its place. -/
theorem perm_last_into {H : List α} {old : Nat} (hold : old + 1 < H.length) :
    (H.take (H.length - 1)).set old H[H.length - 1] ~ H.eraseIdx old := by
  have hH : H = H.take (H.length - 1) ++ [H[H.length - 1]] := by
    conv => lhs; rw [← List.take_append_drop (H.length - 1) H]
    congr 1
    rw [List.drop_eq_getElem_cons (by omega)]
    simp [show H.length - 1 + 1 = H.length by omega]
  generalize hA : H.take (H.length - 1) = A
  generalize he : H[H.length - 1] = e
  rw [hA, he] at hH
  have hlA : old < A.length := by rw [← hA]; simp; omega
  conv => rhs; rw [hH]
  rw [List.eraseIdx_append_of_lt_length hlA, List.set_eq_take_append_cons_drop, if_pos hlA,
    List.eraseIdx_eq_take_drop_succ]
  exact List.perm_middle.trans (List.perm_append_singleton _ _).symm

/-- **`Remove`** of position `old`, not the last, from a heap: the last
element into its place, `Upheap`, and `Downheap` if that did not move it.
The result is a heap of the other elements. -/
theorem remove_heap {H : List α} (hh : Heap k H) {old : Nat} (hold : old + 1 < H.length) :
    let A := H.take (H.length - 1)
    let e := H[H.length - 1]
    let r := up k e A old
    let F := if r.2 = old then (down k e A old).1.set (down k e A old).2 e else r.1.set r.2 e
    Heap k F ∧ F ~ H.eraseIdx old ∧ F.length = H.length - 1 := by
  intro A e r F
  have hlA : A.length = H.length - 1 := by simp [A]
  have hAget : ∀ c, c < H.length - 1 → A[c]? = H[c]? := fun c hc => by
    simp [A, hc]
  have hAord : ∀ p c, p < c → Ord2 k H p c → Ord2 k A p c := fun p c hpc h a b ha hb => by
    have hcl : c < H.length - 1 := by have := (List.getElem?_eq_some_iff.mp hb).1; omega
    rw [hAget c hcl] at hb; rw [hAget p (by omega)] at ha
    exact h a b ha hb
  have hHold : H[old]? = some H[old] := List.getElem?_eq_getElem (by omega)
  -- the hole's parent is at most its children, through the removed element
  have hgp : 0 < old → ∀ c, 0 < c → (c - 1) / 2 = old → Ord2 k A ((old - 1) / 2) c := by
    intro h0 c hc hpc a b ha hb
    have hcl : c < H.length - 1 := by have := (List.getElem?_eq_some_iff.mp hb).1; omega
    rw [hAget c hcl] at hb; rw [hAget _ (by omega)] at ha
    have h1 := hh old h0 a H[old] ha hHold
    have h2 := hh c hc H[old] b (by rw [hpc]; exact hHold) hb
    omega
  have hperm : A.set old e ~ H.eraseIdx old := perm_last_into hold
  have heH : H[H.length - 1]? = some e := List.getElem?_eq_getElem (by omega)
  by_cases hmv : 0 < old ∧ ∃ y, A[(old - 1) / 2]? = some y ∧ k e < k y
  · -- `Upheap` moves it
    obtain ⟨h0, y, hy, hlt⟩ := hmv
    have hu : UpInv k A old e := by
      refine ⟨by omega, fun c hc _ _ => hAord _ c (by omega) (hh c hc), ?_, hgp⟩
      intro c hc hpc b hb
      have := hgp h0 c hc hpc y b hy hb
      omega
    obtain ⟨h1, h2, h3, h4⟩ := up_spec k e old A hu
    have hr2 : r.2 ≠ old := by
      show (up k e A old).2 ≠ old
      obtain ⟨i, rfl⟩ : ∃ i, old = i + 1 := ⟨old - 1, by omega⟩
      rw [up_succ]
      rw [show (i + 1 - 1) / 2 = i / 2 by omega] at hy
      rw [hy]; simp only [if_pos hlt]
      have := up_le k (x := e) (i := i / 2) (A := A.set (i + 1) y)
      omega
    simp only [F, if_neg hr2]
    exact ⟨h1, h2.trans hperm, by rw [List.length_set, h3]; omega⟩
  · -- it stays: `Downheap`
    have hr : r.2 = old := by
      show (up k e A old).2 = old
      cases old with
      | zero => rw [up_zero]
      | succ i =>
        rw [up_succ]
        cases hy : A[i / 2]? with
        | none => rfl
        | some y =>
          simp only
          rw [if_neg (fun hlt => hmv ⟨by omega, y, by rw [show (i + 1 - 1) / 2 = i / 2 by omega]; exact hy, hlt⟩)]
    have hd : DownInv k A old e := by
      refine ⟨by omega, fun c hc _ _ => hAord _ c (by omega) (hh c hc), ?_, hgp⟩
      intro h0 a ha
      exact Nat.le_of_not_lt (fun hlt => hmv ⟨h0, a, ha, hlt⟩)
    obtain ⟨h1, h2, h3, h4⟩ := down_spec k e _ old A rfl hd
    simp only [F, if_pos hr]
    exact ⟨h1, h2.trans hperm, by rw [List.length_set, h3]; omega⟩

/-- The heap order reads only the elements' keys. -/
theorem heap_congr {k' : α → Nat} {A : List α} (hh : Heap k A) (hk : ∀ a ∈ A, k' a = k a) : Heap k' A := by
  intro c hc a b ha hb
  rw [hk a (List.mem_of_getElem? ha), hk b (List.mem_of_getElem? hb)]
  exact hh c hc a b ha hb

/-- `Upheap` reads only the keys of `x` and the array's elements. -/
theorem up_congr {k' : α → Nat} {x : α} : ∀ {i : Nat} {A : List α}, (∀ a, (a = x ∨ a ∈ A) → k' a = k a) →
    up k' x A i = up k x A i
  | 0, A, _ => by rw [up_zero, up_zero]
  | i + 1, A, h => by
    rw [up_succ, up_succ]
    cases hy : A[i / 2]? with
    | none => rfl
    | some y =>
      simp only
      have hyA : y ∈ A := List.mem_of_getElem? hy
      rw [h x (Or.inl rfl), h y (Or.inr hyA)]
      split
      · exact up_congr (fun a ha => h a (by
          rcases ha with rfl | ha
          · exact Or.inl rfl
          · rcases List.mem_or_eq_of_mem_set ha with ha | rfl
            · exact Or.inr ha
            · exact Or.inr hyA))
      · rfl

/-- `Downheap` reads only the keys of `x` and the array's elements. -/
theorem down_congr {k' : α → Nat} {x : α} : ∀ (n i : Nat) (A : List α), A.length - i = n →
    (∀ a, (a = x ∨ a ∈ A) → k' a = k a) → down k' x A i = down k x A i := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro i A hn h
  have hpk : pick k' A i = pick k A i := by
    unfold pick kk
    have e1 : (A[2 * i + 2]?.map k') = (A[2 * i + 2]?.map k) := by
      cases e : A[2 * i + 2]? with
      | none => rfl
      | some a => simp [h a (Or.inr (List.mem_of_getElem? e))]
    have e2 : (A[2 * i + 1]?.map k') = (A[2 * i + 1]?.map k) := by
      cases e : A[2 * i + 1]? with
      | none => rfl
      | some a => simp [h a (Or.inr (List.mem_of_getElem? e))]
    rw [e1, e2]
  rw [down_eq, down_eq, hpk]
  split
  · cases hy : A[pick k A i]? with
    | none => rfl
    | some y =>
      simp only
      have hyA : y ∈ A := List.mem_of_getElem? hy
      rw [h x (Or.inl rfl), h y (Or.inr hyA)]
      split
      · rename_i hc _
        exact ih (A.length - pick k A i) (by have := pick_ge k A i; omega) _ _ (by simp)
          (fun a ha => h a (by
            rcases ha with rfl | ha
            · exact Or.inl rfl
            · rcases List.mem_or_eq_of_mem_set ha with ha | rfl
              · exact Or.inr ha
              · exact Or.inr hyA))
      · rfl
  · rfl

/-! ## The least key -/

/-- In a heap, the first element's key is at most every element's. -/
theorem heap_min {A : List α} (hh : Heap k A) {a : α} (ha : A[0]? = some a) : ∀ b ∈ A, k a ≤ k b := by
  have key : ∀ (c : Nat) b, A[c]? = some b → k a ≤ k b := by
    intro c
    induction c using Nat.strongRecOn with
    | ind c ih =>
    intro b hb
    cases c with
    | zero => rw [ha] at hb; cases hb; exact Nat.le_refl _
    | succ c =>
      have hpl : (c + 1 - 1) / 2 < A.length := by have := (List.getElem?_eq_some_iff.mp hb).1; omega
      have hp : A[(c + 1 - 1) / 2]? = some A[(c + 1 - 1) / 2] := List.getElem?_eq_getElem hpl
      have h1 := ih _ (by omega) _ hp
      have h2 := hh (c + 1) (by omega) _ b hp hb
      omega
  intro b hb
  obtain ⟨c, hc, e⟩ := List.getElem_of_mem hb
  exact key c b (by rw [List.getElem?_eq_getElem hc, e])

end Amcc.Gen.BheapModel
