/-!
# The insertion sort, on lists (card `t5c`)

What a sort function of a `Ptrary` (`Amcc/Gen/Sort.lean`) does to the array,
as a function on lists with a key `κ`:

* `swapAt l j`: elements `j` and `j + 1` exchanged.
* `sift l j`: the element at `j` moved down by adjacent exchanges while its
  key is below the one before it — one pass of the inner loop.
* `isortN l n`: `sift` at `0`, `1`, …, `n - 1` — the outer loop.
  `sortL l = isortN l l.length`.

The laws: `sortL l` is a permutation of `l` (`sortL_perm`) and is sorted by
the key (`sortL_sorted`: `Sorted κ`, every element's key at most every later
one's). The C functions are proved to compute these exactly
(`Amcc/Gen/SortProof.lean`).
-/

namespace Amcc.Gen.Sort

variable {α : Type} (κ : α → Nat)

/-- Elements `j` and `j + 1` exchanged (nothing past the end). -/
def swapAt : List α → Nat → List α
  | a :: b :: l, 0 => b :: a :: l
  | a :: l, j + 1 => a :: swapAt l j
  | l, _ => l

/-- The element at `j` moved down while its key is below the one before. -/
def sift : List α → Nat → List α
  | l, 0 => l
  | l, j + 1 =>
    match l[j]?, l[j + 1]? with
    | some y, some x => if κ x < κ y then sift (swapAt l j) j else l
    | _, _ => l

/-- The first `n` steps of the insertion sort. -/
def isortN (l : List α) : Nat → List α
  | 0 => l
  | n + 1 => sift κ (isortN l n) n

/-- **The insertion sort.** -/
def sortL (l : List α) : List α := isortN κ l l.length

/-- Sorted by the key: every element's key at most every later one's. -/
def Sorted (l : List α) : Prop := l.Pairwise (fun a b => κ a ≤ κ b)

instance (l : List α) : Decidable (Sorted κ l) := by unfold Sorted; infer_instance

/-! ## Permutation -/

theorem swapAt_perm : ∀ (l : List α) (j : Nat), (swapAt l j).Perm l
  | a :: b :: l, 0 => List.Perm.swap a b l
  | a :: l, j + 1 => by
    cases l with
    | nil => cases j <;> exact List.Perm.refl _
    | cons b l => exact (swapAt_perm (b :: l) j).cons a
  | [], _ => List.Perm.refl _
  | [_], 0 => List.Perm.refl _

theorem swapAt_length (l : List α) (j : Nat) : (swapAt l j).length = l.length :=
  (swapAt_perm l j).length_eq

theorem sift_perm : ∀ (l : List α) (j : Nat), (sift κ l j).Perm l
  | l, 0 => List.Perm.refl _
  | l, j + 1 => by
    simp only [sift]
    split
    · split
      · exact (sift_perm _ j).trans (swapAt_perm l j)
      · exact List.Perm.refl _
    · exact List.Perm.refl _

theorem isortN_perm (l : List α) : ∀ n, (isortN κ l n).Perm l
  | 0 => List.Perm.refl _
  | n + 1 => (sift_perm κ _ n).trans (isortN_perm l n)

/-- **The sort permutes.** -/
theorem sortL_perm (l : List α) : (sortL κ l).Perm l := isortN_perm κ l _

theorem isortN_length (l : List α) (n : Nat) : (isortN κ l n).length = l.length :=
  (isortN_perm κ l n).length_eq

/-! ## Order -/

theorem swapAt_mid : ∀ (A : List α) (y x : α) (R : List α),
    swapAt (A ++ y :: x :: R) A.length = A ++ x :: y :: R
  | [], _, _, _ => rfl
  | a :: A, y, x, R => by
    simp only [List.cons_append, List.length_cons, swapAt]
    rw [swapAt_mid A y x R]

theorem sorted_cons {a : α} {l : List α} : Sorted κ (a :: l) ↔ (∀ b ∈ l, κ a ≤ κ b) ∧ Sorted κ l :=
  List.pairwise_cons

theorem sorted_append {A B : List α} :
    Sorted κ (A ++ B) ↔ Sorted κ A ∧ Sorted κ B ∧ ∀ a ∈ A, ∀ b ∈ B, κ a ≤ κ b :=
  List.pairwise_append

/-- **One pass**: an element `x` after a sorted `A`, before a sorted `B`
whose keys are all above `x`'s and all at least `A`'s, ends in place. -/
theorem sift_mid (j : Nat) : ∀ (A : List α) (x : α) (B R : List α), A.length = j → Sorted κ A → Sorted κ B →
    (∀ b ∈ B, κ x < κ b) → (∀ a ∈ A, ∀ b ∈ B, κ a ≤ κ b) →
    ∃ C, sift κ (A ++ x :: B ++ R) j = C ++ R ∧ Sorted κ C ∧ C.length = j + 1 + B.length := by
  induction j with
  | zero =>
    intro A x B R hA _ hB hxB _
    have : A = [] := List.eq_nil_of_length_eq_zero hA
    subst this
    exact ⟨x :: B, by simp [sift], (sorted_cons κ).mpr ⟨fun b hb => Nat.le_of_lt (hxB b hb), hB⟩, by simp; omega⟩
  | succ j ih =>
    intro A x B R hA hsA hB hxB hAB
    obtain ⟨A', y, rfl⟩ : ∃ A' y, A = A' ++ [y] := by
      rcases List.eq_nil_or_concat A with h | ⟨A', y, h⟩
      · subst h; simp at hA
      · exact ⟨A', y, by simpa using h⟩
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hA
    subst hA
    have hsA' := (sorted_append κ).mp hsA
    have hy : ∀ a ∈ A', κ a ≤ κ y := fun a ha => hsA'.2.2 a ha y (by simp)
    have hyB : ∀ b ∈ B, κ y ≤ κ b := fun b hb => hAB y (by simp) b hb
    have hl : A' ++ [y] ++ x :: B ++ R = A' ++ y :: x :: (B ++ R) := by simp
    have h1 : (A' ++ y :: x :: (B ++ R))[A'.length]? = some y := by simp
    have h2 : (A' ++ y :: x :: (B ++ R))[A'.length + 1]? = some x := by
      rw [List.getElem?_append_right (by omega)]; simp
    rw [hl]
    simp only [sift, h1, h2]
    by_cases hxy : κ x < κ y
    · rw [if_pos hxy, swapAt_mid]
      obtain ⟨C, hC, hsC, hlC⟩ := ih A' x (y :: B) R rfl hsA'.1
        ((sorted_cons κ).mpr ⟨hyB, hB⟩)
        (fun b hb => by
          rcases List.mem_cons.mp hb with rfl | hb
          · exact hxy
          · exact hxB b hb)
        (fun a ha b hb => by
          rcases List.mem_cons.mp hb with rfl | hb
          · exact hy a ha
          · exact hAB a (by simp [ha]) b hb)
      refine ⟨C, by simpa using hC, hsC, by simp at hlC ⊢; omega⟩
    · rw [if_neg hxy]
      refine ⟨A' ++ [y] ++ x :: B, by simp, ?_, by simp; omega⟩
      refine (sorted_append κ).mpr ⟨hsA, (sorted_cons κ).mpr ⟨fun b hb => Nat.le_of_lt (hxB b hb), hB⟩, ?_⟩
      intro a ha b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · rcases List.mem_append.mp ha with ha | ha
        · exact Nat.le_trans (hy a ha) (by omega)
        · simp at ha; subst ha; omega
      · exact hAB a ha b hb

/-- After `n` steps the first `n` elements are sorted and the rest untouched. -/
theorem isortN_prefix (l : List α) : ∀ n, n ≤ l.length →
    ∃ C, isortN κ l n = C ++ l.drop n ∧ Sorted κ C ∧ C.length = n
  | 0, _ => ⟨[], by simp [isortN], List.Pairwise.nil, rfl⟩
  | n + 1, hn => by
    obtain ⟨C, hC, hsC, hlC⟩ := isortN_prefix l n (by omega)
    have hd : l.drop n = l[n] :: l.drop (n + 1) := by
      rw [List.drop_eq_getElem_cons (by omega)]
    obtain ⟨C', hC', hsC', hlC'⟩ := sift_mid κ n C l[n] [] (l.drop (n + 1)) hlC hsC List.Pairwise.nil
      (by simp) (by simp)
    refine ⟨C', ?_, hsC', by simpa using hlC'⟩
    show sift κ (isortN κ l n) n = _
    rw [hC, hd]; simpa using hC'

/-- **The sort sorts.** -/
theorem sortL_sorted (l : List α) : Sorted κ (sortL κ l) := by
  obtain ⟨C, hC, hsC, -⟩ := isortN_prefix κ l l.length (Nat.le_refl _)
  unfold sortL; rw [hC]; simpa using hsC

end Amcc.Gen.Sort
