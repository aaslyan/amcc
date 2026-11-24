import Amcc.Gen.Llist

/-!
# `amcc.winmm`: sliding-window minimum or maximum over two `Llist`s (card `winmm`)

An `amcc.winmm` record pairs a window list `c` (rows in arrival order) with a
monotonic auxiliary list `mc` over the same owner and element ctype, keyed by
an integer field `valfld` of type `vt`, with `isMax = true` for sliding-window
maximum or `false` for sliding-window minimum.

Emitted functions (named on the window field `c`):

* `Push(parent?, row)`: appends `row` to the window `c`, removes from the tail
  of `mc` every row dominated by `row` (`≤` for max, `≥` for min), and appends
  `row` to `mc`.
* `Pop(parent?) -> E *`: removes and returns the head of the window `c` (or
  `NULL` if empty), removing it from the head of `mc` if it sits there.
* `Best(parent?) -> E *`: returns the head of `mc` (or `NULL` if empty), which
  is the latest maximum (or minimum) in the window.

Here: the CSubset definitions, the pure monotonic-queue model `mono`, and the
algebraic laws (`mono_append`, `mono_tail`, `best_max`, `best_min`,
`best_none_iff`). The call specifications live in `Amcc/Gen/WinmmProof.lean`.
-/

namespace Amcc.Gen.Winmm

open CSubset Amcc.Gen

/-- Resolved configuration for an `amcc.winmm` record. -/
structure Cfg where
  /-- Window `Llist` field context (arrival order). -/
  c : FieldCtx
  /-- Auxiliary monotonic `Llist` field context (same owner and element). -/
  mc : FieldCtx
  /-- Mangled scalar integer value field on the element. -/
  valfld : Ident
  /-- Scalar type of `valfld` (`u8`, `u32`, or `u64`). -/
  vt : ScalarTy
  /-- `true` for window maximum (`op:max`), `false` for window minimum (`op:min`). -/
  isMax : Bool
  deriving DecidableEq, Repr

/-! ## Generated CSubset functions -/

/-- Whether tail element `_t` is dominated by the incoming `row` (and thus popped). -/
def domExpr (valfld : Ident) (isMax : Bool) : Expr :=
  if isMax then le (rf "_t" valfld) (rf "row" valfld)
  else le (rf "row" valfld) (rf "_t" valfld)

/-- `Push`: append to window `c`, pop dominated tail elements of `mc`, append to `mc`. -/
def pushDef (cfg : Cfg) : FunDef :=
  cfg.c.fnP "Push" [("row", cfg.c.eT)] none
    [u32L "_k", u32L "_i", ptrL "_t" cfg.c.elem]
    [ call (cfg.c.fn "Insert") (cfg.c.args ++ [rv "row"])
    , set (lv "_k") (cfg.mc.rpf "n")
    , callTo "_t" (cfg.mc.fn "Last") cfg.mc.args
    , loopW "_i" (.var "_k") (land (notNull "_t" cfg.c.elem) (domExpr cfg.valfld cfg.isMax))
        [ call (cfg.mc.fn "Remove") (cfg.mc.args ++ [rv "_t"])
        , callTo "_t" (cfg.mc.fn "Last") cfg.mc.args ]
    , call (cfg.mc.fn "Insert") (cfg.mc.args ++ [rv "row"]) ]

/-- `Pop`: remove and return the head of `c`, popping the head of `mc` if it matches. -/
def popDef (cfg : Cfg) : FunDef :=
  cfg.c.fnP "Pop" [] (some cfg.c.eT) [ptrL "_r" cfg.c.elem, ptrL "_h" cfg.c.elem]
    [ callTo "_r" (cfg.c.fn "First") cfg.c.args
    , when (notNull "_r" cfg.c.elem)
        [ callTo "_h" (cfg.mc.fn "First") cfg.mc.args
        , when (eq (rv "_h") (rv "_r")) [call (cfg.mc.fn "RemoveFirst") cfg.mc.args]
        , call (cfg.c.fn "RemoveFirst") cfg.c.args ]
    , ret (rv "_r") ]

/-- `Best`: return the head of `mc` (`NULL` if empty). -/
def bestDef (cfg : Cfg) : FunDef :=
  cfg.c.fnP "Best" [] (some cfg.c.eT) [ptrL "_r" cfg.c.elem]
    [ callTo "_r" (cfg.mc.fn "First") cfg.mc.args
    , ret (rv "_r") ]

/-- All three functions emitted for an `amcc.winmm` record. -/
def funs (cfg : Cfg) : List FunDef :=
  [pushDef cfg, popDef cfg, bestDef cfg]

/-! ## Abstract model and algebraic laws -/

/-- Strict beat relation: `a` beats `b` (`val b < val a` for max, `val a < val b` for min). -/
def beats (isMax : Bool) (val : α → Nat) (a b : α) : Bool :=
  if isMax then decide (val b < val a) else decide (val a < val b)

/-- Weak dominance: `b` dominates `a` iff `a` does not strictly beat `b`
(`val a ≤ val b` for max, `val b ≤ val a` for min). -/
def dom (isMax : Bool) (val : α → Nat) (a b : α) : Bool :=
  !beats isMax val a b

theorem beats_iff (isMax : Bool) (val : α → Nat) (a b : α) :
    beats isMax val a b = true ↔ (if isMax then val b < val a else val a < val b) := by
  unfold beats; cases isMax <;> simp

theorem dom_iff (isMax : Bool) (val : α → Nat) (a b : α) :
    dom isMax val a b = true ↔ (if isMax then val a ≤ val b else val b ≤ val a) := by
  unfold dom beats; cases isMax <;> simp [Nat.not_lt]

/-- **The monotonic queue**: the subsequence of `qs` of elements that strictly beat
every later element in `qs`. -/
def mono (isMax : Bool) (val : α → Nat) : List α → List α
  | [] => []
  | r :: rest =>
    if rest.all (fun s => beats isMax val r s) then r :: mono isMax val rest
    else mono isMax val rest

theorem mono_sublist (isMax : Bool) (val : α → Nat) (qs : List α) :
    (mono isMax val qs).Sublist qs := by
  induction qs with
  | nil => exact List.Sublist.slnil
  | cons r rest ih =>
    simp only [mono]
    split
    · exact List.Sublist.cons₂ r ih
    · exact List.Sublist.cons r ih

theorem mono_mem {isMax : Bool} {val : α → Nat} {qs : List α} {r : α}
    (h : r ∈ mono isMax val qs) : r ∈ qs :=
  (mono_sublist isMax val qs).subset h

/-- Every pair of adjacent elements in `mono` satisfies `beats`, hence `mono` is strictly
ordered by `beats`. -/
def StrictlyOrdered (isMax : Bool) (val : α → Nat) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => beats isMax val a b = true ∧ StrictlyOrdered isMax val (b :: rest)

theorem mono_strictlyOrdered (isMax : Bool) (val : α → Nat) (qs : List α) :
    StrictlyOrdered isMax val (mono isMax val qs) := by
  induction qs with
  | nil => trivial
  | cons r rest ih =>
    simp only [mono]
    split
    · next hall =>
      cases hm : mono isMax val rest with
      | nil => trivial
      | cons b bs =>
        refine ⟨?_, hm ▸ ih⟩
        have hb : b ∈ rest := mono_mem (hm ▸ List.mem_cons_self)
        exact (List.all_eq_true.mp hall) b hb
    · exact ih

theorem strictlyOrdered_head_beats {isMax : Bool} {val : α → Nat} {a : α} {xs : List α}
    (h : StrictlyOrdered isMax val (a :: xs)) : ∀ x ∈ xs, beats isMax val a x = true := by
  induction xs generalizing a with
  | nil => intro x hx; cases hx
  | cons b rest ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact h.1
    · have h1 := h.1
      have h2 := ih h.2 x hmem
      rw [beats_iff] at h1 h2 ⊢
      cases isMax <;> simp_all <;> omega

/-- **`mono_append`**: appending `q` filters `mono qs` to elements that strictly beat `q`,
and appends `q`. -/
theorem mono_append (isMax : Bool) (val : α → Nat) (qs : List α) (q : α) :
    mono isMax val (qs ++ [q]) = (mono isMax val qs).filter (fun r => beats isMax val r q) ++ [q] := by
  induction qs with
  | nil => simp [mono]
  | cons r rest ih =>
    simp only [List.cons_append, mono, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
    by_cases hrest : rest.all (fun s => beats isMax val r s) = true
    · by_cases hq : beats isMax val r q = true <;> simp [hrest, hq, ih]
    · have hf : rest.all (fun s => beats isMax val r s) = false := Bool.eq_false_iff.mpr hrest
      simp [hf, ih]

/-- For a `StrictlyOrdered` list, `filter (beats · q)` drops a suffix: it equals
`takeWhile (beats · q)`. -/
theorem filter_eq_takeWhile_of_strictlyOrdered {isMax : Bool} {val : α → Nat} {ms : List α}
    (h : StrictlyOrdered isMax val ms) (q : α) :
    ms.filter (fun r => beats isMax val r q) = ms.takeWhile (fun r => beats isMax val r q) := by
  induction ms with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.filter_cons, List.takeWhile_cons]
    by_cases ha : beats isMax val a q = true
    · simp only [ha, ↓reduceIte]
      congr 1
      cases rest with
      | nil => rfl
      | cons _ _ => exact ih h.2
    · have haf : beats isMax val a q = false := Bool.eq_false_iff.mpr ha
      simp only [haf, Bool.false_eq_true, ↓reduceIte]
      have hnone : ∀ x ∈ rest, beats isMax val x q = false := fun x hx => by
        have hab := strictlyOrdered_head_beats h x hx
        rw [beats_iff] at hab
        have ha' : ¬ (if isMax then val q < val a else val a < val q) := fun hc =>
          ha ((beats_iff isMax val a q).mpr hc)
        by_cases hxq : beats isMax val x q = true
        · rw [beats_iff] at hxq
          cases isMax <;> simp_all <;> omega
        · exact Bool.eq_false_iff.mpr hxq
      clear ih h ha haf
      induction rest with
      | nil => rfl
      | cons b bs ih2 =>
        simp only [List.filter_cons, hnone b List.mem_cons_self]
        exact ih2 (fun x hx => hnone x (List.mem_cons_of_mem _ hx))

private theorem mem_takeWhile_true {p : α → Bool} : ∀ {xs : List α} {x : α}, x ∈ xs.takeWhile p → p x = true
  | [], _, h => by cases h
  | a :: rest, x, h => by
    simp only [List.takeWhile_cons] at h
    split at h
    · next ha =>
      rcases List.mem_cons.mp h with rfl | hm
      · exact ha
      · exact mem_takeWhile_true hm
    · cases h

/-- The elements dropped from `mono qs` when appending `q` form a suffix whose elements are
all dominated by `q`. -/
theorem mono_append_suffix (isMax : Bool) (val : α → Nat) (qs : List α) (q : α) :
    ∃ pref suff, mono isMax val qs = pref ++ suff ∧
      mono isMax val (qs ++ [q]) = pref ++ [q] ∧
      (∀ x ∈ suff, dom isMax val x q = true) ∧
      (∀ x ∈ pref, beats isMax val x q = true) := by
  let p := fun r => beats isMax val r q
  refine ⟨(mono isMax val qs).takeWhile p, (mono isMax val qs).dropWhile p,
    (List.takeWhile_append_dropWhile).symm, ?_, ?_, ?_⟩
  · rw [mono_append, filter_eq_takeWhile_of_strictlyOrdered (mono_strictlyOrdered isMax val qs) q]
  · intro x hx
    have hso := mono_strictlyOrdered isMax val qs
    have hnot : ∀ xs : List α, StrictlyOrdered isMax val xs →
        ∀ y ∈ xs.dropWhile p, dom isMax val y q = true := by
      intro xs
      induction xs with
      | nil => intro _ y hy; cases hy
      | cons a rest ih =>
        intro hs y hy
        simp only [List.dropWhile_cons] at hy
        by_cases ha : p a = true
        · rw [ha] at hy
          cases rest with
          | nil => cases hy
          | cons _ _ => exact ih hs.2 y hy
        · have haf : p a = false := Bool.eq_false_iff.mpr ha
          rw [haf] at hy
          rcases List.mem_cons.mp hy with rfl | hmem
          · simp only [dom, p] at haf ⊢; simp [haf]
          · have hab := strictlyOrdered_head_beats hs y hmem
            rw [beats_iff] at hab
            have ha' : ¬ (if isMax then val q < val a else val a < val q) := fun hc =>
              ha ((beats_iff isMax val a q).mpr hc)
            rw [dom_iff]
            cases isMax <;> simp_all <;> omega
    exact hnot (mono isMax val qs) hso x hx
  · intro x hx
    exact mem_takeWhile_true (p := p) hx

/-- **`mono_tail`**: `mono qs.tail` drops the head of `mono qs` iff that head is `qs`'s head. -/
theorem mono_tail [DecidableEq α] (isMax : Bool) (val : α → Nat) {qs : List α} (hnd : qs.Nodup) :
    mono isMax val qs.tail =
      if (mono isMax val qs).head? = qs.head? then (mono isMax val qs).tail
      else mono isMax val qs := by
  cases qs with
  | nil => simp [mono]
  | cons r rest =>
    simp only [List.tail_cons, List.head?_cons, mono]
    by_cases hall : rest.all (fun s => beats isMax val r s) = true
    · simp [hall]
    · rw [if_neg hall]
      have hne : (mono isMax val rest).head? ≠ some r := by
        intro heq
        have hmem : r ∈ mono isMax val rest := List.mem_of_head? heq
        have hmemR : r ∈ rest := mono_mem hmem
        exact (List.nodup_cons.mp hnd).1 hmemR
      rw [if_neg hne]

/-- **`best_none_iff`**: `mono qs` is empty (so `Best` returns `NULL`) iff `qs` is empty. -/
theorem best_none_iff (isMax : Bool) (val : α → Nat) (qs : List α) :
    (mono isMax val qs).head? = none ↔ qs = [] := by
  constructor
  · intro h
    cases qs with
    | nil => rfl
    | cons r rest =>
      exfalso
      have hne : mono isMax val (r :: rest) ≠ [] := by
        have hlast : ∃ a pre, r :: rest = pre ++ [a] := by
          cases hrev : (r :: rest).reverse with
          | nil => have := congrArg List.length hrev; simp at this
          | cons a pre =>
            refine ⟨a, pre.reverse, ?_⟩
            have := congrArg List.reverse hrev
            simpa using this
        obtain ⟨a, pre, heq⟩ := hlast
        rw [heq, mono_append]
        exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      cases hm : mono isMax val (r :: rest) with
      | nil => exact hne hm
      | cons _ _ => rw [hm] at h; cases h
  · intro h; subst h; rfl

/-- Generalized optimality: for any `r` at the head of `mono qs`, `r ∈ qs`, `r` weakly
dominates every element of `qs`, and `r` strictly beats every element after it in `qs`
(so `r` is the latest optimal element). -/
theorem best_opt (isMax : Bool) (val : α → Nat) :
    ∀ (qs : List α) (r : α), (mono isMax val qs).head? = some r →
      r ∈ qs ∧ (∀ s ∈ qs, dom isMax val s r = true) ∧
      (∃ pre suf, qs = pre ++ r :: suf ∧ ∀ s ∈ suf, beats isMax val r s = true)
  | [], _, h => by simp [mono] at h
  | a :: rest, r, h => by
    simp only [mono] at h
    by_cases hall : rest.all (fun s => beats isMax val a s) = true
    · rw [if_pos hall] at h
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      refine ⟨List.mem_cons_self, fun s hs => ?_, [], rest, rfl, fun s hs => (List.all_eq_true.mp hall) s hs⟩
      rcases List.mem_cons.mp hs with rfl | hmem
      · rw [dom_iff]; cases isMax <;> simp
      · have hb := (List.all_eq_true.mp hall) s hmem
        rw [beats_iff] at hb; rw [dom_iff]
        cases isMax <;> simp_all <;> omega
    · rw [if_neg hall] at h
      obtain ⟨hmem, hdom, pre, suf, heq, hbeat⟩ := best_opt isMax val rest r h
      refine ⟨List.mem_cons_of_mem _ hmem, fun s hs => ?_, a :: pre, suf, by rw [heq]; rfl, hbeat⟩
      rcases List.mem_cons.mp hs with hEq | hs'
      · subst hEq
        have hex : ∃ y ∈ rest, beats isMax val s y = false := by
          have hf : rest.all (fun u => beats isMax val s u) = false := Bool.eq_false_iff.mpr hall
          simpa [List.all_eq_false] using hf
        obtain ⟨y, hy, hny⟩ := hex
        have hyr := hdom y hy
        rw [dom_iff] at hyr ⊢
        have ha' : ¬ (if isMax then val y < val s else val s < val y) := fun hc => by
          have := (beats_iff isMax val s y).mpr hc; rw [hny] at this; cases this
        cases isMax <;> simp_all <;> omega
      · exact hdom s hs'

/-- **`best_max`**: for `isMax = true`, the head of `mono` is in `qs`, has maximum value
over `qs`, and strictly beats every later element (so it is the latest maximum). -/
theorem best_max (val : α → Nat) {qs : List α} {r : α} (h : (mono true val qs).head? = some r) :
    r ∈ qs ∧ (∀ s ∈ qs, val s ≤ val r) ∧
    (∃ pre suf, qs = pre ++ r :: suf ∧ ∀ s ∈ suf, val s < val r) := by
  obtain ⟨hm, hd, pre, suf, heq, hb⟩ := best_opt true val qs r h
  exact ⟨hm, fun s hs => by simpa [dom_iff] using hd s hs,
    pre, suf, heq, fun s hs => by simpa [beats_iff] using hb s hs⟩

/-- **`best_min`**: for `isMax = false`, the head of `mono` is in `qs`, has minimum value
over `qs`, and strictly beats every later element (so it is the latest minimum). -/
theorem best_min (val : α → Nat) {qs : List α} {r : α} (h : (mono false val qs).head? = some r) :
    r ∈ qs ∧ (∀ s ∈ qs, val r ≤ val s) ∧
    (∃ pre suf, qs = pre ++ r :: suf ∧ ∀ s ∈ suf, val r < val s) := by
  obtain ⟨hm, hd, pre, suf, heq, hb⟩ := best_opt false val qs r h
  exact ⟨hm, fun s hs => by simpa [dom_iff] using hd s hs,
    pre, suf, heq, fun s hs => by simpa [beats_iff] using hb s hs⟩

end Amcc.Gen.Winmm
