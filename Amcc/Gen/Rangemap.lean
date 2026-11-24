import Amcc.Gen.Rbtree

/-!
# `amcc.rangemap`: disjoint half-open ranges `[lo, hi)` over an `Rbtree` (card `rangemap`)

An `amcc.rangemap` record attaches interval-map operations to an `Rbtree` sorted by `lofld`:

* `FindCover(parent?, x) -> E *`: returns the unique row with `lo ≤ x < hi`, or `NULL`.
* `FirstOverlap(parent?, lo, hi) -> E *`: returns the first row meeting `[lo, hi)`, or `NULL`.
* `InsertMaybe(parent?, row) -> bool`: inserts `row` if `row.lo < row.hi` and no row meets it;
  else returns `false` with memory unchanged.
* `InsertMerge(parent?, row)` (when `del = some d`): absorbs and deletes every row meeting or
  touching `row` (widening `row` to `[min lo, max hi)`), then inserts `row`.

Here: the CSubset definitions, the pure interval-list models (`Disj`, `Maximal`, `covers`,
`meets`, `touchesOrMeets`, `Cover`, `mergeRanges`), and the algebraic laws (`cover_unique`,
`cover_insert`, `cover_merge`, `disj_merge`, `maximal_merge`). Call specifications live in
`Amcc/Gen/RangemapProof.lean`.
-/

namespace Amcc.Gen.Rangemap

open CSubset Amcc.Gen

/-- Resolved configuration for an `amcc.rangemap` record on an `Rbtree` field. -/
structure Cfg where
  /-- The `Rbtree` field (sorted by `lofld`). -/
  c : FieldCtx
  /-- Mangled start-of-range field (`lo`), matching the tree's `sortfld`. -/
  lofld : Ident
  /-- Mangled end-of-range field (`hi`), same scalar integer type `vt`. -/
  hifld : Ident
  /-- Unsigned integer scalar type (`u8`, `u32`, `u64`). -/
  vt : ScalarTy
  /-- Root `Tpool`'s `Delete` function, when `InsertMerge` is emitted. -/
  del : Option Ident := none
  deriving DecidableEq, Repr

/-! ## Generated CSubset functions -/

/-- `FindCover(x)`: `FirstGe(x)`; if `r.lo == x` return `r`, else check predecessor `p` for `x < p.hi`.
No `x + 1` arithmetic, so safe at the maximum value of `vt`. -/
def findCoverDef (cfg : Cfg) : FunDef :=
  cfg.c.fnP "FindCover" [("x", .scalar cfg.vt)] (some cfg.c.eT)
    [ptrL "_r" cfg.c.elem, ptrL "_p" cfg.c.elem]
    [ callTo "_r" (cfg.c.fn "FirstGe") (cfg.c.args ++ [rv "x"])
    , when (land (notNull "_r" cfg.c.elem) (eq (rf "_r" cfg.lofld) (rv "x"))) [ret (rv "_r")]
    , .cond (notNull "_r" cfg.c.elem)
        (blk [callTo "_p" (cfg.c.fn "Prev") [rv "_r"]])
        (blk [callTo "_p" (cfg.c.fn "Last") cfg.c.args])
    , when (land (notNull "_p" cfg.c.elem) (lt (rv "x") (rf "_p" cfg.hifld))) [ret (rv "_p")]
    , ret cfg.c.enul ]

/-- `FirstOverlap(lo, hi)`: first row meeting `[lo, hi)`, or `NULL`. -/
def firstOverlapDef (cfg : Cfg) : FunDef :=
  cfg.c.fnP "FirstOverlap" [("lo", .scalar cfg.vt), ("hi", .scalar cfg.vt)] (some cfg.c.eT)
    [ptrL "_r" cfg.c.elem, ptrL "_p" cfg.c.elem]
    [ when (le (rv "hi") (rv "lo")) [ret cfg.c.enul]
    , callTo "_r" (cfg.c.fn "FirstGe") (cfg.c.args ++ [rv "lo"])
    , .cond (notNull "_r" cfg.c.elem)
        (blk [callTo "_p" (cfg.c.fn "Prev") [rv "_r"]])
        (blk [callTo "_p" (cfg.c.fn "Last") cfg.c.args])
    , when (land (notNull "_p" cfg.c.elem) (lt (rv "lo") (rf "_p" cfg.hifld))) [ret (rv "_p")]
    , when (land (notNull "_r" cfg.c.elem) (lt (rf "_r" cfg.lofld) (rv "hi"))) [ret (rv "_r")]
    , ret cfg.c.enul ]

/-- `InsertMaybe(row)`: inserts `row` iff `row.lo < row.hi` and no existing row meets it. -/
def insertMaybeDef (cfg : Cfg) : FunDef :=
  cfg.c.fnP "InsertMaybe" [("row", cfg.c.eT)] (some (.scalar .bool))
    [ptrL "_ov" cfg.c.elem]
    [ when (le (rf "row" cfg.hifld) (rf "row" cfg.lofld)) [ret (bl false)]
    , callTo "_ov" (cfg.c.fn "FirstOverlap") (cfg.c.args ++ [rf "row" cfg.lofld, rf "row" cfg.hifld])
    , when (notNull "_ov" cfg.c.elem) [ret (bl false)]
    , call (cfg.c.fn "Insert") (cfg.c.args ++ [rv "row"])
    , ret (bl true) ]

/-- `InsertMerge(row)`: absorbs and deletes every row meeting or touching `row` (`row.lo < row.hi`),
widening `row`, then inserts `row`. -/
def insertMergeDef (cfg : Cfg) (del : Ident) : FunDef :=
  cfg.c.fnP "InsertMerge" [("row", cfg.c.eT)] none
    [u32L "_k", u32L "_i", ptrL "_r" cfg.c.elem, ptrL "_p" cfg.c.elem,
     ptrL "_cur" cfg.c.elem, ptrL "_nxt" cfg.c.elem]
    [ set (lv "_k") (cfg.c.rpf "n")
    , callTo "_r" (cfg.c.fn "FirstGe") (cfg.c.args ++ [rf "row" cfg.lofld])
    , .cond (notNull "_r" cfg.c.elem)
        (blk [callTo "_p" (cfg.c.fn "Prev") [rv "_r"]])
        (blk [callTo "_p" (cfg.c.fn "Last") cfg.c.args])
    , .cond (land (notNull "_p" cfg.c.elem) (le (rf "row" cfg.lofld) (rf "_p" cfg.hifld)))
        (blk [set (lv "_cur") (rv "_p")])
        (blk [set (lv "_cur") (rv "_r")])
    , loopW "_i" (.var "_k")
        (land (notNull "_cur" cfg.c.elem) (le (rf "_cur" cfg.lofld) (rf "row" cfg.hifld)))
        [ callTo "_nxt" (cfg.c.fn "Next") [rv "_cur"]
        , when (lt (rf "_cur" cfg.lofld) (rf "row" cfg.lofld))
            [set (fx "row" cfg.lofld) (rf "_cur" cfg.lofld)]
        , when (lt (rf "row" cfg.hifld) (rf "_cur" cfg.hifld))
            [set (fx "row" cfg.hifld) (rf "_cur" cfg.hifld)]
        , call del [rv "_cur"]
        , set (lv "_cur") (rv "_nxt") ]
    , call (cfg.c.fn "Insert") (cfg.c.args ++ [rv "row"]) ]

/-- All functions emitted for an `amcc.rangemap` record. -/
def funs (cfg : Cfg) : List FunDef :=
  [findCoverDef cfg, firstOverlapDef cfg, insertMaybeDef cfg] ++
  match cfg.del with
  | some d => [insertMergeDef cfg d]
  | none => []

/-! ## Abstract model and algebraic laws -/

section model

variable {α : Type} (lo hi : α → Nat)

/-- Row `r` covers point `x`: `lo r ≤ x < hi r`. -/
def covers (x : Nat) (r : α) : Bool :=
  decide (lo r ≤ x ∧ x < hi r)

/-- Row `r` meets (overlaps) half-open range `[a, b)`: `a < b ∧ lo r < b ∧ a < hi r`. -/
def meets (a b : Nat) (r : α) : Bool :=
  decide (a < b ∧ lo r < b ∧ a < hi r)

/-- Row `r` meets or touches half-open range `[a, b)`: `lo r ≤ b ∧ a ≤ hi r`. -/
def touchesOrMeets (a b : Nat) (r : α) : Bool :=
  decide (lo r ≤ b ∧ a ≤ hi r)

/-- Point `x` is covered by some range in `zs`. -/
def Cover (zs : List α) (x : Nat) : Prop :=
  ∃ r ∈ zs, lo r ≤ x ∧ x < hi r

/-- `Disj lo hi zs`: every row is non-empty (`lo r < hi r`) and consecutive rows are
disjoint and ordered (`hi a ≤ lo b`). -/
def Disj : List α → Prop
  | [] => True
  | [a] => lo a < hi a
  | a :: b :: rest => lo a < hi a ∧ hi a ≤ lo b ∧ Disj (b :: rest)

/-- `Maximal lo hi zs`: `Disj` plus consecutive rows do not touch (`hi a < lo b`). -/
def Maximal : List α → Prop
  | [] => True
  | [a] => lo a < hi a
  | a :: b :: rest => lo a < hi a ∧ hi a < lo b ∧ Maximal (b :: rest)

theorem disj_nonempty : ∀ {zs : List α}, Disj lo hi zs → ∀ r ∈ zs, lo r < hi r
  | [], _, _, h => by cases h
  | [a], hd, r, hr => by simp at hr; subst hr; exact hd
  | a :: b :: rest, ⟨ha, _, hrest⟩, r, hr => by
    rcases List.mem_cons.mp hr with rfl | hm
    · exact ha
    · exact disj_nonempty hrest r hm

theorem disj_tail : ∀ {a : α} {zs : List α}, Disj lo hi (a :: zs) → Disj lo hi zs
  | _, [], _ => trivial
  | _, _ :: _, h => h.2.2

theorem disj_head_le_all : ∀ {a : α} {zs : List α}, Disj lo hi (a :: zs) →
    ∀ r ∈ zs, hi a ≤ lo r
  | _, [], _, _, h => by cases h
  | a, b :: rest, ⟨_, hab, hrest⟩, r, hr => by
    rcases List.mem_cons.mp hr with rfl | hm
    · exact hab
    · have hb : lo b < hi b := disj_nonempty lo hi hrest b List.mem_cons_self
      have hbr : hi b ≤ lo r := disj_head_le_all hrest r hm
      omega

theorem disj_pairwise_lo : ∀ {zs : List α}, Disj lo hi zs → zs.Pairwise (fun a b => hi a ≤ lo b)
  | [], _ => List.Pairwise.nil
  | a :: rest, hd =>
    List.pairwise_cons.mpr ⟨disj_head_le_all lo hi hd, disj_pairwise_lo (disj_tail lo hi hd)⟩

theorem disj_lo_lt : ∀ {zs : List α}, Disj lo hi zs → zs.Pairwise (fun a b => lo a < lo b) := fun hd =>
  (disj_pairwise_lo lo hi hd).imp_of_mem (fun ha _ h => by
    have := disj_nonempty lo hi hd _ ha; omega)

theorem disj_lo_le : ∀ {zs : List α}, Disj lo hi zs → zs.Pairwise (fun a b => lo a ≤ lo b) := fun hd =>
  (disj_lo_lt lo hi hd).imp (fun h => Nat.le_of_lt h)

theorem disj_of_maximal : ∀ {zs : List α}, Maximal lo hi zs → Disj lo hi zs
  | [], _ => trivial
  | [_], h => h
  | _ :: _ :: _, ⟨h1, h2, h3⟩ => ⟨h1, Nat.le_of_lt h2, disj_of_maximal h3⟩

/-- **`cover_unique`**: under `Disj`, at most one row in `zs` covers any point `x`. -/
theorem cover_unique {zs : List α} (hd : Disj lo hi zs) {x : Nat} {a b : α}
    (ha : a ∈ zs) (hb : b ∈ zs) (hca : lo a ≤ x ∧ x < hi a) (hcb : lo b ≤ x ∧ x < hi b) :
    a = b := by
  induction zs with
  | nil => cases ha
  | cons c rest ih =>
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · have := disj_head_le_all lo hi hd b hb'; omega
    · have := disj_head_le_all lo hi hd a ha'; omega
    · exact ih (disj_tail lo hi hd) ha' hb'

/-- Pure insertion of `q` into a sorted disjoint list `zs` at its `lo` position. -/
def insertByLo (q : α) : List α → List α
  | [] => [q]
  | a :: rest => if lo q < lo a then q :: a :: rest else a :: insertByLo q rest

theorem mem_insertByLo {q x : α} : ∀ {zs : List α}, x ∈ insertByLo lo q zs ↔ x = q ∨ x ∈ zs
  | [] => by simp [insertByLo]
  | a :: rest => by
    simp only [insertByLo]
    split
    · simp
    · simp only [List.mem_cons, mem_insertByLo]
      constructor
      · rintro (rfl | h | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)

/-- **`cover_insert`**: inserting `q` covers `x` iff `zs` covered `x` or `q` covers `x`. -/
theorem cover_insert {zs : List α} {q : α} {x : Nat} :
    Cover lo hi (insertByLo lo q zs) x ↔ Cover lo hi zs x ∨ (lo q ≤ x ∧ x < hi q) := by
  constructor
  · rintro ⟨r, hr, h1, h2⟩
    rcases (mem_insertByLo lo).mp hr with rfl | hm
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl ⟨r, hm, h1, h2⟩
  · rintro (⟨r, hm, h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨r, (mem_insertByLo lo).mpr (Or.inr hm), h1, h2⟩
    · exact ⟨q, (mem_insertByLo lo).mpr (Or.inl rfl), h1, h2⟩

/-- Inserting a non-empty range `q` that meets no row in `Disj zs` preserves `Disj`. -/
theorem disj_insert {zs : List α} {q : α} (hd : Disj lo hi zs) (hq : lo q < hi q)
    (hno : ∀ r ∈ zs, meets lo hi (lo q) (hi q) r = false) :
    Disj lo hi (insertByLo lo q zs) := by
  induction zs with
  | nil => exact hq
  | cons a rest ih =>
    have ha : lo a < hi a := disj_nonempty lo hi hd a List.mem_cons_self
    have hnoa : ¬ (lo q < hi q ∧ lo a < hi q ∧ lo q < hi a) := by
      have := hno a List.mem_cons_self; simpa [meets] using this
    simp only [insertByLo]
    split
    · next hlt =>
      have hle : hi q ≤ lo a := by omega
      exact ⟨hq, hle, hd⟩
    · next hge =>
      have hle : hi a ≤ lo q := by omega
      have hrest := ih (disj_tail lo hi hd) (fun r hr => hno r (List.mem_cons_of_mem _ hr))
      cases rest with
      | nil => exact ⟨ha, hle, hq⟩
      | cons b bs =>
        simp only [insertByLo] at hrest ⊢
        by_cases hlt' : lo q < lo b
        · simp only [hlt', ↓reduceIte] at hrest ⊢
          exact ⟨ha, hle, hrest⟩
        · simp only [hlt', ↓reduceIte] at hrest ⊢
          exact ⟨ha, hd.2.1, hrest⟩

/-- Merged bounds `[newLo, newHi)` when absorbing every row in `zs` that meets or touches `[a, b)`. -/
def mergeLo (a b : Nat) (zs : List α) : Nat :=
  (zs.filter (touchesOrMeets lo hi a b)).foldl (fun acc r => Nat.min acc (lo r)) a

def mergeHi (a b : Nat) (zs : List α) : Nat :=
  (zs.filter (touchesOrMeets lo hi a b)).foldl (fun acc r => Nat.max acc (hi r)) b

theorem foldl_min_le : ∀ (xs : List α) (acc : Nat),
    xs.foldl (fun m r => Nat.min m (lo r)) acc ≤ acc
  | [], _ => Nat.le_refl _
  | x :: xs, acc =>
    Nat.le_trans (foldl_min_le xs _) (Nat.min_le_left _ _)

theorem foldl_min_le_mem : ∀ {xs : List α} {acc : Nat} {r : α}, r ∈ xs →
    xs.foldl (fun m y => Nat.min m (lo y)) acc ≤ lo r
  | [], _, _, h => by cases h
  | x :: xs, acc, r, hr => by
    rcases List.mem_cons.mp hr with rfl | hm
    · exact Nat.le_trans (foldl_min_le lo xs _) (Nat.min_le_right _ _)
    · exact foldl_min_le_mem (xs := xs) (acc := Nat.min acc (lo x)) hm

theorem foldl_min_ge_of : ∀ {xs : List α} {acc k : Nat},
    k ≤ acc → (∀ r ∈ xs, k ≤ lo r) → k ≤ xs.foldl (fun m y => Nat.min m (lo y)) acc
  | [], _, _, hk, _ => hk
  | x :: xs, acc, k, hk, hall => by
    refine foldl_min_ge_of (xs := xs) (acc := Nat.min acc (lo x)) ?_ (fun r hr => hall r (List.mem_cons_of_mem _ hr))
    have hx := hall x List.mem_cons_self
    simp [Nat.min]; omega

theorem foldl_min_exists : ∀ (xs : List α) (acc : Nat),
    xs.foldl (fun m y => Nat.min m (lo y)) acc = acc ∨
    ∃ r ∈ xs, xs.foldl (fun m y => Nat.min m (lo y)) acc = lo r
  | [], _ => Or.inl rfl
  | x :: xs, acc => by
    rcases foldl_min_exists xs (Nat.min acc (lo x)) with heq | ⟨r, hr, heq⟩
    · rw [List.foldl_cons, heq]
      by_cases h : acc ≤ lo x
      · exact Or.inl (by simp [Nat.min]; omega)
      · exact Or.inr ⟨x, List.mem_cons_self, by simp [Nat.min]; omega⟩
    · exact Or.inr ⟨r, List.mem_cons_of_mem _ hr, by simpa [List.foldl_cons] using heq⟩

theorem foldl_max_ge : ∀ (xs : List α) (acc : Nat),
    acc ≤ xs.foldl (fun m r => Nat.max m (hi r)) acc
  | [], _ => Nat.le_refl _
  | x :: xs, acc =>
    Nat.le_trans (Nat.le_max_left _ _) (foldl_max_ge xs _)

theorem foldl_max_ge_mem : ∀ {xs : List α} {acc : Nat} {r : α}, r ∈ xs →
    hi r ≤ xs.foldl (fun m y => Nat.max m (hi y)) acc
  | [], _, _, h => by cases h
  | x :: xs, acc, r, hr => by
    rcases List.mem_cons.mp hr with rfl | hm
    · exact Nat.le_trans (Nat.le_max_right _ _) (foldl_max_ge hi xs _)
    · exact foldl_max_ge_mem (xs := xs) (acc := Nat.max acc (hi x)) hm

theorem foldl_max_le_of : ∀ {xs : List α} {acc k : Nat},
    acc ≤ k → (∀ r ∈ xs, hi r ≤ k) → xs.foldl (fun m y => Nat.max m (hi y)) acc ≤ k
  | [], _, _, hk, _ => hk
  | x :: xs, acc, k, hk, hall => by
    refine foldl_max_le_of (xs := xs) (acc := Nat.max acc (hi x)) ?_ (fun r hr => hall r (List.mem_cons_of_mem _ hr))
    have hx := hall x List.mem_cons_self
    simp [Nat.max]; omega

theorem foldl_max_exists : ∀ (xs : List α) (acc : Nat),
    xs.foldl (fun m y => Nat.max m (hi y)) acc = acc ∨
    ∃ r ∈ xs, xs.foldl (fun m y => Nat.max m (hi y)) acc = hi r
  | [], _ => Or.inl rfl
  | x :: xs, acc => by
    rcases foldl_max_exists xs (Nat.max acc (hi x)) with heq | ⟨r, hr, heq⟩
    · rw [List.foldl_cons, heq]
      by_cases h : acc ≤ hi x
      · exact Or.inr ⟨x, List.mem_cons_self, by simp [Nat.max]; omega⟩
      · exact Or.inl (by simp [Nat.max]; omega)
    · exact Or.inr ⟨r, List.mem_cons_of_mem _ hr, by simpa [List.foldl_cons] using heq⟩

/-- Abstract merged list: rows strictly before `[a, b)`, followed by the widened row `q`,
followed by rows strictly after `[a, b)`. -/
def mergeList (a b : Nat) (zs : List α) (q : α) : List α :=
  zs.filter (fun r => decide (hi r < a)) ++ [q] ++ zs.filter (fun r => decide (b < lo r))

/-- **`cover_merge`**: under `Disj`, `mergeList` with `q` widened to `[mergeLo, mergeHi)`
covers `x` iff `zs` covered `x` or `x ∈ [a, b)`. -/
theorem cover_merge {zs : List α} {a b : Nat} {q : α} {lo' hi' : α → Nat}
    (hd : Disj lo hi zs) (hab : a < b)
    (hlo_q : lo' q = mergeLo lo hi a b zs) (hhi_q : hi' q = mergeHi lo hi a b zs)
    (hkeep : ∀ r ∈ zs, r ≠ q → lo' r = lo r ∧ hi' r = hi r)
    (hqnot : q ∉ zs) {x : Nat} :
    Cover lo' hi' (mergeList lo hi a b zs q) x ↔ Cover lo hi zs x ∨ (a ≤ x ∧ x < b) := by
  have hml_le : mergeLo lo hi a b zs ≤ a := foldl_min_le lo _ a
  have hmh_ge : b ≤ mergeHi lo hi a b zs := foldl_max_ge hi _ b
  constructor
  · rintro ⟨r, hr, h1, h2⟩
    unfold mergeList at hr
    rcases List.mem_append.mp hr with hL | hR
    · rcases List.mem_append.mp hL with hpre | hqmem
      · have hrm := (List.mem_filter.mp hpre).1
        have hne : r ≠ q := fun e => hqnot (e ▸ hrm)
        have ⟨e1, e2⟩ := hkeep r hrm hne
        exact Or.inl ⟨r, hrm, e1 ▸ h1, e2 ▸ h2⟩
      · simp at hqmem; subst hqmem
        rw [hlo_q] at h1; rw [hhi_q] at h2
        by_cases hxa : a ≤ x
        · by_cases hxb : x < b
          · exact Or.inr ⟨hxa, hxb⟩
          · -- `b ≤ x < mergeHi`: some absorbed row has `hi r0 = mergeHi > x` and `lo r0 ≤ b ≤ x`!
            rcases foldl_max_exists hi (zs.filter (touchesOrMeets lo hi a b)) b with hEq | ⟨r0, hr0, hEq⟩
            · unfold mergeHi at h2; rw [hEq] at h2; omega
            · unfold mergeHi at h2; rw [hEq] at h2
              have hr0f := List.mem_filter.mp hr0
              have htm : lo r0 ≤ b ∧ a ≤ hi r0 := of_decide_eq_true hr0f.2
              exact Or.inl ⟨r0, hr0f.1, by omega, h2⟩
        · -- `mergeLo ≤ x < a`: some absorbed row has `lo r0 = mergeLo ≤ x` and `a ≤ hi r0`!
          rcases foldl_min_exists lo (zs.filter (touchesOrMeets lo hi a b)) a with hEq | ⟨r0, hr0, hEq⟩
          · unfold mergeLo at h1; rw [hEq] at h1; omega
          · unfold mergeLo at h1; rw [hEq] at h1
            have hr0f := List.mem_filter.mp hr0
            have htm : lo r0 ≤ b ∧ a ≤ hi r0 := of_decide_eq_true hr0f.2
            exact Or.inl ⟨r0, hr0f.1, h1, by omega⟩
    · have hrm := (List.mem_filter.mp hR).1
      have hne : r ≠ q := fun e => hqnot (e ▸ hrm)
      have ⟨e1, e2⟩ := hkeep r hrm hne
      exact Or.inl ⟨r, hrm, e1 ▸ h1, e2 ▸ h2⟩
  · rintro (⟨r, hrm, h1, h2⟩ | ⟨h1, h2⟩)
    · have hne : r ≠ q := fun e => hqnot (e ▸ hrm)
      have ⟨e1, e2⟩ := hkeep r hrm hne
      by_cases hlt : hi r < a
      · refine ⟨r, ?_, e1.symm ▸ h1, e2.symm ▸ h2⟩
        unfold mergeList
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.mpr ⟨hrm, decide_eq_true hlt⟩))
      · by_cases hgt : b < lo r
        · refine ⟨r, ?_, e1.symm ▸ h1, e2.symm ▸ h2⟩
          unfold mergeList
          exact List.mem_append_right _ (List.mem_filter.mpr ⟨hrm, decide_eq_true hgt⟩)
        · have htm : r ∈ zs.filter (touchesOrMeets lo hi a b) :=
            List.mem_filter.mpr ⟨hrm, decide_eq_true ⟨by omega, by omega⟩⟩
          have hlo_r : mergeLo lo hi a b zs ≤ lo r := foldl_min_le_mem lo htm
          have hhi_r : hi r ≤ mergeHi lo hi a b zs := foldl_max_ge_mem hi htm
          refine ⟨q, ?_, by rw [hlo_q]; omega, by rw [hhi_q]; omega⟩
          unfold mergeList
          exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
    · refine ⟨q, ?_, by rw [hlo_q]; omega, by rw [hhi_q]; omega⟩
      unfold mergeList
      exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)

private theorem disj_filter {p : α → Bool} : ∀ {zs : List α}, Disj lo hi zs → Disj lo hi (zs.filter p)
  | [], _ => trivial
  | a :: rest, hd => by
    simp only [List.filter_cons]
    have hrest := disj_filter (p := p) (disj_tail lo hi hd)
    cases p a
    · exact hrest
    · simp only [↓reduceIte]
      have ha := disj_nonempty lo hi hd a List.mem_cons_self
      cases hf : rest.filter p with
      | nil => exact ha
      | cons b bs =>
        have hb : b ∈ rest := (List.mem_filter.mp (by rw [hf]; exact List.mem_cons_self)).1
        exact ⟨ha, disj_head_le_all lo hi hd b hb, hf ▸ hrest⟩

private theorem maximal_filter {p : α → Bool} : ∀ {zs : List α}, Maximal lo hi zs → Maximal lo hi (zs.filter p)
  | [], _ => trivial
  | a :: rest, hm => by
    have hd := disj_of_maximal lo hi hm
    simp only [List.filter_cons]
    have hm_tail : Maximal lo hi rest := by cases rest with | nil => trivial | cons _ _ => exact hm.2.2
    have hrest := maximal_filter (p := p) hm_tail
    cases p a
    · exact hrest
    · simp only [↓reduceIte]
      have ha := disj_nonempty lo hi hd a List.mem_cons_self
      cases hf : rest.filter p with
      | nil => exact ha
      | cons b bs =>
        have hb : b ∈ rest := (List.mem_filter.mp (by rw [hf]; exact List.mem_cons_self)).1
        have hlt : hi a < lo b := by
          cases rest with
          | nil => cases hb
          | cons c cs =>
            rcases List.mem_cons.mp hb with rfl | hbc
            · exact hm.2.1
            · have hc := disj_nonempty lo hi (disj_tail lo hi hd) c List.mem_cons_self
              have hcb := disj_head_le_all lo hi (disj_tail lo hi hd) b hbc
              have hac := hm.2.1
              omega
        exact ⟨ha, hlt, hf ▸ hrest⟩

private theorem disj_congr {lo' hi' : α → Nat} : ∀ {zs : List α},
    (∀ r ∈ zs, lo' r = lo r ∧ hi' r = hi r) → Disj lo hi zs → Disj lo' hi' zs
  | [], _, _ => trivial
  | [a], hk, h => by
    have ⟨e1, e2⟩ := hk a List.mem_cons_self
    show lo' a < hi' a; rw [e1, e2]; exact h
  | a :: b :: rest, hk, ⟨h1, h2, h3⟩ => by
    have ⟨e1, e2⟩ := hk a List.mem_cons_self
    have ⟨f1, _⟩ := hk b (List.mem_cons_of_mem _ List.mem_cons_self)
    exact ⟨by rw [e1, e2]; exact h1, by rw [e2, f1]; exact h2,
           disj_congr (fun r hr => hk r (List.mem_cons_of_mem _ hr)) h3⟩

private theorem maximal_congr {lo' hi' : α → Nat} : ∀ {zs : List α},
    (∀ r ∈ zs, lo' r = lo r ∧ hi' r = hi r) → Maximal lo hi zs → Maximal lo' hi' zs
  | [], _, _ => trivial
  | [a], hk, h => by
    have ⟨e1, e2⟩ := hk a List.mem_cons_self
    show lo' a < hi' a; rw [e1, e2]; exact h
  | a :: b :: rest, hk, ⟨h1, h2, h3⟩ => by
    have ⟨e1, e2⟩ := hk a List.mem_cons_self
    have ⟨f1, _⟩ := hk b (List.mem_cons_of_mem _ List.mem_cons_self)
    exact ⟨by rw [e1, e2]; exact h1, by rw [e2, f1]; exact h2,
           maximal_congr (fun r hr => hk r (List.mem_cons_of_mem _ hr)) h3⟩

private theorem disj_append_cons {lo' hi' : α → Nat} : ∀ {pre suf : List α} {q : α},
    Disj lo' hi' pre → Disj lo' hi' suf → lo' q < hi' q →
    (∀ r ∈ pre, hi' r ≤ lo' q) → (∀ r ∈ suf, hi' q ≤ lo' r) →
    Disj lo' hi' (pre ++ [q] ++ suf)
  | [], [], _, _, _, hq, _, _ => hq
  | [], b :: bs, _, _, hsuf, hq, _, hqs => ⟨hq, hqs b List.mem_cons_self, hsuf⟩
  | [a], [], _, hpre, _, hq, hpq, _ => ⟨hpre, hpq a List.mem_cons_self, hq⟩
  | [a], b :: bs, _, hpre, hsuf, hq, hpq, hqs =>
    ⟨hpre, hpq a List.mem_cons_self, hq, hqs b List.mem_cons_self, hsuf⟩
  | a :: c :: cs, suf, q, ⟨h1, h2, h3⟩, hsuf, hq, hpq, hqs =>
    ⟨h1, h2, disj_append_cons h3 hsuf hq (fun r hr => hpq r (List.mem_cons_of_mem _ hr)) hqs⟩

private theorem maximal_append_cons {lo' hi' : α → Nat} : ∀ {pre suf : List α} {q : α},
    Maximal lo' hi' pre → Maximal lo' hi' suf → lo' q < hi' q →
    (∀ r ∈ pre, hi' r < lo' q) → (∀ r ∈ suf, hi' q < lo' r) →
    Maximal lo' hi' (pre ++ [q] ++ suf)
  | [], [], _, _, _, hq, _, _ => hq
  | [], b :: bs, _, _, hsuf, hq, _, hqs => ⟨hq, hqs b List.mem_cons_self, hsuf⟩
  | [a], [], _, hpre, _, hq, hpq, _ => ⟨hpre, hpq a List.mem_cons_self, hq⟩
  | [a], b :: bs, _, hpre, hsuf, hq, hpq, hqs =>
    ⟨hpre, hpq a List.mem_cons_self, hq, hqs b List.mem_cons_self, hsuf⟩
  | a :: c :: cs, suf, q, ⟨h1, h2, h3⟩, hsuf, hq, hpq, hqs =>
    ⟨h1, h2, maximal_append_cons h3 hsuf hq (fun r hr => hpq r (List.mem_cons_of_mem _ hr)) hqs⟩

theorem disj_pre_lt_absorbed {zs : List α} {a : Nat} (hd : Disj lo hi zs)
    {r x : α} (hr : r ∈ zs) (hx : x ∈ zs) (hra : hi r < a) (hxa : a ≤ hi x) :
    hi r ≤ lo x := by
  induction zs with
  | nil => cases hr
  | cons c rest ih =>
    rcases List.mem_cons.mp hr with rfl | hr' <;> rcases List.mem_cons.mp hx with rfl | hx'
    · omega
    · exact disj_head_le_all lo hi hd x hx'
    · have hcx := disj_head_le_all lo hi hd r hr'
      have hrn := disj_nonempty lo hi (disj_tail lo hi hd) r hr'
      omega
    · exact ih (disj_tail lo hi hd) hr' hx'

theorem maximal_pre_lt_absorbed {zs : List α} {a : Nat} (hm : Maximal lo hi zs)
    {r x : α} (hr : r ∈ zs) (hx : x ∈ zs) (hra : hi r < a) (hxa : a ≤ hi x) :
    hi r < lo x := by
  induction zs with
  | nil => cases hr
  | cons c rest ih =>
    have hd := disj_of_maximal lo hi hm
    have hm_tail : Maximal lo hi rest := by cases rest with | nil => trivial | cons _ _ => exact hm.2.2
    rcases List.mem_cons.mp hr with rfl | hr' <;> rcases List.mem_cons.mp hx with rfl | hx'
    · omega
    · cases rest with
      | nil => cases hx'
      | cons d ds =>
        rcases List.mem_cons.mp hx' with rfl | hxd
        · exact hm.2.1
        · have hd0 := disj_nonempty lo hi (disj_tail lo hi hd) d List.mem_cons_self
          have hdx := disj_head_le_all lo hi (disj_tail lo hi hd) x hxd
          have hcd := hm.2.1
          omega
    · have hcx := disj_head_le_all lo hi hd r hr'
      have hrn := disj_nonempty lo hi (disj_tail lo hi hd) r hr'
      omega
    · exact ih hm_tail hr' hx'

theorem disj_absorbed_lt_suf {zs : List α} {b : Nat} (hd : Disj lo hi zs)
    {x r : α} (hx : x ∈ zs) (hr : r ∈ zs) (hxb : lo x ≤ b) (hrb : b < lo r) :
    hi x ≤ lo r := by
  induction zs with
  | nil => cases hr
  | cons c rest ih =>
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hr with rfl | hr'
    · omega
    · exact disj_head_le_all lo hi hd r hr'
    · have hcx := disj_head_le_all lo hi hd x hx'
      have hcn := disj_nonempty lo hi hd r List.mem_cons_self
      omega
    · exact ih (disj_tail lo hi hd) hx' hr'

theorem maximal_absorbed_lt_suf {zs : List α} {b : Nat} (hm : Maximal lo hi zs)
    {x r : α} (hx : x ∈ zs) (hr : r ∈ zs) (hxb : lo x ≤ b) (hrb : b < lo r) :
    hi x < lo r := by
  induction zs with
  | nil => cases hr
  | cons c rest ih =>
    have hd := disj_of_maximal lo hi hm
    have hm_tail : Maximal lo hi rest := by cases rest with | nil => trivial | cons _ _ => exact hm.2.2
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hr with rfl | hr'
    · omega
    · cases rest with
      | nil => cases hr'
      | cons d ds =>
        rcases List.mem_cons.mp hr' with rfl | hrd
        · exact hm.2.1
        · have hd0 := disj_nonempty lo hi (disj_tail lo hi hd) d List.mem_cons_self
          have hdr := disj_head_le_all lo hi (disj_tail lo hi hd) r hrd
          have hcd := hm.2.1
          omega
    · have hcx := disj_head_le_all lo hi hd x hx'
      have hcn := disj_nonempty lo hi hd r List.mem_cons_self
      omega
    · exact ih hm_tail hx' hr'

/-- **`disj_merge`**: `mergeList` preserves `Disj`. -/
theorem disj_merge {zs : List α} {a b : Nat} {q : α} {lo' hi' : α → Nat}
    (hd : Disj lo hi zs) (hab : a < b)
    (hlo_q : lo' q = mergeLo lo hi a b zs) (hhi_q : hi' q = mergeHi lo hi a b zs)
    (hkeep : ∀ r ∈ zs, r ≠ q → lo' r = lo r ∧ hi' r = hi r)
    (hqnot : q ∉ zs) :
    Disj lo' hi' (mergeList lo hi a b zs q) := by
  have hml_le : mergeLo lo hi a b zs ≤ a := foldl_min_le lo _ a
  have hmh_ge : b ≤ mergeHi lo hi a b zs := foldl_max_ge hi _ b
  have hpre : Disj lo' hi' (zs.filter (fun r => decide (hi r < a))) :=
    disj_congr lo hi (fun r hr => hkeep r (List.mem_filter.mp hr).1 (fun e => hqnot (e ▸ (List.mem_filter.mp hr).1)))
      (disj_filter lo hi hd)
  have hsuf : Disj lo' hi' (zs.filter (fun r => decide (b < lo r))) :=
    disj_congr lo hi (fun r hr => hkeep r (List.mem_filter.mp hr).1 (fun e => hqnot (e ▸ (List.mem_filter.mp hr).1)))
      (disj_filter lo hi hd)
  refine disj_append_cons hpre hsuf (by rw [hlo_q, hhi_q]; omega) (fun r hr => ?_) (fun r hr => ?_)
  · have hrf := List.mem_filter.mp hr
    have hra : hi r < a := of_decide_eq_true hrf.2
    have hke := hkeep r hrf.1 (fun e => hqnot (e ▸ hrf.1))
    rw [hke.2, hlo_q]
    refine foldl_min_ge_of lo (by omega) (fun x hx => ?_)
    have hxf := List.mem_filter.mp hx
    exact disj_pre_lt_absorbed lo hi hd hrf.1 hxf.1 hra (of_decide_eq_true hxf.2).2
  · have hrf := List.mem_filter.mp hr
    have hrb : b < lo r := of_decide_eq_true hrf.2
    have hke := hkeep r hrf.1 (fun e => hqnot (e ▸ hrf.1))
    rw [hke.1, hhi_q]
    refine foldl_max_le_of hi (by omega) (fun x hx => ?_)
    have hxf := List.mem_filter.mp hx
    exact disj_absorbed_lt_suf lo hi hd hxf.1 hrf.1 (of_decide_eq_true hxf.2).1 hrb

/-- **`maximal_merge`**: `mergeList` preserves `Maximal` (no two resulting ranges touch). -/
theorem maximal_merge {zs : List α} {a b : Nat} {q : α} {lo' hi' : α → Nat}
    (hm : Maximal lo hi zs) (hab : a < b)
    (hlo_q : lo' q = mergeLo lo hi a b zs) (hhi_q : hi' q = mergeHi lo hi a b zs)
    (hkeep : ∀ r ∈ zs, r ≠ q → lo' r = lo r ∧ hi' r = hi r)
    (hqnot : q ∉ zs) :
    Maximal lo' hi' (mergeList lo hi a b zs q) := by
  have hml_le : mergeLo lo hi a b zs ≤ a := foldl_min_le lo _ a
  have hmh_ge : b ≤ mergeHi lo hi a b zs := foldl_max_ge hi _ b
  have hpre : Maximal lo' hi' (zs.filter (fun r => decide (hi r < a))) :=
    maximal_congr lo hi (fun r hr => hkeep r (List.mem_filter.mp hr).1 (fun e => hqnot (e ▸ (List.mem_filter.mp hr).1)))
      (maximal_filter lo hi hm)
  have hsuf : Maximal lo' hi' (zs.filter (fun r => decide (b < lo r))) :=
    maximal_congr lo hi (fun r hr => hkeep r (List.mem_filter.mp hr).1 (fun e => hqnot (e ▸ (List.mem_filter.mp hr).1)))
      (maximal_filter lo hi hm)
  refine maximal_append_cons hpre hsuf (by rw [hlo_q, hhi_q]; omega) (fun r hr => ?_) (fun r hr => ?_)
  · have hrf := List.mem_filter.mp hr
    have hra : hi r < a := of_decide_eq_true hrf.2
    have hke := hkeep r hrf.1 (fun e => hqnot (e ▸ hrf.1))
    rw [hke.2, hlo_q]
    have hle : hi r + 1 ≤ mergeLo lo hi a b zs :=
      foldl_min_ge_of lo (by omega) (fun x hx => by
        have hxf := List.mem_filter.mp hx
        have := maximal_pre_lt_absorbed lo hi hm hrf.1 hxf.1 hra (of_decide_eq_true hxf.2).2
        omega)
    omega
  · have hrf := List.mem_filter.mp hr
    have hrb : b < lo r := of_decide_eq_true hrf.2
    have hke := hkeep r hrf.1 (fun e => hqnot (e ▸ hrf.1))
    rw [hke.1, hhi_q]
    have hle : mergeHi lo hi a b zs + 1 ≤ lo r := by
      have h1 : mergeHi lo hi a b zs ≤ lo r - 1 :=
        foldl_max_le_of hi (by omega) (fun x hx => by
          have hxf := List.mem_filter.mp hx
          have := maximal_absorbed_lt_suf lo hi hm hxf.1 hrf.1 (of_decide_eq_true hxf.2).1 hrb
          omega)
      omega
    omega

end model

end Amcc.Gen.Rangemap
