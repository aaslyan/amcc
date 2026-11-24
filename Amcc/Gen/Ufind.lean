import Amcc.Gen.Basic

/-!
# `Ufind`: union-find (disjoint-set forest) over rows (card `ufind`)

Union by rank with single-pass path halving, over intrusive fields on the element
struct (`<xf>_up`, `<xf>_rank`, `<xf>_sz`, `<xf>_in`) and two counts on the owner
(`<f>_n`, `<f>_nclass`).

**Member lifetime obligation.** `Ufind` is **not** an xref index (`Unxref` and
`Delete` do not know the field). Deleting a member row breaks `Rep` by the frame
rule; keeping members alive while they participate in the partition is the
client's proof obligation.

Generated, for owner `O`, field `f`, element `E`:
```c
void     O_f_Insert(O *parent, E *row);
E       *O_f_Find(O *parent, E *row);
E       *O_f_Root(O *parent, E *row);
bool     O_f_Union(O *parent, E *a, E *b);
bool     O_f_SameQ(O *parent, E *a, E *b);
uint32_t O_f_ClassN(O *parent, E *row);
uint32_t O_f_N(O *parent);
uint32_t O_f_NClass(O *parent);
```
(omitting `O *parent` when `O` is the root).
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.Ufind

open CSubset Amcc.Gen

variable (c : FieldCtx)

/-! ## Field names -/

def u8l (n : Nat) : Expr := .lit (.u8 (UInt8.ofNat n))

def upF : Ident := c.xfN "up"
def rankF : Ident := c.xfN "rank"
def szF : Ident := c.xfN "sz"
def inF : Ident := c.xfN "in"

/-! ## Generated functions -/

/-- `Insert(parent?, row)`: make a non-member row `row` a singleton class of its own. -/
def insertDef : FunDef :=
  c.fnP "Insert" [("row", c.eT)] none []
    [ when (lnot (rf "row" (inF c)))
        [ set (fx "row" (upF c)) c.enul
        , set (fx "row" (rankF c)) (u8l 0)
        , set (fx "row" (szF c)) (u32l 1)
        , set (fx "row" (inF c)) (bl true)
        , set (c.pf "n") (add (c.rpf "n") (u32l 1))
        , set (c.pf "nclass") (add (c.rpf "nclass") (u32l 1)) ] ]

/-- `Root(parent?, row)`: read-only walk up `up` pointers to the class representative. -/
def rootDef : FunDef :=
  c.fnP "Root" [("row", c.eT)] (some c.eT)
    [u32L "_k", u32L "_i", ptrL "_cur" c.elem, ptrL "_p" c.elem]
    [ set (lv "_k") (c.rpf "n")
    , set (lv "_cur") (rv "row")
    , set (lv "_p") (rf "_cur" (upF c))
    , loopW "_i" (.var "_k") (notNull "_p" c.elem)
        [ set (lv "_cur") (rv "_p")
        , set (lv "_p") (rf "_cur" (upF c)) ]
    , ret (rv "_cur") ]

/-- `Find(parent?, row)`: single-pass path-halving walk to the class representative. -/
def findDef : FunDef :=
  c.fnP "Find" [("row", c.eT)] (some c.eT)
    [u32L "_k", u32L "_i", ptrL "_cur" c.elem, ptrL "_p" c.elem, ptrL "_g" c.elem]
    [ set (lv "_k") (c.rpf "n")
    , set (lv "_cur") (rv "row")
    , set (lv "_p") (rf "_cur" (upF c))
    , loopW "_i" (.var "_k") (notNull "_p" c.elem)
        [ set (lv "_g") (rf "_p" (upF c))
        , ifte (notNull "_g" c.elem)
            [ set (fx "_cur" (upF c)) (rv "_g")
            , set (lv "_cur") (rv "_g") ]
            [ set (lv "_cur") (rv "_p") ]
        , set (lv "_p") (rf "_cur" (upF c)) ]
    , ret (rv "_cur") ]

/-- `Union(parent?, a, b)`: union by rank of the classes of `a` and `b`.
Returns `true` if two distinct classes merged, `false` if already in one class. -/
def unionDef : FunDef :=
  c.fnP "Union" [("a", c.eT), ("b", c.eT)] (some (.scalar .bool))
    [ptrL "_ra" c.elem, ptrL "_rb" c.elem]
    [ callTo "_ra" (c.fn "Find") (c.args ++ [rv "a"])
    , callTo "_rb" (c.fn "Find") (c.args ++ [rv "b"])
    , when (eq (rv "_ra") (rv "_rb")) [ret (bl false)]
    , ifte (lt (rf "_ra" (rankF c)) (rf "_rb" (rankF c)))
        [ set (fx "_ra" (upF c)) (rv "_rb")
        , set (fx "_rb" (szF c)) (add (rf "_rb" (szF c)) (rf "_ra" (szF c))) ]
        [ set (fx "_rb" (upF c)) (rv "_ra")
        , set (fx "_ra" (szF c)) (add (rf "_ra" (szF c)) (rf "_rb" (szF c)))
        , when (eq (rf "_ra" (rankF c)) (rf "_rb" (rankF c)))
            [ set (fx "_ra" (rankF c)) (add (rf "_ra" (rankF c)) (u8l 1)) ] ]
    , set (c.pf "nclass") (sub (c.rpf "nclass") (u32l 1))
    , ret (bl true) ]

/-- `SameQ(parent?, a, b)`: `true` iff `a` and `b` share a class (runs `Find` on both). -/
def sameQDef : FunDef :=
  c.fnP "SameQ" [("a", c.eT), ("b", c.eT)] (some (.scalar .bool))
    [ptrL "_ra" c.elem, ptrL "_rb" c.elem]
    [ callTo "_ra" (c.fn "Find") (c.args ++ [rv "a"])
    , callTo "_rb" (c.fn "Find") (c.args ++ [rv "b"])
    , ret (eq (rv "_ra") (rv "_rb")) ]

/-- `ClassN(parent?, row)`: size of `row`'s equivalence class (runs `Find`). -/
def classNDef : FunDef :=
  c.fnP "ClassN" [("row", c.eT)] (some (.scalar .u32)) [ptrL "_r" c.elem]
    [ callTo "_r" (c.fn "Find") (c.args ++ [rv "row"])
    , ret (rf "_r" (szF c)) ]

/-- `N(parent?)`: total number of member rows. -/
def nDef : FunDef := c.fnP "N" [] (some (.scalar .u32)) [] [ret (c.rpf "n")]

/-- `NClass(parent?)`: number of equivalence classes. -/
def nclassDef : FunDef := c.fnP "NClass" [] (some (.scalar .u32)) [] [ret (c.rpf "nclass")]

/-- Fields and functions emitted for a `reftype:Ufind` field. -/
def emit : Emit where
  ownerFields := [(c.pfN "n", .scalar .u32), (c.pfN "nclass", .scalar .u32)]
  elemFields :=
    [ (upF c, .ptr (.strct c.elem))
    , (rankF c, .scalar .u8)
    , (szF c, .scalar .u32)
    , (inF c, .scalar .bool) ]
  funs := [insertDef c, rootDef c, findDef c, unionDef c, sameQDef c, classNDef c, nDef c, nclassDef c]

/-! ## Pure partition model and algebraic laws -/

section model

variable {α : Type} [DecidableEq α]

/-- Every member of a partition `v : List (List α)`. -/
def members (v : List (List α)) : List α := v.flatten

/-- A well-formed partition: every class is non-empty, and all members across all classes
are pairwise distinct (equivalently `v.flatten.Nodup`). -/
def PartOk (v : List (List α)) : Prop :=
  (∀ C ∈ v, C ≠ []) ∧ v.flatten.Nodup

/-- `a` and `b` lie in the same class of partition `v`. -/
def InSameClass (v : List (List α)) (a b : α) : Prop :=
  ∃ C ∈ v, a ∈ C ∧ b ∈ C

instance (v : List (List α)) (a b : α) : Decidable (InSameClass v a b) := by
  unfold InSameClass; infer_instance

/-- The unique class containing `a` (or `[]` if `a ∉ members v`). -/
def classOf (v : List (List α)) (a : α) : List α :=
  (v.find? (fun C => decide (a ∈ C))).getD []

/-- Sum of class sizes equals total member count (`n = Σ |C|`). -/
theorem sum_sizes_eq_members (v : List (List α)) :
    (v.map List.length).sum = (members v).length := by
  induction v with
  | nil => rfl
  | cons C rest ih => simp only [members, List.flatten_cons, List.map_cons, List.sum_cons, List.length_append]; rw [ih]; rfl

/-- In a `PartOk` partition, a member `a` belongs to at most one class (so any two classes
containing `a` are equal). -/
theorem partOk_class_unique {v : List (List α)} (hp : PartOk v)
    {C₁ C₂ : List α} {a : α} (h1 : C₁ ∈ v) (h2 : C₂ ∈ v) (ha1 : a ∈ C₁) (ha2 : a ∈ C₂) :
    C₁ = C₂ := by
  induction v with
  | nil => cases h1
  | cons D rest ih =>
    have hnd := List.nodup_append.mp (by simpa [List.flatten_cons] using hp.2)
    have hpt : PartOk rest := ⟨fun C hC => hp.1 C (List.mem_cons_of_mem _ hC), hnd.2.1⟩
    rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
    · rfl
    · exfalso
      have ha_flat : a ∈ rest.flatten := List.mem_flatten.mpr ⟨C₂, h2', ha2⟩
      exact hnd.2.2 a ha1 a ha_flat rfl
    · exfalso
      have ha_flat : a ∈ rest.flatten := List.mem_flatten.mpr ⟨C₁, h1', ha1⟩
      exact hnd.2.2 a ha2 a ha_flat rfl
    · exact ih hpt h1' h2'

/-- **`same_equiv`**: on members of a `PartOk` partition, `InSameClass v` is reflexive,
symmetric, and transitive. -/
theorem same_refl {v : List (List α)} {a : α} (ha : a ∈ members v) :
    InSameClass v a a := by
  obtain ⟨C, hCv, haC⟩ := List.mem_flatten.mp ha
  exact ⟨C, hCv, haC, haC⟩

theorem same_symm {v : List (List α)} {a b : α} (h : InSameClass v a b) :
    InSameClass v b a := by
  obtain ⟨C, hCv, ha, hb⟩ := h
  exact ⟨C, hCv, hb, ha⟩

theorem same_trans {v : List (List α)} (hp : PartOk v) {a b c : α}
    (hab : InSameClass v a b) (hbc : InSameClass v b c) :
    InSameClass v a c := by
  obtain ⟨C₁, h1, ha1, hb1⟩ := hab
  obtain ⟨C₂, h2, hb2, hc2⟩ := hbc
  have heq := partOk_class_unique hp h1 h2 hb1 hb2
  subst heq
  exact ⟨C₁, h1, ha1, hc2⟩

theorem same_equiv {v : List (List α)} (hp : PartOk v) :
    (∀ a ∈ members v, InSameClass v a a) ∧
    (∀ a b, InSameClass v a b → InSameClass v b a) ∧
    (∀ a b c, InSameClass v a b → InSameClass v b c → InSameClass v a c) :=
  ⟨fun _ h => same_refl h, fun _ _ h => same_symm h, fun _ _ _ h1 h2 => same_trans hp h1 h2⟩

/-- Inserting a fresh element `q ∉ members v` as `[q] :: v` preserves `PartOk`. -/
theorem partOk_insert {v : List (List α)} {q : α} (hp : PartOk v) (hq : q ∉ members v) :
    PartOk ([q] :: v) := by
  refine ⟨fun C hC => ?_, ?_⟩
  · rcases List.mem_cons.mp hC with rfl | hm
    · exact List.cons_ne_nil q []
    · exact hp.1 C hm
  · simp only [List.flatten_cons, List.cons_append, List.nil_append, List.nodup_cons]
    exact ⟨hq, hp.2⟩

/-- Merging two distinct classes `A` and `B` of a partition `v` into `(A ++ B) :: rest`
(where `rest = v.filter (fun C => C ≠ A && C ≠ B)`). -/
def mergePart (v : List (List α)) (A B : List α) : List (List α) :=
  (A ++ B) :: v.filter (fun C => decide (C ≠ A ∧ C ≠ B))

private theorem nodup_flatten_filter {v : List (List α)} (p : List α → Bool)
    (hnd : v.flatten.Nodup) : (v.filter p).flatten.Nodup := by
  induction v with
  | nil => exact List.nodup_nil
  | cons C rest ih =>
    have h := List.nodup_append.mp (by simpa [List.flatten_cons] using hnd)
    have ihr := ih h.2.1
    simp only [List.filter_cons]
    cases p C
    · exact ihr
    · simp only [↓reduceIte, List.flatten_cons, List.nodup_append]
      refine ⟨h.1, ihr, fun x hx y hy => ?_⟩
      obtain ⟨D, hD, hyD⟩ := List.mem_flatten.mp hy
      exact h.2.2 x hx y (List.mem_flatten.mpr ⟨D, (List.mem_filter.mp hD).1, hyD⟩)

private theorem nodup_classes_of_partOk {v : List (List α)} (hp : PartOk v) : v.Nodup := by
  induction v with
  | nil => exact List.nodup_nil
  | cons C rest ih =>
    have h := List.nodup_append.mp (by simpa [List.flatten_cons] using hp.2)
    have hpt : PartOk rest := ⟨fun D hD => hp.1 D (List.mem_cons_of_mem _ hD), h.2.1⟩
    refine List.nodup_cons.mpr ⟨fun hCr => ?_, ih hpt⟩
    cases hCeq : C with
    | nil => exact hp.1 C List.mem_cons_self hCeq
    | cons x xs =>
      have hx : x ∈ C := hCeq ▸ List.mem_cons_self
      exact h.2.2 x hx x (List.mem_flatten.mpr ⟨C, hCr, hx⟩) rfl

private theorem disj_of_ne_in_partOk {v : List (List α)} (hp : PartOk v)
    {C₁ C₂ : List α} (h1 : C₁ ∈ v) (h2 : C₂ ∈ v) (hne : C₁ ≠ C₂) {x : α}
    (hx1 : x ∈ C₁) (hx2 : x ∈ C₂) : False :=
  hne (partOk_class_unique hp h1 h2 hx1 hx2)

private theorem nodup_class_of_partOk {v : List (List α)} (hp : PartOk v)
    {C : List α} (hC : C ∈ v) : C.Nodup := by
  induction v with
  | nil => cases hC
  | cons D rest ih =>
    have h := List.nodup_append.mp (by simpa [List.flatten_cons] using hp.2)
    rcases List.mem_cons.mp hC with rfl | hm
    · exact h.1
    · exact ih ⟨fun E hE => hp.1 E (List.mem_cons_of_mem _ hE), h.2.1⟩ hm

/-- Merging two distinct classes `A, B ∈ v` preserves `PartOk`. -/
theorem partOk_merge {v : List (List α)} (hp : PartOk v)
    {A B : List α} (hA : A ∈ v) (hB : B ∈ v) (hAB : A ≠ B) :
    PartOk (mergePart v A B) := by
  refine ⟨fun C hC => ?_, ?_⟩
  · rcases List.mem_cons.mp hC with rfl | hrest
    · intro hnil
      exact hp.1 A hA (List.append_eq_nil_iff.mp hnil).1
    · exact hp.1 C (List.mem_filter.mp hrest).1
  · simp only [mergePart, List.flatten_cons, List.nodup_append]
    refine ⟨?_, nodup_flatten_filter _ hp.2, fun x hx y hy heq => ?_⟩
    · exact ⟨nodup_class_of_partOk hp hA, nodup_class_of_partOk hp hB,
        fun x hx y hy e => disj_of_ne_in_partOk hp hA hB hAB hx (e ▸ hy)⟩
    · subst heq
      obtain ⟨D, hDf, hxD⟩ := List.mem_flatten.mp hy
      have ⟨hDv, hDne⟩ := List.mem_filter.mp hDf
      have ⟨hDA, hDB⟩ := of_decide_eq_true hDne
      rcases List.mem_append.mp hx with hxA | hxB
      · exact disj_of_ne_in_partOk hp hDv hA hDA hxD hxA
      · exact disj_of_ne_in_partOk hp hDv hB hDB hxD hxB

/-- Merging two distinct classes preserves the member set identically. -/
theorem mem_members_merge {v : List (List α)} {A B : List α} (hA : A ∈ v) (hB : B ∈ v) {x : α} :
    x ∈ members (mergePart v A B) ↔ x ∈ members v := by
  simp only [members, mergePart, List.flatten_cons, List.mem_append, List.mem_flatten]
  constructor
  · rintro ((hxA | hxB) | ⟨D, hDf, hxD⟩)
    · exact ⟨A, hA, hxA⟩
    · exact ⟨B, hB, hxB⟩
    · exact ⟨D, (List.mem_filter.mp hDf).1, hxD⟩
  · rintro ⟨D, hDv, hxD⟩
    by_cases hDA : D = A
    · subst hDA; exact Or.inl (Or.inl hxD)
    · by_cases hDB : D = B
      · subst hDB; exact Or.inl (Or.inr hxD)
      · exact Or.inr ⟨D, List.mem_filter.mpr ⟨hDv, decide_eq_true ⟨hDA, hDB⟩⟩, hxD⟩

/-- **`same_union`**: after merging distinct classes `A` (containing `a`) and `B` (containing `b`),
`x` and `y` share a class iff they already did, or one was with `a` and the other with `b`. -/
theorem same_union {v : List (List α)} (hp : PartOk v)
    {A B : List α} {a b : α} (hA : A ∈ v) (hB : B ∈ v) (_hAB : A ≠ B)
    (ha : a ∈ A) (hb : b ∈ B) {x y : α} :
    InSameClass (mergePart v A B) x y ↔
      InSameClass v x y ∨
      (InSameClass v x a ∧ InSameClass v y b) ∨
      (InSameClass v x b ∧ InSameClass v y a) := by
  constructor
  · rintro ⟨C, hCm, hxC, hyC⟩
    rcases List.mem_cons.mp hCm with rfl | hCf
    · rcases List.mem_append.mp hxC with hxA | hxB <;> rcases List.mem_append.mp hyC with hyA | hyB
      · exact Or.inl ⟨A, hA, hxA, hyA⟩
      · exact Or.inr (Or.inl ⟨⟨A, hA, hxA, ha⟩, ⟨B, hB, hyB, hb⟩⟩)
      · exact Or.inr (Or.inr ⟨⟨B, hB, hxB, hb⟩, ⟨A, hA, hyA, ha⟩⟩)
      · exact Or.inl ⟨B, hB, hxB, hyB⟩
    · exact Or.inl ⟨C, (List.mem_filter.mp hCf).1, hxC, hyC⟩
  · rintro (⟨C, hCv, hxC, hyC⟩ | ⟨⟨C₁, h1, hx1, ha1⟩, ⟨C₂, h2, hy2, hb2⟩⟩ | ⟨⟨C₁, h1, hx1, hb1⟩, ⟨C₂, h2, hy2, ha2⟩⟩)
    · by_cases hCA : C = A
      · exact ⟨A ++ B, List.mem_cons_self, List.mem_append_left _ (hCA ▸ hxC), List.mem_append_left _ (hCA ▸ hyC)⟩
      · by_cases hCB : C = B
        · exact ⟨A ++ B, List.mem_cons_self, List.mem_append_right _ (hCB ▸ hxC), List.mem_append_right _ (hCB ▸ hyC)⟩
        · exact ⟨C, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hCv, decide_eq_true ⟨hCA, hCB⟩⟩), hxC, hyC⟩
    · have e1 := partOk_class_unique hp h1 hA ha1 ha
      have e2 := partOk_class_unique hp h2 hB hb2 hb
      exact ⟨A ++ B, List.mem_cons_self, List.mem_append_left _ (e1 ▸ hx1), List.mem_append_right _ (e2 ▸ hy2)⟩
    · have e1 := partOk_class_unique hp h1 hB hb1 hb
      have e2 := partOk_class_unique hp h2 hA ha2 ha
      exact ⟨A ++ B, List.mem_cons_self, List.mem_append_right _ (e1 ▸ hx1), List.mem_append_left _ (e2 ▸ hy2)⟩

private theorem length_filter_ne_one {ys : List (List α)} {E : List α}
    (hndy : ys.Nodup) (hEy : E ∈ ys) :
    (ys.filter (fun D => decide (D ≠ E))).length + 1 = ys.length := by
  induction ys with
  | nil => cases hEy
  | cons x xs' ihx =>
    have ⟨hxn, hndx⟩ := List.nodup_cons.mp hndy
    simp only [List.filter_cons]
    rcases List.mem_cons.mp hEy with rfl | hEx
    · have hself : xs'.filter (fun D => decide (D ≠ E)) = xs' :=
        List.filter_eq_self.mpr (fun D hD => decide_eq_true (fun e => hxn (e ▸ hD)))
      have hff : decide (E ≠ E) = false := decide_eq_false (fun h => h rfl)
      rw [hff, if_neg (by decide), hself]; simp
    · have hxne : x ≠ E := fun e => hxn (e ▸ hEx)
      have := ihx hndx hEx
      simp only [decide_eq_true hxne, ↓reduceIte, List.length_cons]; omega

private theorem length_filter_ne_two {xs : List (List α)} {A B : List α}
    (hnd : xs.Nodup) (hA : A ∈ xs) (hB : B ∈ xs) (hAB : A ≠ B) :
    (xs.filter (fun C => decide (C ≠ A ∧ C ≠ B))).length + 2 = xs.length := by
  induction xs with
  | nil => cases hA
  | cons x rest ih =>
    have ⟨hxn, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [List.filter_cons]
    rcases List.mem_cons.mp hA with hAx | hA' <;> rcases List.mem_cons.mp hB with hBx | hB'
    · exact absurd (hAx.trans hBx.symm) hAB
    · subst hAx
      have h1 : rest.filter (fun D => decide (D ≠ A ∧ D ≠ B)) = rest.filter (fun D => decide (D ≠ B)) :=
        List.filter_congr (fun D hD => by have hDA : D ≠ A := fun e => hxn (e ▸ hD); simp [hDA])
      have h2 := length_filter_ne_one hnd' hB'
      have hff : decide (A ≠ A ∧ A ≠ B) = false := decide_eq_false (fun h => h.1 rfl)
      rw [hff, if_neg (by decide), h1, List.length_cons]; omega
    · subst hBx
      have h1 : rest.filter (fun D => decide (D ≠ A ∧ D ≠ B)) = rest.filter (fun D => decide (D ≠ A)) :=
        List.filter_congr (fun D hD => by have hDB : D ≠ B := fun e => hxn (e ▸ hD); simp [hDB])
      have h2 := length_filter_ne_one hnd' hA'
      have hff : decide (B ≠ A ∧ B ≠ B) = false := decide_eq_false (fun h => h.2 rfl)
      rw [hff, if_neg (by decide), h1, List.length_cons]; omega
    · have hxA : x ≠ A := fun e => hxn (e ▸ hA')
      have hxB : x ≠ B := fun e => hxn (e ▸ hB')
      have hcond : decide (x ≠ A ∧ x ≠ B) = true := decide_eq_true ⟨hxA, hxB⟩
      have := ih hnd' hA' hB'
      simp only [hcond, ↓reduceIte, List.length_cons]; omega

/-- **`nclass_union`**: merging two distinct classes lowers the class count by exactly 1. -/
theorem nclass_union {v : List (List α)} (hp : PartOk v)
    {A B : List α} (hA : A ∈ v) (hB : B ∈ v) (hAB : A ≠ B) :
    (mergePart v A B).length + 1 = v.length := by
  simp only [mergePart, List.length_cons]
  have h := length_filter_ne_two (nodup_classes_of_partOk hp) hA hB hAB
  omega

private theorem length_le_of_nodup_sub : ∀ {xs ys : List α},
    xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: rest, ys, hnd, hsub => by
    have ⟨hxn, hndr⟩ := List.nodup_cons.mp hnd
    have hxys : x ∈ ys := hsub x List.mem_cons_self
    have hsub' : ∀ z ∈ rest, z ∈ ys.erase x := fun z hz => by
      have hne : z ≠ x := fun e => hxn (e ▸ hz)
      exact (List.mem_erase_of_ne hne).mpr (hsub z (List.mem_cons_of_mem _ hz))
    have ih := length_le_of_nodup_sub hndr hsub'
    have her : (ys.erase x).length + 1 = ys.length := by
      rw [List.length_erase_of_mem hxys]
      cases ys with
      | nil => cases hxys
      | cons _ _ => simp
    simp only [List.length_cons]; omega

/-- Merging two distinct classes preserves total member count. -/
theorem n_union {v : List (List α)} (hp : PartOk v)
    {A B : List α} (hA : A ∈ v) (hB : B ∈ v) (hAB : A ≠ B) :
    (members (mergePart v A B)).length = (members v).length := by
  have hnd1 := (partOk_merge hp hA hB hAB).2
  have hnd2 := hp.2
  have h1 := length_le_of_nodup_sub hnd1 (fun _ hx => (mem_members_merge hA hB).mp hx)
  have h2 := length_le_of_nodup_sub hnd2 (fun _ hx => (mem_members_merge hA hB).mpr hx)
  unfold members at *; omega

end model

end Amcc.Gen.Ufind
