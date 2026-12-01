import Amcc.Logic.Path
import Amcc.Logic.Fresh

/-!
# Objects of a generated database, and the frame law by object and name

Every field a generated database's representation reads, and every field a
generated function writes, is a field of one of four kinds of object (`Obj`):

* a row: heap block `b`, the rows a `Tpool` hands out (`Tpool.rowP b`);
* the root global `g`;
* element `i` of an inline array `f` of a row or of the root (`Inlary`);
* element `i` of an array block `b` (a `Tary`'s rows).

`ofp_clash`: the paths of two object fields overlap only when they are the
same field of the same object, or one is a row's (or the root's) inline array
field `f` and the other a field of one of that array's elements.

`keep` is the frame law: an operation that writes only object fields `WS`
(and whole blocks `WB`, each new or an array of records named in `A`, an
index's slot records) keeps every property that reads only readable object
fields `RS`, none of which clashes with a written one and none of which is a
field named in `A` of an array element (`AFree`). `keepB` lets the property
read whole `A`-record arrays too, provided they are not written whole.

Ported from the exchange's `Store/A/Paths.lean` (one schema, its slot names
fixed), here for every schema.
-/

namespace Amcc.View

open CSubset Amcc.Logic

/-- An object of a generated database. -/
inductive Obj where
  | row (b : Nat)
  | glob (g : Ident)
  /-- Element `i` of the inline array `f` of the row or global at root `r`. -/
  | inl (r : Root) (f : Ident) (i : Nat)
  /-- Embedded struct chain `r.f.fs...` inside the row or global at root `r`. -/
  | sub (r : Root) (f : Ident) (fs : List Ident)
  /-- Element `i` of the array block `b`. -/
  | elem (b i : Nat)
  deriving DecidableEq

def Obj.path : Obj → Path
  | .row b => ⟨.blk b, []⟩
  | .glob g => ⟨.glob g, []⟩
  | .inl r f i => ⟨r, [.fld f, .idx i]⟩
  | .sub r f fs => ⟨r, .fld f :: fs.map .fld⟩
  | .elem b i => ⟨.blk b, [.idx i]⟩

@[simp] theorem Obj.path_row (b : Nat) : (Obj.row b).path = ⟨.blk b, []⟩ := rfl
@[simp] theorem Obj.path_glob (g : Ident) : (Obj.glob g).path = ⟨.glob g, []⟩ := rfl
@[simp] theorem Obj.path_inl (r : Root) (f : Ident) (i : Nat) : (Obj.inl r f i).path = ⟨r, [.fld f, .idx i]⟩ := rfl
@[simp] theorem Obj.path_sub (r : Root) (f : Ident) (fs : List Ident) :
    (Obj.sub r f fs).path = ⟨r, .fld f :: fs.map .fld⟩ := rfl
@[simp] theorem Obj.path_elem (b i : Nat) : (Obj.elem b i).path = ⟨.blk b, [.idx i]⟩ := rfl

/-- The row or global whose storage starts at root `r`. -/
def Obj.base : Root → Obj
  | .blk b => .row b
  | .glob g => .glob g
  | .ro g => .glob g

/-- `y` is a `.sub` object whose struct chain starts with `(x, f)` (on `Obj.base r` or an outer `.sub`). -/
def SubClash (x : Obj) (f : Ident) (y : Obj) : Prop :=
  match y with
  | .sub r f2 fs2 =>
    (x = Obj.base r ∧ f = f2) ∨
    (∃ f1 fs1, x = .sub r f1 fs1 ∧ (f1 :: fs1 ++ [f]).isPrefixOf (f2 :: fs2) = true)
  | _ => False

/-- Two object fields whose paths may overlap. -/
def Clash (x : Obj) (f : Ident) (y : Obj) (g : Ident) : Prop :=
  (x = y ∧ f = g) ∨
  (∃ r i, x = Obj.base r ∧ y = .inl r f i) ∨
  (∃ r i, y = Obj.base r ∧ x = .inl r g i) ∨
  SubClash x f y ∨
  SubClash y g x

theorem clash_symm {x y : Obj} {f g : Ident} (h : Clash x f y g) : Clash y g x f := by
  rcases h with ⟨rfl, rfl⟩ | h | h | h | h
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

theorem isPrefixOf_cons_iff {a b : PathStep} {as bs : List PathStep} :
    (a :: as).isPrefixOf (b :: bs) = (a == b && as.isPrefixOf bs) := rfl

theorem isPrefixOf_map_fld (as bs : List Ident) :
    (as.map PathStep.fld).isPrefixOf (bs.map PathStep.fld) = as.isPrefixOf bs := by
  induction as generalizing bs with
  | nil => rfl
  | cons a as ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      simp only [List.map_cons, List.isPrefixOf, ih]
      by_cases h : a = b
      · subst h; simp
      · have h1 : (PathStep.fld a == PathStep.fld b) = false := beq_eq_false_iff_ne.mpr (fun e => h (PathStep.fld.inj e))
        have h2 : (a == b) = false := beq_eq_false_iff_ne.mpr h
        rw [h1, h2]

theorem prefix_append_singleton {α : Type} [DecidableEq α] {as bs : List α} {f g : α}
    (h : (as ++ [f]).isPrefixOf (bs ++ [g]) = true) :
    (as = bs ∧ f = g) ∨ (as ++ [f]).isPrefixOf bs = true := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil =>
      simp only [List.nil_append, List.isPrefixOf, Bool.and_true, beq_iff_eq] at h
      exact Or.inl ⟨rfl, h⟩
    | cons b bs =>
      simp only [List.nil_append, List.cons_append, List.isPrefixOf, Bool.and_true, beq_iff_eq] at h ⊢
      exact Or.inr h
  | cons a as ih =>
    cases bs with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.isPrefixOf, Bool.and_eq_true, beq_iff_eq] at h
      cases as <;> simp at h
    | cons b bs =>
      simp only [List.cons_append, List.isPrefixOf, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h2⟩ := h
      rcases ih h2 with ⟨rfl, rfl⟩ | h3
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (by simp [h3])

theorem fldPath_sub_steps (r : Root) (f : Ident) (fs : List Ident) (g : Ident) :
    (fldPath (Obj.sub r f fs).path g).steps = ((f :: fs) ++ [g]).map PathStep.fld := by
  simp [fldPath, Obj.path, List.map_append]

private theorem not_prefix_idx_map_fld (f : Ident) (i : Nat) (a : Ident) (ls : List Ident) :
    ([PathStep.fld f, .idx i, .fld a]).isPrefixOf (ls.map PathStep.fld) = false := by
  cases ls with
  | nil => rfl
  | cons l1 ls1 =>
    cases ls1 with
    | nil => simp [List.isPrefixOf]
    | cons l2 ls2 => simp [List.isPrefixOf]

private theorem not_prefix_map_fld_idx (f : Ident) (i : Nat) (a : Ident) (f1 : Ident) (fs1 : List Ident) (b : Ident) :
    (((f1 :: fs1) ++ [b]).map PathStep.fld).isPrefixOf [PathStep.fld f, .idx i, .fld a] = false := by
  cases fs1 with
  | nil => simp [List.isPrefixOf]
  | cons f2 fs2 => simp [List.isPrefixOf]

/-- **Object fields overlap only when they clash.** -/
theorem ofp_clash (x y : Obj) (f g : Ident)
    (h : (fldPath x.path f).overlaps (fldPath y.path g) = true) : Clash x f y g := by
  cases x with
  | row b1 =>
    cases y with
    | row b2 =>
      simp only [Obj.path, fldPath, Path.overlaps, List.nil_append, List.isPrefixOf,
        Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Root.blk.injEq, PathStep.fld.injEq,
        Bool.and_true] at h
      obtain ⟨rfl, h2⟩ := h
      rcases h2 with rfl | rfl <;> exact Or.inl ⟨rfl, rfl⟩
    | glob _ => simp [Obj.path, fldPath, Path.overlaps] at h
    | inl r a i =>
      simp only [Obj.path, fldPath, Path.overlaps, List.nil_append, List.cons_append, List.isPrefixOf,
        Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, PathStep.fld.injEq, Bool.and_true,
        Bool.and_false, Bool.false_eq_true, or_false] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inr (Or.inl ⟨.blk b1, i, rfl, rfl⟩)
    | sub r f2 fs2 =>
      simp only [Obj.path, fldPath, Path.overlaps, List.nil_append, List.cons_append, List.isPrefixOf,
        Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, PathStep.fld.injEq, Bool.and_true] at h
      obtain ⟨rfl, h2⟩ := h
      rcases h2 with rfl | ⟨rfl, h3⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))))
      · cases fs2 <;> simp at h3
    | elem b2 i2 =>
      simp [Obj.path, fldPath, Path.overlaps, List.isPrefixOf] at h
  | glob g1 =>
    cases y with
    | row _ => simp [Obj.path, fldPath, Path.overlaps] at h
    | glob g2 =>
      simp only [Obj.path, fldPath, Path.overlaps, List.nil_append, List.isPrefixOf,
        Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Root.glob.injEq, PathStep.fld.injEq,
        Bool.and_true] at h
      obtain ⟨rfl, h2⟩ := h
      rcases h2 with rfl | rfl <;> exact Or.inl ⟨rfl, rfl⟩
    | inl r a i =>
      simp only [Obj.path, fldPath, Path.overlaps, List.nil_append, List.cons_append, List.isPrefixOf,
        Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, PathStep.fld.injEq, Bool.and_true,
        Bool.and_false, Bool.false_eq_true, or_false] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inr (Or.inl ⟨.glob g1, i, rfl, rfl⟩)
    | sub r f2 fs2 =>
      simp only [Obj.path, fldPath, Path.overlaps, List.nil_append, List.cons_append, List.isPrefixOf,
        Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, PathStep.fld.injEq, Bool.and_true] at h
      obtain ⟨rfl, h2⟩ := h
      rcases h2 with rfl | ⟨rfl, h3⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))))
      · cases fs2 <;> simp at h3
    | elem _ _ => simp [Obj.path, fldPath, Path.overlaps] at h
  | inl r1 a1 i1 =>
    cases y with
    | row b2 =>
      simp only [Obj.path, fldPath, Path.overlaps, List.nil_append, List.cons_append, List.isPrefixOf,
        Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, PathStep.fld.injEq, Bool.and_true,
        Bool.and_false, Bool.false_eq_true, false_or] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inr (Or.inr (Or.inl ⟨.blk b2, i1, rfl, rfl⟩))
    | glob g2 =>
      simp only [Obj.path, fldPath, Path.overlaps, List.nil_append, List.cons_append, List.isPrefixOf,
        Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, PathStep.fld.injEq, Bool.and_true,
        Bool.and_false, Bool.false_eq_true, false_or] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inr (Or.inr (Or.inl ⟨.glob g2, i1, rfl, rfl⟩))
    | inl r2 a2 i2 =>
      simp only [Obj.path, fldPath, Path.overlaps, List.cons_append, List.nil_append, List.isPrefixOf,
        Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, PathStep.fld.injEq, PathStep.idx.injEq,
        Bool.and_true] at h
      obtain ⟨rfl, h2⟩ := h
      rcases h2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> exact Or.inl ⟨rfl, rfl⟩
    | sub r2 f2 fs2 =>
      have h' : r1 = r2 ∧
          (([PathStep.fld a1, .idx i1, .fld f]).isPrefixOf (((f2 :: fs2) ++ [g]).map PathStep.fld) = true ∨
           (((f2 :: fs2) ++ [g]).map PathStep.fld).isPrefixOf [PathStep.fld a1, .idx i1, .fld f] = true) := by
        simpa [Path.overlaps, fldPath_sub_steps, fldPath, Obj.path] using h
      rw [not_prefix_idx_map_fld, not_prefix_map_fld_idx] at h'
      simp at h'
    | elem b2 i2 =>
      simp [Obj.path, fldPath, Path.overlaps, List.isPrefixOf] at h
  | sub r1 f1 fs1 =>
    cases y with
    | row b2 =>
      simp only [Obj.path, fldPath, Path.overlaps, List.nil_append, List.cons_append, List.isPrefixOf,
        Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, PathStep.fld.injEq, Bool.and_true] at h
      obtain ⟨rfl, h2⟩ := h
      rcases h2 with ⟨rfl, h3⟩ | rfl
      · cases fs1 <;> simp at h3
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    | glob g2 =>
      simp only [Obj.path, fldPath, Path.overlaps, List.nil_append, List.cons_append, List.isPrefixOf,
        Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, PathStep.fld.injEq, Bool.and_true] at h
      obtain ⟨rfl, h2⟩ := h
      rcases h2 with ⟨rfl, h3⟩ | rfl
      · cases fs1 <;> simp at h3
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    | inl r2 a2 i2 =>
      have h' : r1 = r2 ∧
          ((((f1 :: fs1) ++ [f]).map PathStep.fld).isPrefixOf [PathStep.fld a2, .idx i2, .fld g] = true ∨
           ([PathStep.fld a2, .idx i2, .fld g]).isPrefixOf (((f1 :: fs1) ++ [f]).map PathStep.fld) = true) := by
        simpa [Path.overlaps, fldPath_sub_steps, fldPath, Obj.path] using h
      rw [not_prefix_map_fld_idx, not_prefix_idx_map_fld] at h'
      simp at h'
    | sub r2 f2 fs2 =>
      have h' : r1 = r2 ∧
          ((((f1 :: fs1) ++ [f]).map PathStep.fld).isPrefixOf (((f2 :: fs2) ++ [g]).map PathStep.fld) = true ∨
           (((f2 :: fs2) ++ [g]).map PathStep.fld).isPrefixOf (((f1 :: fs1) ++ [f]).map PathStep.fld) = true) := by
        simpa [Path.overlaps, fldPath_sub_steps, fldPath, Obj.path] using h
      obtain ⟨rfl, h2⟩ := h'
      rw [isPrefixOf_map_fld, isPrefixOf_map_fld] at h2
      rcases h2 with h2 | h2
      · rcases prefix_append_singleton h2 with ⟨he, rfl⟩ | hp
        · obtain ⟨rfl, rfl⟩ := List.cons.inj he
          exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨f1, fs1, rfl, hp⟩))))
      · rcases prefix_append_singleton h2 with ⟨he, rfl⟩ | hp
        · obtain ⟨rfl, rfl⟩ := List.cons.inj he
          exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨f2, fs2, rfl, hp⟩))))
    | elem b2 i2 =>
      simp [Obj.path, fldPath, Path.overlaps, List.isPrefixOf] at h
  | elem b1 i1 =>
    cases y with
    | elem b2 i2 =>
      simp only [Obj.path, fldPath, Path.overlaps, List.cons_append, List.nil_append, List.isPrefixOf,
        Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Root.blk.injEq, PathStep.idx.injEq,
        PathStep.fld.injEq, Bool.and_true] at h
      obtain ⟨rfl, h2⟩ := h
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact Or.inl ⟨rfl, rfl⟩
    | _ => simp [Obj.path, fldPath, Path.overlaps, List.isPrefixOf] at h

/-! ## Blocks written whole -/

section
variable (A : List Ident)

/-- A block an operation may write whole: new (at or past the counter), or an
array of records named in `A`, which holds no field of a row, the root, an
inline element, or an array element not named in `A`. -/
def BlkOK (m : Mem) (b : Nat) : Prop :=
  m.next ≤ b ∨ ∃ vs, readMem m ⟨.blk b, []⟩ = some (.arr vs) ∧ ∀ v ∈ vs, ElemV A v

/-- A field of an object that is no array element's field named in `A`. -/
def AFree (x : Obj) (g : Ident) : Prop := ∀ b i, x = .elem b i → g ∉ A

theorem AFree.row (a : Nat) (g : Ident) : AFree A (.row a) g := fun _ _ e => by cases e
theorem AFree.glob (a : Ident) (g : Ident) : AFree A (.glob a) g := fun _ _ e => by cases e
theorem AFree.inl (r : Root) (f : Ident) (i : Nat) (g : Ident) : AFree A (.inl r f i) g := fun _ _ e => by cases e
theorem AFree.sub (r : Root) (f : Ident) (fs : List Ident) (g : Ident) : AFree A (.sub r f fs) g := fun _ _ e => by cases e
theorem AFree.name {x : Obj} {g : Ident} (h : g ∉ A) : AFree A x g := fun _ _ _ => h

end

/-- **A readable field is not inside an array of records**, unless the path
indexes into the array and the field is one of the records'. -/
theorem fld_not_elemarr' {m : Mem} {b : Nat} {vs : List Value} (hb : readMem m ⟨.blk b, []⟩ = some (.arr vs))
    {F : List Ident} (hvs : ∀ v ∈ vs, ElemV F v) {x : Path} {f : Ident} (hx : (readMem m (fldPath x f)).isSome)
    (hf : ∀ i st, x.steps = .idx i :: st → f ∉ F) : x.root ≠ .blk b := by
  intro e
  rw [readMem_blk_root] at hb
  obtain ⟨r, st⟩ := x
  simp only at e hf; subst e
  simp only [readMem, Store.readPath, fldPath, Store.rootVal, Mem.toStore, hb] at hx
  cases st with
  | nil => simp [Value.getPath, Value.getStep] at hx
  | cons s st =>
    cases s with
    | fld g =>
      -- an array has no field: `getStep (.arr _) (.fld _) = none`
      simp [Value.getPath, Value.getStep] at hx
    | idx i =>
      have h := getPath_arr_elem_fld hvs (hf i st rfl) (.idx i :: st)
      simp only [List.cons_append] at h
      simp [h] at hx

theorem AFree.steps {A : List Ident} {x : Obj} {g : Ident} (h : AFree A x g) :
    ∀ i st, x.path.steps = .idx i :: st → g ∉ A := by
  intro i st e
  cases x with
  | row a => simp [Obj.path] at e
  | glob a => simp [Obj.path] at e
  | inl r f j => simp [Obj.path] at e
  | sub r f fs => simp [Obj.path] at e
  | elem a j => exact h a j rfl

/-- A readable `A`-free field is in no array of `A`-records. -/
theorem obj_not_arr {A : List Ident} {m : Mem} {b : Nat} {vs : List Value} (hb : readMem m ⟨.blk b, []⟩ = some (.arr vs))
    (hvs : ∀ v ∈ vs, ElemV A v) {x : Obj} {g : Ident}
    (hx : (readMem m (fldPath x.path g)).isSome) (hg : AFree A x g) : x.path.root ≠ .blk b :=
  fld_not_elemarr' hb hvs hx hg.steps

theorem readMem_root_lt {m : Mem} (hf : m.Fresh) {P : Path} {b : Nat} (hb : P.root = .blk b)
    (h : (readMem m P).isSome) : b < m.next := by
  apply hf.lt
  simp only [readMem, Store.readPath, Mem.toStore, hb, Store.rootVal] at h
  cases e : m.hp.get? b with
  | none => simp [e] at h
  | some v => rfl

/-- A readable field of an object is in no block an operation may write whole. -/
theorem blk_apart {A : List Ident} {m : Mem} (hf : m.Fresh) {b : Nat} (hb : BlkOK A m b) {x : Obj} {f : Ident}
    (hr : (readMem m (fldPath x.path f)).isSome) (hs : AFree A x f) :
    (⟨.blk b, []⟩ : Path).overlaps (fldPath x.path f) = false := by
  apply overlaps_of_root_ne
  intro e
  rcases hb with hb | ⟨vs, hvs, hp⟩
  · have := readMem_root_lt hf e.symm hr; omega
  · exact obj_not_arr hvs hp hr hs e.symm

/-! ## The frame law -/

/-- The paths of the object fields `S`. -/
def OFp (S : Obj → Ident → Prop) : Path → Prop := fun w => ∃ x f, S x f ∧ w = fldPath x.path f

/-- A footprint of object fields and whole blocks. -/
def WFp (S : Obj → Ident → Prop) (B : Nat → Prop) : Path → Prop := fun w =>
  OFp S w ∨ ∃ b, B b ∧ w = ⟨.blk b, []⟩

/-- No written field clashes with a read one. -/
def NoClash (WS RS : Obj → Ident → Prop) : Prop := ∀ x f y g, WS x f → RS y g → ¬ Clash x f y g

/-- **The frame law, by object and name.** -/
theorem keep {A : List Ident} {P : Mem → Prop} {RS WS : Obj → Ident → Prop} {WB : Nat → Prop} {W : Path → Prop}
    {m m' : Mem} (hR : ∀ m', (∀ r, OFp RS r → readMem m' r = readMem m r) → P m')
    (hw : PWrites W m m')
    (hW : ∀ w, W w → WFp WS WB w) (hd : NoClash WS RS)
    (hb : ∀ b, WB b → BlkOK A m b) (hr : ∀ y g, RS y g → (readMem m (fldPath y.path g)).isSome)
    (he : ∀ y g, RS y g → AFree A y g) (hf : m.Fresh) : P m' := by
  refine hR m' (fun r hrr => hw.2 r (fun w hww => ?_) (by obtain ⟨y, g, hy, rfl⟩ := hrr; exact hr y g hy))
  obtain ⟨y, g, hy, rfl⟩ := hrr
  rcases hW w hww with ⟨x, f, hx, rfl⟩ | ⟨b, hbb, rfl⟩
  · cases e : (fldPath x.path f).overlaps (fldPath y.path g) with
    | false => rfl
    | true => exact absurd (ofp_clash x y f g e) (hd x f y g hx hy)
  · exact blk_apart hf (hb b hbb) (hr y g hy) (he y g hy)

/-- **The frame law with blocks read.** As `keep`, for a property that also
reads whole blocks `RB`, each an array of `A`-records: every written object
has some readable `A`-free field (so it is in no such block) or is new. -/
theorem keepB {A : List Ident} {P : Mem → Prop} {RS WS : Obj → Ident → Prop} {RB WB : Nat → Prop}
    {W : Path → Prop} {m m' : Mem} (hR : ∀ m', (∀ r, WFp RS RB r → readMem m' r = readMem m r) → P m')
    (hw : PWrites W m m')
    (hW : ∀ w, W w → WFp WS WB w) (hd : NoClash WS RS)
    (hb : ∀ b, WB b → BlkOK A m b) (hr : ∀ y g, RS y g → (readMem m (fldPath y.path g)).isSome)
    (he : ∀ y g, RS y g → AFree A y g)
    (hrb : ∀ b, RB b → ∃ vs, readMem m ⟨.blk b, []⟩ = some (.arr vs) ∧ ∀ v ∈ vs, ElemV A v)
    (hwo : ∀ x f, WS x f → (∃ g, (readMem m (fldPath x.path g)).isSome ∧ AFree A x g) ∨
      ∃ b, x.path.root = .blk b ∧ m.next ≤ b)
    (hbb : ∀ b b', WB b → RB b' → b ≠ b')
    (hf : m.Fresh) : P m' := by
  refine hR m' (fun r hrr => hw.2 r (fun w hww => ?_) ?_)
  · rcases hrr with ⟨y, g, hy, rfl⟩ | ⟨b', hb', rfl⟩
    · rcases hW w hww with ⟨x, f, hx, rfl⟩ | ⟨b, hbb', rfl⟩
      · cases e : (fldPath x.path f).overlaps (fldPath y.path g) with
        | false => rfl
        | true => exact absurd (ofp_clash x y f g e) (hd x f y g hx hy)
      · exact blk_apart hf (hb b hbb') (hr y g hy) (he y g hy)
    · rcases hW w hww with ⟨x, f, hx, rfl⟩ | ⟨b, hbb', rfl⟩
      · obtain ⟨vs, hvs, hp⟩ := hrb b' hb'
        apply overlaps_of_root_ne
        rcases hwo x f hx with ⟨g, hg, hgs⟩ | ⟨b, hb0, hnx⟩
        · have := obj_not_arr hvs hp hg hgs
          simpa [fldPath] using this
        · have hlt := readMem_root_lt hf (P := ⟨.blk b', []⟩) rfl (by rw [hvs]; rfl)
          simp only [fldPath, hb0, ne_eq, Root.blk.injEq]
          omega
      · apply overlaps_of_root_ne
        simp only [ne_eq, Root.blk.injEq]
        exact hbb b b' hbb' hb'
  · rcases hrr with ⟨y, g, hy, rfl⟩ | ⟨b', hb', rfl⟩
    · exact hr y g hy
    · obtain ⟨vs, hvs, -⟩ := hrb b' hb'; rw [hvs]; rfl

end Amcc.View
