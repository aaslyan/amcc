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
  /-- Element `i` of the array block `b`. -/
  | elem (b i : Nat)
  deriving DecidableEq

def Obj.path : Obj → Path
  | .row b => ⟨.blk b, []⟩
  | .glob g => ⟨.glob g, []⟩
  | .inl r f i => ⟨r, [.fld f, .idx i]⟩
  | .elem b i => ⟨.blk b, [.idx i]⟩

@[simp] theorem Obj.path_row (b : Nat) : (Obj.row b).path = ⟨.blk b, []⟩ := rfl
@[simp] theorem Obj.path_glob (g : Ident) : (Obj.glob g).path = ⟨.glob g, []⟩ := rfl
@[simp] theorem Obj.path_inl (r : Root) (f : Ident) (i : Nat) : (Obj.inl r f i).path = ⟨r, [.fld f, .idx i]⟩ := rfl
@[simp] theorem Obj.path_elem (b i : Nat) : (Obj.elem b i).path = ⟨.blk b, [.idx i]⟩ := rfl

/-- The row or global whose storage starts at root `r`. -/
def Obj.base : Root → Obj
  | .blk b => .row b
  | .glob g => .glob g
  | .ro g => .glob g

/-- Two object fields whose paths may overlap. -/
def Clash (x : Obj) (f : Ident) (y : Obj) (g : Ident) : Prop :=
  (x = y ∧ f = g) ∨ (∃ r i, x = Obj.base r ∧ y = .inl r f i) ∨ (∃ r i, y = Obj.base r ∧ x = .inl r g i)

theorem clash_symm {x y : Obj} {f g : Ident} (h : Clash x f y g) : Clash y g x f := by
  rcases h with ⟨rfl, rfl⟩ | h | h
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

theorem isPrefixOf_cons_iff {a b : PathStep} {as bs : List PathStep} :
    (a :: as).isPrefixOf (b :: bs) = (a == b && as.isPrefixOf bs) := rfl

/-- **Object fields overlap only when they clash.** -/
theorem ofp_clash (x y : Obj) (f g : Ident)
    (h : (fldPath x.path f).overlaps (fldPath y.path g) = true) : Clash x f y g := by
  cases x <;> cases y <;>
    simp [Obj.path, fldPath, Path.overlaps, List.isPrefixOf, Clash, Obj.base] at h ⊢ <;>
    first
    | done
    | (rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all; done)
    | (rcases h with h | h <;> simp_all; done)
    | (obtain ⟨rfl, h⟩ := h; rcases h with h | h <;> simp_all; done)
    | (obtain ⟨rfl, h⟩ := h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all; done)
    | (obtain ⟨rfl, h⟩ := h; first | (exact ⟨.blk _, _, rfl, by simp_all⟩) | (exact ⟨.glob _, _, rfl, by simp_all⟩) | (exact ⟨.ro _, _, rfl, by simp_all⟩))
    | (simp_all; done)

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
