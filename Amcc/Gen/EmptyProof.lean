import Amcc.Gen.LlistProof
import Amcc.Gen.RbtreeProof
import Amcc.Gen.ThashC
import Amcc.Gen.BheapC
import Amcc.Gen.TaryC
import Amcc.Gen.InlaryProof
import Amcc.Gen.OhashC
import Amcc.Gen.UfindProof

/-!
# Zero is empty, for every index reftype

An owner whose index fields all hold zero — pointers `NULL`, counts `0` —
represents the empty index. That is what a new owner row holds: `Tpool`'s
`AllocMaybe` returns the row cleared (`Tpool.Cleared`), so a client starts a
new parent without proving anything about representations.

* `ZeroOn m o fs`: the owner's fields `fs` hold their zeros (`Z`: `NULL` or
  a `u32` zero).
* `Llist.rep_zero`, `Tr.rep_zero` (`Rbtree`), `Th.rep_zero` (`Thash`),
  `Oh.rep_zero` (open `Thash`), `Bh.rep_zero` (`Bheap`), `Tary.rep_zero`: each reftype's owner fields at
  zero give the empty view (`zeros` names them).
* `cleared_zeroOn`: in a cleared pool row, an index whose owner sits at
  steps `s` below the row (`[]` for the row itself, `[.fld g, .idx i]` for
  element `i` of an `Inlary` `g`) reads its zeros, when the clearing writes
  them there (`ZeroLeaves`, decidable per schema). With the lemmas above, every
  index inside a new row is empty, including those inside its `Inlary`
  elements (`inlary_steps`).
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.Empty

open CSubset Amcc.Logic Amcc.Gen

/-- A field's zero: a pointer's `NULL` or a count's `0`. -/
inductive Z where
  | null
  | zero
  deriving DecidableEq, Repr

def Z.val : Z → Value
  | .null => .null
  | .zero => .u32 0

/-- `v` is the zero `z`. -/
def isZ : Z → Value → Bool
  | .null, .null => true
  | .zero, .u32 k => k == 0
  | _, _ => false

theorem isZ_eq {z : Z} {v : Value} (h : isZ z v = true) : v = z.val := by
  cases z <;> cases v <;> simp_all [isZ, Z.val]

/-- The owner's fields `fs` hold their zeros. -/
def ZeroOn (m : Mem) (o : Path) (fs : List (Ident × Z)) : Prop := ∀ x ∈ fs, rdP m o x.1 = some x.2.val

theorem ZeroOn.rd {m : Mem} {o : Path} {fs : List (Ident × Z)} (h : ZeroOn m o fs) {f : Ident} {z : Z}
    (hf : (f, z) ∈ fs) : rdP m o f = some z.val := h _ hf

/-! ## The five reftypes -/

/-- `Llist`'s owner fields and their zeros. -/
def llistZ (c : FieldCtx) : List (Ident × Z) := [(c.pfN "head", .null), (c.pfN "tail", .null), (c.pfN "n", .zero)]

theorem sep_nil {o : Path} : ∀ x y, (x = o ∨ x ∈ ([] : List Path)) → (y = o ∨ y ∈ ([] : List Path)) → Sep x y := by
  intro x y hx hy
  simp only [List.not_mem_nil, or_false] at hx hy
  subst hx hy; exact Sep.refl _

/-- **`Llist`: zero is the empty list.** -/
theorem Llist.rep_zero {c : FieldCtx} {m : Mem} {o : Path} (h : ZeroOn m o (llistZ c)) : Llist.Rep c m o [] := by
  refine ⟨⟨fun _ => ⟨none, none, false⟩, ⟨none, none, 0⟩⟩, ⟨List.nodup_nil, rfl, rfl, rfl, trivial, trivial,
    fun q hq => absurd hq List.not_mem_nil⟩, ⟨⟨?_, ?_, ?_⟩, fun q hq => absurd hq List.not_mem_nil⟩,
    fun x y hx hy => sep_nil x y (by simpa using hx) (by simpa using hy)⟩
  · exact h.rd (z := .null) (by simp [llistZ])
  · exact h.rd (z := .null) (by simp [llistZ])
  · exact h.rd (z := .zero) (by simp [llistZ])

/-- `Rbtree`'s owner fields and their zeros. -/
def rbtreeZ (t : RbtreeC.Tr) : List (Ident × Z) := [(t.root, .null), (t.cnt, .zero), (t.head, .null), (t.tail, .null)]

/-- **`Rbtree`: zero is the empty tree.** -/
theorem Tr.rep_zero {t : RbtreeC.Tr} {m : Mem} {o : Path} (h : ZeroOn m o (rbtreeZ t)) : t.Rep m o [] := by
  have hroot : rdP m o t.root = some .null := h.rd (z := .null) (by simp [rbtreeZ])
  have hcnt : rdP m o t.cnt = some (.u32 0) := h.rd (z := .zero) (by simp [rbtreeZ])
  have hhead : rdP m o t.head = some .null := h.rd (z := .null) (by simp [rbtreeZ])
  have htail : rdP m o t.tail = some .null := h.rd (z := .null) (by simp [rbtreeZ])
  refine ⟨⟨⟨.leaf, ⟨trivial, ?_, List.nodup_nil, List.Pairwise.nil⟩, rfl⟩, ⟨?_, trivial, ?_, List.nodup_nil⟩, ?_⟩,
    ⟨⟨none, by rw [hroot]; rfl⟩, ⟨0, hcnt⟩, ⟨none, by rw [hhead]; rfl⟩, ⟨none, by rw [htail]; rfl⟩,
      fun a ha => absurd ha List.not_mem_nil, fun a ha => absurd ha List.not_mem_nil,
      fun a ha => absurd ha List.not_mem_nil⟩,
    fun x y hx hy => sep_nil x y hx hy, fun a ha => absurd ha List.not_mem_nil⟩
  · simp [RbtreeC.Tr.sproj, RbtreeC.Lens.heapOf, hroot, Rbtree.dP, Rbtree.Tree.Bt.ptr, RbtreeC.decPtr]
  · simp [RbtreeC.Tr.sproj, hhead, Rbtree.dP, RbtreeC.decPtr, Rbtree.Side.Seg]
  · simp [RbtreeC.Tr.sproj, htail, Rbtree.dP, RbtreeC.decPtr]
  · simp [RbtreeC.Tr.sproj, RbtreeC.Lens.heapOf, hcnt, Rbtree.dC]

/-- `Thash`'s owner fields and their zeros. -/
def thashZ (t : ThashC.Th) : List (Ident × Z) := [(t.bE, .null), (t.bN, .zero), (t.cnt, .zero)]

/-- **`Thash`: zero is the empty set** — no bucket block yet. -/
theorem Th.rep_zero {t : ThashC.Th} {m : Mem} {o : Path} (h : ZeroOn m o (thashZ t)) : t.Rep m o [] :=
  ⟨0, [], h.rd (z := .zero) (by simp [thashZ]), h.rd (z := .zero) (by simp [thashZ]),
    Or.inl ⟨rfl, h.rd (z := .null) (by simp [thashZ]), rfl⟩, List.Perm.nil, List.nodup_nil,
    fun r hr => absurd hr List.not_mem_nil, List.Pairwise.nil, fun x y hx hy => sep_nil x y hx hy, by decide⟩

/-- A `Thash` over any key (`ThashC.G`: a string key, or `unique:N`): the
owner fields and their zeros. -/
def thashGZ (t : ThashC.G) : List (Ident × Z) := [(t.bE, .null), (t.bN, .zero), (t.cnt, .zero)]

/-- **`Thash` over any key: zero is the empty set.** -/
theorem G.rep_zero {t : ThashC.G} {m : Mem} {o : Path} (h : ZeroOn m o (thashGZ t)) : t.Rep m o [] :=
  ⟨0, [], h.rd (z := .zero) (by simp [thashGZ]), h.rd (z := .zero) (by simp [thashGZ]),
    Or.inl ⟨rfl, h.rd (z := .null) (by simp [thashGZ]), rfl⟩, List.Perm.nil, List.nodup_nil,
    fun r hr => absurd hr List.not_mem_nil, fun _ => List.Pairwise.nil, fun x y hx hy => sep_nil x y hx hy, by decide⟩

/-- The open-addressed `Thash`'s owner fields and their zeros. -/
def ohashZ (t : OhashC.Oh) : List (Ident × Z) := [(t.sE, .null), (t.sN, .zero), (t.cnt, .zero)]

/-- **Open `Thash`: zero is the empty set** — no slot array yet. -/
theorem Oh.rep_zero {t : OhashC.Oh} {m : Mem} {o : Path} (h : ZeroOn m o (ohashZ t)) : t.Rep m o [] :=
  ⟨0, [], h.rd (z := .zero) (by simp [ohashZ]), h.rd (z := .zero) (by simp [ohashZ]),
    Or.inl ⟨rfl, h.rd (z := .null) (by simp [ohashZ]), rfl⟩, fun r hr => absurd hr List.not_mem_nil,
    List.Pairwise.nil, fun x y hx hy => sep_nil x y hx hy, by decide⟩

/-- `Bheap`'s owner fields and their zeros. -/
def bheapZ (t : BheapC.Bh) : List (Ident × Z) := [(t.eE, .null), (t.nN, .zero), (t.mX, .zero)]

/-- **`Bheap`: zero is the empty heap** — no array yet. -/
theorem Bh.rep_zero {t : BheapC.Bh} {m : Mem} {o : Path} (h : ZeroOn m o (bheapZ t)) : t.Rep m o [] :=
  ⟨[], 0, h.rd (z := .zero) (by simp [bheapZ]), h.rd (z := .zero) (by simp [bheapZ]),
    Or.inl ⟨rfl, h.rd (z := .null) (by simp [bheapZ])⟩, Nat.le_refl _, by decide, List.Perm.nil, List.nodup_nil,
    fun r hr => absurd hr List.not_mem_nil, fun r hr => absurd hr List.not_mem_nil,
    fun i hi _ _ ha => by simp at ha, fun x y hx hy => sep_nil x y hx hy, by decide⟩

/-- `Tary`'s owner fields and their zeros. -/
def taryZ (c : FieldCtx) : List (Ident × Z) := [(Tary.eF c, .null), (Tary.nF c, .zero), (Tary.mF c, .zero)]

/-- **`Tary`: zero is the empty array** — no block yet. -/
theorem Tary.rep_zero {c : FieldCtx} {structs : List StructDef} {m : Mem} {o : Path} (h : ZeroOn m o (taryZ c)) :
    Tary.RepB c structs m o none 0 [] :=
  ⟨h.rd (z := .zero) (by simp [taryZ]), h.rd (z := .zero) (by simp [taryZ]), h.rd (z := .null) (by simp [taryZ]),
    Nat.le_refl _, (by decide), (fun _ => rfl), (fun b hb => by cases hb), (fun b hb => by cases hb)⟩

/-- `Ufind`'s owner fields and their zeros (card `ufind`). -/
def ufindZ (c : FieldCtx) : List (Ident × Z) := [(c.pfN "n", .zero), (c.pfN "nclass", .zero)]

/-- **`Ufind`: zero is the empty partition.** -/
theorem Ufind.rep_zero {c : FieldCtx} {m : Mem} {o : Path} (h : ZeroOn m o (ufindZ c)) :
    Ufind.Rep c m o [] :=
  ⟨⟨fun _ => none, fun _ => 0, fun _ => 0⟩,
   ⟨⟨fun _ hC => (by cases hC), List.nodup_nil⟩, (by decide),
    fun _ hx => (by simp [Ufind.members] at hx),
    fun _ hx _ _ => (by simp [Ufind.members] at hx),
    fun _ hC => (by cases hC),
    fun _ hx => (by simp [Ufind.members] at hx)⟩,
   ⟨h.rd (z := .zero) (by simp [ufindZ]), h.rd (z := .zero) (by simp [ufindZ]),
    fun _ hx => (by simp [Ufind.members] at hx)⟩,
   fun x y hx hy => sep_nil x y (by simpa [Ufind.members] using hx) (by simpa [Ufind.members] using hy)⟩

/-! ## A cleared row -/

/-- The clearing of `e` writes the zeros `fs` at the owner reached by steps `s`. -/
def ZeroLeaves (structs : List StructDef) (e : Ident) (s : List PathStep) (fs : List (Ident × Z)) : Prop :=
  ∀ x ∈ fs, ∃ w ∈ Tpool.Zw structs e, w.1 = s ++ [.fld x.1] ∧ isZ x.2 w.2.2 = true

instance (structs : List StructDef) (e : Ident) (s : List PathStep) (fs : List (Ident × Z)) :
    Decidable (ZeroLeaves structs e s fs) := by unfold ZeroLeaves; exact inferInstance

/-- **In a cleared row**, the owner at steps `s` reads the zeros the clearing
wrote there. -/
theorem cleared_zeroOn {c : FieldCtx} {structs : List StructDef} {m : Mem} {b : Nat}
    (hcl : Tpool.Cleared c structs m b) {s : List PathStep} {fs : List (Ident × Z)}
    (hz : ZeroLeaves structs c.elem s fs) : ZeroOn m (pathApp (Tpool.rowP b) s) fs := by
  intro x hx
  obtain ⟨w, hw, hp, hzv⟩ := hz x hx
  have h := hcl w hw
  rw [hp, isZ_eq hzv] at h
  exact h

/-- Element `i` of an `Inlary` `g` of the row is the owner at steps `[.fld g, .idx i]`. -/
theorem inlary_steps (b : Nat) (g : Ident) (i : Nat) :
    Inlary.elemP (Tpool.rowP b) g i = pathApp (Tpool.rowP b) [.fld g, .idx i] := rfl

end Amcc.Gen.Empty
