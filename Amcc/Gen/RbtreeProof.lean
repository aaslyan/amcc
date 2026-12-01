import Amcc.Gen.RbtreeC
import Amcc.Gen.RbtreeSide
import Amcc.Gen.Calls

/-!
# `Rbtree`: the generated functions meet the model, for every field

The ordered list a memory holds at owner path `o` is read off it on its
rows (`sproj`): the tree is the nodes the rows hold (`RbtreeC.node`), the
root and size in the owner; the list is each row's `next`/`prev`/`in` fields
and the owner's `head` and `tail`. **`Rep t m o zs`**: that side satisfies
the model's invariant (`Side.SideOK`: the tree holds `zs` in key order, the
list threads `zs` ascending, the size is its length), its fields are
encoded where the C reads them, and the owner and the rows are pairwise the
same object or disjoint.

Ported from `Containers/OrdList/Proof.lean`. The C of `InsertImpl` and
`RemoveImpl` is the model's statement list (`Side.sideInsertF`,
`sideRemoveF`), the tree half through the tree functions' simulations
(`RbtreeC`), the list half statement by statement here, as there. What
changed in the port: the side is read on a list of rows, not on every block
(paths overlap, blocks do not), so each list write is a read over write
between separated objects (`IsP.wr`, `sproj_wrNext`, …) instead of a
block-wise `simp`; the tree functions' footprint (`PWrites`) shows they leave
the list and owner fields alone (`tree_keep`), which replaces the fresh-block
argument; and a footprint (`sideFp`) is part of each conclusion, for the
frame law.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Amcc.Gen.RbtreeC.Tr
open CSubset
variable (t : Tr)
abbrev next : Ident := Rbtree.N t.c
abbrev prev : Ident := Rbtree.P t.c
abbrev inl : Ident := Rbtree.I t.c
abbrev head : Ident := t.c.pfN "head"
abbrev tail : Ident := t.c.pfN "tail"
end Amcc.Gen.RbtreeC.Tr

namespace Amcc.Gen.Rbtree

open CSubset Amcc.Logic Amcc.Gen Amcc.Gen.RbtreeC
open Amcc.Gen.Rbtree.Tree (Heap Node Fld insertF treeRemoveF lbF Shape keyOf KeysEq Frame Ge)
open Amcc.Exec
open Amcc.Gen.Rbtree.Side (SideHeap SLink spliceF unlinkF sideInsertF sideRemoveF sideLbF SideOK Threaded
  setNextOrHead setPrevOrTail insertBy ahead)
open Amcc.Containers (upd upd_same upd_other nextAfter)

/-! ## Reading the side off memory -/

/-- A pointer field, `NULL` where it is not one. -/
def dP (o : Option Value) : Ptr := (decPtr o).getD none

/-- A flag, `false` where it is not one. -/
def dB : Option Value → Bool
  | some (.bool b) => b
  | _ => false

/-- A count, `0` where it is not one. -/
def dC : Option Value → Nat
  | some (.u32 c) => c.toNat
  | _ => 0

theorem dP_encPtr (v : Ptr) : dP (some (encPtr v)) = v := by cases v <;> rfl

theorem encPtr_none : encPtr none = .null := rfl

/-- A field holding an encoded pointer. -/
def IsP (o : Option Value) : Prop := ∃ v, o = some (encPtr v)
/-- A field holding a flag. -/
def IsB (o : Option Value) : Prop := ∃ b, o = some (.bool b)
/-- A field holding a count. -/
def IsU (o : Option Value) : Prop := ∃ c : UInt32, o = some (.u32 c)


/-- The owner and the rows, pairwise the same object or disjoint. -/
def SepOn (o : Path) (S : List Path) : Prop :=
  ∀ a b, (a = o ∨ a ∈ S) → (b = o ∨ b ∈ S) → Sep a b

end Amcc.Gen.Rbtree

namespace Amcc.Gen.RbtreeC.Tr

open CSubset Amcc.Logic Amcc.Gen Amcc.Gen.RbtreeC
open Amcc.Gen.Rbtree (dP dB dC IsP IsB IsU SepOn)
open Amcc.Gen.Rbtree.Side (SideHeap SLink SideOK)

variable (t : Tr)

/-- A listed row's list links; nothing off the rows. -/
def link (m : Mem) (S : List Path) (a : Path) : SLink Path :=
  if a ∈ S then ⟨dP (rdP m a t.next), dP (rdP m a t.prev), dB (rdP m a t.inl)⟩ else ⟨none, none, false⟩

/-- **The side memory holds on the rows `S`**, read off it. -/
def sproj (m : Mem) (o : Path) (S : List Path) : SideHeap Path :=
  ⟨Lens.heapOf t m S (dP (rdP m o t.root)) (dC (rdP m o t.cnt)), link t m S, dP (rdP m o t.head),
    dP (rdP m o t.tail)⟩

/-- A row's fields. -/
def rowFields : List Ident := [t.key, t.left, t.right, t.parent, t.red, t.next, t.prev, t.inl]

/-- The owner's fields. -/
def parFields : List Ident := [t.root, t.cnt, t.head, t.tail]

/-- The row fields a side function writes: all but the key. -/
def wFields : List Ident := [t.left, t.right, t.parent, t.red, t.next, t.prev, t.inl]

/-- **What a side function writes**: the rows' fields but the key, and the
owner's four. -/
def sideFp (o : Path) (S : List Path) : Path → Prop := fun w =>
  (∃ a f, a ∈ S ∧ f ∈ t.wFields ∧ w = fldPath a f) ∨ (∃ f, f ∈ t.parFields ∧ w = fldPath o f)

/-- **A usable field**: the row fields are distinct, the owner's fields are
distinct and none of the row fields. Decidable, and checked per schema. -/
def Valid : Prop := (t.rowFields ++ t.parFields).Nodup

instance : Decidable t.Valid := by unfold Valid; exact inferInstance

/-- Where the C reads: the owner's four fields hold a pointer, a count, a
pointer, a pointer; every listed row's list fields hold two pointers and a
flag. -/
structure Ok (m : Mem) (o : Path) (zs : List Path) : Prop where
  root : IsP (rdP m o t.root)
  cnt : IsU (rdP m o t.cnt)
  head : IsP (rdP m o t.head)
  tail : IsP (rdP m o t.tail)
  next : ∀ a ∈ zs, IsP (rdP m a t.next)
  prev : ∀ a ∈ zs, IsP (rdP m a t.prev)
  inl : ∀ a ∈ zs, IsB (rdP m a t.inl)

/-- **Memory `m` holds the ordered list `zs` at owner `o`**: the model's
invariant on the view, the fields' shapes, the owner and rows separated, and
every listed row's membership flag set. -/
def Rep (m : Mem) (o : Path) (zs : List Path) : Prop :=
  SideOK true (sproj t m o zs) zs ∧ Ok t m o zs ∧ SepOn o zs ∧ ∀ a ∈ zs, ((sproj t m o zs).link a).inS = true

/-- Every two of the field's twelve names differ (from `Valid`). -/
structure Distinct (t : Tr) : Prop where
  key_left : t.key ≠ t.left
  key_right : t.key ≠ t.right
  key_parent : t.key ≠ t.parent
  key_red : t.key ≠ t.red
  key_next : t.key ≠ t.next
  key_prev : t.key ≠ t.prev
  key_inl : t.key ≠ t.inl
  key_root : t.key ≠ t.root
  key_cnt : t.key ≠ t.cnt
  key_head : t.key ≠ t.head
  key_tail : t.key ≠ t.tail
  left_right : t.left ≠ t.right
  left_parent : t.left ≠ t.parent
  left_red : t.left ≠ t.red
  left_next : t.left ≠ t.next
  left_prev : t.left ≠ t.prev
  left_inl : t.left ≠ t.inl
  left_root : t.left ≠ t.root
  left_cnt : t.left ≠ t.cnt
  left_head : t.left ≠ t.head
  left_tail : t.left ≠ t.tail
  right_parent : t.right ≠ t.parent
  right_red : t.right ≠ t.red
  right_next : t.right ≠ t.next
  right_prev : t.right ≠ t.prev
  right_inl : t.right ≠ t.inl
  right_root : t.right ≠ t.root
  right_cnt : t.right ≠ t.cnt
  right_head : t.right ≠ t.head
  right_tail : t.right ≠ t.tail
  parent_red : t.parent ≠ t.red
  parent_next : t.parent ≠ t.next
  parent_prev : t.parent ≠ t.prev
  parent_inl : t.parent ≠ t.inl
  parent_root : t.parent ≠ t.root
  parent_cnt : t.parent ≠ t.cnt
  parent_head : t.parent ≠ t.head
  parent_tail : t.parent ≠ t.tail
  red_next : t.red ≠ t.next
  red_prev : t.red ≠ t.prev
  red_inl : t.red ≠ t.inl
  red_root : t.red ≠ t.root
  red_cnt : t.red ≠ t.cnt
  red_head : t.red ≠ t.head
  red_tail : t.red ≠ t.tail
  next_prev : t.next ≠ t.prev
  next_inl : t.next ≠ t.inl
  next_root : t.next ≠ t.root
  next_cnt : t.next ≠ t.cnt
  next_head : t.next ≠ t.head
  next_tail : t.next ≠ t.tail
  prev_inl : t.prev ≠ t.inl
  prev_root : t.prev ≠ t.root
  prev_cnt : t.prev ≠ t.cnt
  prev_head : t.prev ≠ t.head
  prev_tail : t.prev ≠ t.tail
  inl_root : t.inl ≠ t.root
  inl_cnt : t.inl ≠ t.cnt
  inl_head : t.inl ≠ t.head
  inl_tail : t.inl ≠ t.tail
  root_cnt : t.root ≠ t.cnt
  root_head : t.root ≠ t.head
  root_tail : t.root ≠ t.tail
  cnt_head : t.cnt ≠ t.head
  cnt_tail : t.cnt ≠ t.tail
  head_tail : t.head ≠ t.tail

theorem Valid.distinct {t : Tr} (hv : t.Valid) : t.Distinct := by
  unfold Valid rowFields parFields at hv
  simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hv
  exact {
    key_left := by grind,
    key_right := by grind,
    key_parent := by grind,
    key_red := by grind,
    key_next := by grind,
    key_prev := by grind,
    key_inl := by grind,
    key_root := by grind,
    key_cnt := by grind,
    key_head := by grind,
    key_tail := by grind,
    left_right := by grind,
    left_parent := by grind,
    left_red := by grind,
    left_next := by grind,
    left_prev := by grind,
    left_inl := by grind,
    left_root := by grind,
    left_cnt := by grind,
    left_head := by grind,
    left_tail := by grind,
    right_parent := by grind,
    right_red := by grind,
    right_next := by grind,
    right_prev := by grind,
    right_inl := by grind,
    right_root := by grind,
    right_cnt := by grind,
    right_head := by grind,
    right_tail := by grind,
    parent_red := by grind,
    parent_next := by grind,
    parent_prev := by grind,
    parent_inl := by grind,
    parent_root := by grind,
    parent_cnt := by grind,
    parent_head := by grind,
    parent_tail := by grind,
    red_next := by grind,
    red_prev := by grind,
    red_inl := by grind,
    red_root := by grind,
    red_cnt := by grind,
    red_head := by grind,
    red_tail := by grind,
    next_prev := by grind,
    next_inl := by grind,
    next_root := by grind,
    next_cnt := by grind,
    next_head := by grind,
    next_tail := by grind,
    prev_inl := by grind,
    prev_root := by grind,
    prev_cnt := by grind,
    prev_head := by grind,
    prev_tail := by grind,
    inl_root := by grind,
    inl_cnt := by grind,
    inl_head := by grind,
    inl_tail := by grind,
    root_cnt := by grind,
    root_head := by grind,
    root_tail := by grind,
    cnt_head := by grind,
    cnt_tail := by grind,
    head_tail := by grind }

variable {t}

/-- The tree lens of a usable field. -/
def Distinct.lens (hd : t.Distinct) : Lens t where
  kl := hd.key_left
  kr := hd.key_right
  kp := hd.key_parent
  kd := hd.key_red
  lr := hd.left_right
  lp := hd.left_parent
  ld := hd.left_red
  rp := hd.right_parent
  rd := hd.right_red
  pd := hd.parent_red
  root_node := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨hd.key_root.symm, hd.left_root.symm, hd.right_root.symm, hd.parent_root.symm, hd.red_root.symm⟩
  cnt_node := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨hd.key_cnt.symm, hd.left_cnt.symm, hd.right_cnt.symm, hd.parent_cnt.symm, hd.red_cnt.symm⟩
  root_cnt := hd.root_cnt

end Amcc.Gen.RbtreeC.Tr

namespace Amcc.Gen.Rbtree

open CSubset Amcc.Logic Amcc.Gen Amcc.Gen.RbtreeC
open Amcc.Gen.RbtreeC.Tr (link sproj rowFields parFields wFields sideFp Valid Ok Rep Distinct)
open Amcc.Gen.Rbtree.Tree (Heap Node Fld insertF treeRemoveF lbF Shape keyOf KeysEq Frame Ge)
open Amcc.Exec
open Amcc.Gen.Rbtree.Side (SideHeap SLink spliceF unlinkF sideInsertF sideRemoveF sideLbF SideOK Threaded
  setNextOrHead setPrevOrTail insertBy ahead)
open Amcc.Containers (upd upd_same upd_other nextAfter prevB)

variable {t : Tr}

/-! ## One write, one view update -/

section mem
variable {m : Mem} {o : Path} {S : List Path}

theorem fld_disj {a b : Path} {f g : Ident} (hs : Sep a b) (h : a = b → f ≠ g) :
    (fldPath a f).overlaps (fldPath b g) = false := by
  rcases hs with rfl | hs
  · exact fldPath_ne_disjoint (h rfl)
  · exact fldPath_disjoint hs

theorem IsP.wr {a b : Path} {f g : Ident} {w : Value} (h : IsP (rdP m a f)) (hs : Sep b a)
    (hw : b = a → f = g → ∃ v, w = encPtr v) : IsP (rdP (wrP m b g w) a f) := by
  rw [rdP_wrP hs g f w]
  split
  · rename_i hc; obtain ⟨v, rfl⟩ := hw hc.1 hc.2.1; exact ⟨v, rfl⟩
  · exact h

theorem IsB.wr {a b : Path} {f g : Ident} {w : Value} (h : IsB (rdP m a f)) (hs : Sep b a)
    (hw : b = a → f = g → ∃ c, w = .bool c) : IsB (rdP (wrP m b g w) a f) := by
  rw [rdP_wrP hs g f w]
  split
  · rename_i hc; obtain ⟨c, rfl⟩ := hw hc.1 hc.2.1; exact ⟨c, rfl⟩
  · exact h

theorem IsU.wr {a b : Path} {f g : Ident} {w : Value} (h : IsU (rdP m a f)) (hs : Sep b a)
    (hw : b = a → f = g → ∃ c, w = .u32 c) : IsU (rdP (wrP m b g w) a f) := by
  rw [rdP_wrP hs g f w]
  split
  · rename_i hc; obtain ⟨c, rfl⟩ := hw hc.1 hc.2.1; exact ⟨c, rfl⟩
  · exact h

theorem IsP.isSome {o : Option Value} (h : IsP o) : o.isSome := by obtain ⟨v, rfl⟩ := h; rfl
theorem IsB.isSome {o : Option Value} (h : IsB o) : o.isSome := by obtain ⟨v, rfl⟩ := h; rfl
theorem IsU.isSome {o : Option Value} (h : IsU o) : o.isSome := by obtain ⟨v, rfl⟩ := h; rfl

/-- A pointer write to a list or owner pointer field keeps `Ok`. -/
theorem _root_.Amcc.Gen.RbtreeC.Tr.Ok.wrPtr (hd : t.Distinct) {zs : List Path} (h : t.Ok m o zs) {b : Path}
    (hb : ∀ a, (a = o ∨ a ∈ zs) → Sep b a) {f : Ident}
    (hf : f = t.next ∨ f = t.prev ∨ f = t.head ∨ f = t.tail) (v : Ptr) :
    t.Ok (wrP m b f (encPtr v)) o zs := by
  have hc : t.cnt ≠ f := by
    rcases hf with rfl | rfl | rfl | rfl
    · exact hd.next_cnt.symm
    · exact hd.prev_cnt.symm
    · exact hd.cnt_head
    · exact hd.cnt_tail
  have hi : t.inl ≠ f := by
    rcases hf with rfl | rfl | rfl | rfl
    · exact hd.next_inl.symm
    · exact hd.prev_inl.symm
    · exact hd.inl_head
    · exact hd.inl_tail
  exact ⟨h.root.wr (hb _ (Or.inl rfl)) (fun _ _ => ⟨v, rfl⟩),
    h.cnt.wr (hb _ (Or.inl rfl)) (fun _ e => absurd e hc),
    h.head.wr (hb _ (Or.inl rfl)) (fun _ _ => ⟨v, rfl⟩),
    h.tail.wr (hb _ (Or.inl rfl)) (fun _ _ => ⟨v, rfl⟩),
    fun a ha => (h.next a ha).wr (hb a (Or.inr ha)) (fun _ _ => ⟨v, rfl⟩),
    fun a ha => (h.prev a ha).wr (hb a (Or.inr ha)) (fun _ _ => ⟨v, rfl⟩),
    fun a ha => (h.inl a ha).wr (hb a (Or.inr ha)) (fun _ e => absurd e hi)⟩

/-- A flag write to `in` keeps `Ok`. -/
theorem _root_.Amcc.Gen.RbtreeC.Tr.Ok.wrIn (hd : t.Distinct) {zs : List Path} (h : t.Ok m o zs) {b : Path}
    (hb : ∀ a, (a = o ∨ a ∈ zs) → Sep b a) (v : Bool) : t.Ok (wrP m b t.inl (.bool v)) o zs :=
  ⟨h.root.wr (hb _ (Or.inl rfl)) (fun _ e => absurd e hd.inl_root.symm),
    h.cnt.wr (hb _ (Or.inl rfl)) (fun _ e => absurd e hd.inl_cnt.symm),
    h.head.wr (hb _ (Or.inl rfl)) (fun _ e => absurd e hd.inl_head.symm),
    h.tail.wr (hb _ (Or.inl rfl)) (fun _ e => absurd e hd.inl_tail.symm),
    fun a ha => (h.next a ha).wr (hb a (Or.inr ha)) (fun _ e => absurd e hd.next_inl),
    fun a ha => (h.prev a ha).wr (hb a (Or.inr ha)) (fun _ e => absurd e hd.prev_inl),
    fun a ha => (h.inl a ha).wr (hb a (Or.inr ha)) (fun _ _ => ⟨v, rfl⟩)⟩

/-- A count write keeps `Ok`. -/
theorem _root_.Amcc.Gen.RbtreeC.Tr.Ok.wrCnt (hd : t.Distinct) {zs : List Path} (h : t.Ok m o zs)
    (hb : ∀ a, (a = o ∨ a ∈ zs) → Sep o a) (c : UInt32) : t.Ok (wrP m o t.cnt (.u32 c)) o zs :=
  ⟨h.root.wr (hb _ (Or.inl rfl)) (fun _ e => absurd e hd.root_cnt),
    h.cnt.wr (hb _ (Or.inl rfl)) (fun _ _ => ⟨c, rfl⟩),
    h.head.wr (hb _ (Or.inl rfl)) (fun _ e => absurd e hd.cnt_head.symm),
    h.tail.wr (hb _ (Or.inl rfl)) (fun _ e => absurd e hd.cnt_tail.symm),
    fun a ha => (h.next a ha).wr (hb a (Or.inr ha)) (fun _ e => absurd e hd.next_cnt),
    fun a ha => (h.prev a ha).wr (hb a (Or.inr ha)) (fun _ e => absurd e hd.prev_cnt),
    fun a ha => (h.inl a ha).wr (hb a (Or.inr ha)) (fun _ e => absurd e hd.inl_cnt)⟩

theorem _root_.Amcc.Gen.RbtreeC.Tr.Ok.mono {zs zs' : List Path} (h : t.Ok m o zs) (hz : ∀ a ∈ zs', a ∈ zs) : t.Ok m o zs' :=
  ⟨h.root, h.cnt, h.head, h.tail, fun a ha => h.next a (hz a ha), fun a ha => h.prev a (hz a ha),
    fun a ha => h.inl a (hz a ha)⟩

/-- A write of a field that is not a tree field, at the owner or a row,
keeps every row's node. -/
theorem heapOf_keep (hsep : SepOn o S) {b : Path} (hb : b = o ∨ b ∈ S) {g : Ident}
    (hg : g ≠ t.key ∧ g ≠ t.left ∧ g ≠ t.right ∧ g ≠ t.parent ∧ g ≠ t.red) (w : Value) (r : Ptr) (c : Nat) :
    Lens.heapOf t (wrP m b g w) S r c = Lens.heapOf t m S r c := by
  simp only [Lens.heapOf, Heap.mk.injEq, and_true]
  funext a
  split
  · rename_i ha; exact Lens.node_keep (hsep b a hb (Or.inr ha)) (fun _ => hg) w
  · rfl

/-- A write of a field that is not a list field keeps every row's links. -/
theorem link_keep (hsep : SepOn o S) {b : Path} (hb : b = o ∨ b ∈ S) {g : Ident}
    (hg : g ≠ t.next ∧ g ≠ t.prev ∧ g ≠ t.inl) (w : Value) : link t (wrP m b g w) S = link t m S := by
  funext a
  simp only [link]
  split
  · rename_i ha
    have hs := hsep b a hb (Or.inr ha)
    rw [Lens.rdP_keep hs (fun _ => hg.1.symm), Lens.rdP_keep hs (fun _ => hg.2.1.symm),
      Lens.rdP_keep hs (fun _ => hg.2.2.symm)]
  · rfl

theorem not_tree_next (hd : t.Distinct) : t.next ≠ t.key ∧ t.next ≠ t.left ∧ t.next ≠ t.right ∧
    t.next ≠ t.parent ∧ t.next ≠ t.red :=
  ⟨hd.key_next.symm, hd.left_next.symm, hd.right_next.symm, hd.parent_next.symm, hd.red_next.symm⟩
theorem not_tree_prev (hd : t.Distinct) : t.prev ≠ t.key ∧ t.prev ≠ t.left ∧ t.prev ≠ t.right ∧
    t.prev ≠ t.parent ∧ t.prev ≠ t.red :=
  ⟨hd.key_prev.symm, hd.left_prev.symm, hd.right_prev.symm, hd.parent_prev.symm, hd.red_prev.symm⟩
theorem not_tree_inl (hd : t.Distinct) : t.inl ≠ t.key ∧ t.inl ≠ t.left ∧ t.inl ≠ t.right ∧
    t.inl ≠ t.parent ∧ t.inl ≠ t.red :=
  ⟨hd.key_inl.symm, hd.left_inl.symm, hd.right_inl.symm, hd.parent_inl.symm, hd.red_inl.symm⟩
theorem not_tree_head (hd : t.Distinct) : t.head ≠ t.key ∧ t.head ≠ t.left ∧ t.head ≠ t.right ∧
    t.head ≠ t.parent ∧ t.head ≠ t.red :=
  ⟨hd.key_head.symm, hd.left_head.symm, hd.right_head.symm, hd.parent_head.symm, hd.red_head.symm⟩
theorem not_tree_tail (hd : t.Distinct) : t.tail ≠ t.key ∧ t.tail ≠ t.left ∧ t.tail ≠ t.right ∧
    t.tail ≠ t.parent ∧ t.tail ≠ t.red :=
  ⟨hd.key_tail.symm, hd.left_tail.symm, hd.right_tail.symm, hd.parent_tail.symm, hd.red_tail.symm⟩
theorem not_tree_cnt (hd : t.Distinct) : t.cnt ≠ t.key ∧ t.cnt ≠ t.left ∧ t.cnt ≠ t.right ∧
    t.cnt ≠ t.parent ∧ t.cnt ≠ t.red :=
  ⟨hd.key_cnt.symm, hd.left_cnt.symm, hd.right_cnt.symm, hd.parent_cnt.symm, hd.red_cnt.symm⟩
theorem not_list_head (hd : t.Distinct) : t.head ≠ t.next ∧ t.head ≠ t.prev ∧ t.head ≠ t.inl :=
  ⟨hd.next_head.symm, hd.prev_head.symm, hd.inl_head.symm⟩
theorem not_list_tail (hd : t.Distinct) : t.tail ≠ t.next ∧ t.tail ≠ t.prev ∧ t.tail ≠ t.inl :=
  ⟨hd.next_tail.symm, hd.prev_tail.symm, hd.inl_tail.symm⟩
theorem not_list_cnt (hd : t.Distinct) : t.cnt ≠ t.next ∧ t.cnt ≠ t.prev ∧ t.cnt ≠ t.inl :=
  ⟨hd.next_cnt.symm, hd.prev_cnt.symm, hd.inl_cnt.symm⟩

/-- The view's owner fields after a write at another object, or another
field of the owner. -/
theorem own_keep (hsep : SepOn o S) {b : Path} (hb : b = o ∨ b ∈ S) {f g : Ident} (h : b = o → f ≠ g)
    (w : Value) : rdP (wrP m b g w) o f = rdP m o f :=
  Lens.rdP_keep (hsep b o hb (Or.inl rfl)) h w

theorem sproj_wrNext (hd : t.Distinct) (hsep : SepOn o S) {b : Path} (hb : b ∈ S)
    (hr : (rdP m b t.next).isSome) (v : Ptr) :
    sproj t (wrP m b t.next (encPtr v)) o S = (sproj t m o S).setNext b v := by
  have kO : ∀ f, f ≠ t.next → rdP (wrP m b t.next (encPtr v)) o f = rdP m o f :=
    fun f hf => own_keep hsep (Or.inr hb) (fun _ => hf) _
  simp only [Tr.sproj, SideHeap.setNext, heapOf_keep hsep (Or.inr hb) (not_tree_next hd),
    kO _ hd.next_root.symm, kO _ hd.next_cnt.symm, kO _ hd.next_head.symm, kO _ hd.next_tail.symm,
    SideHeap.mk.injEq, and_true, true_and]
  funext a
  simp only [Tr.link, upd]
  by_cases e : a = b
  · subst e
    simp only [hb, if_true]
    rw [rdP_wrP_self hr, Lens.rdP_keep (Sep.refl _) (fun _ => hd.next_prev.symm),
      Lens.rdP_keep (Sep.refl _) (fun _ => hd.next_inl.symm), dP_encPtr]
  · by_cases ha : a ∈ S
    · have hs := hsep b a (Or.inr hb) (Or.inr ha)
      simp only [ha, if_true, e, if_false]
      rw [Lens.rdP_keep hs (fun h => absurd h.symm e), Lens.rdP_keep hs (fun h => absurd h.symm e),
        Lens.rdP_keep hs (fun h => absurd h.symm e)]
    · simp [ha, e]

theorem sproj_wrPrev (hd : t.Distinct) (hsep : SepOn o S) {b : Path} (hb : b ∈ S)
    (hr : (rdP m b t.prev).isSome) (v : Ptr) :
    sproj t (wrP m b t.prev (encPtr v)) o S = (sproj t m o S).setPrev b v := by
  have kO : ∀ f, f ≠ t.prev → rdP (wrP m b t.prev (encPtr v)) o f = rdP m o f :=
    fun f hf => own_keep hsep (Or.inr hb) (fun _ => hf) _
  simp only [Tr.sproj, SideHeap.setPrev, heapOf_keep hsep (Or.inr hb) (not_tree_prev hd),
    kO _ hd.prev_root.symm, kO _ hd.prev_cnt.symm, kO _ hd.prev_head.symm, kO _ hd.prev_tail.symm,
    SideHeap.mk.injEq, and_true, true_and]
  funext a
  simp only [Tr.link, upd]
  by_cases e : a = b
  · subst e
    simp only [hb, if_true]
    rw [rdP_wrP_self hr, Lens.rdP_keep (Sep.refl _) (fun _ => hd.next_prev),
      Lens.rdP_keep (Sep.refl _) (fun _ => hd.prev_inl.symm), dP_encPtr]
  · by_cases ha : a ∈ S
    · have hs := hsep b a (Or.inr hb) (Or.inr ha)
      simp only [ha, if_true, e, if_false]
      rw [Lens.rdP_keep hs (fun h => absurd h.symm e), Lens.rdP_keep hs (fun h => absurd h.symm e),
        Lens.rdP_keep hs (fun h => absurd h.symm e)]
    · simp [ha, e]

theorem sproj_wrIn (hd : t.Distinct) (hsep : SepOn o S) {b : Path} (hb : b ∈ S)
    (hr : (rdP m b t.inl).isSome) (v : Bool) :
    sproj t (wrP m b t.inl (.bool v)) o S = (sproj t m o S).setIn b v := by
  have kO : ∀ f, f ≠ t.inl → rdP (wrP m b t.inl (.bool v)) o f = rdP m o f :=
    fun f hf => own_keep hsep (Or.inr hb) (fun _ => hf) _
  simp only [Tr.sproj, SideHeap.setIn, heapOf_keep hsep (Or.inr hb) (not_tree_inl hd),
    kO _ hd.inl_root.symm, kO _ hd.inl_cnt.symm, kO _ hd.inl_head.symm, kO _ hd.inl_tail.symm,
    SideHeap.mk.injEq, and_true, true_and]
  funext a
  simp only [Tr.link, upd]
  by_cases e : a = b
  · subst e
    simp only [hb, if_true]
    rw [rdP_wrP_self hr, Lens.rdP_keep (Sep.refl _) (fun _ => hd.next_inl),
      Lens.rdP_keep (Sep.refl _) (fun _ => hd.prev_inl)]
    rfl
  · by_cases ha : a ∈ S
    · have hs := hsep b a (Or.inr hb) (Or.inr ha)
      simp only [ha, if_true, e, if_false]
      rw [Lens.rdP_keep hs (fun h => absurd h.symm e), Lens.rdP_keep hs (fun h => absurd h.symm e),
        Lens.rdP_keep hs (fun h => absurd h.symm e)]
    · simp [ha, e]

theorem sproj_wrHead (hd : t.Distinct) (hsep : SepOn o S) (hr : (rdP m o t.head).isSome) (v : Ptr) :
    sproj t (wrP m o t.head (encPtr v)) o S = (sproj t m o S).setHead v := by
  simp only [Tr.sproj, SideHeap.setHead, heapOf_keep hsep (Or.inl rfl) (not_tree_head hd),
    link_keep hsep (Or.inl rfl) (not_list_head hd), rdP_wrP_fld _ _ hd.root_head,
    rdP_wrP_fld _ _ hd.cnt_head, rdP_wrP_fld _ _ hd.head_tail.symm, rdP_wrP_self hr, dP_encPtr]

theorem sproj_wrTail (hd : t.Distinct) (hsep : SepOn o S) (hr : (rdP m o t.tail).isSome) (v : Ptr) :
    sproj t (wrP m o t.tail (encPtr v)) o S = (sproj t m o S).setTail v := by
  simp only [Tr.sproj, SideHeap.setTail, heapOf_keep hsep (Or.inl rfl) (not_tree_tail hd),
    link_keep hsep (Or.inl rfl) (not_list_tail hd), rdP_wrP_fld _ _ hd.root_tail,
    rdP_wrP_fld _ _ hd.cnt_tail, rdP_wrP_fld _ _ hd.head_tail, rdP_wrP_self hr, dP_encPtr]

theorem sproj_wrCnt (hd : t.Distinct) (hsep : SepOn o S) (hr : (rdP m o t.cnt).isSome) (c : UInt32) :
    sproj t (wrP m o t.cnt (.u32 c)) o S =
      { sproj t m o S with tree := { (sproj t m o S).tree with cnt := c.toNat } } := by
  unfold Tr.sproj
  rw [heapOf_keep hsep (Or.inl rfl) (not_tree_cnt hd), link_keep hsep (Or.inl rfl) (not_list_cnt hd),
    rdP_wrP_fld _ _ hd.root_cnt, rdP_wrP_fld _ _ hd.cnt_head.symm, rdP_wrP_fld _ _ hd.cnt_tail.symm,
    rdP_wrP_self hr]
  rfl

theorem sproj_wrNextNull (hd : t.Distinct) (hsep : SepOn o S) {b : Path} (hb : b ∈ S)
    (hr : (rdP m b t.next).isSome) :
    sproj t (wrP m b t.next .null) o S = (sproj t m o S).setNext b none := sproj_wrNext hd hsep hb hr none

theorem sproj_wrPrevNull (hd : t.Distinct) (hsep : SepOn o S) {b : Path} (hb : b ∈ S)
    (hr : (rdP m b t.prev).isSome) :
    sproj t (wrP m b t.prev .null) o S = (sproj t m o S).setPrev b none := sproj_wrPrev hd hsep hb hr none

/-- The view on two lists with the same rows is the same. -/
theorem sproj_congr {S S' : List Path} (h : ∀ a, a ∈ S ↔ a ∈ S') : sproj t m o S = sproj t m o S' := by
  unfold Tr.sproj Lens.heapOf Tr.link
  simp only [h]

/-- **The tree functions leave the list and owner fields alone**: they write
only the rows' tree fields and the root. -/
theorem tree_keep (hd : t.Distinct) {rh0 : Base} {m0 m' : Mem} (hw : PWrites (treeFp t rh0) m0 m')
    (hsep : SepOn rh0.o rh0.S) {a : Path} (ha : a = rh0.o ∨ a ∈ rh0.S) {f : Ident}
    (hf : f = t.next ∨ f = t.prev ∨ f = t.inl ∨ f = t.head ∨ f = t.tail ∨ f = t.cnt)
    (hr : (rdP m0 a f).isSome) : rdP m' a f = rdP m0 a f := by
  have hnt : f ≠ t.left ∧ f ≠ t.right ∧ f ≠ t.parent ∧ f ≠ t.red ∧ f ≠ t.root := by
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hd.left_next.symm, hd.right_next.symm, hd.parent_next.symm, hd.red_next.symm, hd.next_root⟩
    · exact ⟨hd.left_prev.symm, hd.right_prev.symm, hd.parent_prev.symm, hd.red_prev.symm, hd.prev_root⟩
    · exact ⟨hd.left_inl.symm, hd.right_inl.symm, hd.parent_inl.symm, hd.red_inl.symm, hd.inl_root⟩
    · exact ⟨hd.left_head.symm, hd.right_head.symm, hd.parent_head.symm, hd.red_head.symm, hd.root_head.symm⟩
    · exact ⟨hd.left_tail.symm, hd.right_tail.symm, hd.parent_tail.symm, hd.red_tail.symm, hd.root_tail.symm⟩
    · exact ⟨hd.left_cnt.symm, hd.right_cnt.symm, hd.parent_cnt.symm, hd.red_cnt.symm, hd.root_cnt.symm⟩
  refine hw.2 (fldPath a f) (fun w hw' => ?_) hr
  rcases hw' with ⟨b, g, hb, hg, rfl⟩ | rfl
  · refine fld_disj (hsep b a (Or.inr hb) ha) (fun _ e => ?_)
    rcases hg with rfl | rfl | rfl | rfl
    · exact hnt.1 e.symm
    · exact hnt.2.1 e.symm
    · exact hnt.2.2.1 e.symm
    · exact hnt.2.2.2.1 e.symm
  · exact fld_disj (hsep _ a (Or.inl rfl) ha) (fun _ e => hnt.2.2.2.2 e.symm)

theorem treeFp_le {rh0 : Base} (hS : rh0.S = S) (ho : rh0.o = o) :
    ∀ w, treeFp t rh0 w → sideFp t o S w := by
  intro w hw
  rcases hw with ⟨a, f, ha, hf, rfl⟩ | rfl
  · refine Or.inl ⟨a, f, hS ▸ ha, ?_, rfl⟩
    rcases hf with rfl | rfl | rfl | rfl <;> simp [wFields]
  · exact Or.inr ⟨t.root, by simp [parFields], by rw [ho]⟩

/-- A simulation state's heap is the view's tree. -/
theorem St.heap {L : Lens t} {rh0 : Base} {H : Heap Path} (hs : L.St rh0 m H) :
    Lens.heapOf t m rh0.S (dP (rdP m rh0.o t.root)) (dC (rdP m rh0.o t.cnt)) = H := by
  obtain ⟨c, hc, hcn⟩ := hs.cntRd
  rw [hs.root, hc, dP_encPtr]
  rcases H with ⟨nodes, root, cnt⟩
  simp only [Lens.heapOf, dC, hcn, Heap.mk.injEq, and_true]
  funext a
  split
  · rename_i ha; exact (hs.nodes a ha).symm
  · rename_i ha; exact (hs.off a ha).symm

end mem

/-- The side invariant depends only on the listed rows' nodes and links,
the root, the size, the head and the tail. -/
theorem sideOK_of_agree {S S' : SideHeap Path} {xs : List Path} (h : SideOK true S xs)
    (hn : ∀ a ∈ xs, S'.tree.nodes a = S.tree.nodes a) (hr : S'.tree.root = S.tree.root)
    (hc : S'.tree.cnt = S.tree.cnt) (hl : ∀ a ∈ xs, S'.link a = S.link a) (hh : S'.head = S.head)
    (ht : S'.tail = S.tail) : SideOK true S' xs := by
  obtain ⟨⟨tr, htr, e⟩, hT, hcnt⟩ := h
  simp only [if_true] at e ⊢
  refine ⟨⟨tr, Tree.isTree_congr htr (fun a ha => by rw [hn a (e ▸ ha)]) hr, e⟩,
    ⟨?_, ?_, ?_, hT.nodup⟩, hc ▸ hcnt⟩
  · rw [hh]; exact Side.seg_congr xs (fun a ha => by rw [hl a ha]) hT.fwd
  · exact Side.bseg_congr xs (fun a ha => by rw [hl a ha]) hT.bwd
  · rw [ht]; exact hT.tail

/-- The side invariant read on rows `S` holds read on any rows `S'` that still
hold the list. -/
theorem sideOK_restrict {m : Mem} {o : Path} {S S' xs : List Path} (h : SideOK true (t.sproj m o S) xs)
    (h1 : ∀ a ∈ xs, a ∈ S) (h2 : ∀ a ∈ xs, a ∈ S') : SideOK true (t.sproj m o S') xs := by
  refine sideOK_of_agree h (fun a ha => ?_) (by rfl) (by rfl) (fun a ha => ?_) (by rfl) (by rfl)
  · simp only [Tr.sproj, Lens.heapOf, h1 a ha, h2 a ha, if_true]
  · simp only [Tr.sproj, Tr.link, h1 a ha, h2 a ha, if_true]

section flags
variable {α : Type} [DecidableEq α]

@[simp] theorem setNext_inS (S : SideHeap α) (b : α) (v : Option α) (a : α) :
    ((S.setNext b v).link a).inS = (S.link a).inS := by
  unfold SideHeap.setNext upd; by_cases h : a = b <;> simp [h]
@[simp] theorem setPrev_inS (S : SideHeap α) (b : α) (v : Option α) (a : α) :
    ((S.setPrev b v).link a).inS = (S.link a).inS := by
  unfold SideHeap.setPrev upd; by_cases h : a = b <;> simp [h]
@[simp] theorem setHead_link (S : SideHeap α) (v : Option α) : (S.setHead v).link = S.link := rfl
@[simp] theorem setTail_link (S : SideHeap α) (v : Option α) : (S.setTail v).link = S.link := rfl
@[simp] theorem setNextOrHead_inS (S : SideHeap α) (q v : Option α) (a : α) :
    ((setNextOrHead S q v).link a).inS = (S.link a).inS := by cases q <;> simp [setNextOrHead]
@[simp] theorem setPrevOrTail_inS (S : SideHeap α) (q v : Option α) (a : α) :
    ((setPrevOrTail S q v).link a).inS = (S.link a).inS := by cases q <;> simp [setPrevOrTail]
@[simp] theorem spliceF_inS (S : SideHeap α) (l : α) (nb : Option α) (a : α) :
    ((spliceF S l nb).link a).inS = (S.link a).inS := by cases nb <;> simp [spliceF]
theorem setIn_inS (S : SideHeap α) (b : α) (v : Bool) (a : α) :
    ((S.setIn b v).link a).inS = if a = b then v else (S.link a).inS := by
  unfold SideHeap.setIn upd; by_cases h : a = b <;> simp [h]

end flags

theorem insertBy_congr {α : Type} (k k' : α → Nat) (ws : Bool) (l : α) :
    ∀ zs : List α, (∀ a, a = l ∨ a ∈ zs → k a = k' a) → insertBy k ws l zs = insertBy k' ws l zs
  | [], _ => rfl
  | x :: rest, h => by
    simp only [insertBy, h l (Or.inl rfl), h x (Or.inr (List.mem_cons_self ..)),
      insertBy_congr k k' ws l rest (fun a ha => h a (by rcases ha with ha | ha <;> simp [ha]))]


/-! ## Model facts the C proofs need -/

section model
variable {α : Type} [DecidableEq α]

theorem insertBy_mem (key : α → Nat) (ws : Bool) (l : α) :
    ∀ (zs : List α) (a : α), a ∈ insertBy key ws l zs ↔ a = l ∨ a ∈ zs
  | [], a => by simp [insertBy]
  | x :: rest, a => by
    simp only [insertBy]
    split
    · simp
    · simp only [List.mem_cons, insertBy_mem key ws l rest a]; grind

/-- The `prev` of a row on a threaded list is on it, or `NULL`. -/
theorem bseg_prev_mem {pv : α → Option α} {a q : α} :
    ∀ {b : Option α} {zs : List α}, Side.BSeg pv b zs → a ∈ zs → pv a = some q → b = some q ∨ q ∈ zs
  | _, [], _, ha, _ => by cases ha
  | b, c :: r, ⟨h1, h2⟩, ha, hq => by
    by_cases e : a = c
    · subst e; exact Or.inl (h1 ▸ hq)
    · have ha' : a ∈ r := by simpa [e] using ha
      rcases bseg_prev_mem h2 ha' hq with h | h
      · exact Or.inr (by simp at h; simp [h])
      · exact Or.inr (List.mem_cons_of_mem _ h)

theorem Threaded.prev_mem {S : SideHeap α} {zs : List α} (h : Threaded S zs) {a q : α}
    (ha : a ∈ zs) (hq : (S.link a).prev = some q) : q ∈ zs := by
  rcases bseg_prev_mem h.bwd ha hq with h | h
  · cases h
  · exact h

theorem Threaded.tail_mem {S : SideHeap α} {zs : List α} (h : Threaded S zs) {q : α}
    (hq : S.tail = some q) : q ∈ zs := by
  rw [h.tail] at hq; exact List.mem_of_getLast? hq


theorem seg_some_mem {nx : α → Option α} {q : α} : ∀ {r : List α}, Side.Seg nx (some q) r none → q ∈ r
  | [], h => by cases h
  | c :: r, ⟨h1, _⟩ => by cases h1; exact List.mem_cons_self ..

theorem seg_next_mem {nx : α → Option α} {a q : α} :
    ∀ {p : Option α} {zs : List α}, Side.Seg nx p zs none → a ∈ zs → nx a = some q → q ∈ zs
  | _, [], _, ha, _ => by cases ha
  | _, c :: r, ⟨_, h2⟩, ha, hq => by
    by_cases e : a = c
    · subst e; rw [hq] at h2; exact List.mem_cons_of_mem _ (seg_some_mem h2)
    · exact List.mem_cons_of_mem _ (seg_next_mem h2 (by simpa [e] using ha) hq)

theorem Threaded.next_mem {S : SideHeap α} {zs : List α} (h : Threaded S zs) {a q : α}
    (ha : a ∈ zs) (hq : (S.link a).next = some q) : q ∈ zs := seg_next_mem h.fwd ha hq


@[simp] theorem setNextOrHead_tree (S : SideHeap α) (q v : Option α) :
    (setNextOrHead S q v).tree = S.tree := by cases q <;> rfl

@[simp] theorem setPrevOrTail_tree (S : SideHeap α) (q v : Option α) :
    (setPrevOrTail S q v).tree = S.tree := by cases q <;> rfl


theorem seg_head {nx : α → Option α} : ∀ {p : Option α} {zs : List α}, Side.Seg nx p zs none → p = zs.head?
  | _, [], h => h
  | _, _ :: _, ⟨h1, _⟩ => h1

theorem seg_nextAfter {nx : α → Option α} :
    ∀ {p : Option α} {zs : List α}, Side.Seg nx p zs none → zs.Nodup → ∀ a ∈ zs, nx a = nextAfter zs a
  | _, [], _, _, a, ha => by cases ha
  | _, c :: r, ⟨_, h2⟩, hnd, a, ha => by
    by_cases e : c = a
    · subst e; simp only [nextAfter, if_true]; exact seg_head h2
    · simp only [nextAfter, e, if_false]
      exact seg_nextAfter h2 (List.nodup_cons.mp hnd).2 a (by
        rcases List.mem_cons.mp ha with h | h
        · exact absurd h.symm e
        · exact h)

/-- **The side invariant depends only on the listed rows**, the tree's
nodes, root and size, and the list's head and tail. -/
theorem sideOK_congr {ws : Bool} {S S' : SideHeap α} {zs : List α} (h : SideOK ws S zs)
    (ht : S'.tree = S.tree) (hl : ∀ a ∈ zs, S'.link a = S.link a) (hh : S'.head = S.head)
    (htl : S'.tail = S.tail) : SideOK ws S' zs := by
  obtain ⟨hsh, hT, hc⟩ := h
  refine ⟨ht ▸ hsh, ⟨?_, ?_, ?_, hT.nodup⟩, ht ▸ hc⟩
  · rw [hh]; exact Side.seg_congr zs (fun a ha => by rw [hl a ha]) hT.fwd
  · exact Side.bseg_congr zs (fun a ha => by rw [hl a ha]) hT.bwd
  · rw [htl]; exact hT.tail

end model

/-- Close `PWrites (sideFp …) m (wrP (… m₀ …) b f w)` from `PWrites (sideFp …) m m₀`, every
write being at a listed row (membership in context) or at the owner. -/
syntax "wclose" term : tactic
macro_rules
  | `(tactic| wclose $h:term) =>
    `(tactic| ((try simp only [Mem.toStore_toMem]); (repeat (refine PWrites.wrP ?_ ?_ _)); (all_goals first | exact $h | exact Or.inl ⟨_, _, (by assumption), (by simp [Tr.wFields]), rfl⟩ | exact Or.inr ⟨_, (by simp [Tr.parFields]), rfl⟩)))

/-! ## Insert -/

/-- The frame `InsertImpl` starts in. -/
theorem insert_frame (m : Mem) (o l : Path) :
    buildFrame m (insertImplDef t.c) [encPtr (some o), encPtr (some l)] =
      .ok [("parent", encPtr (some o)), ("l", encPtr (some l)), ("pos", .null), ("prev", .null),
        ("t", .null), ("_r", .null)] := rfl

/-- **`InsertImpl(parent, l)`.** A memory holding the ordered list `zs` at
`o`, a row `l` not on it that holds a node (tree fields encoded) and list
fields of the right shapes, the owner and the rows (with `l`) separated:
the call returns, and the memory holds `insertBy key true l zs` (`l` after
every row of key at most its own). Only the side's fields of `l :: zs` and
the owner change. -/
theorem insert_callAt {prog : Program} (hv : t.Valid) (hok : TreeNamesOk prog t)
    (hlk : lookupFun prog (t.c.fn "InsertImpl") = .ok (insertImplDef t.c))
    {m : Mem} {o l : Path} {zs : List Path} {nl : Node Path}
    (hr : t.Rep m o zs) (hsep : SepOn o (l :: zs)) (hl : node t m l = some nl)
    (hlP : IsP (rdP m l t.next)) (hlQ : IsP (rdP m l t.prev)) (hlB : IsB (rdP m l t.inl))
    (hlz : l ∉ zs) (hc : zs.length + 2 < 2 ^ 32) (dd : Nat) :
    ∃ m', callAt prog (dd + 2) m (t.c.fn "InsertImpl") [encPtr (some o), encPtr (some l)] = .ok (m', none) ∧
      t.Rep m' o (insertBy (keyOf (node t m)) true l zs) ∧ PWrites (t.sideFp o (l :: zs)) m m' := by
  have hd := hv.distinct
  let L := hd.lens
  obtain ⟨hS, hok0, -, hfl⟩ := hr
  obtain ⟨⟨r0, hr0⟩, ⟨c0, hc0⟩, ⟨h0, hh0⟩, ⟨tl0, htl0⟩, hlN, hlPv, hlI⟩ := hok0
  have hlm : l ∈ l :: zs := List.mem_cons_self ..
  have hsl : ∀ a, (a = o ∨ a ∈ l :: zs) → Sep l a := fun a ha => hsep l a (Or.inr hlm) ha
  have hso : ∀ a, (a = o ∨ a ∈ l :: zs) → Sep o a := fun a ha => hsep o a (Or.inl rfl) ha
  let S0 := t.sproj m o (l :: zs)
  have hS0 : SideOK true S0 zs := by
    refine sideOK_of_agree hS (fun a ha => ?_) (by rfl) (by rfl) (fun a ha => ?_) (by rfl) (by rfl)
    · simp [S0, Tr.sproj, Lens.heapOf, ha]
    · simp [S0, Tr.sproj, Tr.link, ha]
  have hSt : S0.tree = Lens.heapOf t m (l :: zs) r0 c0.toNat := by
    simp only [S0, Tr.sproj, hr0, hc0, dP_encPtr, dC]
  have hStl : S0.tail = tl0 := by simp only [S0, Tr.sproj, htl0, dP_encPtr]
  obtain ⟨hsh, hT, hcnt⟩ := hS0
  have hcz : c0.toNat = zs.length := by rw [hSt] at hcnt; exact hcnt
  have hl0 : S0.tree.nodes l = some nl := by rw [hSt]; simp [Lens.heapOf, hl]
  have hkey : insertBy (keyOf (node t m)) true l zs = insertBy (keyOf S0.tree.nodes) true l zs := by
    refine insertBy_congr _ _ true l zs (fun a ha => ?_)
    show keyOf (node t m) a = keyOf S0.tree.nodes a
    rw [hSt]; simp only [keyOf, Lens.heapOf, List.mem_cons, if_pos ha]
  let T : Heap Path := { S0.tree with cnt := S0.tree.cnt + 1 }
  obtain ⟨H4, nb, hins, pre, post, e, -, -, -, hnb, -⟩ :=
    Tree.insertF_shape true (H := T) (Side.shape_cnt _ hsh) (x := l) (nx := nl) hl0
      (by simpa using hlz) (by simp [T, hcnt])
  have hnbm : ∀ p, nb = some p → p ∈ zs := by
    intro p hp
    have : p ∈ pre ++ post := by
      rw [hnb] at hp
      simp only [if_true] at hp
      exact List.mem_append_right _ (List.mem_of_mem_head? hp)
    rw [← e] at this; simpa using this
  let S4 : SideHeap Path := { S0 with tree := H4 }
  let S' : SideHeap Path := (spliceF S4 l nb).setIn l true
  have hside : sideInsertF true S0 l = some S' := by
    simp only [sideInsertF]
    rw [show ({ S0.tree with cnt := S0.tree.cnt + 1 } : Heap Path) = T from rfl, hins]
    rfl
  obtain ⟨S'', h'', hokS, -, -, -⟩ := Side.sideInsertF_insertBy ⟨hsh, hT, hcnt⟩ hl0 hlz
  rw [hside] at h''
  cases h''
  -- the tree half of the model
  obtain ⟨⟨H2, nb2⟩, hpl, hr2⟩ := Exec.bind_some hins
  obtain ⟨H3, hif, hr3⟩ := Exec.bind_some hr2
  obtain ⟨H4', hwr, hpure⟩ := Exec.bind_some hr3
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at hpure
  obtain ⟨hp1, hp2⟩ := hpure
  rw [hp1] at hwr
  rw [show nb2 = nb from hp2] at hpl
  -- memory: the count, then the tree functions
  have hcadd : (c0 + 1).toNat = c0.toNat + 1 := u32_add_toNat (by simp; omega)
  have hc1 : rdP (wrP m o t.cnt (.u32 (c0 + 1))) o t.cnt = some (.u32 (c0 + 1)) :=
    rdP_wrP_self (by simp [hc0]) _
  have hr1 : rdP (wrP m o t.cnt (.u32 (c0 + 1))) o t.root = some (encPtr r0) := by
    rw [rdP_wrP_fld _ _ hd.root_cnt]; exact hr0
  have hT1 : Lens.heapOf t (wrP m o t.cnt (.u32 (c0 + 1))) (l :: zs) r0 (c0 + 1).toNat = T := by
    rw [heapOf_keep hsep (Or.inl rfl) (not_tree_cnt hd), hcadd]
    simp only [T, hSt]; rfl
  have hs1 : L.St ⟨o, l :: zs, wrP m o t.cnt (.u32 (c0 + 1))⟩ (wrP m o t.cnt (.u32 (c0 + 1))) T :=
    hT1 ▸ Lens.St.init L hsep hr1 hc1
  have hTc : T.cnt + 1 < 2 ^ 32 := by simp only [T, hSt, Lens.heapOf]; omega
  obtain ⟨m2, hcall2, hs2⟩ := place_sim L (lk_place hok) hs1 hTc hpl (dd + 1)
  have hc2 : H2.cnt + 1 < 2 ^ 32 := by rw [hs2.cnt, ← hs1.cnt]; exact hTc
  obtain ⟨m3, hcall3, hs3⟩ := insFix_sim L (lk_rot hok) (lk_insFix hok) hs2 hc2 hif dd
  refine callAt_none (P := fun m' => t.Rep m' o (insertBy (keyOf (node t m)) true l zs) ∧
      PWrites (t.sideFp o (l :: zs)) m m') hlk (insert_frame m o l) rfl ?_
  unfold_body
  -- parent->n = parent->n + 1;
  refine ex_cons (x_set_pq rfl hc0 (ev_bin_ok (by decide) (by decide) (ev_pq rfl hc0) (ev_lit_u32 1) rfl)) ?_
  -- pos = Place(parent, l); InsertFixup(parent, l);
  refine ex_call_to (d := dd + 1) rfl (args2 (ev_var rfl) (ev_var rfl)) hcall2 ?_
  refine ex_call (d := dd + 1) (args2 (ev_var rfl) (ev_var rfl)) hcall3 ?_
  -- _r = parent->root; _r->is_red = false;
  refine s_var rfl (ev_root hs3) ?_
  refine s_wrRed hs3 rfl (ev_lit_bool false) hwr (fun m4 hs4 => ?_)
  have hw4 : PWrites (t.sideFp o (l :: zs)) m m4 :=
    ((PWrites.refl _ m).wrP (Or.inr ⟨t.cnt, by simp [Tr.parFields], rfl⟩) _).trans
      (hs4.writes.mono (treeFp_le rfl rfl))
  -- the list and owner fields are as in `m`, the tree is `H4`
  have hkeep : ∀ f, (f = t.next ∨ f = t.prev ∨ f = t.inl ∨ f = t.head ∨ f = t.tail) →
      ∀ a, (a = o ∨ a ∈ l :: zs) → (rdP m a f).isSome → rdP m4 a f = rdP m a f := by
    intro f hf a ha hrd
    have hne : o = a → f ≠ t.cnt := fun _ => by
      rcases hf with rfl | rfl | rfl | rfl | rfl
      · exact hd.next_cnt
      · exact hd.prev_cnt
      · exact hd.inl_cnt
      · exact hd.cnt_head.symm
      · exact hd.cnt_tail.symm
    have h1 : rdP (wrP m o t.cnt (.u32 (c0 + 1))) a f = rdP m a f := Lens.rdP_keep (hso a ha) hne _
    rw [tree_keep hd hs4.writes hsep ha (by rcases hf with h | h | h | h | h <;> simp only [h, true_or, or_true])
      (by rw [h1]; exact hrd), h1]
  have rdN : ∀ a ∈ l :: zs, (rdP m a t.next).isSome := fun a ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hlP.isSome
    · exact (hlN a ha).isSome
  have rdQ : ∀ a ∈ l :: zs, (rdP m a t.prev).isSome := fun a ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hlQ.isSome
    · exact (hlPv a ha).isSome
  have rdI : ∀ a ∈ l :: zs, (rdP m a t.inl).isSome := fun a ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hlB.isSome
    · exact (hlI a ha).isSome
  have hh : rdP m4 o t.head = rdP m o t.head :=
    hkeep _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) o (Or.inl rfl) (by simp [hh0])
  have htl : rdP m4 o t.tail = rdP m o t.tail :=
    hkeep _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) o (Or.inl rfl) (by simp [htl0])
  have hS4 : t.sproj m4 o (l :: zs) = S4 := by
    have htree : Lens.heapOf t m4 (l :: zs) (dP (rdP m4 o t.root)) (dC (rdP m4 o t.cnt)) = H4 := St.heap hs4
    have hlink : Tr.link t m4 (l :: zs) = Tr.link t m (l :: zs) := by
      funext a
      simp only [Tr.link]
      split
      · rename_i ha
        rw [hkeep _ (Or.inl rfl) a (Or.inr ha) (rdN a ha), hkeep _ (Or.inr (Or.inl rfl)) a (Or.inr ha) (rdQ a ha),
          hkeep _ (Or.inr (Or.inr (Or.inl rfl))) a (Or.inr ha) (rdI a ha)]
      · rfl
    simp only [Tr.sproj, S4, S0, htree, hlink, hh, htl]
  have hok4 : t.Ok m4 o (l :: zs) := by
    obtain ⟨c4, hc4, -⟩ := hs4.cntRd
    refine ⟨⟨_, hs4.root⟩, ⟨_, hc4⟩, ?_, ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
    · rw [hh]; exact ⟨_, hh0⟩
    · rw [htl]; exact ⟨_, htl0⟩
    · rw [hkeep _ (Or.inl rfl) a (Or.inr ha) (rdN a ha)]
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hlP
      · exact hlN a ha
    · rw [hkeep _ (Or.inr (Or.inl rfl)) a (Or.inr ha) (rdQ a ha)]
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hlQ
      · exact hlPv a ha
    · rw [hkeep _ (Or.inr (Or.inr (Or.inl rfl))) a (Or.inr ha) (rdI a ha)]
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hlB
      · exact hlI a ha
  have hmemL : ∀ a, a ∈ insertBy (keyOf S0.tree.nodes) true l zs ↔ a ∈ l :: zs := by
    intro a; rw [insertBy_mem, List.mem_cons]
  have hsepL : SepOn o (insertBy (keyOf (node t m)) true l zs) := by
    intro a b ha hb
    rw [hkey, hmemL] at ha hb
    exact hsep a b ha hb
  have hzs' : ∀ a ∈ insertBy (keyOf (node t m)) true l zs, a ∈ l :: zs := by
    intro a ha; rw [hkey, hmemL] at ha; exact ha
  have hfinal : ∀ m', t.sproj m' o (l :: zs) = S' → t.Ok m' o (l :: zs) →
      t.Rep m' o (insertBy (keyOf (node t m)) true l zs) := by
    intro m' hview hok'
    refine ⟨?_, hok'.mono hzs', hsepL, fun a ha => ?_⟩
    · rw [hkey, sproj_congr hmemL, hview]; exact hokS
    · rw [hkey] at ha ⊢
      rw [sproj_congr hmemL, hview]
      simp only [S', setIn_inS, spliceF_inS, S4]
      split
      · rfl
      · rename_i hal
        have haz : a ∈ zs := (List.mem_cons.mp ((hmemL a).mp ha)).resolve_left hal
        have : S0.link a = (t.sproj m o zs).link a := by
          simp [S0, Tr.sproj, Tr.link, haz]
        rw [this]; exact hfl a haz
  refine ex_ifNull rfl (fun hn => ?_) (fun p hp => ?_)
  · -- no successor: at the tail
    subst hn
    simp only [List.cons_append, List.nil_append]
    have htv : rdP m4 o t.tail = some (encPtr tl0) := by rw [htl]; exact htl0
    refine s_var rfl (ev_pq rfl htv) ?_
    obtain ⟨pv, hpv⟩ := hok4.prev l hlm
    refine ex_cons (x_set_pq rfl hpv (ev_var rfl)) ?_
    have ok5 := hok4.wrPtr hd hsl (Or.inr (Or.inl rfl)) tl0
    obtain ⟨nv, hnv⟩ := ok5.next l hlm
    refine ex_cons (x_set_pq rfl hnv (ev_null _)) ?_
    have ok6 := ok5.wrPtr hd hsl (Or.inl rfl) none
    refine ex_ifSome (x := "t") rfl (fun q hq => ?_) (fun hq => ?_)
    · subst hq
      have hqz : q ∈ zs := Threaded.tail_mem hT hStl
      have hqm : q ∈ l :: zs := List.mem_cons_of_mem _ hqz
      obtain ⟨qv, hqv⟩ := ok6.next q hqm
      refine ex_cons (x_set_pq rfl hqv (ev_var rfl)) ?_
      have ok7 := ok6.wrPtr hd (fun a ha => hsep q a (Or.inr hqm) ha) (Or.inl rfl) (some l)
      obtain ⟨tv, htv7⟩ := ok7.tail
      refine ex_cons (x_set_pq rfl htv7 (ev_var rfl)) ?_
      have ok8 := ok7.wrPtr hd hso (Or.inr (Or.inr (Or.inr rfl))) (some l)
      obtain ⟨iv, hiv⟩ := ok8.inl l hlm
      refine ex_cons (x_set_pq rfl hiv (ev_lit_bool true)) ?_
      have ok9 := ok8.wrIn hd hsl true
      refine ex_nil ⟨rfl, hfinal _ ?_ ok9, ?_⟩
      · simp only [Mem.toStore_toMem, ← encPtr_none]
        rw [sproj_wrIn hd hsep hlm (ok8.inl l hlm).isSome, sproj_wrTail hd hsep ok7.tail.isSome,
          sproj_wrNext hd hsep hqm (ok6.next q hqm).isSome,
          sproj_wrNext hd hsep hlm (ok5.next l hlm).isSome, sproj_wrPrev hd hsep hlm (hok4.prev l hlm).isSome, hS4]
        have : S' = ((((S4.setPrev l (some q)).setNext l none).setNext q (some l)).setTail (some l)).setIn l true := by
          simp only [S', spliceF, S4, hStl, setNextOrHead]
        rw [← this]
      · wclose hw4
    · subst hq
      obtain ⟨hv, hhv⟩ := ok6.head
      refine ex_cons (x_set_pq rfl hhv (ev_var rfl)) ?_
      have ok7 := ok6.wrPtr hd hso (Or.inr (Or.inr (Or.inl rfl))) (some l)
      obtain ⟨tv, htv7⟩ := ok7.tail
      refine ex_cons (x_set_pq rfl htv7 (ev_var rfl)) ?_
      have ok8 := ok7.wrPtr hd hso (Or.inr (Or.inr (Or.inr rfl))) (some l)
      obtain ⟨iv, hiv⟩ := ok8.inl l hlm
      refine ex_cons (x_set_pq rfl hiv (ev_lit_bool true)) ?_
      have ok9 := ok8.wrIn hd hsl true
      refine ex_nil ⟨rfl, hfinal _ ?_ ok9, ?_⟩
      · simp only [Mem.toStore_toMem, ← encPtr_none]
        rw [sproj_wrIn hd hsep hlm (ok8.inl l hlm).isSome, sproj_wrTail hd hsep ok7.tail.isSome,
          sproj_wrHead hd hsep ok6.head.isSome,
          sproj_wrNext hd hsep hlm (ok5.next l hlm).isSome, sproj_wrPrev hd hsep hlm (hok4.prev l hlm).isSome, hS4]
        have : S' = ((((S4.setPrev l none).setNext l none).setHead (some l)).setTail (some l)).setIn l true := by
          simp only [S', spliceF, S4, hStl, setNextOrHead]
        rw [← this]
      · wclose hw4
  · -- before the successor `p`
    subst hp
    simp only [List.cons_append, List.nil_append]
    have hpz : p ∈ zs := hnbm p rfl
    have hpm : p ∈ l :: zs := List.mem_cons_of_mem _ hpz
    obtain ⟨v, hv⟩ := hok4.prev p hpm
    have hvp : v = (S0.link p).prev := by
      have : rdP m p t.prev = some (encPtr v) := by
        rw [← hkeep _ (Or.inr (Or.inl rfl)) p (Or.inr hpm) (rdQ p hpm)]; exact hv
      simp only [S0, Tr.sproj, Tr.link, hpm, if_true, this, dP_encPtr]
    refine s_var rfl (ev_pq rfl hv) ?_
    obtain ⟨pv, hpv⟩ := hok4.prev l hlm
    refine ex_cons (x_set_pq rfl hpv (ev_var rfl)) ?_
    have ok5 := hok4.wrPtr hd hsl (Or.inr (Or.inl rfl)) v
    obtain ⟨nv, hnv⟩ := ok5.next l hlm
    refine ex_cons (x_set_pq rfl hnv (ev_var rfl)) ?_
    have ok6 := ok5.wrPtr hd hsl (Or.inl rfl) (some p)
    obtain ⟨qv, hqv⟩ := ok6.prev p hpm
    refine ex_cons (x_set_pq rfl hqv (ev_var rfl)) ?_
    have ok7 := ok6.wrPtr hd (fun a ha => hsep p a (Or.inr hpm) ha) (Or.inr (Or.inl rfl)) (some l)
    refine ex_ifSome (x := "prev") rfl (fun q hq => ?_) (fun hq => ?_)
    · subst hq
      have hqz : q ∈ zs := Threaded.prev_mem hT hpz hvp.symm
      have hqm : q ∈ l :: zs := List.mem_cons_of_mem _ hqz
      obtain ⟨wv, hwv⟩ := ok7.next q hqm
      refine ex_cons (x_set_pq rfl hwv (ev_var rfl)) ?_
      have ok8 := ok7.wrPtr hd (fun a ha => hsep q a (Or.inr hqm) ha) (Or.inl rfl) (some l)
      obtain ⟨iv, hiv⟩ := ok8.inl l hlm
      refine ex_cons (x_set_pq rfl hiv (ev_lit_bool true)) ?_
      have ok9 := ok8.wrIn hd hsl true
      refine ex_nil ⟨rfl, hfinal _ ?_ ok9, ?_⟩
      · simp only [Mem.toStore_toMem, ← encPtr_none]
        rw [sproj_wrIn hd hsep hlm (ok8.inl l hlm).isSome,
          sproj_wrNext hd hsep hqm (ok7.next q hqm).isSome,
          sproj_wrPrev hd hsep hpm (ok6.prev p hpm).isSome, sproj_wrNext hd hsep hlm (ok5.next l hlm).isSome,
          sproj_wrPrev hd hsep hlm (hok4.prev l hlm).isSome, hS4]
        have : S' = ((((S4.setPrev l (some q)).setNext l (some p)).setPrev p (some l)).setNext q (some l)).setIn
            l true := by
          simp only [S', spliceF, S4, ← hvp, setNextOrHead]
        rw [← this]
      · wclose hw4
    · subst hq
      obtain ⟨hv', hhv⟩ := ok7.head
      refine ex_cons (x_set_pq rfl hhv (ev_var rfl)) ?_
      have ok8 := ok7.wrPtr hd hso (Or.inr (Or.inr (Or.inl rfl))) (some l)
      obtain ⟨iv, hiv⟩ := ok8.inl l hlm
      refine ex_cons (x_set_pq rfl hiv (ev_lit_bool true)) ?_
      have ok9 := ok8.wrIn hd hsl true
      refine ex_nil ⟨rfl, hfinal _ ?_ ok9, ?_⟩
      · simp only [Mem.toStore_toMem, ← encPtr_none]
        rw [sproj_wrIn hd hsep hlm (ok8.inl l hlm).isSome, sproj_wrHead hd hsep ok7.head.isSome,
          sproj_wrPrev hd hsep hpm (ok6.prev p hpm).isSome, sproj_wrNext hd hsep hlm (ok5.next l hlm).isSome,
          sproj_wrPrev hd hsep hlm (hok4.prev l hlm).isSome, hS4]
        have : S' = ((((S4.setPrev l none).setNext l (some p)).setPrev p (some l)).setHead (some l)).setIn
            l true := by
          simp only [S', spliceF, S4, ← hvp, setNextOrHead]
        rw [← this]
      · wclose hw4


/-! ## Remove -/

/-- The frame `RemoveImpl` starts in. -/
theorem remove_frame (m : Mem) (o l : Path) :
    buildFrame m (removeImplDef t.c) [encPtr (some o), encPtr (some l)] =
      .ok [("parent", encPtr (some o)), ("l", encPtr (some l)), ("_prev", .null), ("_next", .null)] := rfl

/-- **`RemoveImpl(parent, l)`.** A memory holding the ordered list `zs` at
`o`, `l` on it: the call returns, and the memory holds `zs.erase l`; `l`'s
flag is false. Only the side's fields of `zs` and the owner change. -/
theorem remove_callAt {prog : Program} (hv : t.Valid) (hok : TreeNamesOk prog t)
    (hlk : lookupFun prog (t.c.fn "RemoveImpl") = .ok (removeImplDef t.c))
    {m : Mem} {o l : Path} {zs : List Path}
    (hr : t.Rep m o zs) (hl : l ∈ zs) (hc : zs.length + 1 < 2 ^ 32) (dd : Nat) :
    ∃ m', callAt prog (dd + 3) m (t.c.fn "RemoveImpl") [encPtr (some o), encPtr (some l)] = .ok (m', none) ∧
      t.Rep m' o (zs.erase l) ∧ rdP m' l t.inl = some (.bool false) ∧ PWrites (t.sideFp o zs) m m' ∧
      (∃ n, node t m' l = some n) ∧ rdP m' l t.next = some .null ∧ rdP m' l t.prev = some .null := by
  have hd := hv.distinct
  let L := hd.lens
  obtain ⟨hS, hok0, hsep, hfl⟩ := hr
  have hok0' := hok0
  obtain ⟨⟨r0, hr0⟩, ⟨c0, hc0⟩, ⟨h0, hh0⟩, ⟨tl0, htl0⟩, hlN, hlPv, hlI⟩ := hok0'
  have hsl : ∀ a, (a = o ∨ a ∈ zs) → Sep l a := fun a ha => hsep l a (Or.inr hl) ha
  have hso : ∀ a, (a = o ∨ a ∈ zs) → Sep o a := fun a ha => hsep o a (Or.inl rfl) ha
  have hSt : (t.sproj m o zs).tree = Lens.heapOf t m zs r0 c0.toNat := by
    simp only [Tr.sproj, hr0, hc0, dP_encPtr, dC]
  obtain ⟨hsh, hT, hcnt⟩ := hS
  have hcz : c0.toNat = zs.length := by rw [hSt] at hcnt; exact hcnt
  -- the model
  obtain ⟨S', hside, hokS, hinS, -, -⟩ := Side.sideRemoveF_spec true ⟨hsh, hT, hcnt⟩ hl
  obtain ⟨T, htr, hr2⟩ := Exec.bind_some hside
  simp only [pure, Option.some.injEq] at hr2
  -- memory: the tree first
  have hs0 : L.St ⟨o, zs, m⟩ m (t.sproj m o zs).tree := hSt ▸ Lens.St.init L hsep hr0 hc0
  have hc0' : (t.sproj m o zs).tree.cnt + 1 < 2 ^ 32 := by rw [hSt]; simp only [Lens.heapOf]; omega
  obtain ⟨m1, hcall1, hs1⟩ := remove_sim L (lk_rot hok) (lk_delFix hok) (lk_transplant hok) (lk_min hok)
    (lk_remove hok) hs0 hc0' htr dd
  -- the removed node stays a node, its links cleared
  obtain ⟨T', htr', -, -, nl, hnl, -⟩ := Rbtree.Tree.treeRemoveF_shape (z := l) hsh (by simpa using hl)
    (by simp [hcnt])
  rw [htr] at htr'
  cases htr'
  refine callAt_none (P := fun m' => t.Rep m' o (zs.erase l) ∧ rdP m' l t.inl = some (.bool false) ∧
      PWrites (t.sideFp o zs) m m' ∧ (∃ n, node t m' l = some n) ∧ rdP m' l t.next = some .null ∧
      rdP m' l t.prev = some .null) hlk (remove_frame m o l) rfl ?_
  have hw1 : PWrites (t.sideFp o zs) m m1 := hs1.writes.mono (treeFp_le rfl rfl)
  unfold_body
  refine ex_call (d := dd + 2) (args2 (ev_var rfl) (ev_var rfl)) hcall1 ?_
  -- after the tree: list and owner fields as in `m`
  have hkeep : ∀ f, (f = t.next ∨ f = t.prev ∨ f = t.inl ∨ f = t.head ∨ f = t.tail ∨ f = t.cnt) →
      ∀ a, (a = o ∨ a ∈ zs) → (rdP m a f).isSome → rdP m1 a f = rdP m a f :=
    fun f hf a ha hrd => tree_keep hd hs1.writes hsep ha hf hrd
  let S1 : SideHeap Path := { t.sproj m o zs with tree := T }
  have hh : rdP m1 o t.head = rdP m o t.head := hkeep _ (by simp) o (Or.inl rfl) (by simp [hh0])
  have htl : rdP m1 o t.tail = rdP m o t.tail := hkeep _ (by simp) o (Or.inl rfl) (by simp [htl0])
  have hS1 : t.sproj m1 o zs = S1 := by
    have htree : Lens.heapOf t m1 zs (dP (rdP m1 o t.root)) (dC (rdP m1 o t.cnt)) = T := St.heap hs1
    have hlink : Tr.link t m1 zs = Tr.link t m zs := by
      funext a
      simp only [Tr.link]
      split
      · rename_i ha
        rw [hkeep _ (by simp) a (Or.inr ha) (hlN a ha).isSome, hkeep _ (by simp) a (Or.inr ha) (hlPv a ha).isSome,
          hkeep _ (by simp) a (Or.inr ha) (hlI a ha).isSome]
      · rfl
    simp only [Tr.sproj, S1, htree, hlink, hh, htl]
  have hok1 : t.Ok m1 o zs := by
    obtain ⟨c1, hc1, -⟩ := hs1.cntRd
    refine ⟨⟨_, hs1.root⟩, ⟨_, hc1⟩, ?_, ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
    · rw [hh]; exact ⟨_, hh0⟩
    · rw [htl]; exact ⟨_, htl0⟩
    · rw [hkeep _ (by simp) a (Or.inr ha) (hlN a ha).isSome]; exact hlN a ha
    · rw [hkeep _ (by simp) a (Or.inr ha) (hlPv a ha).isSome]; exact hlPv a ha
    · rw [hkeep _ (by simp) a (Or.inr ha) (hlI a ha).isSome]; exact hlI a ha
  -- _prev = l->prev; _next = l->next;
  have hprv : rdP m1 l t.prev = some (encPtr ((t.sproj m o zs).link l).prev) := by
    obtain ⟨v, hv⟩ := hok1.prev l hl
    have : rdP m l t.prev = some (encPtr v) := by
      rw [← hkeep _ (by simp) l (Or.inr hl) (hlPv l hl).isSome]; exact hv
    rw [hv]; simp only [Tr.sproj, Tr.link, hl, if_true, this, dP_encPtr]
  have hnxt : rdP m1 l t.next = some (encPtr ((t.sproj m o zs).link l).next) := by
    obtain ⟨v, hv⟩ := hok1.next l hl
    have : rdP m l t.next = some (encPtr v) := by
      rw [← hkeep _ (by simp) l (Or.inr hl) (hlN l hl).isSome]; exact hv
    rw [hv]; simp only [Tr.sproj, Tr.link, hl, if_true, this, dP_encPtr]
  refine s_var rfl (ev_pq rfl hprv) ?_
  refine s_var rfl (ev_pq rfl hnxt) ?_
  -- if (_prev != NULL) _prev->next = _next; else parent->head = _next;
  refine ex_join (P := fun m' loc' => loc' = Env.set (Env.set [("parent", encPtr (some o)), ("l", encPtr (some l)),
      ("_prev", Value.null), ("_next", Value.null)] "_prev"
        (encPtr ((t.sproj m o zs).link l).prev)) "_next" (encPtr ((t.sproj m o zs).link l).next) ∧
      t.Ok m' o zs ∧ t.sproj m' o zs = setNextOrHead S1 ((t.sproj m o zs).link l).prev
        ((t.sproj m o zs).link l).next ∧ PWrites (t.sideFp o zs) m m') ?_ (fun m2 loc2 hP => ?_)
  · refine ex_ifSome (x := "_prev") rfl (fun q hq => ?_) (fun hq => ?_)
    · have hqz : q ∈ zs := Threaded.prev_mem hT hl hq
      obtain ⟨w, hw⟩ := hok1.next q hqz
      refine ex_cons (x_set_pq (by simp only [hq]; rfl) hw (ev_var rfl)) ?_
      refine ex_nil ⟨rfl, rfl, hok1.wrPtr hd (fun a ha => hsep q a (Or.inr hqz) ha) (Or.inl rfl) _, ?_, ?_⟩
      · simp only [Store.toMem_glb, Mem.toStore_toMem]
        rw [sproj_wrNext hd hsep hqz (hok1.next q hqz).isSome, hS1, hq]; rfl
      · wclose hw1
    · obtain ⟨w, hw⟩ := hok1.head
      refine ex_cons (x_set_pq rfl hw (ev_var rfl)) ?_
      refine ex_nil ⟨rfl, rfl, hok1.wrPtr hd hso (Or.inr (Or.inr (Or.inl rfl))) _, ?_, ?_⟩
      · simp only [Mem.toStore_toMem]
        rw [sproj_wrHead hd hsep hok1.head.isSome, hS1, hq]; rfl
      · wclose hw1
  obtain ⟨rfl, hok2, hS2, hw2⟩ := hP
  -- if (_next != NULL) _next->prev = _prev; else parent->tail = _prev;
  refine ex_join (P := fun m' loc' => loc' = Env.set (Env.set [("parent", encPtr (some o)), ("l", encPtr (some l)),
      ("_prev", Value.null), ("_next", Value.null)] "_prev"
        (encPtr ((t.sproj m o zs).link l).prev)) "_next" (encPtr ((t.sproj m o zs).link l).next) ∧
      t.Ok m' o zs ∧ t.sproj m' o zs = setPrevOrTail (setNextOrHead S1 ((t.sproj m o zs).link l).prev
        ((t.sproj m o zs).link l).next) ((t.sproj m o zs).link l).next ((t.sproj m o zs).link l).prev ∧
      PWrites (t.sideFp o zs) m m') ?_ (fun m3 loc3 hP => ?_)
  · refine ex_ifSome (x := "_next") rfl (fun q hq => ?_) (fun hq => ?_)
    · have hqz : q ∈ zs := Threaded.next_mem hT hl hq
      obtain ⟨w, hw⟩ := hok2.prev q hqz
      refine ex_cons (x_set_pq (by simp only [hq]; rfl) hw (ev_var rfl)) ?_
      refine ex_nil ⟨rfl, rfl, hok2.wrPtr hd (fun a ha => hsep q a (Or.inr hqz) ha) (Or.inr (Or.inl rfl)) _, ?_, ?_⟩
      · simp only [Mem.toStore_toMem]
        rw [sproj_wrPrev hd hsep hqz (hok2.prev q hqz).isSome, hS2, hq]; rfl
      · wclose hw2
    · obtain ⟨w, hw⟩ := hok2.tail
      refine ex_cons (x_set_pq rfl hw (ev_var rfl)) ?_
      refine ex_nil ⟨rfl, rfl, hok2.wrPtr hd hso (Or.inr (Or.inr (Or.inr rfl))) _, ?_, ?_⟩
      · simp only [Mem.toStore_toMem]
        rw [sproj_wrTail hd hsep hok2.tail.isSome, hS2, hq]; rfl
      · wclose hw2
  obtain ⟨rfl, hok3, hS3, hwr3⟩ := hP
  have hnode3 : node t m3 l = some nl := by
    have := congrArg (fun S : SideHeap Path => S.tree.nodes l) hS3
    simp only [Tr.sproj, setPrevOrTail_tree, setNextOrHead_tree, Lens.heapOf, hl, if_true, S1] at this
    rw [this]; exact hnl
  -- l->next = NULL; l->prev = NULL; l->in = false; parent->n = parent->n - 1;
  obtain ⟨c3, hc3⟩ := hok3.cnt
  have hc3T : c3.toNat = T.cnt := by
    have := congrArg (fun S : SideHeap Path => S.tree.cnt) hS3
    simp only [Tr.sproj, hc3, dC, setPrevOrTail_tree, setNextOrHead_tree, Lens.heapOf] at this
    exact this
  have hTc : T.cnt = zs.length := by
    rw [hs1.cnt]; simp only [Lens.cnt0, hc0]; exact hcz
  obtain ⟨w1, hw1'⟩ := hok3.next l hl
  refine ex_cons (x_set_pq rfl hw1' (ev_null _)) ?_
  have ok4 := hok3.wrPtr hd hsl (Or.inl rfl) none
  obtain ⟨w2, hw2'⟩ := ok4.prev l hl
  refine ex_cons (x_set_pq rfl hw2' (ev_null _)) ?_
  have ok5 := ok4.wrPtr hd hsl (Or.inr (Or.inl rfl)) none
  obtain ⟨w3, hw3⟩ := ok5.inl l hl
  refine ex_cons (x_set_pq rfl hw3 (ev_lit_bool false)) ?_
  have ok6 := ok5.wrIn hd hsl false
  have hc6 : rdP (wrP (wrP (wrP m3 l t.next (encPtr none)) l t.prev (encPtr none)) l t.inl (.bool false)) o t.cnt =
      some (.u32 c3) := by
    rw [Lens.rdP_keep (hsl o (Or.inl rfl)) (fun _ => hd.inl_cnt.symm),
      Lens.rdP_keep (hsl o (Or.inl rfl)) (fun _ => hd.prev_cnt.symm),
      Lens.rdP_keep (hsl o (Or.inl rfl)) (fun _ => hd.next_cnt.symm)]
    exact hc3
  refine ex_cons (x_set_pq rfl hc6 (ev_bin_ok (by decide) (by decide) (ev_pq rfl hc6) (ev_lit_u32 1) rfl)) ?_
  have ok7 := ok6.wrCnt hd hso (c3 - 1)
  have hsub : (c3 - 1).toNat = c3.toNat - 1 := u32_sub_toNat (by
    have : 0 < zs.length := List.length_pos_of_mem hl
    simp; omega)
  have hmemE : ∀ a ∈ zs.erase l, a ∈ zs := fun a ha => List.mem_of_mem_erase ha
  have hfin : t.sproj (wrP (wrP (wrP (wrP m3 l t.next (encPtr none)) l t.prev (encPtr none)) l t.inl
      (.bool false)) o t.cnt (.u32 (c3 - 1))) o zs =
      { Side.unlinkF { t.sproj m o zs with tree := T } l with
        tree := { (Side.unlinkF { t.sproj m o zs with tree := T } l).tree with
          cnt := (Side.unlinkF { t.sproj m o zs with tree := T } l).tree.cnt - 1 } } := by
    rw [sproj_wrCnt hd hsep ok6.cnt.isSome, sproj_wrIn hd hsep hl (ok5.inl l hl).isSome,
      sproj_wrPrev hd hsep hl (ok4.prev l hl).isSome, sproj_wrNext hd hsep hl (hok3.next l hl).isSome, hS3]
    simp only [Side.unlinkF, S1, hsub, hc3T, SideHeap.setNext, SideHeap.setPrev, SideHeap.setIn,
      setPrevOrTail_tree, setNextOrHead_tree]
  refine ex_nil ⟨rfl, ⟨?_, ok7.mono hmemE, fun a b ha hb => hsep a b
    (ha.imp id (hmemE a)) (hb.imp id (hmemE b)), fun a ha => ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Mem.toStore_toMem, ← encPtr_none]
    rw [← hr2, ← hfin, erase_eq] at hokS
    exact sideOK_restrict hokS hmemE (fun a ha => ha)
  · simp only [Mem.toStore_toMem, ← encPtr_none]
    have hane : a ≠ l := ((List.Nodup.mem_erase_iff hT.nodup).mp (erase_eq zs l ▸ ha)).1
    have e1 : ∀ M, (t.sproj M o (zs.erase l)).link a = (t.sproj M o zs).link a := fun M => by
      simp [Tr.sproj, Tr.link, ha, hmemE a ha]
    rw [e1, hfin]
    simp only [Side.unlinkF, setIn_inS, if_neg hane, setPrev_inS, setNext_inS, setPrevOrTail_inS,
      setNextOrHead_inS]
    exact hfl a (hmemE a ha)
  · rw [Mem.toStore_toMem, Lens.rdP_keep (hso l (Or.inr hl)) (fun _ => hd.inl_cnt)]
    exact rdP_wrP_self (Option.isSome_iff_exists.mpr ⟨_, hw3⟩) _
  · wclose hwr3
  · -- `l` still decodes: its five node fields are none of the four written
    have hso' := hso l (Or.inr hl)
    have hll := hsl l (Or.inr hl)
    refine ⟨nl, ?_⟩
    rw [Mem.toStore_toMem, ← hnode3]
    unfold node
    rw [Lens.rdP_keep hso' (fun _ => hd.key_cnt), Lens.rdP_keep hll (fun _ => hd.key_inl),
      Lens.rdP_keep hll (fun _ => hd.key_prev), Lens.rdP_keep hll (fun _ => hd.key_next),
      Lens.rdP_keep hso' (fun _ => hd.left_cnt), Lens.rdP_keep hll (fun _ => hd.left_inl),
      Lens.rdP_keep hll (fun _ => hd.left_prev), Lens.rdP_keep hll (fun _ => hd.left_next),
      Lens.rdP_keep hso' (fun _ => hd.right_cnt), Lens.rdP_keep hll (fun _ => hd.right_inl),
      Lens.rdP_keep hll (fun _ => hd.right_prev), Lens.rdP_keep hll (fun _ => hd.right_next),
      Lens.rdP_keep hso' (fun _ => hd.parent_cnt), Lens.rdP_keep hll (fun _ => hd.parent_inl),
      Lens.rdP_keep hll (fun _ => hd.parent_prev), Lens.rdP_keep hll (fun _ => hd.parent_next),
      Lens.rdP_keep hso' (fun _ => hd.red_cnt), Lens.rdP_keep hll (fun _ => hd.red_inl),
      Lens.rdP_keep hll (fun _ => hd.red_prev), Lens.rdP_keep hll (fun _ => hd.red_next)]
  · rw [Mem.toStore_toMem, Lens.rdP_keep (hso l (Or.inr hl)) (fun _ => hd.next_cnt),
      Lens.rdP_keep (hsl l (Or.inr hl)) (fun _ => hd.next_inl),
      Lens.rdP_keep (hsl l (Or.inr hl)) (fun _ => hd.next_prev)]
    exact rdP_wrP_self (Option.isSome_iff_exists.mpr ⟨_, hw1'⟩) _
  · rw [Mem.toStore_toMem, Lens.rdP_keep (hso l (Or.inr hl)) (fun _ => hd.prev_cnt),
      Lens.rdP_keep (hsl l (Or.inr hl)) (fun _ => hd.prev_inl)]
    exact rdP_wrP_self (Option.isSome_iff_exists.mpr ⟨_, hw2'⟩) _


/-! ## Reading the list -/

/-- The element before `a` (`a->prev`) on a list with consistent back links. -/
theorem bseg_prevB {α : Type} [DecidableEq α] {pv : α → Option α} :
    ∀ {b : Option α} {zs : List α}, Side.BSeg pv b zs → zs.Nodup → ∀ a ∈ zs, pv a = prevB b zs a
  | _, [], _, _, a, ha => by cases ha
  | b, c :: r, ⟨h1, h2⟩, hnd, a, ha => by
    by_cases e : c = a
    · subst e; simp [prevB, h1]
    · have ha' : a ∈ r := by
        rcases List.mem_cons.mp ha with h | h
        · exact absurd h.symm e
        · exact h
      simp only [prevB, e, if_false]
      exact bseg_prevB h2 (List.nodup_cons.mp hnd).2 a ha'

section reads
variable {m : Mem} {o : Path} {zs : List Path}

theorem _root_.Amcc.Gen.RbtreeC.Tr.Rep.glob (hown : OwnerAt t.c o) (hr : t.Rep m o zs) :
    ∀ g, t.c.glob = some g → ∃ v, Env.get? m.glb g = some v := by
  intro g hg
  have h := hown
  unfold OwnerAt at h; rw [hg] at h; subst h
  obtain ⟨v, hv⟩ := hr.2.1.root
  exact glob_of_rdP hv

/-- The owner's `head` is the first row. -/
theorem _root_.Amcc.Gen.RbtreeC.Tr.Rep.head (hr : t.Rep m o zs) : rdP m o t.head = some (encPtr zs.head?) := by
  obtain ⟨⟨-, hT, -⟩, hok, -, -⟩ := hr
  obtain ⟨h0, hh0⟩ := hok.head
  have := seg_head hT.fwd
  simp only [Tr.sproj, hh0, dP_encPtr] at this
  rw [hh0, this]

/-- The owner's `tail` is the last row. -/
theorem _root_.Amcc.Gen.RbtreeC.Tr.Rep.tail (hr : t.Rep m o zs) : rdP m o t.tail = some (encPtr zs.getLast?) := by
  obtain ⟨⟨-, hT, -⟩, hok, -, -⟩ := hr
  obtain ⟨t0, ht0⟩ := hok.tail
  have := hT.tail
  simp only [Tr.sproj, ht0, dP_encPtr] at this
  rw [ht0, this]

/-- The owner's count is the length. -/
theorem _root_.Amcc.Gen.RbtreeC.Tr.Rep.cnt (hr : t.Rep m o zs) : rdP m o t.cnt = some (.u32 (UInt32.ofNat zs.length)) := by
  obtain ⟨⟨-, -, hc⟩, hok, -, -⟩ := hr
  obtain ⟨c0, hc0⟩ := hok.cnt
  simp only [Tr.sproj, Lens.heapOf, hc0, dC] at hc
  rw [hc0, ← hc, UInt32.ofNat_toNat]

/-- The owner's root is `NULL` exactly when the list is empty. -/
theorem _root_.Amcc.Gen.RbtreeC.Tr.Rep.root (hr : t.Rep m o zs) : ∃ r : Ptr, rdP m o t.root = some (encPtr r) ∧ r.isNone = zs.isEmpty := by
  obtain ⟨⟨⟨tr, htr, e⟩, -, -⟩, hok, -, -⟩ := hr
  obtain ⟨r0, hr0⟩ := hok.root
  refine ⟨r0, hr0, ?_⟩
  have hroot := htr.root
  simp only [Tr.sproj, Lens.heapOf, hr0, dP_encPtr] at hroot
  simp only [if_true] at e
  subst e
  subst hroot
  cases tr <;> simp

/-- **Walk order**: a listed row's `next` is the row after it. -/
theorem _root_.Amcc.Gen.RbtreeC.Tr.Rep.next (hr : t.Rep m o zs) {a : Path} (ha : a ∈ zs) :
    rdP m a t.next = some (encPtr (nextAfter zs a)) := by
  obtain ⟨⟨-, hT, -⟩, hok, -, -⟩ := hr
  obtain ⟨v, hv⟩ := hok.next a ha
  have := seg_nextAfter hT.fwd hT.nodup a ha
  simp only [Tr.sproj, Tr.link, ha, if_true, hv, dP_encPtr] at this
  rw [hv, this]

/-- A listed row's `prev` is the row before it. -/
theorem _root_.Amcc.Gen.RbtreeC.Tr.Rep.prev (hr : t.Rep m o zs) {a : Path} (ha : a ∈ zs) :
    rdP m a t.prev = some (encPtr (prevB none zs a)) := by
  obtain ⟨⟨-, hT, -⟩, hok, -, -⟩ := hr
  obtain ⟨v, hv⟩ := hok.prev a ha
  have := bseg_prevB hT.bwd hT.nodup a ha
  simp only [Tr.sproj, Tr.link, ha, if_true, hv, dP_encPtr] at this
  rw [hv, this]

/-- A listed row's flag is set. -/
theorem _root_.Amcc.Gen.RbtreeC.Tr.Rep.flag (hr : t.Rep m o zs) {a : Path} (ha : a ∈ zs) : rdP m a t.inl = some (.bool true) := by
  obtain ⟨-, hok, -, hfl⟩ := hr
  obtain ⟨b, hb⟩ := hok.inl a ha
  have := hfl a ha
  simp only [Tr.sproj, Tr.link, ha, if_true, hb, dB] at this
  rw [hb, this]

/-- A listed row holds a node, whose key is the row's key. -/
theorem _root_.Amcc.Gen.RbtreeC.Tr.Rep.node (hr : t.Rep m o zs) {a : Path} (ha : a ∈ zs) : ∃ n, node t m a = some n := by
  obtain ⟨⟨⟨tr, htr, e⟩, -, -⟩, -, -, -⟩ := hr
  simp only [if_true] at e
  obtain ⟨n, hn⟩ := Tree.rep_mem htr.rep (e ▸ ha)
  simp only [Tr.sproj, Lens.heapOf, ha, if_true] at hn
  exact ⟨n, hn⟩

end reads

/-! ## What `Rep` reads -/

/-- The fields `Rep` reads: the owner's four, each listed row's eight. -/
def repFp (t : Tr) (o : Path) (zs : List Path) : Path → Prop := fun w =>
  (∃ f, f ∈ t.parFields ∧ w = fldPath o f) ∨ (∃ a f, a ∈ zs ∧ f ∈ t.rowFields ∧ w = fldPath a f)

/-- **`Rep` reads only its footprint**: two memories that agree there hold
the same ordered list. With an operation's `PWrites` this is the frame law. -/
theorem rep_reads (o : Path) (zs : List Path) : PReads (repFp t o zs) (fun m => t.Rep m o zs) := by
  intro m m' hag ⟨hS, hok, hsep, hfl⟩
  have hO : ∀ f, f ∈ t.parFields → rdP m' o f = rdP m o f := fun f hf => hag _ (Or.inl ⟨f, hf, rfl⟩)
  have hR : ∀ a, a ∈ zs → ∀ f, f ∈ t.rowFields → rdP m' a f = rdP m a f :=
    fun a ha f hf => hag _ (Or.inr ⟨a, f, ha, hf, rfl⟩)
  have hsp : t.sproj m' o zs = t.sproj m o zs := by
    have hn : ∀ a, a ∈ zs → node t m' a = node t m a := fun a ha => by
      unfold node
      rw [hR a ha t.key (by simp [Tr.rowFields]), hR a ha t.left (by simp [Tr.rowFields]),
        hR a ha t.right (by simp [Tr.rowFields]), hR a ha t.parent (by simp [Tr.rowFields]),
        hR a ha t.red (by simp [Tr.rowFields])]
    have hl : Tr.link t m' zs = Tr.link t m zs := by
      funext a
      simp only [Tr.link]
      split
      · rename_i ha
        rw [hR a ha t.next (by simp [Tr.rowFields]), hR a ha t.prev (by simp [Tr.rowFields]),
          hR a ha t.inl (by simp [Tr.rowFields])]
      · rfl
    have hh : Lens.heapOf t m' zs = Lens.heapOf t m zs := by
      funext r c
      simp only [Lens.heapOf, Heap.mk.injEq, and_true]
      funext a
      split
      · rename_i ha; exact hn a ha
      · rfl
    simp only [Tr.sproj, hh, hl, hO t.root (by simp [Tr.parFields]), hO t.cnt (by simp [Tr.parFields]),
      hO t.head (by simp [Tr.parFields]), hO t.tail (by simp [Tr.parFields])]
  refine ⟨hsp ▸ hS, ?_, hsep, fun a ha => hsp ▸ hfl a ha⟩
  exact ⟨hO t.root (by simp [Tr.parFields]) ▸ hok.root, hO t.cnt (by simp [Tr.parFields]) ▸ hok.cnt,
    hO t.head (by simp [Tr.parFields]) ▸ hok.head, hO t.tail (by simp [Tr.parFields]) ▸ hok.tail,
    fun a ha => hR a ha t.next (by simp [Tr.rowFields]) ▸ hok.next a ha,
    fun a ha => hR a ha t.prev (by simp [Tr.rowFields]) ▸ hok.prev a ha,
    fun a ha => hR a ha t.inl (by simp [Tr.rowFields]) ▸ hok.inl a ha⟩

/-! ## The API: one call specification per generated function -/

section api
variable {p : Program} {m : Mem} {o : Path} {zs : List Path}

/-- The tree functions resolve, from their nine lookups (what a schema's
file checks by `rfl`). -/
theorem treeNamesOk (h1 : lookupFun p (t.rot true) = .ok (t.rotFn true))
    (h2 : lookupFun p (t.rot false) = .ok (t.rotFn false))
    (h3 : lookupFun p (t.c.fn "InsertFixup") = .ok t.insFixFn) (h4 : lookupFun p (t.c.fn "Place") = .ok t.placeFn)
    (h5 : lookupFun p (t.c.fn "Transplant") = .ok t.transplantFn)
    (h6 : lookupFun p (t.c.fn "FirstImpl") = .ok t.minFn)
    (h7 : lookupFun p (t.c.fn "RemoveFixup") = .ok t.delFixFn)
    (h8 : lookupFun p (t.c.fn "TreeRemove") = .ok t.removeFn)
    (h9 : lookupFun p (t.c.fn "LowerBound") = .ok t.lbFn) : TreeNamesOk p t := by
  intro fd hfd
  simp only [Tr.funs, List.mem_cons, List.not_mem_nil, or_false] at hfd
  rcases hfd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9

/-- **`Insert(row)`, on the list.** A row not listed, holding a node and list
fields of the right shapes with its flag clear, separated from the owner and
the rows: the list becomes `insertBy key true q zs` — `q` after every row
of key at most its own, so equal keys keep insertion order. Only the side's
fields of `q :: zs` and the owner change. -/
theorem rep_insert (hv : t.Valid) (hok : TreeNamesOk p t)
    (hlkI : lookupFun p (t.c.fn "InsertImpl") = .ok (insertImplDef t.c))
    (hlk : lookupFun p (t.c.fn "Insert") = .ok (insertDef t.c))
    (hown : OwnerAt t.c o) (hr : t.Rep m o zs) {q : Path} (hq : q ∉ zs) (hsep : SepOn o (q :: zs))
    {nq : Node Path} (hn : node t m q = some nq) (hP : IsP (rdP m q t.next)) (hQ : IsP (rdP m q t.prev))
    (hI : rdP m q t.inl = some (.bool false)) (hc : zs.length + 2 < 2 ^ 32) (d : Nat) :
    ∃ m', callAt p (d + 3) m (t.c.fn "Insert") (argsV t.c o ++ [.ptr q]) = .ok (m', none) ∧
      t.Rep m' o (insertBy (keyOf (node t m)) true q zs) ∧ PWrites (t.sideFp o (q :: zs)) m m' := by
  obtain ⟨m', hcall, hr', hw⟩ := insert_callAt hv hok hlkI hr hsep hn hP hQ ⟨_, hI⟩ hq hc d
  have hfr := frame_fnP (ps := [("row", t.c.eT)]) (vs := [.ptr q]) (ls := []) (op := "Insert") (r := none)
    (body := [when (lnot (rf "row" (Rbtree.I t.c))) [call (t.c.fn "InsertImpl") [Rbtree.pa, rv "row"]]])
    hown (hr.glob hown) rfl (by simp) rfl
  generalize hloc : frameOf t.c o [("row", t.c.eT)] [.ptr q] [] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have hrow : loc.get? "row" = some (.ptr q) := by rw [← hloc]; frame_get hown
  obtain ⟨m'', h1, rfl⟩ := callAt_none (P := fun m'' => m'' = m') hlk hfr rfl (by
    refine ex_when (β := true) (by simp only [lnot, rf, fx]; rw [ev_lnot (ev_pq hrow hI)]; rfl) ?_
    simp only [if_true, List.append_nil]
    refine ex_call (d := d + 2) (args2 (ev_var hpar) (ev_var hrow)) hcall ?_
    exact ex_nil ⟨rfl, rfl⟩)
  exact ⟨_, h1, hr', hw⟩

/-- **`Remove(row)`, on the list.** A listed row: the list loses exactly it,
and its flag is clear; it is still a node (its links cleared), and its list
links are `NULL`, so it can go in again. Only the side's fields of `zs` and
the owner change. -/
theorem rep_remove (hv : t.Valid) (hok : TreeNamesOk p t)
    (hlkR : lookupFun p (t.c.fn "RemoveImpl") = .ok (removeImplDef t.c))
    (hlk : lookupFun p (t.c.fn "Remove") = .ok (removeDef t.c))
    (hown : OwnerAt t.c o) (hr : t.Rep m o zs) {q : Path} (hq : q ∈ zs) (hc : zs.length + 1 < 2 ^ 32)
    (d : Nat) :
    ∃ m', callAt p (d + 4) m (t.c.fn "Remove") (argsV t.c o ++ [.ptr q]) = .ok (m', none) ∧
      t.Rep m' o (zs.erase q) ∧ rdP m' q t.inl = some (.bool false) ∧ PWrites (t.sideFp o zs) m m' ∧
      (∃ n, node t m' q = some n) ∧ rdP m' q t.next = some .null ∧ rdP m' q t.prev = some .null := by
  have hI := hr.flag hq
  obtain ⟨m', hcall, hr', hfl', hw⟩ := remove_callAt hv hok hlkR hr hq hc d
  have hfr := frame_fnP (ps := [("row", t.c.eT)]) (vs := [.ptr q]) (ls := []) (op := "Remove") (r := none)
    (body := [when (rf "row" (Rbtree.I t.c)) [call (t.c.fn "RemoveImpl") [Rbtree.pa, rv "row"]]])
    hown (hr.glob hown) rfl (by simp) rfl
  generalize hloc : frameOf t.c o [("row", t.c.eT)] [.ptr q] [] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have hrow : loc.get? "row" = some (.ptr q) := by rw [← hloc]; frame_get hown
  obtain ⟨m'', h1, rfl⟩ := callAt_none (P := fun m'' => m'' = m') hlk hfr rfl (by
    refine ex_when (β := true) (ev_pq hrow hI) ?_
    simp only [if_true, List.append_nil]
    refine ex_call (d := d + 3) (args2 (ev_var hpar) (ev_var hrow)) hcall ?_
    exact ex_nil ⟨rfl, rfl⟩)
  exact ⟨_, h1, hr', hfl', hw⟩

/-- `First` returns the first row (`NULL` if none). -/
theorem rep_first (hlk : lookupFun p (t.c.fn "First") = .ok (firstDef t.c))
    (hown : OwnerAt t.c o) (hr : t.Rep m o zs) (d : Nat) :
    callAt p d m (t.c.fn "First") (argsV t.c o) = .ok (m, some (encPtr zs.head?)) := by
  obtain ⟨loc, hfr, hpar⟩ := reader_frame (op := "First") (r := some t.c.eT)
    (body := [ret (t.c.rpf "head")]) hown (hr.glob hown) rfl
  exact callAt_ret_read hlk hfr rfl (ev_pq hpar hr.head) d

/-- `Last` returns the last row (`NULL` if none). -/
theorem rep_last (hlk : lookupFun p (t.c.fn "Last") = .ok (lastDef t.c))
    (hown : OwnerAt t.c o) (hr : t.Rep m o zs) (d : Nat) :
    callAt p d m (t.c.fn "Last") (argsV t.c o) = .ok (m, some (encPtr zs.getLast?)) := by
  obtain ⟨loc, hfr, hpar⟩ := reader_frame (op := "Last") (r := some t.c.eT)
    (body := [ret (t.c.rpf "tail")]) hown (hr.glob hown) rfl
  exact callAt_ret_read hlk hfr rfl (ev_pq hpar hr.tail) d

/-- `N` returns the number of rows. -/
theorem rep_n (hlk : lookupFun p (t.c.fn "N") = .ok (nDef t.c))
    (hown : OwnerAt t.c o) (hr : t.Rep m o zs) (d : Nat) :
    callAt p d m (t.c.fn "N") (argsV t.c o) = .ok (m, some (.u32 (UInt32.ofNat zs.length))) := by
  obtain ⟨loc, hfr, hpar⟩ := reader_frame (op := "N") (r := some (.scalar .u32))
    (body := [ret (t.c.rpf "n")]) hown (hr.glob hown) rfl
  exact callAt_ret_read hlk hfr rfl (ev_pq hpar hr.cnt) d

/-- `EmptyQ` says whether the list is empty. -/
theorem rep_emptyQ (hlk : lookupFun p (t.c.fn "EmptyQ") = .ok (emptyQDef t.c))
    (hown : OwnerAt t.c o) (hr : t.Rep m o zs) (d : Nat) :
    callAt p d m (t.c.fn "EmptyQ") (argsV t.c o) = .ok (m, some (.bool zs.isEmpty)) := by
  obtain ⟨loc, hfr, hpar⟩ := reader_frame (op := "EmptyQ") (r := some (.scalar .bool))
    (body := [ret (eq (t.c.rpf "root") t.c.enul)]) hown (hr.glob hown) rfl
  obtain ⟨r, hrd, he⟩ := hr.root
  refine callAt_ret_read hlk hfr rfl ?_ d
  rw [← he]
  exact ev_bin_ok (by decide) (by decide) (ev_pq hpar hrd) (ev_null _) (bin_eq_encPtr_null r)

/-- `Next(row)` returns the row after it (`NULL` after the last). -/
theorem rep_next (hlk : lookupFun p (t.c.fn "Next") = .ok (nextDef t.c))
    (hr : t.Rep m o zs) {q : Path} (hq : q ∈ zs) (d : Nat) :
    callAt p d m (t.c.fn "Next") [.ptr q] = .ok (m, some (encPtr (nextAfter zs q))) :=
  callAt_ret_read hlk row_frame rfl (ev_pq (by rfl) (hr.next hq)) d

/-- `Prev(row)` returns the row before it (`NULL` before the first). -/
theorem rep_prev (hlk : lookupFun p (t.c.fn "Prev") = .ok (prevDef t.c))
    (hr : t.Rep m o zs) {q : Path} (hq : q ∈ zs) (d : Nat) :
    callAt p d m (t.c.fn "Prev") [.ptr q] = .ok (m, some (encPtr (prevB none zs q))) :=
  callAt_ret_read hlk row_frame rfl (ev_pq (by rfl) (hr.prev hq)) d

/-- `InTreeQ(row)` is true for a listed row. -/
theorem rep_inTreeQ (hlk : lookupFun p (t.c.fn "InTreeQ") = .ok (inTreeQDef t.c))
    (hr : t.Rep m o zs) {q : Path} (hq : q ∈ zs) (d : Nat) :
    callAt p d m (t.c.fn "InTreeQ") [.ptr q] = .ok (m, some (.bool true)) :=
  callAt_ret_read hlk row_frame rfl (ev_pq (by rfl) (hr.flag hq)) d

private theorem nextAfter_append_cons {α : Type} [DecidableEq α] {a : α} :
    ∀ {pre suf : List α}, (pre ++ a :: suf).Nodup → nextAfter (pre ++ a :: suf) a = suf.head?
  | [], _, _ => by simp [nextAfter]
  | b :: pre, suf, hnd => by
    have ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hne : b ≠ a := fun h => hnot (by subst h; simp)
    simp only [List.cons_append, nextAfter, hne, if_false]
    exact nextAfter_append_cons hnd'

/-- `LowerBound(parent, k)`: the first row whose key is at least `k`. -/
theorem lb_call (hv : t.Valid) (hok : TreeNamesOk p t) (hr : t.Rep m o zs) (hc : zs.length + 1 < 2 ^ 32)
    {kv : Value} {k : Nat} (hk : decKey t.kt (some kv) = some k) (d : Nat) :
    callAt p d m (t.c.fn "LowerBound") [encPtr (some o), kv] =
      .ok (m, some (encPtr (zs.find? (fun b => decide (k ≤ keyOf (node t m) b))))) := by
  have hd := hv.distinct
  let L := hd.lens
  obtain ⟨hS, hok0, hsep, -⟩ := id hr
  obtain ⟨⟨r0, hr0⟩, ⟨c0, hc0⟩, -⟩ := hok0
  have hSt : (t.sproj m o zs).tree = Lens.heapOf t m zs r0 c0.toNat := by
    simp only [Tr.sproj, hr0, hc0, dP_encPtr, dC]
  have hs0 : L.St ⟨o, zs, m⟩ m (t.sproj m o zs).tree := hSt ▸ Lens.St.init L hsep hr0 hc0
  have hcnt : (t.sproj m o zs).tree.cnt + 1 < 2 ^ 32 := by rw [hS.2.2]; exact hc
  obtain ⟨res, hleaf, hspec⟩ := Rbtree.Tree.lbLeafF_eq hS.1 (by simp [hS.2.2]) k
  simp only [↓reduceIte] at hspec
  have hnx : ∀ a, ((t.sproj m o zs).tree.nodes a).isSome → rdP m a (Rbtree.N t.c) = some (encPtr (nextAfter zs a)) := by
    intro a ha
    have haz : a ∈ zs := by
      rw [hSt] at ha; simp only [Lens.heapOf] at ha
      by_cases h : a ∈ zs
      · exact h
      · simp [h] at ha
    exact hr.next haz
  rw [lb_sim L (lk_lb hok) hk hs0 hcnt hnx hleaf d]
  have hfind : zs.find? (Ge (t.sproj m o zs).tree k) = zs.find? (fun b => decide (k ≤ keyOf (node t m) b)) :=
    Side.find?_congr (fun b hb => by simp [Ge, keyOf, hSt, Lens.heapOf, hb])
  rw [← hfind]
  cases res with
  | none => rw [hspec.2]
  | some ab =>
    cases ab with
    | mk a b =>
      cases b
      · rw [hspec.2]
      · obtain ⟨pre, suf, hzs, hfd⟩ := hspec
        have hna : nextAfter zs a = suf.head? := by rw [hzs]; exact nextAfter_append_cons (hzs ▸ hS.2.1.nodup)
        simp only [hfd, hna]

/-- **`FirstGe(key)`**: the first row, in order, whose key is at least `key`
(`NULL` if none). `kv` is the key as a value of the field's key type. -/
theorem rep_firstGe (hv : t.Valid) (hok : TreeNamesOk p t)
    (hlk : lookupFun p (t.c.fn "FirstGe") = .ok (firstGeDef t.c t.kt))
    (hown : OwnerAt t.c o) (hr : t.Rep m o zs) (hc : zs.length + 1 < 2 ^ 32)
    {kv : Value} {k : Nat} (hk : decKey t.kt (some kv) = some k) (d : Nat) :
    callAt p (d + 1) m (t.c.fn "FirstGe") (argsV t.c o ++ [kv]) =
      .ok (m, some (encPtr (zs.find? (fun b => decide (k ≤ keyOf (node t m) b))))) := by
  have hfr := frame_fnP (ps := [("key", .scalar t.kt)]) (vs := [kv]) (ls := [ptrL "_r" t.c.elem])
    (op := "FirstGe") (r := some t.c.eT)
    (body := [callTo "_r" (t.c.fn "LowerBound") [Rbtree.pa, rv "key"], ret (rv "_r")])
    hown (hr.glob hown) rfl (by simp [ptrL, nul]) rfl
  generalize hloc : frameOf t.c o [("key", .scalar t.kt)] [kv] [ptrL "_r" t.c.elem] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have hkey : loc.get? "key" = some kv := by rw [← hloc]; frame_get hown
  have hr0 : loc.get? "_r" = some .null := by rw [← hloc]; frame_get hown
  refine callAt_val hlk hfr rfl ?_
  refine ex_call_to (d := d) (by simp [hr0]) (args2 (ev_var hpar) (ev_var hkey)) (lb_call hv hok hr hc hk d) ?_
  exact ex_ret (x_ret_some (ev_var (by rw [Env.get?_set_self, hr0]; rfl))) ⟨rfl, rfl⟩

/-- **`Find(key)`**: the first row, in order, whose key is `key` (`NULL` if
none). -/
theorem rep_find (hv : t.Valid) (hok : TreeNamesOk p t)
    (hlk : lookupFun p (t.c.fn "Find") = .ok (findDef t.c t.key t.kt))
    (hown : OwnerAt t.c o) (hr : t.Rep m o zs) (hc : zs.length + 1 < 2 ^ 32)
    {kv : Value} {k : Nat} (hk : decKey t.kt (some kv) = some k) (d : Nat) :
    callAt p (d + 1) m (t.c.fn "Find") (argsV t.c o ++ [kv]) =
      .ok (m, some (encPtr (zs.find? (fun b => keyOf (node t m) b == k)))) := by
  have hfr := frame_fnP (ps := [("key", .scalar t.kt)]) (vs := [kv]) (ls := [ptrL "_r" t.c.elem])
    (op := "Find") (r := some t.c.eT)
    (body := [ callTo "_r" (t.c.fn "LowerBound") [Rbtree.pa, rv "key"]
            , when (Rbtree.notN t.c "_r") [when (eq (rf "_r" t.key) (rv "key")) [ret (rv "_r")]]
            , ret t.c.enul ])
    hown (hr.glob hown) rfl (by simp [ptrL, nul]) rfl
  generalize hloc : frameOf t.c o [("key", .scalar t.kt)] [kv] [ptrL "_r" t.c.elem] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have hkey : loc.get? "key" = some kv := by rw [← hloc]; frame_get hown
  have hr0 : loc.get? "_r" = some .null := by rw [← hloc]; frame_get hown
  -- the lower bound, and why its key test is `Find`'s answer
  have hsorted : Tree.Sorted (t.sproj m o zs).tree.nodes zs := by
    obtain ⟨⟨⟨tr, htr, e⟩, -, -⟩, -⟩ := hr
    simp only [if_true] at e
    exact e ▸ htr.sorted
  have hkn : ∀ b ∈ zs, keyOf (t.sproj m o zs).tree.nodes b = keyOf (node t m) b := fun b hb => by
    simp [keyOf, Tr.sproj, Lens.heapOf, hb]
  have hlb : (zs.find? (fun b => decide (k ≤ keyOf (node t m) b))).filter (fun b => keyOf (node t m) b == k) =
      zs.find? (fun b => keyOf (node t m) b == k) := by
    have h0 := Tree.find_eq_of_lb hsorted k
    rw [Side.find?_congr (p := fun b => decide (k ≤ keyOf (t.sproj m o zs).tree.nodes b))
        (q := fun b => decide (k ≤ keyOf (node t m) b)) (fun b hb => by simp only [hkn b hb]),
      Side.find?_congr (p := fun b => keyOf (t.sproj m o zs).tree.nodes b == k)
        (q := fun b => keyOf (node t m) b == k) (fun b hb => by simp only [hkn b hb])] at h0
    cases hf : zs.find? (fun b => decide (k ≤ keyOf (node t m) b)) with
    | none => rw [hf] at h0; simpa using h0
    | some a =>
      rw [hf] at h0
      have ha := List.mem_of_find?_eq_some hf
      simp only [Option.filter_some, hkn a ha] at h0 ⊢
      exact h0
  generalize hR : zs.find? (fun b => decide (k ≤ keyOf (node t m) b)) = R at hlb
  have hR' := hR
  refine callAt_val hlk hfr rfl ?_
  refine ex_call_to (d := d) (by simp [hr0]) (args2 (ev_var hpar) (ev_var hkey)) (lb_call hv hok hr hc hk d) ?_
  rw [hR]
  have hr1 : (loc.set "_r" (encPtr R)).get? "_r" = some (encPtr R) := by rw [Env.get?_set_self, hr0]; rfl
  refine ex_when (ev_ne_null_ptr hr1 _) ?_
  cases R with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, if_false, List.nil_append]
    simp only [Option.filter_none] at hlb
    rw [← hlb]
    exact ex_ret (x_ret_some (ev_null _)) ⟨rfl, rfl⟩
  | some a =>
    simp only [Option.isSome_some, if_true, List.cons_append, List.nil_append]
    have ha : a ∈ zs := List.mem_of_find?_eq_some hR'
    obtain ⟨n, hn⟩ := hr.node ha
    have hka := (Lens.node_some hn).1
    obtain ⟨va, hva, hkva⟩ : ∃ va, rdP m a t.key = some va ∧ decKey t.kt (some va) = some n.key := by
      cases h : rdP m a t.key with
      | none => rw [h] at hka; cases t.kt <;> simp [decKey] at hka
      | some va => rw [h] at hka; exact ⟨va, rfl, hka⟩
    have hkeyA : keyOf (node t m) a = n.key := by simp [keyOf, hn]
    refine ex_when (ev_bin_ok (by decide) (by decide) (ev_pq hr1 hva) (ev_var (by
      rw [Env.get?_set_ne _ (by decide), hkey])) (key_eq hkva hk)) ?_
    by_cases e : n.key = k
    · simp only [e, decide_true, if_true, List.cons_append, List.nil_append]
      simp only [Option.filter_some, hkeyA, e, beq_self_eq_true, if_true] at hlb
      rw [← hlb]
      exact ex_ret (x_ret_some (ev_var hr1)) ⟨rfl, rfl⟩
    · simp only [e, decide_false, Bool.false_eq_true, if_false, List.nil_append]
      have : (n.key == k) = false := by simp [e]
      simp only [Option.filter_some, hkeyA, this, Bool.false_eq_true, if_false] at hlb
      rw [← hlb]
      exact ex_ret (x_ret_some (ev_null _)) ⟨rfl, rfl⟩

end api

end Amcc.Gen.Rbtree
