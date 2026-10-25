import Amcc.Containers.OrdList.TreeC
import Amcc.Containers.OrdList.Side
import Amcc.Logic.Fresh

/-!
# `OrdList`: the side functions meet the model

The ordered list a memory holds is read off it (`sproj`): the tree is the
nodes the blocks hold (`TreeC.node`), the root and size in the parent block
`db`; the list is each block's `next`/`prev`/`inl` fields and the parent's
head and tail. **`Rep t m db zs`**: that side satisfies the model's
invariant (`Side.SideOK`: the tree holds `zs` by key, the list threads `zs`
in the layout's direction, the size is its length) and its fields are
encoded where the C reads them.

* `rep_insert`: `<pfx>_insert(db, l)` leaves `insertBy key ws l zs`;
* `rep_remove`: `<pfx>_remove(db, l)` leaves `zs.erase l`;
* `rep_find`: `<pfx>_find(db, k)` returns `zs.find?` of the key;
* reads: the head is `zs.head?`, a listed row's `next` is `nextAfter zs`.

The C of each function is the model's statement list (`Side.sideInsertF`,
`sideRemoveF`, `sideFindF`), the tree half through the tree functions'
simulations (`TreeC`), the list half statement by statement here.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Amcc.Containers.OrdList

open CSubset Amcc.Logic Amcc.Lens Amcc.Containers
open Amcc.Containers.OrdList.TreeC
open Amcc.Containers.Tree (Heap Node Fld kid Ctl loopN insertF treeRemoveF findF Shape keyOf KeysEq Frame)
open Amcc.Containers.Side (SideHeap SLink spliceF unlinkF sideInsertF sideRemoveF sideFindF SideOK
  Threaded setNextOrHead setPrevOrTail insertBy)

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

/-- A field holding an encoded pointer. -/
def IsP (o : Option Value) : Prop := ∃ v, o = some (encPtr v)
/-- A field holding a flag. -/
def IsB (o : Option Value) : Prop := ∃ b, o = some (.bool b)
/-- A field holding a count. -/
def IsU (o : Option Value) : Prop := ∃ c : UInt32, o = some (.u32 c)

namespace Layout

variable (t : Layout)

/-- A row's list links. -/
def link (m : Mem) (a : Nat) : SLink Nat :=
  ⟨dP (rdB m a t.next), dP (rdB m a t.prev), dB (rdB m a t.inl)⟩

/-- **The side memory holds**, read off it. -/
def sproj (m : Mem) (db : Nat) : SideHeap Nat :=
  ⟨⟨node t m, dP (rdB m db t.root), dC (rdB m db t.cnt)⟩, t.link m, dP (rdB m db t.head),
    dP (rdB m db t.tail)⟩

/-- The tree's fields and the list's fields: every field a side function
writes on a row. -/
def rowFields : List Ident := [t.key, t.left, t.right, t.parent, t.red, t.next, t.prev, t.inl]

/-- The parent's fields. -/
def parFields : List Ident := [t.root, t.cnt, t.head, t.tail]

/-- Every field a side function writes (all but the key). -/
def wFields : List Ident := [t.left, t.right, t.parent, t.red, t.next, t.prev, t.inl, t.root, t.cnt, t.head, t.tail]

/-- **What a side function writes**: the side's fields but the key, on any
block. (The tree functions are proved generic in the block they write; the
side's fields are what separates it from the other containers.) -/
def sideFp : Fp := Fp.fields (fun _ => True) (· ∈ t.wFields)

theorem wrB_side {m m' : Mem} (h : Writes t.sideFp m m') {b : Nat} {f : Ident} (hf : f ∈ t.wFields)
    (w : Value) : Writes t.sideFp m (wrB m' b f w) := h.wrB ⟨trivial, hf⟩ w

theorem treeFp_le : (treeFp t).Le t.sideFp :=
  ⟨fun _ f h => ⟨trivial, by
    rcases h.2 with rfl | rfl | rfl | rfl | rfl <;> simp [wFields]⟩, fun _ h => h.elim⟩

/-- **A usable layout**: the row fields are distinct, the parent's fields
are distinct and none of the row fields. Decidable. -/
def Valid : Prop := (t.rowFields ++ t.parFields).Nodup

instance : Decidable t.Valid := by unfold Valid; exact inferInstance

/-- Where the C reads: the parent's four fields hold a pointer, a count, a
pointer, a pointer; every listed row's list fields hold two pointers and a
flag. -/
structure Ok (m : Mem) (db : Nat) (zs : List Nat) : Prop where
  root : IsP (rdB m db t.root)
  cnt : IsU (rdB m db t.cnt)
  head : IsP (rdB m db t.head)
  tail : IsP (rdB m db t.tail)
  next : ∀ a ∈ zs, IsP (rdB m a t.next)
  prev : ∀ a ∈ zs, IsP (rdB m a t.prev)
  inl : ∀ a ∈ zs, IsB (rdB m a t.inl)

/-- **Memory `m` holds the ordered list `zs`, parent block `db`.** -/
def Rep (m : Mem) (db : Nat) (zs : List Nat) : Prop :=
  SideOK t.wantSucc (t.sproj m db) zs ∧ t.Ok m db zs

/-- Every two of the layout's twelve fields differ (from `Valid`). -/
structure Distinct (t : Layout) : Prop where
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

theorem Valid.distinct {t : Layout} (hv : t.Valid) : t.Distinct := by
  unfold Valid rowFields parFields at hv
  simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hv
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

end Layout

/-- `simp` with every field distinctness of a layout, both ways round. -/
syntax "side_simp" term : tactic
macro_rules
  | `(tactic| side_simp $hd:term) =>
    `(tactic| simp only [rdB_wrB, Layout.Distinct.key_left $hd, (Layout.Distinct.key_left $hd).symm, Layout.Distinct.key_right $hd, (Layout.Distinct.key_right $hd).symm, Layout.Distinct.key_parent $hd, (Layout.Distinct.key_parent $hd).symm, Layout.Distinct.key_red $hd, (Layout.Distinct.key_red $hd).symm, Layout.Distinct.key_next $hd, (Layout.Distinct.key_next $hd).symm, Layout.Distinct.key_prev $hd, (Layout.Distinct.key_prev $hd).symm, Layout.Distinct.key_inl $hd, (Layout.Distinct.key_inl $hd).symm, Layout.Distinct.key_root $hd, (Layout.Distinct.key_root $hd).symm, Layout.Distinct.key_cnt $hd, (Layout.Distinct.key_cnt $hd).symm, Layout.Distinct.key_head $hd, (Layout.Distinct.key_head $hd).symm, Layout.Distinct.key_tail $hd, (Layout.Distinct.key_tail $hd).symm, Layout.Distinct.left_right $hd, (Layout.Distinct.left_right $hd).symm, Layout.Distinct.left_parent $hd, (Layout.Distinct.left_parent $hd).symm, Layout.Distinct.left_red $hd, (Layout.Distinct.left_red $hd).symm, Layout.Distinct.left_next $hd, (Layout.Distinct.left_next $hd).symm, Layout.Distinct.left_prev $hd, (Layout.Distinct.left_prev $hd).symm, Layout.Distinct.left_inl $hd, (Layout.Distinct.left_inl $hd).symm, Layout.Distinct.left_root $hd, (Layout.Distinct.left_root $hd).symm, Layout.Distinct.left_cnt $hd, (Layout.Distinct.left_cnt $hd).symm, Layout.Distinct.left_head $hd, (Layout.Distinct.left_head $hd).symm, Layout.Distinct.left_tail $hd, (Layout.Distinct.left_tail $hd).symm, Layout.Distinct.right_parent $hd, (Layout.Distinct.right_parent $hd).symm, Layout.Distinct.right_red $hd, (Layout.Distinct.right_red $hd).symm, Layout.Distinct.right_next $hd, (Layout.Distinct.right_next $hd).symm, Layout.Distinct.right_prev $hd, (Layout.Distinct.right_prev $hd).symm, Layout.Distinct.right_inl $hd, (Layout.Distinct.right_inl $hd).symm, Layout.Distinct.right_root $hd, (Layout.Distinct.right_root $hd).symm, Layout.Distinct.right_cnt $hd, (Layout.Distinct.right_cnt $hd).symm, Layout.Distinct.right_head $hd, (Layout.Distinct.right_head $hd).symm, Layout.Distinct.right_tail $hd, (Layout.Distinct.right_tail $hd).symm, Layout.Distinct.parent_red $hd, (Layout.Distinct.parent_red $hd).symm, Layout.Distinct.parent_next $hd, (Layout.Distinct.parent_next $hd).symm, Layout.Distinct.parent_prev $hd, (Layout.Distinct.parent_prev $hd).symm, Layout.Distinct.parent_inl $hd, (Layout.Distinct.parent_inl $hd).symm, Layout.Distinct.parent_root $hd, (Layout.Distinct.parent_root $hd).symm, Layout.Distinct.parent_cnt $hd, (Layout.Distinct.parent_cnt $hd).symm, Layout.Distinct.parent_head $hd, (Layout.Distinct.parent_head $hd).symm, Layout.Distinct.parent_tail $hd, (Layout.Distinct.parent_tail $hd).symm, Layout.Distinct.red_next $hd, (Layout.Distinct.red_next $hd).symm, Layout.Distinct.red_prev $hd, (Layout.Distinct.red_prev $hd).symm, Layout.Distinct.red_inl $hd, (Layout.Distinct.red_inl $hd).symm, Layout.Distinct.red_root $hd, (Layout.Distinct.red_root $hd).symm, Layout.Distinct.red_cnt $hd, (Layout.Distinct.red_cnt $hd).symm, Layout.Distinct.red_head $hd, (Layout.Distinct.red_head $hd).symm, Layout.Distinct.red_tail $hd, (Layout.Distinct.red_tail $hd).symm, Layout.Distinct.next_prev $hd, (Layout.Distinct.next_prev $hd).symm, Layout.Distinct.next_inl $hd, (Layout.Distinct.next_inl $hd).symm, Layout.Distinct.next_root $hd, (Layout.Distinct.next_root $hd).symm, Layout.Distinct.next_cnt $hd, (Layout.Distinct.next_cnt $hd).symm, Layout.Distinct.next_head $hd, (Layout.Distinct.next_head $hd).symm, Layout.Distinct.next_tail $hd, (Layout.Distinct.next_tail $hd).symm, Layout.Distinct.prev_inl $hd, (Layout.Distinct.prev_inl $hd).symm, Layout.Distinct.prev_root $hd, (Layout.Distinct.prev_root $hd).symm, Layout.Distinct.prev_cnt $hd, (Layout.Distinct.prev_cnt $hd).symm, Layout.Distinct.prev_head $hd, (Layout.Distinct.prev_head $hd).symm, Layout.Distinct.prev_tail $hd, (Layout.Distinct.prev_tail $hd).symm, Layout.Distinct.inl_root $hd, (Layout.Distinct.inl_root $hd).symm, Layout.Distinct.inl_cnt $hd, (Layout.Distinct.inl_cnt $hd).symm, Layout.Distinct.inl_head $hd, (Layout.Distinct.inl_head $hd).symm, Layout.Distinct.inl_tail $hd, (Layout.Distinct.inl_tail $hd).symm, Layout.Distinct.root_cnt $hd, (Layout.Distinct.root_cnt $hd).symm, Layout.Distinct.root_head $hd, (Layout.Distinct.root_head $hd).symm, Layout.Distinct.root_tail $hd, (Layout.Distinct.root_tail $hd).symm, Layout.Distinct.cnt_head $hd, (Layout.Distinct.cnt_head $hd).symm, Layout.Distinct.cnt_tail $hd, (Layout.Distinct.cnt_tail $hd).symm, Layout.Distinct.head_tail $hd, (Layout.Distinct.head_tail $hd).symm, false_and, and_false, if_false, if_true, and_self, true_and, Option.isSome_some])

/-- Close `Writes t.sideFp m (wrB (… m₀ …) b f w)` from `Writes t.sideFp m m₀`. -/
syntax "wclose" term : tactic
macro_rules
  | `(tactic| wclose $h:term) =>
    `(tactic| ((try simp only [Mem.toStore_toMem]); (repeat (refine Layout.wrB_side _ ?_ (by simp [Layout.wFields]) _)); exact $h))

/-! ## One list write, one model update -/

namespace Layout

variable {t : Layout} {m : Mem} {db : Nat}

theorem node_wr_list (hd : t.Distinct) {f : Ident} (hf : f = t.next ∨ f = t.prev ∨ f = t.inl)
    (b : Nat) (w : Value) : node t (wrB m b f w) = node t m := by
  funext a
  rcases hf with rfl | rfl | rfl <;> simp only [node] <;> side_simp hd

theorem node_wr_par (hd : t.Distinct) {f : Ident} (hf : f = t.root ∨ f = t.cnt ∨ f = t.head ∨ f = t.tail)
    (b : Nat) (w : Value) : node t (wrB m b f w) = node t m := by
  funext a
  rcases hf with rfl | rfl | rfl | rfl <;> simp only [node] <;> side_simp hd

theorem sproj_wrNext (hd : t.Distinct) {b : Nat} (hb : (rdB m b t.next).isSome) (v : Ptr) :
    t.sproj (wrB m b t.next (encPtr v)) db = (t.sproj m db).setNext b v := by
  simp only [sproj, SideHeap.setNext, SideHeap.mk.injEq, Heap.mk.injEq, node_wr_list hd (Or.inl rfl)]
  refine ⟨⟨trivial, ?_, ?_⟩, ?_, ?_, ?_⟩
  · side_simp hd
  · side_simp hd
  · funext a
    simp only [link, upd]
    by_cases e : a = b
    · subst e; side_simp hd; simp [hb, dP_encPtr]
    · side_simp hd; simp [e]
  · side_simp hd
  · side_simp hd

theorem sproj_wrPrev (hd : t.Distinct) {b : Nat} (hb : (rdB m b t.prev).isSome) (v : Ptr) :
    t.sproj (wrB m b t.prev (encPtr v)) db = (t.sproj m db).setPrev b v := by
  simp only [sproj, SideHeap.setPrev, SideHeap.mk.injEq, Heap.mk.injEq,
    node_wr_list hd (Or.inr (Or.inl rfl))]
  refine ⟨⟨trivial, ?_, ?_⟩, ?_, ?_, ?_⟩
  · side_simp hd
  · side_simp hd
  · funext a
    simp only [link, upd]
    by_cases e : a = b
    · subst e; side_simp hd; simp [hb, dP_encPtr]
    · side_simp hd; simp [e]
  · side_simp hd
  · side_simp hd

theorem sproj_wrIn (hd : t.Distinct) {b : Nat} (hb : (rdB m b t.inl).isSome) (v : Bool) :
    t.sproj (wrB m b t.inl (.bool v)) db = (t.sproj m db).setIn b v := by
  simp only [sproj, SideHeap.setIn, SideHeap.mk.injEq, Heap.mk.injEq,
    node_wr_list hd (Or.inr (Or.inr rfl))]
  refine ⟨⟨trivial, ?_, ?_⟩, ?_, ?_, ?_⟩
  · side_simp hd
  · side_simp hd
  · funext a
    simp only [link, upd]
    by_cases e : a = b
    · subst e; side_simp hd; simp [hb, dB]
    · side_simp hd; simp [e]
  · side_simp hd
  · side_simp hd

theorem sproj_wrHead (hd : t.Distinct) (hb : (rdB m db t.head).isSome) (v : Ptr) :
    t.sproj (wrB m db t.head (encPtr v)) db = (t.sproj m db).setHead v := by
  simp only [sproj, SideHeap.setHead, SideHeap.mk.injEq, Heap.mk.injEq,
    node_wr_par hd (Or.inr (Or.inr (Or.inl rfl)))]
  refine ⟨⟨trivial, ?_, ?_⟩, ?_, ?_, ?_⟩
  · side_simp hd
  · side_simp hd
  · funext a; simp only [link]; side_simp hd
  · side_simp hd; simp [hb, dP_encPtr]
  · side_simp hd

theorem sproj_wrTail (hd : t.Distinct) (hb : (rdB m db t.tail).isSome) (v : Ptr) :
    t.sproj (wrB m db t.tail (encPtr v)) db = (t.sproj m db).setTail v := by
  simp only [sproj, SideHeap.setTail, SideHeap.mk.injEq, Heap.mk.injEq,
    node_wr_par hd (Or.inr (Or.inr (Or.inr rfl)))]
  refine ⟨⟨trivial, ?_, ?_⟩, ?_, ?_, ?_⟩
  · side_simp hd
  · side_simp hd
  · funext a; simp only [link]; side_simp hd
  · side_simp hd
  · side_simp hd; simp [hb, dP_encPtr]

theorem sproj_wrCnt (hd : t.Distinct) (hb : (rdB m db t.cnt).isSome) (c : UInt32) :
    t.sproj (wrB m db t.cnt (.u32 c)) db =
      { t.sproj m db with tree := { (t.sproj m db).tree with cnt := c.toNat } } := by
  simp only [sproj, SideHeap.mk.injEq, Heap.mk.injEq, node_wr_par hd (Or.inr (Or.inl rfl))]
  refine ⟨⟨trivial, ?_, ?_⟩, ?_, ?_, ?_⟩
  · side_simp hd
  · side_simp hd; simp [hb, dC]
  · funext a; simp only [link]; side_simp hd
  · side_simp hd
  · side_simp hd

end Layout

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

/-! ## Insert -/

namespace Layout

variable {t : Layout}

/-- The tree lens of a usable layout. -/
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

/-- The frame `<pfx>_insert` starts in. -/
theorem insert_frame (m : Mem) (db l : Nat) :
    buildFrame m t.sideInsertFn [encPtr (some db), encPtr (some l)] =
      .ok [("db", encPtr (some db)), ("l", encPtr (some l)), ("pos", .null), ("prev", .null),
        ("t", .null), ("_r", .null)] := rfl

theorem insert_body_shape : t.sideInsertFn.body = Stmt.block (
    [Layout.inc (t.g t.cnt)] ++ t.insertStmts "l" (some "pos") ++ [
      Layout.ifte (Layout.eq (Layout.rd (Layout.var "pos")) t.nullL) [
        Layout.set (Layout.var "t") (Layout.rd (t.g t.tail)),
        Layout.set (Layout.pf "l" t.prev) (Layout.rd (Layout.var "t")),
        Layout.set (Layout.pf "l" t.next) t.nullL,
        Layout.ifte (Layout.ne (Layout.rd (Layout.var "t")) t.nullL)
          [Layout.set (Layout.pf "t" t.next) (Layout.rd (Layout.var "l"))]
          [Layout.set (t.g t.head) (Layout.rd (Layout.var "l"))],
        Layout.set (t.g t.tail) (Layout.rd (Layout.var "l"))] [
        Layout.set (Layout.var "prev") (Layout.rd (Layout.pf "pos" t.prev)),
        Layout.set (Layout.pf "l" t.prev) (Layout.rd (Layout.var "prev")),
        Layout.set (Layout.pf "l" t.next) (Layout.rd (Layout.var "pos")),
        Layout.set (Layout.pf "pos" t.prev) (Layout.rd (Layout.var "l")),
        Layout.ifte (Layout.ne (Layout.rd (Layout.var "prev")) t.nullL)
          [Layout.set (Layout.pf "prev" t.next) (Layout.rd (Layout.var "l"))]
          [Layout.set (t.g t.head) (Layout.rd (Layout.var "l"))]],
      Layout.set (Layout.pf "l" t.inl) (Layout.lb true)]) := rfl

/-! ## Fields a run leaves alone, and encoded shapes -/

theorem wrB_fresh {m : Mem} (h : m.Fresh) (b : Nat) (f : Ident) (w : Value) : (wrB m b f w).Fresh :=
  fun x hx => TreeC.Lens.wrB_none (h x hx)

/-- **Fields outside a footprint, in a fresh memory, after a run that adds
no block**: every block reads them as before. -/
theorem rdB_keep {W : Fp} {m0 m : Mem} (hw : Writes W m0 m)
    (hdom : ∀ b, m0.hp.get? b = none → m.hp.get? b = none) (hfr : m0.Fresh)
    (hblk : ∀ b, ¬ W.blk b) {f : Ident} (hf : ∀ b, ¬ W.fld b f) (a : Nat) : rdB m a f = rdB m0 a f := by
  by_cases ha : a < m0.next
  · exact (OAgree.rd (hf a) (hw.2.2 a ha (hblk a))).symm
  · have h0 := hfr a (Nat.le_of_not_lt ha)
    simp only [rdB, h0, hdom a h0, Option.bind_none]

theorem _root_.Amcc.Containers.OrdList.IsP.wrB {m : Mem} {a b : Nat} {f g : Ident} {w : Value} (h : IsP (rdB m a f))
    (hw : g = f → ∃ v, w = encPtr v) : IsP (rdB (wrB m b g w) a f) := by
  rw [rdB_wrB]
  split
  · rename_i hc; obtain ⟨v, rfl⟩ := hw hc.2.1.symm; exact ⟨v, rfl⟩
  · exact h

theorem _root_.Amcc.Containers.OrdList.IsB.wrB {m : Mem} {a b : Nat} {f g : Ident} {w : Value} (h : IsB (rdB m a f))
    (hw : g = f → ∃ c, w = .bool c) : IsB (rdB (wrB m b g w) a f) := by
  rw [rdB_wrB]
  split
  · rename_i hc; obtain ⟨c, rfl⟩ := hw hc.2.1.symm; exact ⟨c, rfl⟩
  · exact h

theorem _root_.Amcc.Containers.OrdList.IsU.wrB {m : Mem} {a b : Nat} {f g : Ident} {w : Value} (h : IsU (rdB m a f))
    (hw : g = f → ∃ c, w = .u32 c) : IsU (rdB (wrB m b g w) a f) := by
  rw [rdB_wrB]
  split
  · rename_i hc; obtain ⟨c, rfl⟩ := hw hc.2.1.symm; exact ⟨c, rfl⟩
  · exact h


theorem isSome_wrB {m : Mem} {a b : Nat} {f g : Ident} {w : Value} (h : (rdB m a f).isSome) :
    (rdB (wrB m b g w) a f).isSome := by
  rw [rdB_wrB]; split
  · rfl
  · exact h

theorem _root_.Amcc.Containers.OrdList.IsP.isSome {o : Option Value} (h : IsP o) : o.isSome := by obtain ⟨v, rfl⟩ := h; rfl
theorem _root_.Amcc.Containers.OrdList.IsB.isSome {o : Option Value} (h : IsB o) : o.isSome := by obtain ⟨v, rfl⟩ := h; rfl
theorem _root_.Amcc.Containers.OrdList.IsU.isSome {o : Option Value} (h : IsU o) : o.isSome := by obtain ⟨v, rfl⟩ := h; rfl

/-- A pointer write to a list or parent pointer field keeps `Ok`. -/
theorem Ok.wrP (hd : t.Distinct) {m : Mem} {db : Nat} {zs : List Nat} (h : t.Ok m db zs) {f : Ident}
    (hf : f = t.next ∨ f = t.prev ∨ f = t.head ∨ f = t.tail) (b : Nat) (v : Ptr) :
    t.Ok (wrB m b f (encPtr v)) db zs := by
  refine ⟨h.root.wrB (fun _ => ⟨v, rfl⟩), h.cnt.wrB ?_, h.head.wrB (fun _ => ⟨v, rfl⟩),
    h.tail.wrB (fun _ => ⟨v, rfl⟩), fun a ha => (h.next a ha).wrB (fun _ => ⟨v, rfl⟩),
    fun a ha => (h.prev a ha).wrB (fun _ => ⟨v, rfl⟩),
    fun a ha => (h.inl a ha).wrB ?_⟩ <;> intro e <;> exfalso <;>
    rcases hf with rfl | rfl | rfl | rfl <;> revert e <;> side_simp hd <;> simp

/-- A flag write to `inl` keeps `Ok`. -/
theorem Ok.wrIn (hd : t.Distinct) {m : Mem} {db : Nat} {zs : List Nat} (h : t.Ok m db zs) (b : Nat)
    (v : Bool) : t.Ok (wrB m b t.inl (.bool v)) db zs := by
  refine ⟨h.root.wrB ?_, h.cnt.wrB ?_, h.head.wrB ?_, h.tail.wrB ?_,
    fun a ha => (h.next a ha).wrB ?_, fun a ha => (h.prev a ha).wrB ?_,
    fun a ha => (h.inl a ha).wrB (fun _ => ⟨v, rfl⟩)⟩ <;> intro e <;> exfalso <;> revert e <;>
    side_simp hd <;> simp

theorem Ok.mono {m : Mem} {db : Nat} {zs zs' : List Nat} (h : t.Ok m db zs) (hz : ∀ a ∈ zs', a ∈ zs) :
    t.Ok m db zs' :=
  ⟨h.root, h.cnt, h.head, h.tail, fun a ha => h.next a (hz a ha), fun a ha => h.prev a (hz a ha),
    fun a ha => h.inl a (hz a ha)⟩

/-- A count write keeps `Ok`. -/
theorem Ok.wrCnt (hd : t.Distinct) {m : Mem} {db : Nat} {zs : List Nat} (h : t.Ok m db zs) (c : UInt32) :
    t.Ok (wrB m db t.cnt (.u32 c)) db zs := by
  refine ⟨h.root.wrB ?_, h.cnt.wrB (fun _ => ⟨c, rfl⟩), h.head.wrB ?_, h.tail.wrB ?_,
    fun a ha => (h.next a ha).wrB ?_, fun a ha => (h.prev a ha).wrB ?_,
    fun a ha => (h.inl a ha).wrB ?_⟩ <;> intro e <;> exfalso <;> revert e <;>
    side_simp hd <;> simp

theorem sproj_wrNextNull (hd : t.Distinct) {m : Mem} {db b : Nat} (hb : (rdB m b t.next).isSome) :
    t.sproj (wrB m b t.next .null) db = (t.sproj m db).setNext b none := sproj_wrNext hd hb none

theorem sproj_wrPrevNull (hd : t.Distinct) {m : Mem} {db b : Nat} (hb : (rdB m b t.prev).isSome) :
    t.sproj (wrB m b t.prev .null) db = (t.sproj m db).setPrev b none := sproj_wrPrev hd hb none

/-- **`<pfx>_insert(db, l)`.** A memory (fresh) holding the ordered list `zs`
at `db`, a row `l` not on it that holds a node (tree fields encoded) and
list fields of the right shapes, with a key no listed row has: the call
returns, and the memory holds `insertBy key ws l zs` (the list in the
layout's direction, `l` before the first row it is ahead of). Only the
side's fields change, and no node outside `l :: zs`. -/
theorem insert_callAt {prog : Program} (hv : t.Valid) (hok : TreeNamesOk prog t t.wantSucc)
    (hlk : lookupFun prog t.sideInsertFn.name = .ok t.sideInsertFn)
    {m : Mem} (hfr : m.Fresh) {db l : Nat} {zs : List Nat} {nl : Node Nat}
    (hr : t.Rep m db zs) (hl : node t m l = some nl)
    (hlP : IsP (rdB m l t.next)) (hlQ : IsP (rdB m l t.prev)) (hlB : IsB (rdB m l t.inl))
    (hlz : l ∉ zs) (hk : ∀ a ∈ zs, keyOf (node t m) a ≠ nl.key)
    (hc : zs.length + 2 < 2 ^ 32) (dd : Nat) :
    ∃ m', callAt prog (dd + 2) m t.sideInsertFn.name [encPtr (some db), encPtr (some l)] = .ok (m', none) ∧
      t.Rep m' db (insertBy (keyOf (node t m)) t.wantSucc l zs) ∧
      (∀ a, a ∉ l :: zs → node t m' a = node t m a) ∧ Writes t.sideFp m m' ∧
      (∀ a f, a ∉ l :: zs → (f = t.next ∨ f = t.prev ∨ f = t.inl) → rdB m' a f = rdB m a f) := by
  have hd := hv.distinct
  let L := hd.lens
  obtain ⟨hS, hok0⟩ := hr
  obtain ⟨⟨r0, hr0⟩, ⟨c0, hc0⟩, ⟨h0, hh0⟩, ⟨tl0, htl0⟩, hlN, hlPv, hlI⟩ := hok0
  -- the decoded side
  have hSt : (t.sproj m db).tree = ⟨node t m, r0, c0.toNat⟩ := by
    simp only [sproj, hr0, hc0, dP_encPtr, dC]
  have hSh : (t.sproj m db).head = h0 := by simp only [sproj, hh0, dP_encPtr]
  have hStl : (t.sproj m db).tail = tl0 := by simp only [sproj, htl0, dP_encPtr]
  obtain ⟨hsh, hT, hcnt⟩ := hS
  have hcz : c0.toNat = zs.length := by rw [hSt] at hcnt; exact hcnt
  -- the model: the tree insert, then the splice
  have hmem : ∀ a, a ∈ (if t.wantSucc then zs else zs.reverse) ↔ a ∈ zs := by
    intro a; cases t.wantSucc <;> simp
  have hlen : (if t.wantSucc then zs else zs.reverse).length = zs.length := by
    cases t.wantSucc <;> simp
  let T : Heap Nat := { (t.sproj m db).tree with cnt := (t.sproj m db).tree.cnt + 1 }
  obtain ⟨H4, nb, hins, pre, post, e, -, -, -, hnb, hf⟩ :=
    Tree.insertF_shape t.wantSucc (H := T) (Side.shape_cnt _ hsh) (x := l) (nx := nl) hl
      (fun h => hlz ((hmem l).mp h)) (fun a ha => hk a ((hmem a).mp ha)) (by simp [T, hlen, hcnt])
  have hnbm : ∀ p, nb = some p → p ∈ zs := by
    intro p hp
    have : p ∈ pre ++ post := by
      rw [hnb] at hp
      split at hp
      · exact List.mem_append_right _ (List.mem_of_mem_head? hp)
      · exact List.mem_append_left _ (List.mem_of_getLast? hp)
    rw [← e] at this; exact (hmem p).mp this
  let S4 : SideHeap Nat := { t.sproj m db with tree := H4 }
  let S' : SideHeap Nat := (spliceF S4 l nb).setIn l true
  have hside : sideInsertF t.wantSucc (t.sproj m db) l = some S' := by
    simp only [sideInsertF]
    rw [show ({ (t.sproj m db).tree with cnt := (t.sproj m db).tree.cnt + 1 } : Heap Nat) = T from rfl, hins]
    rfl
  obtain ⟨S'', h'', hokS, -, -, -⟩ := Side.sideInsertF_insertBy t.wantSucc ⟨hsh, hT, hcnt⟩ hl hlz hk
  rw [hside] at h''
  cases h''
  -- the tree half of the model
  obtain ⟨⟨H2, nb2⟩, hpl, hr2⟩ := TreeC.bind_some hins
  obtain ⟨H3, hif, hr3⟩ := TreeC.bind_some hr2
  obtain ⟨H4', hwr, hpure⟩ := TreeC.bind_some hr3
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at hpure
  obtain ⟨hp1, hp2⟩ := hpure
  rw [hp1] at hwr
  rw [show nb2 = nb from hp2] at hpl
  -- memory: the count, then the tree functions
  have hcadd : (c0 + 1).toNat = c0.toNat + 1 := u32_add_toNat (by simp; omega)
  have hc1 : rdB (wrB m db t.cnt (.u32 (c0 + 1))) db t.cnt = some (.u32 (c0 + 1)) := rdB_wrB_self hc0 _
  have hr1 : rdB (wrB m db t.cnt (.u32 (c0 + 1))) db t.root = some (encPtr r0) := by
    rw [rdB_wrB_ne_fld _ _ _ hd.root_cnt]; exact hr0
  have hT1 : (⟨node t (wrB m db t.cnt (.u32 (c0 + 1))), r0, (c0 + 1).toNat⟩ : Heap Nat) = T := by
    simp only [T, hSt, node_wr_par hd (Or.inr (Or.inl rfl)), hcadd]
  have hs1 : L.St ⟨db, wrB m db t.cnt (.u32 (c0 + 1))⟩ (wrB m db t.cnt (.u32 (c0 + 1))) T :=
    hT1 ▸ Lens.St.init L hr1 hc1
  have hTc : T.cnt + 1 < 2 ^ 32 := by simp only [T, hSt]; omega
  obtain ⟨m2, hcall2, hs2⟩ := place_sim L t.wantSucc (lk_place hok) hs1 hTc hpl (dd + 1)
  have hc2 : H2.cnt + 1 < 2 ^ 32 := by rw [hs2.cnt, ← hs1.cnt]; exact hTc
  obtain ⟨m3, hcall3, hs3⟩ := insFix_sim L (lk_rot hok) (lk_insFix hok) hs2 hc2 hif dd
  refine callAt_none (P := fun m' => t.Rep m' db (insertBy (keyOf (node t m)) t.wantSucc l zs) ∧
      (∀ a, a ∉ l :: zs → node t m' a = node t m a) ∧ Writes t.sideFp m m' ∧
      (∀ a f, a ∉ l :: zs → (f = t.next ∨ f = t.prev ∨ f = t.inl) → rdB m' a f = rdB m a f)) hlk (insert_frame m db l)
      insert_body_shape ?_
  simp only [Layout.insertStmts, Layout.inc, List.cons_append, List.nil_append, List.singleton_append]
  unfold_body
  -- db->n = db->n + 1;
  refine ex_cons (x_set_pf rfl hc0 (ev_bin_ok (by decide) (by decide) (ev_pf rfl hc0) (ev_lit_u32 1) rfl)) ?_
  -- pos = place(db, l); ins_fix(db, l);
  refine ex_call_to (d := dd + 1) rfl (args2 (ev_var rfl) (ev_var rfl)) hcall2 ?_
  refine ex_call (d := dd + 1) (args2 (ev_var rfl) (ev_var rfl)) hcall3 ?_
  -- _r = db->root; _r->red = false;
  refine s_var rfl (ev_root hs3) ?_
  refine s_wrRed hs3 rfl (ev_lit_bool false) hwr (fun m4 hs4 => ?_)
  have hw4 : Writes t.sideFp m m4 :=
    ((Writes.refl t.sideFp m).wrB ⟨trivial, by simp [wFields]⟩ _).trans (hs4.writes.mono t.treeFp_le)
  -- the list and parent fields are as in `m`, the tree is `H4`
  have hnot : ∀ f, (f = t.next ∨ f = t.prev ∨ f = t.inl ∨ f = t.head ∨ f = t.tail) →
      ∀ b, ¬ (treeFp t).fld b f := by
    intro f hf b hb
    obtain ⟨-, h⟩ := hb
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> revert h <;> side_simp hd <;> simp
  have hkeep : ∀ f, (f = t.next ∨ f = t.prev ∨ f = t.inl ∨ f = t.head ∨ f = t.tail) →
      ∀ a, rdB m4 a f = rdB m a f := by
    intro f hf a
    rw [rdB_keep hs4.writes hs4.dom (wrB_fresh hfr _ _ _) (fun _ h => h) (hnot f hf) a]
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> side_simp hd
  have hS4 : t.sproj m4 db = S4 := by
    obtain ⟨c4, hc4, hcn4⟩ := hs4.cntRd
    have htree : (⟨node t m4, dP (rdB m4 db t.root), dC (rdB m4 db t.cnt)⟩ : Heap Nat) = H4 := by
      rw [← hs4.nodes, hs4.root, hc4, dP_encPtr]
      simp only [dC, hcn4]
    have hlink : t.link m4 = t.link m := by
      funext a; simp only [link, hkeep _ (Or.inl rfl), hkeep _ (Or.inr (Or.inl rfl)),
        hkeep _ (Or.inr (Or.inr (Or.inl rfl)))]
    have hh : rdB m4 db t.head = rdB m db t.head := hkeep _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) db
    have htl : rdB m4 db t.tail = rdB m db t.tail := hkeep _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) db
    simp only [sproj, S4, htree, hlink, hh, htl]
  have hok4 : t.Ok m4 db (l :: zs) := by
    obtain ⟨c4, hc4, -⟩ := hs4.cntRd
    refine ⟨⟨_, hs4.root⟩, ⟨_, hc4⟩, ?_, ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
    · rw [hkeep _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]; exact ⟨_, hh0⟩
    · rw [hkeep _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))]; exact ⟨_, htl0⟩
    · rw [hkeep _ (Or.inl rfl)]
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hlP
      · exact hlN a ha
    · rw [hkeep _ (Or.inr (Or.inl rfl))]
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hlQ
      · exact hlPv a ha
    · rw [hkeep _ (Or.inr (Or.inr (Or.inl rfl)))]
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hlB
      · exact hlI a ha
  have hframe : ∀ m', node t m' = node t m4 → ∀ a, a ∉ l :: zs → node t m' a = node t m a := by
    intro m' hm a ha
    rw [hm, ← hs4.nodes, hf.out a (fun h => ha (by
      rcases List.mem_cons.mp h with h | h
      · exact h ▸ List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ ((hmem a).mp h)))]
    rfl
  have hzs' : ∀ a ∈ insertBy (keyOf (node t m)) t.wantSucc l zs, a ∈ l :: zs := by
    intro a ha
    rcases (insertBy_mem _ _ _ zs a).mp ha with rfl | h
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ h
  have hlm : l ∈ l :: zs := List.mem_cons_self ..
  have htail0 : (t.sproj m db).tail = tl0 := hStl
  refine ex_ifNull rfl (fun hn => ?_) (fun p hp => ?_)
  · -- no neighbour: at the tail
    subst hn
    simp only [List.cons_append, List.nil_append]
    have htv : rdB m4 db t.tail = some (encPtr tl0) := by
      rw [hkeep _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))]; exact htl0
    refine s_var rfl (ev_pf rfl htv) ?_
    obtain ⟨pv, hpv⟩ := hok4.prev l hlm
    refine ex_cons (x_set_pf rfl hpv (ev_var rfl)) ?_
    have ok5 := hok4.wrP hd (Or.inr (Or.inl rfl)) l tl0
    obtain ⟨nv, hnv⟩ := ok5.next l hlm
    refine ex_cons (x_set_pf rfl hnv (ev_null _)) ?_
    have ok6 : t.Ok (wrB (wrB m4 l t.prev (encPtr tl0)) l t.next .null) db (l :: zs) :=
      ok5.wrP hd (Or.inl rfl) l none
    refine ex_ifSome (x := "t") rfl (fun q hq => ?_) (fun hq => ?_)
    · subst hq
      have hqz : q ∈ zs := Threaded.tail_mem hT htail0
      obtain ⟨qv, hqv⟩ := ok6.next q (List.mem_cons_of_mem _ hqz)
      refine ex_cons (x_set_pf rfl hqv (ev_var rfl)) ?_
      have ok7 := ok6.wrP hd (Or.inl rfl) q (some l)
      obtain ⟨tv, htv7⟩ := ok7.tail
      refine ex_cons (x_set_pf rfl htv7 (ev_var rfl)) ?_
      have ok8 := ok7.wrP hd (Or.inr (Or.inr (Or.inr rfl))) db (some l)
      obtain ⟨iv, hiv⟩ := ok8.inl l hlm
      refine ex_cons (x_set_pf rfl hiv (ev_lit_bool true)) ?_
      have ok9 := ok8.wrIn hd l true
      refine ex_nil ⟨rfl, ⟨?_, ok9.mono hzs'⟩, hframe _ ?_, ?_, ?_⟩ <;> simp only [Mem.toStore_toMem]
      rotate_left 2; · wclose hw4
      · intro a f ha hf
        have hal : a ≠ l := fun e => ha (e ▸ List.mem_cons_self ..)
        have haq : a ≠ q := fun e => ha (e ▸ List.mem_cons_of_mem _ hqz)
        rcases hf with rfl | rfl | rfl <;> side_simp hd <;> (try simp only [hal, haq, false_and, if_false]) <;>
          exact hkeep _ (by simp) a
      · rw [sproj_wrIn hd (ok8.inl l hlm).isSome, sproj_wrTail hd ok7.tail.isSome,
          sproj_wrNext hd (ok6.next q (List.mem_cons_of_mem _ hqz)).isSome,
          sproj_wrNextNull hd (ok5.next l hlm).isSome, sproj_wrPrev hd (hok4.prev l hlm).isSome, hS4]
        have : S' = ((((S4.setPrev l (some q)).setNext l none).setNext q (some l)).setTail (some l)).setIn l true := by
          simp only [S', spliceF, S4, htail0, setNextOrHead]
        rw [← this]; exact hokS
      · simp only [node_wr_list hd (Or.inr (Or.inr rfl)), node_wr_par hd (Or.inr (Or.inr (Or.inr rfl))),
          node_wr_list hd (Or.inl rfl), node_wr_list hd (Or.inr (Or.inl rfl))]
    · subst hq
      obtain ⟨hv, hhv⟩ := ok6.head
      refine ex_cons (x_set_pf rfl hhv (ev_var rfl)) ?_
      have ok7 := ok6.wrP hd (Or.inr (Or.inr (Or.inl rfl))) db (some l)
      obtain ⟨tv, htv7⟩ := ok7.tail
      refine ex_cons (x_set_pf rfl htv7 (ev_var rfl)) ?_
      have ok8 := ok7.wrP hd (Or.inr (Or.inr (Or.inr rfl))) db (some l)
      obtain ⟨iv, hiv⟩ := ok8.inl l hlm
      refine ex_cons (x_set_pf rfl hiv (ev_lit_bool true)) ?_
      have ok9 := ok8.wrIn hd l true
      refine ex_nil ⟨rfl, ⟨?_, ok9.mono hzs'⟩, hframe _ ?_, ?_, ?_⟩ <;> simp only [Mem.toStore_toMem]
      rotate_left 2; · wclose hw4
      · intro a f ha hf
        have hal : a ≠ l := fun e => ha (e ▸ List.mem_cons_self ..)
        skip
        rcases hf with rfl | rfl | rfl <;> side_simp hd <;> (try simp only [hal, false_and, if_false]) <;>
          exact hkeep _ (by simp) a
      · rw [sproj_wrIn hd (ok8.inl l hlm).isSome, sproj_wrTail hd ok7.tail.isSome,
          sproj_wrHead hd ok6.head.isSome,
          sproj_wrNextNull hd (ok5.next l hlm).isSome, sproj_wrPrev hd (hok4.prev l hlm).isSome, hS4]
        have : S' = ((((S4.setPrev l none).setNext l none).setHead (some l)).setTail (some l)).setIn l true := by
          simp only [S', spliceF, S4, htail0, setNextOrHead]
        rw [← this]; exact hokS
      · simp only [node_wr_list hd (Or.inr (Or.inr rfl)), node_wr_par hd (Or.inr (Or.inr (Or.inr rfl))),
          node_wr_par hd (Or.inr (Or.inr (Or.inl rfl))), node_wr_list hd (Or.inl rfl),
          node_wr_list hd (Or.inr (Or.inl rfl))]
  · -- before the neighbour `p`
    subst hp
    simp only [List.cons_append, List.nil_append]
    have hpz : p ∈ zs := hnbm p rfl
    have hpm : p ∈ l :: zs := List.mem_cons_of_mem _ hpz
    obtain ⟨v, hv⟩ := hok4.prev p hpm
    have hvp : v = ((t.sproj m db).link p).prev := by
      have : rdB m p t.prev = some (encPtr v) := by
        rw [← hkeep _ (Or.inr (Or.inl rfl))]; exact hv
      simp only [sproj, link, this, dP_encPtr]
    refine s_var rfl (ev_pf rfl hv) ?_
    obtain ⟨pv, hpv⟩ := hok4.prev l hlm
    refine ex_cons (x_set_pf rfl hpv (ev_var rfl)) ?_
    have ok5 := hok4.wrP hd (Or.inr (Or.inl rfl)) l v
    obtain ⟨nv, hnv⟩ := ok5.next l hlm
    refine ex_cons (x_set_pf rfl hnv (ev_var rfl)) ?_
    have ok6 := ok5.wrP hd (Or.inl rfl) l (some p)
    obtain ⟨qv, hqv⟩ := ok6.prev p hpm
    refine ex_cons (x_set_pf rfl hqv (ev_var rfl)) ?_
    have ok7 := ok6.wrP hd (Or.inr (Or.inl rfl)) p (some l)
    refine ex_ifSome (x := "prev") rfl (fun q hq => ?_) (fun hq => ?_)
    · subst hq
      have hqz : q ∈ zs := Threaded.prev_mem hT hpz hvp.symm
      obtain ⟨wv, hwv⟩ := ok7.next q (List.mem_cons_of_mem _ hqz)
      refine ex_cons (x_set_pf rfl hwv (ev_var rfl)) ?_
      have ok8 := ok7.wrP hd (Or.inl rfl) q (some l)
      obtain ⟨iv, hiv⟩ := ok8.inl l hlm
      refine ex_cons (x_set_pf rfl hiv (ev_lit_bool true)) ?_
      have ok9 := ok8.wrIn hd l true
      refine ex_nil ⟨rfl, ⟨?_, ok9.mono hzs'⟩, hframe _ ?_, ?_, ?_⟩ <;> simp only [Mem.toStore_toMem]
      rotate_left 2; · wclose hw4
      · intro a f ha hf
        have hal : a ≠ l := fun e => ha (e ▸ List.mem_cons_self ..)
        have hap : a ≠ p := fun e => ha (e ▸ hpm)
        have haq : a ≠ q := fun e => ha (e ▸ List.mem_cons_of_mem _ hqz)
        rcases hf with rfl | rfl | rfl <;> side_simp hd <;> (try simp only [hal, hap, haq, false_and, if_false]) <;>
          exact hkeep _ (by simp) a
      · rw [sproj_wrIn hd (ok8.inl l hlm).isSome,
          sproj_wrNext hd (ok7.next q (List.mem_cons_of_mem _ hqz)).isSome,
          sproj_wrPrev hd (ok6.prev p hpm).isSome, sproj_wrNext hd (ok5.next l hlm).isSome,
          sproj_wrPrev hd (hok4.prev l hlm).isSome, hS4]
        have : S' = ((((S4.setPrev l (some q)).setNext l (some p)).setPrev p (some l)).setNext q (some l)).setIn
            l true := by
          simp only [S', spliceF, S4, ← hvp, setNextOrHead]
        rw [← this]; exact hokS
      · simp only [node_wr_list hd (Or.inr (Or.inr rfl)), node_wr_list hd (Or.inl rfl),
          node_wr_list hd (Or.inr (Or.inl rfl))]
    · subst hq
      obtain ⟨hv', hhv⟩ := ok7.head
      refine ex_cons (x_set_pf rfl hhv (ev_var rfl)) ?_
      have ok8 := ok7.wrP hd (Or.inr (Or.inr (Or.inl rfl))) db (some l)
      obtain ⟨iv, hiv⟩ := ok8.inl l hlm
      refine ex_cons (x_set_pf rfl hiv (ev_lit_bool true)) ?_
      have ok9 := ok8.wrIn hd l true
      refine ex_nil ⟨rfl, ⟨?_, ok9.mono hzs'⟩, hframe _ ?_, ?_, ?_⟩ <;> simp only [Mem.toStore_toMem]
      rotate_left 2; · wclose hw4
      · intro a f ha hf
        have hal : a ≠ l := fun e => ha (e ▸ List.mem_cons_self ..)
        have hap : a ≠ p := fun e => ha (e ▸ hpm)
        rcases hf with rfl | rfl | rfl <;> side_simp hd <;> (try simp only [hal, hap, false_and, if_false]) <;>
          exact hkeep _ (by simp) a
      · rw [sproj_wrIn hd (ok8.inl l hlm).isSome, sproj_wrHead hd ok7.head.isSome,
          sproj_wrPrev hd (ok6.prev p hpm).isSome, sproj_wrNext hd (ok5.next l hlm).isSome,
          sproj_wrPrev hd (hok4.prev l hlm).isSome, hS4]
        have : S' = ((((S4.setPrev l none).setNext l (some p)).setPrev p (some l)).setHead (some l)).setIn
            l true := by
          simp only [S', spliceF, S4, ← hvp, setNextOrHead]
        rw [← this]; exact hokS
      · simp only [node_wr_list hd (Or.inr (Or.inr rfl)), node_wr_par hd (Or.inr (Or.inr (Or.inl rfl))),
          node_wr_list hd (Or.inl rfl), node_wr_list hd (Or.inr (Or.inl rfl))]

/-! ## Remove -/

/-- The frame `<pfx>_remove` starts in. -/
theorem remove_frame (m : Mem) (db l : Nat) :
    buildFrame m t.sideRemoveFn [encPtr (some db), encPtr (some l)] =
      .ok [("db", encPtr (some db)), ("l", encPtr (some l)), ("_prev", .null), ("_next", .null)] := rfl

/-- **`<pfx>_remove(db, l)`.** A memory (fresh) holding the ordered list
`zs` at `db`, `l` on it: the call returns, and the memory holds
`zs.erase l`; `l`'s links are `NULL` and its flag false; no node outside
`zs` changes. -/
theorem remove_callAt {prog : Program} (hv : t.Valid) (hok : TreeNamesOk prog t t.wantSucc)
    (hlk : lookupFun prog t.sideRemoveFn.name = .ok t.sideRemoveFn)
    {m : Mem} (hfr : m.Fresh) {db l : Nat} {zs : List Nat}
    (hr : t.Rep m db zs) (hl : l ∈ zs) (hc : zs.length + 1 < 2 ^ 32) (dd : Nat) :
    ∃ m', callAt prog (dd + 3) m t.sideRemoveFn.name [encPtr (some db), encPtr (some l)] = .ok (m', none) ∧
      t.Rep m' db (zs.erase l) ∧ (∀ a, a ∉ zs → node t m' a = node t m a) ∧
      rdB m' l t.inl = some (.bool false) ∧ Writes t.sideFp m m' ∧
      (∀ a f, a ∉ zs → (f = t.next ∨ f = t.prev ∨ f = t.inl) → rdB m' a f = rdB m a f) := by
  have hd := hv.distinct
  let L := hd.lens
  obtain ⟨hS, hok0⟩ := hr
  have hok0' := hok0
  obtain ⟨⟨r0, hr0⟩, ⟨c0, hc0⟩, ⟨h0, hh0⟩, ⟨tl0, htl0⟩, hlN, hlPv, hlI⟩ := hok0'
  have hSt : (t.sproj m db).tree = ⟨node t m, r0, c0.toNat⟩ := by
    simp only [sproj, hr0, hc0, dP_encPtr, dC]
  obtain ⟨hsh, hT, hcnt⟩ := hS
  have hcz : c0.toNat = zs.length := by rw [hSt] at hcnt; exact hcnt
  -- the model
  obtain ⟨S', hside, hokS, hinS, -, hout⟩ := Side.sideRemoveF_spec t.wantSucc ⟨hsh, hT, hcnt⟩ hl
  obtain ⟨T, htr, hr2⟩ := TreeC.bind_some hside
  simp only [pure, Option.some.injEq] at hr2
  -- memory: the tree first
  have hs0 : L.St ⟨db, m⟩ m (t.sproj m db).tree := hSt ▸ Lens.St.init L hr0 hc0
  have hc0' : (t.sproj m db).tree.cnt + 1 < 2 ^ 32 := by rw [hSt]; simp only; omega
  obtain ⟨m1, hcall1, hs1⟩ := remove_sim L (lk_rot hok) (lk_delFix hok) (lk_transplant hok) (lk_min hok)
    (lk_remove hok) hs0 hc0' htr dd
  refine callAt_none (P := fun m' => t.Rep m' db (zs.erase l) ∧ (∀ a, a ∉ zs → node t m' a = node t m a) ∧
      rdB m' l t.inl = some (.bool false) ∧ Writes t.sideFp m m' ∧
      (∀ a f, a ∉ zs → (f = t.next ∨ f = t.prev ∨ f = t.inl) → rdB m' a f = rdB m a f)) hlk (remove_frame m db l) rfl ?_
  have hw1 : Writes t.sideFp m m1 := hs1.writes.mono t.treeFp_le
  simp only [Layout.sideRemoveFn, Layout.fnD, Layout.blk, Layout.dec]
  unfold_body
  refine ex_call (d := dd + 2) (args2 (ev_var rfl) (ev_var rfl)) hcall1 ?_
  -- after the tree: list and parent fields as in `m`
  have hnot : ∀ f, (f = t.next ∨ f = t.prev ∨ f = t.inl ∨ f = t.head ∨ f = t.tail) →
      ∀ b, ¬ (treeFp t).fld b f := by
    intro f hf b hb
    obtain ⟨-, h⟩ := hb
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> revert h <;> side_simp hd <;> simp
  have hkeep : ∀ f, (f = t.next ∨ f = t.prev ∨ f = t.inl ∨ f = t.head ∨ f = t.tail) →
      ∀ a, rdB m1 a f = rdB m a f :=
    fun f hf a => rdB_keep hs1.writes hs1.dom hfr (fun _ h => h) (hnot f hf) a
  let S1 : SideHeap Nat := { t.sproj m db with tree := T }
  have hS1 : t.sproj m1 db = S1 := by
    obtain ⟨c1, hc1, hcn1⟩ := hs1.cntRd
    have htree : (⟨node t m1, dP (rdB m1 db t.root), dC (rdB m1 db t.cnt)⟩ : Heap Nat) = T := by
      rw [← hs1.nodes, hs1.root, hc1, dP_encPtr]
      simp only [dC, hcn1]
    have hlink : t.link m1 = t.link m := by
      funext a; simp only [link, hkeep _ (Or.inl rfl), hkeep _ (Or.inr (Or.inl rfl)),
        hkeep _ (Or.inr (Or.inr (Or.inl rfl)))]
    have hh : rdB m1 db t.head = rdB m db t.head := hkeep _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) db
    have htl : rdB m1 db t.tail = rdB m db t.tail := hkeep _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) db
    simp only [sproj, S1, htree, hlink, hh, htl]
  have hok1 : t.Ok m1 db zs := by
    obtain ⟨c1, hc1, -⟩ := hs1.cntRd
    refine ⟨⟨_, hs1.root⟩, ⟨_, hc1⟩, ?_, ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
    · rw [hkeep _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]; exact ⟨_, hh0⟩
    · rw [hkeep _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))]; exact ⟨_, htl0⟩
    · rw [hkeep _ (Or.inl rfl)]; exact hlN a ha
    · rw [hkeep _ (Or.inr (Or.inl rfl))]; exact hlPv a ha
    · rw [hkeep _ (Or.inr (Or.inr (Or.inl rfl)))]; exact hlI a ha
  -- _prev = l->prev; _next = l->next;
  have hprv : rdB m1 l t.prev = some (encPtr ((t.sproj m db).link l).prev) := by
    obtain ⟨v, hv⟩ := hok1.prev l hl
    have : rdB m l t.prev = some (encPtr v) := by rw [← hkeep _ (Or.inr (Or.inl rfl))]; exact hv
    rw [hv]; simp only [sproj, link, this, dP_encPtr]
  have hnxt : rdB m1 l t.next = some (encPtr ((t.sproj m db).link l).next) := by
    obtain ⟨v, hv⟩ := hok1.next l hl
    have : rdB m l t.next = some (encPtr v) := by rw [← hkeep _ (Or.inl rfl)]; exact hv
    rw [hv]; simp only [sproj, link, this, dP_encPtr]
  refine s_var rfl (ev_pf rfl hprv) ?_
  refine s_var rfl (ev_pf rfl hnxt) ?_
  have hlm := hl
  -- if (_prev != NULL) _prev->next = _next; else db->head = _next;
  refine ex_join (P := fun m' loc' => loc' = Env.set (Env.set [("db", encPtr (some db)), ("l", encPtr (some l)),
      ("_prev", Value.null), ("_next", Value.null)] "_prev"
        (encPtr ((t.sproj m db).link l).prev)) "_next" (encPtr ((t.sproj m db).link l).next) ∧
      t.Ok m' db zs ∧ t.sproj m' db = setNextOrHead S1 ((t.sproj m db).link l).prev
        ((t.sproj m db).link l).next ∧ node t m' = node t m1 ∧ Writes t.sideFp m m' ∧
        (∀ a f, a ∉ zs → (f = t.next ∨ f = t.prev ∨ f = t.inl) → rdB m' a f = rdB m a f)) ?_ (fun m2 loc2 hP => ?_)
  · refine ex_ifSome (x := "_prev") rfl (fun q hq => ?_) (fun hq => ?_)
    · have hqz : q ∈ zs := Threaded.prev_mem hT hl hq
      obtain ⟨w, hw⟩ := hok1.next q hqz
      refine ex_cons (x_set_pf (by simp only [hq]; rfl) hw (ev_var rfl)) ?_
      refine ex_nil ⟨rfl, rfl, hok1.wrP hd (Or.inl rfl) q _, ?_, node_wr_list hd (Or.inl rfl) _ _, ?_, ?_⟩
      · simp only [Store.toMem_glb, Mem.toStore_toMem]
        rw [sproj_wrNext hd (hok1.next q hqz).isSome, hS1, hq]; rfl
      · wclose hw1
      · intro a f ha hf
        have haq : a ≠ q := fun e => ha (e ▸ hqz)
        simp only [Mem.toStore_toMem]
        rcases hf with rfl | rfl | rfl <;> side_simp hd <;> (try simp only [haq, false_and, if_false]) <;>
          exact hkeep _ (by simp) a
    · obtain ⟨w, hw⟩ := hok1.head
      refine ex_cons (x_set_pf rfl hw (ev_var rfl)) ?_
      refine ex_nil ⟨rfl, rfl, hok1.wrP hd (Or.inr (Or.inr (Or.inl rfl))) db _, ?_,
        node_wr_par hd (Or.inr (Or.inr (Or.inl rfl))) _ _, ?_, ?_⟩
      · simp only [Mem.toStore_toMem]
        rw [sproj_wrHead hd hok1.head.isSome, hS1, hq]; rfl
      · wclose hw1
      · intro a f ha hf
        simp only [Mem.toStore_toMem]
        rcases hf with rfl | rfl | rfl <;> side_simp hd <;> exact hkeep _ (by simp) a
  obtain ⟨rfl, hok2, hS2, hn2, hw2, hk2⟩ := hP
  -- if (_next != NULL) _next->prev = _prev; else db->tail = _prev;
  refine ex_join (P := fun m' loc' => loc' = Env.set (Env.set [("db", encPtr (some db)), ("l", encPtr (some l)),
      ("_prev", Value.null), ("_next", Value.null)] "_prev"
        (encPtr ((t.sproj m db).link l).prev)) "_next" (encPtr ((t.sproj m db).link l).next) ∧
      t.Ok m' db zs ∧ t.sproj m' db = setPrevOrTail (setNextOrHead S1 ((t.sproj m db).link l).prev
        ((t.sproj m db).link l).next) ((t.sproj m db).link l).next ((t.sproj m db).link l).prev ∧
      node t m' = node t m1 ∧ Writes t.sideFp m m' ∧
      (∀ a f, a ∉ zs → (f = t.next ∨ f = t.prev ∨ f = t.inl) → rdB m' a f = rdB m a f)) ?_ (fun m3 loc3 hP => ?_)
  · refine ex_ifSome (x := "_next") rfl (fun q hq => ?_) (fun hq => ?_)
    · have hqz : q ∈ zs := Threaded.next_mem hT hl hq
      obtain ⟨w, hw⟩ := hok2.prev q hqz
      refine ex_cons (x_set_pf (by simp only [hq]; rfl) hw (ev_var rfl)) ?_
      refine ex_nil ⟨rfl, rfl, hok2.wrP hd (Or.inr (Or.inl rfl)) q _, ?_,
        (node_wr_list hd (Or.inr (Or.inl rfl)) _ _).trans hn2, ?_, ?_⟩
      · simp only [Mem.toStore_toMem]
        rw [sproj_wrPrev hd (hok2.prev q hqz).isSome, hS2, hq]; rfl
      · wclose hw2
      · intro a f ha hf
        have haq : a ≠ q := fun e => ha (e ▸ hqz)
        simp only [Mem.toStore_toMem]
        rcases hf with rfl | rfl | rfl <;> side_simp hd <;> (try simp only [haq, false_and, if_false]) <;>
          exact hk2 a _ ha (by simp)
    · obtain ⟨w, hw⟩ := hok2.tail
      refine ex_cons (x_set_pf rfl hw (ev_var rfl)) ?_
      refine ex_nil ⟨rfl, rfl, hok2.wrP hd (Or.inr (Or.inr (Or.inr rfl))) db _, ?_,
        (node_wr_par hd (Or.inr (Or.inr (Or.inr rfl))) _ _).trans hn2, ?_, ?_⟩
      · simp only [Mem.toStore_toMem]
        rw [sproj_wrTail hd hok2.tail.isSome, hS2, hq]; rfl
      · wclose hw2
      · intro a f ha hf
        simp only [Mem.toStore_toMem]
        rcases hf with rfl | rfl | rfl <;> side_simp hd <;> exact hk2 a _ ha (by simp)
  obtain ⟨rfl, hok3, hS3, hn3, hwr3, hk3⟩ := hP
  -- l->next = NULL; l->prev = NULL; l->inl = false; db->n = db->n - 1;
  obtain ⟨c3, hc3⟩ := hok3.cnt
  have hc3T : c3.toNat = T.cnt := by
    have := congrArg (fun S : SideHeap Nat => S.tree.cnt) hS3
    simp only [sproj, hc3, dC, setPrevOrTail_tree, setNextOrHead_tree] at this
    exact this
  have hTc : T.cnt = zs.length := by
    rw [hs1.cnt]; simp only [Lens.cnt0, hc0]; exact hcz
  obtain ⟨w1, hw1⟩ := hok3.next l hl
  refine ex_cons (x_set_pf rfl hw1 (ev_null _)) ?_
  have ok4 : t.Ok (wrB m3 l t.next .null) db zs := hok3.wrP hd (Or.inl rfl) l none
  obtain ⟨w2, hw2⟩ := ok4.prev l hl
  refine ex_cons (x_set_pf rfl hw2 (ev_null _)) ?_
  have ok5 : t.Ok (wrB (wrB m3 l t.next .null) l t.prev .null) db zs := ok4.wrP hd (Or.inr (Or.inl rfl)) l none
  obtain ⟨w3, hw3⟩ := ok5.inl l hl
  refine ex_cons (x_set_pf rfl hw3 (ev_lit_bool false)) ?_
  have ok6 := ok5.wrIn hd l false
  have hc6 : rdB (wrB (wrB (wrB m3 l t.next .null) l t.prev .null) l t.inl (.bool false)) db t.cnt =
      some (.u32 c3) := by side_simp hd; exact hc3
  refine ex_cons (x_set_pf rfl hc6 (ev_bin_ok (by decide) (by decide) (ev_pf rfl hc6) (ev_lit_u32 1) rfl)) ?_
  have ok7 := ok6.wrCnt hd (c3 - 1)
  have hsub : (c3 - 1).toNat = c3.toNat - 1 := u32_sub_toNat (by
    have : 0 < zs.length := List.length_pos_of_mem hl
    simp; omega)
  refine ex_nil ⟨rfl, ⟨?_, ok7.mono (fun a ha => List.mem_of_mem_erase ha)⟩, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Mem.toStore_toMem]
  rotate_left 3; · wclose hwr3
  · intro a f ha hf
    have hal : a ≠ l := fun e => ha (e ▸ hl)
    rcases hf with rfl | rfl | rfl <;> side_simp hd <;> (try simp only [hal, false_and, if_false]) <;>
      exact hk3 a _ ha (by simp)
  · rw [sproj_wrCnt hd ok6.cnt.isSome, sproj_wrIn hd (ok5.inl l hl).isSome,
      sproj_wrPrevNull hd (ok4.prev l hl).isSome, sproj_wrNextNull hd (hok3.next l hl).isSome, hS3]
    rw [← hr2] at hokS
    have heq : ({ ((setPrevOrTail (setNextOrHead S1 ((t.sproj m db).link l).prev
        ((t.sproj m db).link l).next) ((t.sproj m db).link l).next ((t.sproj m db).link l).prev).setNext l
          none |>.setPrev l none |>.setIn l false) with
        tree := { ((setPrevOrTail (setNextOrHead S1 ((t.sproj m db).link l).prev
        ((t.sproj m db).link l).next) ((t.sproj m db).link l).next ((t.sproj m db).link l).prev).setNext l
          none |>.setPrev l none |>.setIn l false).tree with cnt := (c3 - 1).toNat } } : SideHeap Nat) =
        { Side.unlinkF { t.sproj m db with tree := T } l with
          tree := { (Side.unlinkF { t.sproj m db with tree := T } l).tree with
            cnt := (Side.unlinkF { t.sproj m db with tree := T } l).tree.cnt - 1 } } := by
      simp only [Side.unlinkF, S1, hsub, hc3T, SideHeap.setNext, SideHeap.setPrev, SideHeap.setIn,
        setPrevOrTail_tree, setNextOrHead_tree]
    rw [heq]; exact hokS
  · intro a ha
    rw [node_wr_par hd (Or.inr (Or.inl rfl)), node_wr_list hd (Or.inr (Or.inr rfl)),
      node_wr_list hd (Or.inr (Or.inl rfl)), node_wr_list hd (Or.inl rfl), hn3, ← hs1.nodes]
    have := hout a ha
    rw [← hr2] at this
    simpa [Side.unlinkF, SideHeap.setNext, SideHeap.setPrev, SideHeap.setIn, sproj] using this
  · rw [rdB_wrB_ne_fld _ _ _ hd.inl_cnt]; exact rdB_wrB_self hw3 _

/-! ## Find and the walk -/

/-- **`<pfx>_find(db, k)`.** On a memory holding `zs`, the call returns the
listed row whose key is `k` (`NULL` if none), and changes nothing. -/
theorem find_callAt {prog : Program} (hv : t.Valid) (hok : TreeNamesOk prog t t.wantSucc)
    {m : Mem} {db : Nat} {zs : List Nat} (hr : t.Rep m db zs) (hc : zs.length + 1 < 2 ^ 32)
    (k : UInt64) (dd : Nat) :
    callAt prog dd m (t.f "find") [encPtr (some db), .u64 k] =
      .ok (m, some (encPtr (zs.find? (fun a => keyOf (node t m) a == k.toNat)))) := by
  have hd := hv.distinct
  let L := hd.lens
  obtain ⟨hS, ⟨r0, hr0⟩, ⟨c0, hc0⟩, -⟩ := hr
  have hSt : (t.sproj m db).tree = ⟨node t m, r0, c0.toNat⟩ := by
    simp only [sproj, hr0, hc0, dP_encPtr, dC]
  have hs0 : L.St ⟨db, m⟩ m (t.sproj m db).tree := hSt ▸ Lens.St.init L hr0 hc0
  have hcnt : (t.sproj m db).tree.cnt + 1 < 2 ^ 32 := by rw [hS.2.2]; exact hc
  have hf := Side.sideFindF_eq t.wantSucc hS k.toNat
  exact find_sim L (lk_find hok) hs0 hcnt hf dd

/-- The parent's `head` is the list's first row. -/
theorem Rep.head {m : Mem} {db : Nat} {zs : List Nat} (hr : t.Rep m db zs) :
    rdB m db t.head = some (encPtr zs.head?) := by
  obtain ⟨hS, -, -, ⟨h0, hh0⟩, -⟩ := hr
  have := seg_head hS.2.1.fwd
  simp only [sproj, hh0, dP_encPtr] at this
  rw [hh0, this]

/-- **Walk order**: a listed row's `next` is the row after it. -/
theorem Rep.next {m : Mem} {db : Nat} {zs : List Nat} (hr : t.Rep m db zs) {a : Nat} (ha : a ∈ zs) :
    rdB m a t.next = some (encPtr (nextAfter zs a)) := by
  obtain ⟨hS, hok⟩ := hr
  obtain ⟨v, hv⟩ := hok.next a ha
  have := seg_nextAfter hS.2.1.fwd hS.2.1.nodup a ha
  simp only [sproj, link, hv, dP_encPtr] at this
  rw [hv, this]

end Layout

end Amcc.Containers.OrdList