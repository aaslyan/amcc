import Amcc.Gen.Rbtree
import Amcc.Gen.RbtreeModel
import Amcc.Logic.Path
import Amcc.Logic.Ex

/-!
# `Rbtree`: the tree functions, from AMCC's semantics

AMCC's evaluator, run on each generated tree function of an `Rbtree` field
(`RotateLeft`/`RotateRight`, `InsertFixup`, `Place`, `Transplant`,
`FirstImpl`, `RemoveFixup`, `TreeRemove`, `LowerBound`;
`Amcc/Gen/Rbtree.lean`), computes the functional model
(`Amcc/Gen/RbtreeModel.lean`) on memory. The proofs are generic in the field
`t` (its context, sort key and key type, with `Lens t`: its names distinct)
and the program `prog` (which holds the field's functions, `TreeNamesOk`).

Ported from `Containers/OrdList/TreeC.lean` (itself the multi-asset
exchange's `Store/C/TreeC.lean`). The simulation proofs are that file's, text
unchanged but for names; what changed is the state they run against
(`Lens.St`): a row is an object path, not a heap block, the owner is any path
(the root global, a row, an inline-array element), the rows a run may touch
are a list separated from each other and from the owner, and a key is a
`u8`, `u32` or `u64` (`decKey`, `key_lt`). `find` became `LowerBound`
(`lb_sim`).

## The simulation theorems

For each function, from `L.St rh0 m H` and the model returning `some`, the
call succeeds, returns what the model returns, and ends in `L.St rh0 m' H'`:
`rot_sim`, `transplant_sim`, `min_sim`, `lb_sim` (any budget; `FirstImpl` and
`LowerBound` leave memory unchanged), `place_sim`, `insFix_sim` (budget
`≥ 1`), `delFix_sim` (`≥ 1`), `remove_sim` (`≥ 2`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Amcc.Gen.RbtreeC

open CSubset Amcc.Logic Amcc.Gen
open Amcc.Gen.Rbtree.Tree (Heap Node Fld kid)
open Amcc.Exec
open Amcc.Containers (upd upd_same upd_other)

/-- The tree of one `Rbtree` field: its context, its sort key (a field of
the element) and the key's type. -/
structure Tr where
  c : FieldCtx
  key : Ident
  kt : ScalarTy
  deriving Repr

namespace Tr
variable (t : Tr)
abbrev left : Ident := Rbtree.L t.c
abbrev right : Ident := Rbtree.R t.c
abbrev parent : Ident := Rbtree.U t.c
abbrev red : Ident := Rbtree.K t.c
abbrev root : Ident := t.c.pfN "root"
abbrev cnt : Ident := t.c.pfN "n"
abbrev tRoot : LVal := t.c.pf "root"
abbrev tCnt : LVal := t.c.pf "n"
abbrev st : Ident := t.c.elem
abbrev kid (b : Bool) : Ident := Rbtree.kid t.c b
abbrev isNull (x : Ident) : Expr := Rbtree.isN t.c x
abbrev notNull (x : Ident) : Expr := Rbtree.notN t.c x
abbrev setBound : Stmt := Rbtree.setBound t.c
abbrev rot (d : Bool) : Ident := Rbtree.rot t.c d
def rotFn (d : Bool) : FunDef := Rbtree.rotDef t.c d
def insFixFn : FunDef := Rbtree.insFixDef t.c
def placeFn : FunDef := Rbtree.placeDef t.c t.key
def transplantFn : FunDef := Rbtree.transplantDef t.c
def minFn : FunDef := Rbtree.minDef t.c
def delFixFn : FunDef := Rbtree.delFixDef t.c
def removeFn : FunDef := Rbtree.treeRemoveDef t.c
def lbFn : FunDef := Rbtree.lowerBoundDef t.c t.key t.kt
/-- The tree functions of the field. -/
def funs : List FunDef :=
  [t.rotFn true, t.rotFn false, t.insFixFn, t.placeFn, t.transplantFn, t.minFn, t.delFixFn,
   t.removeFn, t.lbFn]
end Tr

/-- A pointer: `NULL` or an object's path. -/
abbrev Ptr := Option Path

/-- A pointer as a C value. -/
def encPtr : Ptr → Value
  | none => .null
  | some q => .ptr q

/-- The parent parameter's name. -/
abbrev DB : String := "parent"

theorem bin_ne_encPtr_null (v : Ptr) : evalBin .ne (encPtr v) .null = .ok (.bool v.isSome) := by
  cases v <;> rfl

theorem bin_eq_encPtr_null (v : Ptr) : evalBin .eq (encPtr v) .null = .ok (.bool v.isNone) := by
  cases v <;> rfl

theorem ev_ne_null_ptr {m : Mem} {loc : Env} {x : Ident} {v : Ptr} (hx : loc.get? x = some (encPtr v))
    (t : Ty) : evalExpr (m.toStore loc) (.bin .ne (.rd (.var x)) (.null t)) = .ok (.bool v.isSome) := by
  rw [ev_ne_null hx t, bin_ne_encPtr_null]

theorem ev_eq_null_ptr {m : Mem} {loc : Env} {x : Ident} {v : Ptr} (hx : loc.get? x = some (encPtr v))
    (t : Ty) : evalExpr (m.toStore loc) (.bin .eq (.rd (.var x)) (.null t)) = .ok (.bool v.isNone) := by
  rw [ev_eq_null hx t, bin_eq_encPtr_null]

variable {prog : Program}

/-! ## Pointers -/

theorem bin_eq_encPtr (a b : Ptr) : evalBin .eq (encPtr a) (encPtr b) = .ok (.bool (decide (a = b))) := by
  cases a <;> cases b <;> try rfl
  rename_i a b
  by_cases h : a = b
  · subst h; simp [encPtr, evalBin]
  · simp [encPtr, evalBin, h]

/-! ## A tree's lens on memory

The node a row holds is read off the field's five tree fields of the object
at the row's path (`node`): the sort key (of the field's key type `t.kt`),
three pointers (`NULL` or a path), a colour; an object without them holds
no node. The simulation state `L.St rh0 m H` says that memory `m` holds the
model heap `H` on the rows `rh0.S`: each row's node is `node t m`, the
nodes off the rows are none, the owner at `rh0.o` holds the root and the
size, the owner and the rows are pairwise the same object or disjoint, and
from `rh0.m0` only the rows' tree fields and the root changed. A tree
function never writes the size.

Ported from `Containers/OrdList/TreeC.lean`, where a row was a heap block
and blocks never overlap; with paths, the rows are a fixed list `rh0.S`,
separated (`Sep`) from each other and from the owner, which is what makes a
write to one row's field invisible at every other row. -/

/-- The C field of a link. -/
def fname (t : Tr) : Fld → String
  | .left => t.left
  | .right => t.right
  | .parent => t.parent

theorem kid_fname (t : Tr) (b : Bool) : Rbtree.kid t.c b = fname t (kid b) := by cases b <;> rfl

/-- A pointer field's value. -/
def decPtr : Option Value → Option Ptr
  | some .null => some none
  | some (.ptr q) => some (some q)
  | _ => none

@[simp] theorem decPtr_encPtr (v : Ptr) : decPtr (some (encPtr v)) = some v := by cases v <;> rfl

/-- A key of the field's key type, as a number (`u8`, `u32` and `u64` keys;
the comparison the C does is the numbers'). -/
def decKey : ScalarTy → Option Value → Option Nat
  | .u8, some (.u8 a) => some a.toNat
  | .u32, some (.u32 a) => some a.toNat
  | .u64, some (.u64 a) => some a.toNat
  | _, _ => none

/-- `a < b` on two keys of one type is the numbers' `<`. -/
theorem key_lt {kt : ScalarTy} {v w : Value} {a b : Nat} (ha : decKey kt (some v) = some a)
    (hb : decKey kt (some w) = some b) : evalBin .lt v w = .ok (.bool (decide (a < b))) := by
  cases kt <;> cases v <;> cases w <;> simp [decKey] at ha hb <;> subst ha hb <;>
    simp [evalBin, UInt8.lt_iff_toNat_lt, UInt32.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt]

/-- `a == b` on two keys of one type is the numbers' equality. -/
theorem key_eq {kt : ScalarTy} {v w : Value} {a b : Nat} (ha : decKey kt (some v) = some a)
    (hb : decKey kt (some w) = some b) : evalBin .eq v w = .ok (.bool (decide (a = b))) := by
  cases kt <;> cases v <;> cases w <;> simp [decKey] at ha hb <;> subst ha hb <;>
    simp only [evalBin] <;> rename_i x y <;> by_cases e : x = y <;>
    simp [e, UInt8.toNat_inj, UInt32.toNat_inj, UInt64.toNat_inj]

/-- The node the object at path `a` holds: its five tree fields, if all
there with the right shapes. -/
def node (t : Tr) (m : Mem) (a : Path) : Option (Node Path) :=
  match decKey t.kt (rdP m a t.key), decPtr (rdP m a t.left), decPtr (rdP m a t.right),
      decPtr (rdP m a t.parent), rdP m a t.red with
  | some k, some l, some r, some pa, some (.bool b) => some ⟨k, l, r, pa, b⟩
  | _, _, _, _, _ => none

/-- Where a tree's simulation starts: the owner, the rows a run may touch,
and the memory before the call. -/
structure Base where
  o : Path
  S : List Path
  m0 : Mem

/-- What a tree function writes: the links and colour of the rows, and the
root. -/
def treeFp (t : Tr) (rh0 : Base) : Path → Prop := fun w =>
  (∃ a f, a ∈ rh0.S ∧ (f = t.left ∨ f = t.right ∨ f = t.parent ∨ f = t.red) ∧ w = fldPath a f) ∨
    w = fldPath rh0.o t.root

/-- **A usable tree field**: the five node fields are distinct, and the
root and size are none of them, nor each other. -/
structure Lens (t : Tr) : Prop where
  kl : t.key ≠ t.left
  kr : t.key ≠ t.right
  kp : t.key ≠ t.parent
  kd : t.key ≠ t.red
  lr : t.left ≠ t.right
  lp : t.left ≠ t.parent
  ld : t.left ≠ t.red
  rp : t.right ≠ t.parent
  rd : t.right ≠ t.red
  pd : t.parent ≠ t.red
  root_node : t.root ∉ [t.key, t.left, t.right, t.parent, t.red]
  cnt_node : t.cnt ∉ [t.key, t.left, t.right, t.parent, t.red]
  root_cnt : t.root ≠ t.cnt

instance (t : Tr) : Decidable (Lens t) :=
  if h : t.key ≠ t.left ∧ t.key ≠ t.right ∧ t.key ≠ t.parent ∧ t.key ≠ t.red ∧ t.left ≠ t.right ∧
      t.left ≠ t.parent ∧ t.left ≠ t.red ∧ t.right ≠ t.parent ∧ t.right ≠ t.red ∧
      t.parent ≠ t.red ∧ t.root ∉ [t.key, t.left, t.right, t.parent, t.red] ∧
      t.cnt ∉ [t.key, t.left, t.right, t.parent, t.red] ∧ t.root ≠ t.cnt then
    isTrue ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2⟩
  else isFalse (fun L => h ⟨L.kl, L.kr, L.kp, L.kd, L.lr, L.lp, L.ld, L.rp, L.rd, L.pd, L.root_node,
    L.cnt_node, L.root_cnt⟩)

namespace Lens
variable {t : Tr} (L : Lens t)

/-- The size a simulation keeps: the owner's count before the call. -/
def cnt0 (_L : Lens t) (rh0 : Base) : Nat :=
  match rdP rh0.m0 rh0.o t.cnt with
  | some (.u32 c) => c.toNat
  | _ => 0

/-- **The simulation state.** Memory `m` holds the model heap `H` on the
rows `rh0.S`, and differs from `rh0.m0` only in the tree's fields. -/
structure St (_L : Lens t) (rh0 : Base) (m : Mem) (H : Heap Path) : Prop where
  nodes : ∀ a, a ∈ rh0.S → H.nodes a = node t m a
  off : ∀ a, a ∉ rh0.S → H.nodes a = none
  sep : ∀ a b, (a = rh0.o ∨ a ∈ rh0.S) → (b = rh0.o ∨ b ∈ rh0.S) → Sep a b
  root : rdP m rh0.o t.root = some (encPtr H.root)
  cntRd : ∃ c : UInt32, rdP m rh0.o t.cnt = some (.u32 c) ∧ c.toNat = H.cnt
  cnt0 : rdP m rh0.o t.cnt = rdP rh0.m0 rh0.o t.cnt
  writes : PWrites (treeFp t rh0) rh0.m0 m

variable {L} {rh0 : Base} {m : Mem} {H : Heap Path}

theorem St.cnt (hs : L.St rh0 m H) : H.cnt = L.cnt0 rh0 := by
  obtain ⟨c, h1, h2⟩ := hs.cntRd
  unfold Lens.cnt0
  rw [← hs.cnt0, h1]
  exact h2.symm

theorem node_some {m : Mem} {a : Path} {n : Node Path} (h : node t m a = some n) :
    decKey t.kt (rdP m a t.key) = some n.key ∧
      rdP m a t.left = some (encPtr n.left) ∧ rdP m a t.right = some (encPtr n.right) ∧
      rdP m a t.parent = some (encPtr n.parent) ∧ rdP m a t.red = some (.bool n.red) := by
  unfold node at h
  split at h
  · rename_i k l r pa b hk hl hr hp hb
    cases h
    have dec : ∀ {o : Option Value} {v : Ptr}, decPtr o = some v → o = some (encPtr v) := by
      intro o v hd
      match o, hd with
      | some .null, hd => cases hd; rfl
      | some (.ptr q), hd => cases hd; rfl
    exact ⟨hk, dec hl, dec hr, dec hp, hb⟩
  · cases h

/-- A node is on the rows. -/
theorem St.mem (hs : L.St rh0 m H) {a : Path} {n : Node Path} (h : H.nodes a = some n) : a ∈ rh0.S := by
  by_cases hn : a ∈ rh0.S
  · exact hn
  · rw [hs.off a hn] at h; cases h

theorem St.rd (hs : L.St rh0 m H) {f : Fld} {p w : Ptr} (h : H.rd p f = some w) :
    ∃ a, p = some a ∧ rdP m a (fname t f) = some (encPtr w) := by
  cases p with
  | none => simp [Heap.rd, Heap.node] at h
  | some a =>
    cases hn : H.nodes a with
    | none => simp [Heap.rd, Heap.node, hn] at h
    | some n =>
      simp only [Heap.rd, Heap.node, hn, Option.map_some, Option.some.injEq] at h
      subst h
      have hn' := hn
      rw [hs.nodes a (hs.mem hn)] at hn'
      obtain ⟨-, h1, h2, h3, -⟩ := node_some hn'
      exact ⟨a, rfl, by cases f <;> simp only [fname] <;> assumption⟩

theorem St.rdRed (hs : L.St rh0 m H) {p : Ptr} {b : Bool} (h : H.rdRed p = some b) :
    ∃ a, p = some a ∧ rdP m a t.red = some (.bool b) := by
  cases p with
  | none => simp [Heap.rdRed, Heap.node] at h
  | some a =>
    cases hn : H.nodes a with
    | none => simp [Heap.rdRed, Heap.node, hn] at h
    | some n =>
      simp only [Heap.rdRed, Heap.node, hn, Option.map_some, Option.some.injEq] at h
      subst h
      have hn' := hn
      rw [hs.nodes a (hs.mem hn)] at hn'
      exact ⟨a, rfl, (node_some hn').2.2.2.2⟩

theorem St.rdKey (hs : L.St rh0 m H) {p : Ptr} {k : Nat} (h : H.rdKey p = some k) :
    ∃ a v, p = some a ∧ rdP m a t.key = some v ∧ decKey t.kt (some v) = some k := by
  cases p with
  | none => simp [Heap.rdKey, Heap.node] at h
  | some a =>
    cases hn : H.nodes a with
    | none => simp [Heap.rdKey, Heap.node, hn] at h
    | some n =>
      simp only [Heap.rdKey, Heap.node, hn, Option.map_some, Option.some.injEq] at h
      subst h
      have hn' := hn
      rw [hs.nodes a (hs.mem hn)] at hn'
      have hk := (node_some hn').1
      cases hv : rdP m a t.key with
      | none => rw [hv] at hk; cases t.kt <;> simp [decKey] at hk
      | some v => rw [hv] at hk; exact ⟨a, v, rfl, hv, hk⟩

theorem cnt_ne_link (L : Lens t) (f : Fld) : t.cnt ≠ fname t f := by
  have h := L.cnt_node
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  cases f
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1

theorem root_ne_link (L : Lens t) (f : Fld) : t.root ≠ fname t f := by
  have h := L.root_node
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  cases f
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1

theorem cnt_ne_red (L : Lens t) : t.cnt ≠ t.red := by
  have h := L.cnt_node
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  exact h.2.2.2.2

theorem root_ne_red (L : Lens t) : t.root ≠ t.red := by
  have h := L.root_node
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  exact h.2.2.2.2

/-- A write of field `g` of `a` is seen at no other field of `a`, and at no
field of an object `Sep` from `a` and different from it. -/
theorem rdP_keep {m : Mem} {a b : Path} {f g : Ident} (hs : Sep a b) (h : a = b → f ≠ g) (w : Value) :
    rdP (wrP m a g w) b f = rdP m b f := by
  rw [rdP_wrP hs g f w]
  by_cases e : a = b
  · rw [if_neg (fun h' => h e h'.2.1)]
  · rw [if_neg (fun h' => e h'.1)]

/-- Writing a field that is not one of the node fields of `b`, or a node
field of another row, keeps `b`'s node. -/
theorem node_keep {m : Mem} {a b : Path} {g : Ident} (hs : Sep a b)
    (h : a = b → g ≠ t.key ∧ g ≠ t.left ∧ g ≠ t.right ∧ g ≠ t.parent ∧ g ≠ t.red) (w : Value) :
    node t (wrP m a g w) b = node t m b := by
  have k : ∀ f, (a = b → f ≠ g) → rdP (wrP m a g w) b f = rdP m b f := fun f hf => rdP_keep hs hf w
  unfold node
  rw [k t.key (fun e => (h e).1.symm), k t.left (fun e => (h e).2.1.symm),
    k t.right (fun e => (h e).2.2.1.symm), k t.parent (fun e => (h e).2.2.2.1.symm),
    k t.red (fun e => (h e).2.2.2.2.symm)]

theorem node_wr (L : Lens t) {m : Mem} {a : Path} {n : Node Path} (f : Fld) (v : Ptr)
    (hn : node t m a = some n) :
    node t (wrP m a (fname t f) (encPtr v)) a = some (n.set f v) := by
  obtain ⟨hk, hl, hr, hp, hb⟩ := node_some hn
  have hf : (rdP m a (fname t f)).isSome := by cases f <;> simp [fname, hl, hr, hp]
  have self := rdP_wrP_self hf (encPtr v)
  have oth : ∀ g, g ≠ fname t f → rdP (wrP m a (fname t f) (encPtr v)) a g = rdP m a g :=
    fun g hg => rdP_wrP_fld m a hg _
  cases f <;> simp only [fname] at self oth ⊢ <;> unfold node
  · rw [self, oth _ L.kl, oth _ L.lr.symm, oth _ L.lp.symm, oth _ L.ld.symm, hk, hr, hp, hb]
    simp [Node.set]
  · rw [self, oth _ L.kr, oth _ L.lr, oth _ L.rp.symm, oth _ L.rd.symm, hk, hl, hp, hb]
    simp [Node.set]
  · rw [self, oth _ L.kp, oth _ L.lp, oth _ L.rp, oth _ L.pd.symm, hk, hl, hr, hb]
    simp [Node.set]

theorem node_wrRed (L : Lens t) {m : Mem} {a : Path} {n : Node Path} (b : Bool)
    (hn : node t m a = some n) :
    node t (wrP m a t.red (.bool b)) a = some { n with red := b } := by
  obtain ⟨hk, hl, hr, hp, hb⟩ := node_some hn
  have self := rdP_wrP_self (by simp [hb]) (Value.bool b) (q := a) (f := t.red) (m := m)
  have oth : ∀ g, g ≠ t.red → rdP (wrP m a t.red (.bool b)) a g = rdP m a g :=
    fun g hg => rdP_wrP_fld m a hg _
  unfold node
  rw [self, oth _ L.kd, oth _ L.ld, oth _ L.rd, oth _ L.pd, hk, hl, hr, hp]
  simp

theorem St.wr (hs : L.St rh0 m H) {f : Fld} {p v : Ptr} {H' : Heap Path} (h : H.wr p f v = some H') :
    ∃ a, p = some a ∧ (∃ w0, rdP m a (fname t f) = some w0) ∧
      L.St rh0 (wrP m a (fname t f) (encPtr v)) H' := by
  cases p with
  | none => simp [Heap.wr, Heap.modify] at h
  | some a =>
    cases hn : H.nodes a with
    | none => simp [Heap.wr, Heap.modify, hn] at h
    | some n =>
      simp only [Heap.wr, Heap.modify, hn, Option.some.injEq] at h
      subst h
      have ha := hs.mem hn
      have hn' := hn
      rw [hs.nodes a ha] at hn'
      obtain ⟨-, hl, hr, hp, -⟩ := node_some hn'
      have hsep : ∀ b, (b = rh0.o ∨ b ∈ rh0.S) → Sep a b := fun b hb => hs.sep a b (Or.inr ha) hb
      have hro : rdP (wrP m a (fname t f) (encPtr v)) rh0.o t.root = rdP m rh0.o t.root :=
        rdP_keep (hsep _ (Or.inl rfl)) (fun _ => L.root_ne_link f) _
      have hco : rdP (wrP m a (fname t f) (encPtr v)) rh0.o t.cnt = rdP m rh0.o t.cnt :=
        rdP_keep (hsep _ (Or.inl rfl)) (fun _ => L.cnt_ne_link f) _
      refine ⟨a, rfl, ⟨encPtr (n.get f), by cases f <;> simp only [fname, Node.get] <;> assumption⟩,
        ⟨fun b hb => ?_, fun b hb => ?_, hs.sep, ?_, ?_, ?_, ?_⟩⟩
      · show upd H.nodes a (some (n.set f v)) b = _
        by_cases e : b = a
        · subst e; rw [upd_same, L.node_wr f v hn']
        · rw [upd_other _ _ e, hs.nodes b hb, node_keep (hsep b (Or.inr hb))
            (fun e' => absurd e'.symm e)]
      · show upd H.nodes a (some (n.set f v)) b = _
        have e : b ≠ a := fun e => hb (e ▸ ha)
        rw [upd_other _ _ e, hs.off b hb]
      · rw [hro]; exact hs.root
      · rw [hco]; exact hs.cntRd
      · rw [hco]; exact hs.cnt0
      · exact hs.writes.wrP (Or.inl ⟨a, _, ha, by cases f <;> simp [fname], rfl⟩) _

theorem St.wrRed (hs : L.St rh0 m H) {p : Ptr} {b : Bool} {H' : Heap Path} (h : H.wrRed p b = some H') :
    ∃ a, p = some a ∧ (∃ w0, rdP m a t.red = some w0) ∧
      L.St rh0 (wrP m a t.red (.bool b)) H' := by
  cases p with
  | none => simp [Heap.wrRed, Heap.modify] at h
  | some a =>
    cases hn : H.nodes a with
    | none => simp [Heap.wrRed, Heap.modify, hn] at h
    | some n =>
      simp only [Heap.wrRed, Heap.modify, hn, Option.some.injEq] at h
      subst h
      have ha := hs.mem hn
      have hn' := hn
      rw [hs.nodes a ha] at hn'
      obtain ⟨-, -, -, -, hb⟩ := node_some hn'
      have hsep : ∀ c, (c = rh0.o ∨ c ∈ rh0.S) → Sep a c := fun c hc => hs.sep a c (Or.inr ha) hc
      have hro : rdP (wrP m a t.red (.bool b)) rh0.o t.root = rdP m rh0.o t.root :=
        rdP_keep (hsep _ (Or.inl rfl)) (fun _ => L.root_ne_red) _
      have hco : rdP (wrP m a t.red (.bool b)) rh0.o t.cnt = rdP m rh0.o t.cnt :=
        rdP_keep (hsep _ (Or.inl rfl)) (fun _ => L.cnt_ne_red) _
      refine ⟨a, rfl, ⟨_, hb⟩, ⟨fun c hc => ?_, fun c hc => ?_, hs.sep, ?_, ?_, ?_, ?_⟩⟩
      · show upd H.nodes a (some { n with red := b }) c = _
        by_cases e : c = a
        · subst e; rw [upd_same, L.node_wrRed b hn']
        · rw [upd_other _ _ e, hs.nodes c hc, node_keep (hsep c (Or.inr hc))
            (fun e' => absurd e'.symm e)]
      · show upd H.nodes a (some { n with red := b }) c = _
        have e : c ≠ a := fun e => hc (e ▸ ha)
        rw [upd_other _ _ e, hs.off c hc]
      · rw [hro]; exact hs.root
      · rw [hco]; exact hs.cntRd
      · rw [hco]; exact hs.cnt0
      · exact hs.writes.wrP (Or.inl ⟨a, _, ha, by simp, rfl⟩) _

theorem St.setRoot (hs : L.St rh0 m H) (v : Ptr) :
    (∃ w0, rdP m rh0.o t.root = some w0) ∧
      L.St rh0 (wrP m rh0.o t.root (encPtr v)) (H.setRoot v) := by
  have hroot := L.root_node
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hroot
  have hsep : ∀ c, (c = rh0.o ∨ c ∈ rh0.S) → Sep rh0.o c := fun c hc => hs.sep _ c (Or.inl rfl) hc
  refine ⟨⟨_, hs.root⟩, ⟨fun a ha => ?_, hs.off, hs.sep, rdP_wrP_self (by simp [hs.root]) _, ?_, ?_, ?_⟩⟩
  · show H.nodes a = _
    rw [hs.nodes a ha, node_keep (hsep a (Or.inr ha))
      (fun _ => ⟨hroot.1, hroot.2.1, hroot.2.2.1, hroot.2.2.2.1, hroot.2.2.2.2⟩)]
  · rw [rdP_wrP_fld _ _ (Ne.symm L.root_cnt)]; exact hs.cntRd
  · rw [rdP_wrP_fld _ _ (Ne.symm L.root_cnt)]; exact hs.cnt0
  · exact hs.writes.wrP (Or.inr rfl) _

theorem St.rdRoot (hs : L.St rh0 m H) : rdP m rh0.o t.root = some (encPtr H.root) := hs.root

theorem St.rdCnt (hs : L.St rh0 m H) :
    ∃ c : UInt32, rdP m rh0.o t.cnt = some (.u32 c) ∧ c.toNat = H.cnt := hs.cntRd

/-- The model heap a memory holds on the rows `S`. -/
def heapOf (t : Tr) (m : Mem) (S : List Path) (r : Ptr) (c : Nat) : Heap Path :=
  ⟨fun a => if a ∈ S then node t m a else none, r, c⟩

/-- A simulation starts from any memory whose owner holds an encoded root
and a count, with the owner and the rows separated. -/
theorem St.init (L : Lens t) {o : Path} {S : List Path} {m : Mem} {r : Ptr} {c : UInt32}
    (hsep : ∀ a b, (a = o ∨ a ∈ S) → (b = o ∨ b ∈ S) → Sep a b)
    (hr : rdP m o t.root = some (encPtr r)) (hc : rdP m o t.cnt = some (.u32 c)) :
    L.St ⟨o, S, m⟩ m (heapOf t m S r c.toNat) :=
  ⟨fun a ha => by simp [heapOf, ha], fun a ha => by simp [heapOf, ha], hsep, hr, ⟨c, hc, rfl⟩, rfl,
    PWrites.refl _ m⟩

end Lens

/-! ## Symbolic execution steps against the lens -/

section steps
variable {t : Tr} {L : Lens t} {c : Cl} {Q : CSubset.Store → Outcome → Prop} {as : List Stmt}
  {rh0 : Base} {m : Mem} {loc : Env} {H : Heap Path}

theorem ev_rv {x : Ident} {v : Value} (hx : loc.get? x = some v) :
    evalExpr (m.toStore loc) (rv x) = .ok v := ev_var hx

theorem ev_isNull {x : Ident} {p : Ptr} (hx : loc.get? x = some (encPtr p)) :
    evalExpr (m.toStore loc) (t.isNull x) = .ok (.bool (decide (p = none))) := by
  show evalExpr _ (.bin .eq (.rd (.var x)) (.null _)) = _
  rw [ev_eq_null_ptr hx]
  cases p <;> rfl

theorem ev_notNull {x : Ident} {p : Ptr} (hx : loc.get? x = some (encPtr p)) :
    evalExpr (m.toStore loc) (t.notNull x) = .ok (.bool (decide (p ≠ none))) := by
  show evalExpr _ (.bin .ne (.rd (.var x)) (.null _)) = _
  rw [ev_ne_null_ptr hx]
  cases p <;> rfl

theorem ev_peq {x y : Ident} {p q : Ptr} (hx : loc.get? x = some (encPtr p))
    (hy : loc.get? y = some (encPtr q)) :
    evalExpr (m.toStore loc) (eq (rv x) (rv y)) = .ok (.bool (decide (p = q))) := by
  show evalExpr _ (.bin .eq (.rd (.var x)) (.rd (.var y))) = _
  rw [ev_bin (by decide) (by decide) (ev_var hx) (ev_var hy), bin_eq_encPtr]

theorem ev_red (hs : L.St rh0 m H) {x : Ident} {p : Ptr} {b : Bool}
    (hx : loc.get? x = some (encPtr p)) (h : H.rdRed p = some b) :
    evalExpr (m.toStore loc) (.rd (.fld (.deref x) t.red)) = .ok (.bool b) := by
  obtain ⟨a, rfl, hr⟩ := hs.rdRed h
  exact ev_pq hx hr

theorem ev_key (hs : L.St rh0 m H) {x : Ident} {p : Ptr} {k : Nat}
    (hx : loc.get? x = some (encPtr p)) (h : H.rdKey p = some k) :
    ∃ v, evalExpr (m.toStore loc) (.rd (.fld (.deref x) t.key)) = .ok v ∧
      decKey t.kt (some v) = some k := by
  obtain ⟨a, v, rfl, hr, hk⟩ := hs.rdKey h
  exact ⟨v, ev_pq hx hr, hk⟩

theorem ev_root (hs : L.St rh0 m H)
    (hd : loc.get? DB = some (.ptr rh0.o) := by db_rfl) :
    evalExpr (m.toStore loc) (.rd t.tRoot) = .ok (encPtr H.root) := by
  exact ev_pq hd hs.rdRoot

/-- `cnt + 1` in `u32`, exact below the wrap. -/
theorem ev_bound (hs : L.St rh0 m H) (hc : H.cnt + 1 < 2 ^ 32)
    (hd : loc.get? DB = some (.ptr rh0.o) := by db_rfl) :
    ∃ c : UInt32, evalExpr (m.toStore loc) (.bin .add (.rd t.tCnt) (u32l 1)) = .ok (.u32 c) ∧
      c.toNat = H.cnt + 1 := by
  obtain ⟨c, hrd, hct⟩ := hs.rdCnt
  refine ⟨c + 1, ?_, ?_⟩
  · exact ev_bin_ok (by decide) (by decide) (ev_pq hd hrd) (ev_lit_u32 _) rfl
  · rw [u32_add_toNat (by simp; omega)]; simp [hct]


/-- `x = y->f;` for a link `f`. -/
theorem s_ld (f : Fld) (hs : L.St rh0 m H) {x y : Ident} {p w : Ptr}
    (hy : loc.get? y = some (encPtr p)) (hx : (loc.get? x).isSome) (h : H.rd p f = some w)
    (k : Ex prog c as (m.toStore (loc.set x (encPtr w))) Q) :
    Ex prog c (.assign (.var x) (.rd (.fld (.deref y) (fname t f))) :: as) (m.toStore loc) Q := by
  obtain ⟨a, rfl, hrd⟩ := hs.rd h
  exact s_var hx (ev_pq hy hrd) k

/-- `x = y->red;` -/
theorem s_ldRed (hs : L.St rh0 m H) {x y : Ident} {p : Ptr} {b : Bool}
    (hy : loc.get? y = some (encPtr p)) (hx : (loc.get? x).isSome) (h : H.rdRed p = some b)
    (k : Ex prog c as (m.toStore (loc.set x (.bool b))) Q) :
    Ex prog c (.assign (.var x) (.rd (.fld (.deref y) t.red)) :: as) (m.toStore loc) Q :=
  s_var hx (ev_red hs hy h) k

/-- `y->f = e;` for a link `f`. -/
theorem s_wr (f : Fld) (hs : L.St rh0 m H) {y : Ident} {p v : Ptr} {e : Expr} {H' : Heap Path}
    (hy : loc.get? y = some (encPtr p)) (he : evalExpr (m.toStore loc) e = .ok (encPtr v))
    (h : H.wr p f v = some H') (k : ∀ m', L.St rh0 m' H' → Ex prog c as (m'.toStore loc) Q) :
    Ex prog c (.assign (.fld (.deref y) (fname t f)) e :: as) (m.toStore loc) Q := by
  obtain ⟨a, rfl, ⟨w0, hw0⟩, hs'⟩ := hs.wr h
  exact ex_cons (x_set_pq hy hw0 he) (k _ hs')

/-- `y->red = e;` -/
theorem s_wrRed (hs : L.St rh0 m H) {y : Ident} {p : Ptr} {b : Bool} {e : Expr} {H' : Heap Path}
    (hy : loc.get? y = some (encPtr p)) (he : evalExpr (m.toStore loc) e = .ok (.bool b))
    (h : H.wrRed p b = some H') (k : ∀ m', L.St rh0 m' H' → Ex prog c as (m'.toStore loc) Q) :
    Ex prog c (.assign (.fld (.deref y) t.red) e :: as) (m.toStore loc) Q := by
  obtain ⟨a, rfl, ⟨w0, hw0⟩, hs'⟩ := hs.wrRed h
  exact ex_cons (x_set_pq hy hw0 he) (k _ hs')

/-- `root = e;` -/
theorem s_setRoot (hs : L.St rh0 m H) {e : Expr} {v : Ptr}
    (he : evalExpr (m.toStore loc) e = .ok (encPtr v))
    (k : ∀ m', L.St rh0 m' (H.setRoot v) → Ex prog c as (m'.toStore loc) Q)
    (hd : loc.get? DB = some (.ptr rh0.o) := by db_rfl) :
    Ex prog c (.assign t.tRoot e :: as) (m.toStore loc) Q := by
  obtain ⟨⟨w0, hw0⟩, hs'⟩ := hs.setRoot v
  exact ex_cons (x_set_pq hd hw0 he) (k _ hs')

/-- A join point that keeps the frame: the statement only writes memory. -/
theorem ex_joinSt {a : Stmt} {Hj : Heap Path}
    (h : Ex prog c [a] (m.toStore loc) (fun σ' o => o = .normal ∧ σ'.loc = loc ∧ L.St rh0 σ'.toMem Hj))
    (k : ∀ m', L.St rh0 m' Hj → Ex prog c as (m'.toStore loc) Q) : Ex prog c (a :: as) (m.toStore loc) Q :=
  ex_join (P := fun m' loc' => loc' = loc ∧ L.St rh0 m' Hj)
    (by obtain ⟨σ', o, h1, h2, h3, h4⟩ := h; exact ⟨σ', o, h1, h2, h3, h4⟩)
    (fun m' loc' ⟨hl, hs⟩ => hl ▸ k m' hs)

/-- `b = false; if (x != NULL) b = x->red;` (`Rbtree.redOf`, also written
out in `ins_fix`). -/
theorem s_redOf (hs : L.St rh0 m H) {b x : Ident} {p : Ptr} {β : Bool} {τ : Ty} (hne : x ≠ b)
    (hx : loc.get? x = some (encPtr p)) (hb : (loc.get? b).isSome) (h : H.redOf p = some β)
    (k : Ex prog c as (m.toStore (loc.set b (.bool β))) Q) :
    Ex prog c (.assign (.var b) (.lit (.bool false)) ::
      Stmt.when (.bin .ne (.rd (.var x)) (.null τ))
        (Stmt.block [.assign (.var b) (.rd (.fld (.deref x) t.red))]) :: as) (m.toStore loc) Q := by
  refine s_var hb (ev_lit_bool false) ?_
  have hx' : (loc.set b (.bool false)).get? x = some (encPtr p) := by
    rw [Env.get?_set_ne _ hne, hx]
  refine ex_when (ev_ne_null_ptr hx' τ) ?_
  cases p with
  | none =>
    simp only [Rbtree.Tree.Heap.redOf, if_true] at h
    cases h
    simpa using k
  | some a =>
    simp only [Rbtree.Tree.Heap.redOf, reduceCtorEq, if_false] at h
    simp only [Option.isSome_some, if_true, List.cons_append, List.nil_append]
    refine s_ldRed hs hx' (get?_set_isSome hb) h ?_
    rwa [Env.set_set]

end steps

/-! ## Conditionals on pointers and booleans -/

section conds
variable {c : Cl} {Q : CSubset.Store → Outcome → Prop} {as : List Stmt} {m : Mem} {loc : Env}

theorem ex_ifNull {x : Ident} {p : Ptr} {τ : Ty} {ss₁ ss₂ : List Stmt}
    (hx : loc.get? x = some (encPtr p))
    (hn : p = none → Ex prog c (ss₁ ++ as) (m.toStore loc) Q)
    (hs : ∀ a, p = some a → Ex prog c (ss₂ ++ as) (m.toStore loc) Q) :
    Ex prog c (.cond (.bin .eq (.rd (.var x)) (.null τ)) (Stmt.block ss₁) (Stmt.block ss₂) :: as)
      (m.toStore loc) Q := by
  refine ex_if (ev_eq_null_ptr hx τ) ?_
  cases p with
  | none => exact hn rfl
  | some a => exact hs a rfl

theorem ex_ifSome {x : Ident} {p : Ptr} {τ : Ty} {ss₁ ss₂ : List Stmt}
    (hx : loc.get? x = some (encPtr p))
    (hs : ∀ a, p = some a → Ex prog c (ss₁ ++ as) (m.toStore loc) Q)
    (hn : p = none → Ex prog c (ss₂ ++ as) (m.toStore loc) Q) :
    Ex prog c (.cond (.bin .ne (.rd (.var x)) (.null τ)) (Stmt.block ss₁) (Stmt.block ss₂) :: as)
      (m.toStore loc) Q := by
  refine ex_if (ev_ne_null_ptr hx τ) ?_
  cases p with
  | none => exact hn rfl
  | some a => exact hs a rfl

theorem ex_whenNull {x : Ident} {p : Ptr} {τ : Ty} {ss : List Stmt}
    (hx : loc.get? x = some (encPtr p))
    (hn : p = none → Ex prog c (ss ++ as) (m.toStore loc) Q)
    (hs : ∀ a, p = some a → Ex prog c as (m.toStore loc) Q) :
    Ex prog c (Stmt.when (.bin .eq (.rd (.var x)) (.null τ)) (Stmt.block ss) :: as) (m.toStore loc) Q := by
  refine ex_when (ev_eq_null_ptr hx τ) ?_
  cases p with
  | none => exact hn rfl
  | some a => exact hs a rfl

theorem ex_whenSome {x : Ident} {p : Ptr} {τ : Ty} {ss : List Stmt}
    (hx : loc.get? x = some (encPtr p))
    (hs : ∀ a, p = some a → Ex prog c (ss ++ as) (m.toStore loc) Q)
    (hn : p = none → Ex prog c as (m.toStore loc) Q) :
    Ex prog c (Stmt.when (.bin .ne (.rd (.var x)) (.null τ)) (Stmt.block ss) :: as) (m.toStore loc) Q := by
  refine ex_when (ev_ne_null_ptr hx τ) ?_
  cases p with
  | none => exact hn rfl
  | some a => exact hs a rfl

theorem ex_ifEq {x y : Ident} {p q : Ptr} {ss₁ ss₂ : List Stmt}
    (hx : loc.get? x = some (encPtr p)) (hy : loc.get? y = some (encPtr q))
    (ht : p = q → Ex prog c (ss₁ ++ as) (m.toStore loc) Q)
    (hf : p ≠ q → Ex prog c (ss₂ ++ as) (m.toStore loc) Q) :
    Ex prog c (.cond (.bin .eq (.rd (.var x)) (.rd (.var y))) (Stmt.block ss₁) (Stmt.block ss₂) :: as)
      (m.toStore loc) Q := by
  refine ex_if (ev_bin (by decide) (by decide) (ev_var hx) (ev_var hy) |>.trans (bin_eq_encPtr p q)) ?_
  by_cases h : p = q
  · simp only [h, decide_true, if_true]; exact ht h
  · simp only [h, decide_false, Bool.false_eq_true, if_false]; exact hf h



end conds

/-- Unfold a data-layer function body to raw statements. -/
macro "unfold_body" : tactic =>
  `(tactic| simp only [Tr.rotFn, Tr.insFixFn, Tr.placeFn, Tr.transplantFn, Tr.minFn, Tr.delFixFn,
    Tr.removeFn, Tr.lbFn, Rbtree.rotDef, Rbtree.insFixDef, Rbtree.placeDef, Rbtree.transplantDef,
    Rbtree.minDef, Rbtree.delFixDef, Rbtree.treeRemoveDef, Rbtree.lowerBoundDef, Rbtree.fnI,
    Rbtree.ld, Rbtree.pa, Rbtree.isN, Rbtree.notN, Rbtree.redOf, set, lv, rv, rf, fx, when, ifte, blk,
    eq, ne, lt, add, sub, land, lnot, bl, u32l, call, callTo, ret, retv, isNull, notNull, nul, FieldCtx.pf,
    FieldCtx.rpf, FieldCtx.enul, kid_fname, List.cons_append, List.nil_append, List.append_assoc])

/-! ## Rotations and transplant -/

section relink
variable {t : Tr} {L : Lens t} {c : Cl} {Q : CSubset.Store → Outcome → Prop} {as : List Stmt}
  {rh0 : Base} {m : Mem} {loc : Env} {H : Heap Path}

/-- The parent-slot update shared by `rot` and `transplant` (`relinkF`). -/
theorem s_relink (hs : L.St rh0 m H) {p u v : Ident} {pp uu vv : Ptr} {τ : Ty} {H' : Heap Path}
    (hp : loc.get? p = some (encPtr pp)) (hu : loc.get? u = some (encPtr uu))
    (hv : loc.get? v = some (encPtr vv)) (hpl : (loc.get? "pl").isSome)
    (hpp : p ≠ "pl") (hpu : u ≠ "pl") (hpv : v ≠ "pl")
    (h : Rbtree.Tree.relinkF H pp uu vv = some H')
    (k : ∀ m' loc', L.St rh0 m' H' → (∀ y, y ≠ "pl" → loc'.get? y = loc.get? y) →
      Ex prog c as (m'.toStore loc') Q)
    (hdb : loc.get? DB = some (.ptr rh0.o) := by db_rfl) :
    Ex prog c (.cond (.bin .eq (.rd (.var p)) (.null τ))
      (Stmt.block [.assign t.tRoot (.rd (.var v))])
      (Stmt.block [.assign (.var "pl") (.rd (.fld (.deref p) t.left)),
        .cond (.bin .eq (.rd (.var "pl")) (.rd (.var u)))
          (Stmt.block [.assign (.fld (.deref p) t.left) (.rd (.var v))])
          (Stmt.block [.assign (.fld (.deref p) t.right) (.rd (.var v))])]) :: as)
      (m.toStore loc) Q := by
  refine ex_ifNull hp (fun hn => ?_) (fun a ha => ?_)
  · subst hn
    simp only [Rbtree.Tree.relinkF, if_true, pure, Option.some.injEq] at h
    subst h
    exact s_setRoot hs (ev_var hv) (fun m1 hs1 => k m1 loc hs1 (fun _ _ => rfl)) hdb
  · subst ha
    simp only [Rbtree.Tree.relinkF, reduceCtorEq, if_false] at h
    obtain ⟨pl, hpl', h⟩ := bind_some h
    refine s_ld (f := .left) hs hp hpl hpl' ?_
    have hag : ∀ y, y ≠ "pl" → (loc.set "pl" (encPtr pl)).get? y = loc.get? y :=
      fun y hy => Env.get?_set_ne _ hy _
    have hpl2 : (loc.set "pl" (encPtr pl)).get? "pl" = some (encPtr pl) := by
      rw [Env.get?_set_self]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hpl
      rw [hw]; rfl
    refine ex_ifEq hpl2 (by rw [hag u hpu, hu]) (fun he => ?_) (fun he => ?_)
    · rw [if_pos he] at h
      exact s_wr (f := .left) hs (by rw [hag p hpp, hp]) (ev_var (by rw [hag v hpv, hv])) h
        fun m1 hs1 => k m1 _ hs1 hag
    · rw [if_neg he] at h
      exact s_wr (f := .right) hs (by rw [hag p hpp, hp]) (ev_var (by rw [hag v hpv, hv])) h
        fun m1 hs1 => k m1 _ hs1 hag

end relink

/-- The functions of tree `t` resolve to their definitions in the data
layer (`ws`: whether `place` returns the successor). -/
def TreeNamesOk (prog : Program) (t : Tr) : Prop :=
  ∀ fd ∈ t.funs, lookupFun prog fd.name = .ok fd

section funs
variable {t : Tr} (L : Lens t) (hok : TreeNamesOk prog t)
  {rh0 : Base} {m : Mem} {H H' : Heap Path}

include hok in
theorem lk_rot (d : Bool) : lookupFun prog (t.rot d) = .ok (t.rotFn d) :=
  hok (t.rotFn d) (by cases d <;> simp [Tr.funs])

include hok in
theorem lk_insFix : lookupFun prog (t.c.fn "InsertFixup") = .ok t.insFixFn :=
  hok t.insFixFn (by simp [Tr.funs])

include hok in
theorem lk_place : lookupFun prog (t.c.fn "Place") = .ok t.placeFn :=
  hok t.placeFn (by simp [Tr.funs])

include hok in
theorem lk_transplant : lookupFun prog (t.c.fn "Transplant") = .ok t.transplantFn :=
  hok t.transplantFn (by simp [Tr.funs])

include hok in
theorem lk_min : lookupFun prog (t.c.fn "FirstImpl") = .ok t.minFn :=
  hok t.minFn (by simp [Tr.funs])

include hok in
theorem lk_delFix : lookupFun prog (t.c.fn "RemoveFixup") = .ok t.delFixFn :=
  hok t.delFixFn (by simp [Tr.funs])

include hok in
theorem lk_remove : lookupFun prog (t.c.fn "TreeRemove") = .ok t.removeFn :=
  hok t.removeFn (by simp [Tr.funs])

include hok in
theorem lk_lb : lookupFun prog (t.c.fn "LowerBound") = .ok t.lbFn :=
  hok t.lbFn (by simp [Tr.funs])

/-- **`rot_left`/`rot_right`.** -/
theorem rot_sim (d : Bool) (hlk : lookupFun prog (t.rot d) = .ok (t.rotFn d)) {x : Ptr}
    (hs : L.St rh0 m H) (h : Rbtree.Tree.rotF d H x = some H') (dd : Nat) :
    ∃ m', callAt prog dd m (t.rot d) [encPtr (some rh0.o), encPtr x] = .ok (m', none) ∧ L.St rh0 m' H' := by
  refine callAt_none (fr := [(DB, encPtr (some rh0.o)), ("x", encPtr x), ("y", .null), ("b", .null), ("p", .null), ("pl", .null)])
    hlk (by rfl) rfl ?_
  unfold_body
  rw [Rbtree.Tree.rotF] at h
  obtain ⟨y, hy, h⟩ := bind_some h
  refine s_ld (kid !d) hs (by rfl) (by rfl) hy ?_
  obtain ⟨b, hb, h⟩ := bind_some h
  refine s_ld (kid d) hs (by rfl) (by rfl) hb ?_
  obtain ⟨H1, h1, h⟩ := bind_some h
  refine s_wr (kid !d) hs (by rfl) (ev_var (by rfl)) h1 fun m1 hs1 => ?_
  simp only at h
  obtain ⟨H2, h2, h⟩ := ite_bind_some h
  refine ex_joinSt (L := L) (rh0 := rh0) (Hj := H2) ?_ (fun m2 hs2 => ?_)
  · refine ex_whenSome (by rfl) (fun a ha => ?_) (fun hn => ?_)
    · subst ha
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, if_true] at h2
      exact s_wr (f := .parent) hs1 (by rfl) (ev_var (by rfl)) h2 fun m' hs' => ex_nil ⟨rfl, rfl, hs'⟩
    · subst hn
      simp only [ne_eq, not_true_eq_false, if_false, pure, Option.some.injEq] at h2
      subst h2
      exact ex_nil ⟨rfl, rfl, hs1⟩
  obtain ⟨p, hp, h⟩ := bind_some h
  refine s_ld (f := .parent) hs2 (by rfl) (by rfl) hp ?_
  obtain ⟨H3, h3, h⟩ := bind_some h
  refine s_wr (f := .parent) hs2 (by rfl) (ev_var (by rfl)) h3 fun m3 hs3 => ?_
  obtain ⟨H4, h4, h⟩ := bind_some h
  refine s_relink hs3 (by rfl) (by rfl) (by rfl) (by rfl) (by decide) (by decide) (by decide) h4
    fun m4 loc4 hs4 hag => ?_
  obtain ⟨H5, h5, h⟩ := bind_some h
  refine s_wr (kid d) hs4 (by rw [hag _ (by decide)]; rfl) (ev_var (by rw [hag _ (by decide)]; rfl))
    h5 fun m5 hs5 => ?_
  refine s_wr (f := .parent) hs5 (by rw [hag _ (by decide)]; rfl)
    (ev_var (by rw [hag _ (by decide)]; rfl)) h fun m6 hs6 => ?_
  exact ex_nil ⟨rfl, hs6⟩

end funs

section bound
variable {t : Tr} {L : Lens t} {c : Cl} {Q : CSubset.Store → Outcome → Prop} {as : List Stmt}
  {rh0 : Base} {m : Mem} {loc : Env} {H : Heap Path}

/-- `bound = cnt + 1;` (`Rbtree.setBound`). -/
theorem s_setBound (hs : L.St rh0 m H) (hc : H.cnt + 1 < 2 ^ 32) (hb : (loc.get? "bound").isSome)
    (k : ∀ n : UInt32, n.toNat = H.cnt + 1 → Ex prog c as (m.toStore (loc.set "bound" (.u32 n))) Q)
    (hd : loc.get? DB = some (.ptr rh0.o) := by db_rfl) :
    Ex prog c (t.setBound :: as) (m.toStore loc) Q := by
  obtain ⟨n, he, hn⟩ := ev_bound (loc := loc) hs hc hd
  exact s_var hb he (k n hn)

theorem u64_beq (a b : UInt64) : (a == b) = decide (a.toNat = b.toNat) := by
  by_cases h : a = b
  · subst h; simp
  · have : a.toNat ≠ b.toNat := fun e => h (UInt64.toNat_inj.mp e)
    simp [h, this]

theorem u64_lt (a b : UInt64) : decide (a < b) = decide (a.toNat < b.toNat) := by
  simp [UInt64.lt_iff_toNat_lt]

end bound

section funs2
variable {t : Tr} (L : Lens t) {rh0 : Base} {m : Mem} {H H' : Heap Path}

/-- **`transplant`.** -/
theorem transplant_sim (hlk : lookupFun prog (t.c.fn "Transplant") = .ok t.transplantFn)
    {u v : Ptr} (hs : L.St rh0 m H) (h : Rbtree.Tree.transplantF H u v = some H') (dd : Nat) :
    ∃ m', callAt prog dd m (t.c.fn "Transplant") [encPtr (some rh0.o), encPtr u, encPtr v] = .ok (m', none) ∧
      L.St rh0 m' H' := by
  refine callAt_none (fr := [(DB, encPtr (some rh0.o)), ("u", encPtr u), ("v", encPtr v), ("p", .null), ("pl", .null)])
    hlk (by rfl) rfl ?_
  unfold_body
  rw [Rbtree.Tree.transplantF] at h
  obtain ⟨p, hp, h⟩ := bind_some h
  refine s_ld (f := .parent) hs (by rfl) (by rfl) hp ?_
  obtain ⟨H1, h1, h⟩ := bind_some h
  refine s_relink hs (by rfl) (by rfl) (by rfl) (by rfl) (by decide) (by decide) (by decide) h1
    fun m1 loc1 hs1 hag => ?_
  refine ex_whenSome (by rw [hag _ (by decide)]; rfl) (fun a ha => ?_) (fun hn => ?_)
  · subst ha
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, if_true] at h
    exact s_wr (f := .parent) hs1 (by rw [hag _ (by decide)]; rfl)
      (ev_var (by rw [hag _ (by decide)]; rfl)) h fun m2 hs2 => ex_nil ⟨rfl, hs2⟩
  · subst hn
    simp only [ne_eq, not_true_eq_false, if_false, pure, Option.some.injEq] at h
    subst h
    exact ex_nil ⟨rfl, hs1⟩

/-- `min`'s frame. -/
def frMin (db x cur nx bd i : Value) : Env :=
  [(DB, db), ("x", x), ("cur", cur), ("nx", nx), ("bound", bd), ("i", i)]

/-- **`min`.** It reads only: the memory is unchanged. -/
theorem min_sim (hlk : lookupFun prog (t.c.fn "FirstImpl") = .ok t.minFn) {x r : Ptr}
    (hs : L.St rh0 m H) (hc : H.cnt + 1 < 2 ^ 32) (h : Rbtree.Tree.minF H x = some r) (dd : Nat) :
    callAt prog dd m (t.c.fn "FirstImpl") [encPtr (some rh0.o), encPtr x] = .ok (m, some (encPtr r)) := by
  refine callAt_val (fr := frMin (encPtr (some rh0.o)) (encPtr x) .null .null (.u32 0) (.u32 0)) hlk (by rfl) rfl ?_
  unfold_body
  refine s_var (by rfl) (ev_var (by rfl)) ?_
  refine s_setBound hs hc (by rfl) fun n hn => ?_
  rw [Rbtree.Tree.minF, ← hn] at h
  refine ex_forN_sim (Rbtree.Tree.minBody H) (fun cur => some cur)
    (fun cur σ => ∃ nx bd i, σ = m.toStore (frMin (encPtr (some rh0.o)) (encPtr x) (encPtr cur) nx bd i))
    (fun r σ v => σ.toMem = m ∧ v = some (encPtr r))
    (evalIndex_var (by rfl)) (fun _ _ w ⟨nx, bd, _, e⟩ => ⟨nx, bd, w, by subst e; rfl⟩) ?_
    ⟨.null, .u32 n, .u32 0, rfl⟩ h (fun σ' v ⟨e1, e2⟩ => ⟨e1, e2⟩) ?_
  · rintro cur _ cr ⟨nx0, bd, i, rfl⟩ hm
    rw [Rbtree.Tree.minBody] at hm
    obtain ⟨nx, hnx, hm⟩ := bind_some hm
    refine s_ld (f := .left) hs (by rfl) (by rfl) hnx ?_
    refine ex_whenNull (by rfl) (fun hn => ?_) (fun a ha => ?_)
    · subst hn
      simp only [if_true, pure, Option.some.injEq] at hm
      subst hm
      exact ex_ret (x_ret_some (ev_var (by rfl))) ⟨_, rfl, rfl, rfl⟩
    · subst ha
      simp only [reduceCtorEq, if_false, pure, Option.some.injEq] at hm
      subst hm
      exact s_var (by rfl) (ev_var (by rfl)) (ex_nil ⟨rfl, _, _, _, rfl⟩)
  · rintro cur _ hf ⟨nx, bd, i, rfl⟩
    simp only [Option.some.injEq] at hf
    subst hf
    exact ex_ret (x_ret_some (ev_var (by rfl))) ⟨rfl, rfl⟩

/-- `LowerBound`'s frame. -/
def frLb (db k cur side bd i : Value) : Env :=
  [(DB, db), ("k", k), ("cur", cur), ("side", side), ("bound", bd), ("i", i)]

/-- **`LowerBound`.** It reads only: the memory is unchanged. `kv` is the
key argument, a value of the field's key type; `nx` is the threaded `next`
link of every node in `H`. -/
theorem lb_sim (hlk : lookupFun prog (t.c.fn "LowerBound") = .ok t.lbFn) {kv : Value} {k : Nat}
    {res : Option (Path × Bool)} {nx : Path → Ptr} (hk : decKey t.kt (some kv) = some k)
    (hs : L.St rh0 m H) (hc : H.cnt + 1 < 2 ^ 32)
    (hnx : ∀ a, (H.nodes a).isSome → rdP m a (Rbtree.N t.c) = some (encPtr (nx a)))
    (h : Rbtree.Tree.lbLeafF H k = some res) (dd : Nat) :
    callAt prog dd m (t.c.fn "LowerBound") [encPtr (some rh0.o), kv] =
      .ok (m, some (encPtr (match res with
        | none => none
        | some (a, true) => nx a
        | some (a, false) => some a))) := by
  refine callAt_val (fr := frLb (encPtr (some rh0.o)) kv .null .null (.u32 0) (.u32 0)) hlk (by rfl) rfl ?_
  unfold_body
  refine s_var (by rfl) (ev_root hs) ?_
  refine ex_whenNull (by rfl) (fun hrt => ?_) (fun rt hrt => ?_)
  · simp only [Rbtree.Tree.lbLeafF, hrt, pure, Option.some.injEq] at h
    subst h
    exact ex_ret (x_ret_some (ev_null _)) ⟨rfl, rfl⟩
  · simp only [Rbtree.Tree.lbLeafF, hrt] at h
    cases hlp : loopN (Rbtree.Tree.lbLeafBody H k) (fun cur => some (cur, false)) (H.cnt + 1) rt with
    | none => rw [hlp] at h; cases h
    | some ab =>
      rw [hlp] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
      refine s_setBound hs hc (by rfl) fun n hn => ?_
      rw [← hn] at hlp
      refine ex_forN_sim (Rbtree.Tree.lbLeafBody H k) (fun cur => some (cur, false))
        (fun cur σ => ∃ side bd i, σ = m.toStore (frLb (encPtr (some rh0.o)) kv (encPtr (some cur)) side bd i))
        (fun p σ v => σ.toMem = m ∧ v = some (encPtr (if p.2 then nx p.1 else some p.1)))
        (evalIndex_var (by rfl)) (fun _ _ w ⟨side, bd, _, e⟩ => ⟨side, bd, w, by subst e; rfl⟩) ?_
        ⟨.null, .u32 n, .u32 0, by rw [hrt]; rfl⟩ hlp (fun σ' v ⟨e1, e2⟩ => by cases ab with | mk a b => cases b <;> exact ⟨e1, e2⟩) ?_
      · rintro a _ cr ⟨side, bd, i, rfl⟩ hm
        rw [Rbtree.Tree.lbLeafBody] at hm
        obtain ⟨kc, hkc, hm⟩ := bind_some hm
        have han : (H.nodes a).isSome := by
          unfold Rbtree.Tree.Heap.rdKey at hkc
          cases hna : H.nodes a with
          | none => simp [hna] at hkc
          | some _ => rfl
        obtain ⟨kcv, hk1, hk2⟩ := ev_key (loc := frLb (encPtr (some rh0.o)) kv (encPtr (some a)) side bd i)
          hs (x := "cur") (by rfl) hkc
        have hltE : evalExpr (m.toStore (frLb (encPtr (some rh0.o)) kv (encPtr (some a)) side bd i))
            (.bin .lt (.rd (.fld (.deref "cur") t.key)) (.rd (.var "k"))) = .ok (.bool (decide (kc < k))) :=
          ev_bin_ok (by decide) (by decide) hk1 (ev_var (by rfl)) (key_lt hk2 hk)
        by_cases hlt : kc < k
        · rw [if_pos hlt] at hm
          obtain ⟨ch, hch, hm⟩ := bind_some hm
          obtain ⟨_, hae, hrd⟩ := hs.rd hch
          injection hae with hae; subst hae
          have hcondE : evalExpr (m.toStore (frLb (encPtr (some rh0.o)) kv (encPtr (some a)) side bd i))
              (.cond (.bin .lt (.rd (.fld (.deref "cur") t.key)) (.rd (.var "k")))
                (.rd (.fld (.deref "cur") t.right)) (.rd (.fld (.deref "cur") t.left))) = .ok (encPtr ch) := by
            rw [evalExpr, hltE]; simp only [hlt, decide_true, bind, Except.bind]
            exact ev_pq (by rfl) hrd
          refine s_var (by rfl) hcondE ?_
          refine ex_whenNull (by rfl) (fun hcn => ?_) (fun c' hcs => ?_)
          · subst hcn
            simp only [pure, Option.some.injEq] at hm; subst hm
            have hltE' : evalExpr (m.toStore (frLb (encPtr (some rh0.o)) kv (encPtr (some a)) .null bd i))
                (.bin .lt (.rd (.fld (.deref "cur") t.key)) (.rd (.var "k"))) = .ok (.bool true) := by
              have ⟨_, hk1', hk2'⟩ := ev_key (loc := frLb (encPtr (some rh0.o)) kv (encPtr (some a)) .null bd i)
                hs (x := "cur") (by rfl) hkc
              simpa [hlt] using ev_bin_ok (by decide) (by decide) hk1' (ev_var (by rfl)) (key_lt hk2' hk)
            refine ex_ifB hltE' (fun _ => ?_) (fun h => by cases h)
            refine s_var (by rfl) (ev_pq (by rfl) (hnx a han)) ?_
            exact ex_ret (x_ret_some (ev_var (by rfl))) ⟨_, rfl, rfl, rfl⟩
          · subst hcs
            simp only [pure, Option.some.injEq] at hm; subst hm
            exact s_var (by rfl) (ev_var (by rfl)) (ex_nil ⟨rfl, _, _, _, rfl⟩)
        · rw [if_neg hlt] at hm
          obtain ⟨ch, hch, hm⟩ := bind_some hm
          obtain ⟨_, hae, hrd⟩ := hs.rd hch
          injection hae with hae; subst hae
          have hcondE : evalExpr (m.toStore (frLb (encPtr (some rh0.o)) kv (encPtr (some a)) side bd i))
              (.cond (.bin .lt (.rd (.fld (.deref "cur") t.key)) (.rd (.var "k")))
                (.rd (.fld (.deref "cur") t.right)) (.rd (.fld (.deref "cur") t.left))) = .ok (encPtr ch) := by
            rw [evalExpr, hltE]; simp only [hlt, decide_false, bind, Except.bind]
            exact ev_pq (by rfl) hrd
          refine s_var (by rfl) hcondE ?_
          refine ex_whenNull (by rfl) (fun hcn => ?_) (fun c' hcs => ?_)
          · subst hcn
            simp only [pure, Option.some.injEq] at hm; subst hm
            have hltE' : evalExpr (m.toStore (frLb (encPtr (some rh0.o)) kv (encPtr (some a)) .null bd i))
                (.bin .lt (.rd (.fld (.deref "cur") t.key)) (.rd (.var "k"))) = .ok (.bool false) := by
              have ⟨_, hk1', hk2'⟩ := ev_key (loc := frLb (encPtr (some rh0.o)) kv (encPtr (some a)) .null bd i)
                hs (x := "cur") (by rfl) hkc
              simpa [hlt] using ev_bin_ok (by decide) (by decide) hk1' (ev_var (by rfl)) (key_lt hk2' hk)
            refine ex_ifB hltE' (fun h => by cases h) (fun _ => ?_)
            exact ex_ret (x_ret_some (ev_var (by rfl))) ⟨_, rfl, rfl, rfl⟩
          · subst hcs
            simp only [pure, Option.some.injEq] at hm; subst hm
            exact s_var (by rfl) (ev_var (by rfl)) (ex_nil ⟨rfl, _, _, _, rfl⟩)
      · rintro a _ hf ⟨side, bd, i, rfl⟩
        simp only [Option.some.injEq] at hf; subst hf
        exact ex_ret (x_ret_some (ev_var (by rfl))) ⟨rfl, rfl⟩

end funs2

section place
variable {t : Tr} (L : Lens t) {rh0 : Base} {m : Mem} {H H' : Heap Path}

/-- `place`'s frame (`nb`: `succ` or `pred`). -/
def frPlace (ws : Bool) (db x cur nx nb bd i : Value) : Env :=
  [(DB, db), ("x", x), ("cur", cur), ("nx", nx), (if ws then "succ" else "pred", nb), ("bound", bd), ("i", i)]

/-- `place`'s descent: the loop and the return after it, for either
neighbour. -/
theorem place_loop (ws : Bool) {x : Ptr} {nb : Ptr} {H4 : Heap Path} {m4 : Mem} {cur : Ptr}
    (hs4 : L.St rh0 m4 H4) (n : UInt32) (hn : n.toNat = H4.cnt + 1) (dd : Nat)
    (h : loopN (Rbtree.Tree.placeBody ws x) (fun s => some (s.1, s.2.2)) n.toNat (H4, cur, none) = some (H', nb)) :
    Ex prog (cl prog dd)
      [.forN "i" (.var "bound") (Stmt.block
        [.cond (.bin .lt (.rd (.fld (.deref "x") t.key)) (.rd (.fld (.deref "cur") t.key)))
          (Stmt.block ((if ws then [.assign (.var "succ") (.rd (.var "cur"))] else []) ++
            [.assign (.var "nx") (.rd (.fld (.deref "cur") t.left)),
             Stmt.when (.bin .eq (.rd (.var "nx")) (.null (.strct t.st)))
              (Stmt.block [.assign (.fld (.deref "cur") t.left) (.rd (.var "x")),
                .assign (.fld (.deref "x") t.parent) (.rd (.var "cur")),
                .ret (some (.rd (.var (if ws then "succ" else "pred"))))])]))
          (Stmt.block ((if ws then [] else [.assign (.var "pred") (.rd (.var "cur"))]) ++
            [.assign (.var "nx") (.rd (.fld (.deref "cur") t.right)),
             Stmt.when (.bin .eq (.rd (.var "nx")) (.null (.strct t.st)))
              (Stmt.block [.assign (.fld (.deref "cur") t.right) (.rd (.var "x")),
                .assign (.fld (.deref "x") t.parent) (.rd (.var "cur")),
                .ret (some (.rd (.var (if ws then "succ" else "pred"))))])])),
         .assign (.var "cur") (.rd (.var "nx"))]),
       .ret (some (.rd (.var (if ws then "succ" else "pred"))))]
      (m4.toStore (frPlace ws (encPtr (some rh0.o)) (encPtr x) (encPtr cur) .null .null (.u32 n) (.u32 0)))
      (fun σ o => ∃ v, outV o = some v ∧ v = encPtr nb ∧ L.St rh0 σ.toMem H') := by
  refine ex_forN_sim (Rbtree.Tree.placeBody ws x) (fun s => some (s.1, s.2.2))
    (fun s σ => ∃ m' nx bd i, σ = m'.toStore (frPlace ws (encPtr (some rh0.o)) (encPtr x) (encPtr s.2.1) nx (encPtr s.2.2) bd i) ∧
      L.St rh0 m' s.1)
    (fun r σ v => v = some (encPtr r.2) ∧ L.St rh0 σ.toMem r.1)
    (by cases ws <;> exact evalIndex_var (by rfl))
    (fun _ _ w ⟨m', nx, bd, _, e, hs⟩ => ⟨m', nx, bd, w, by subst e; cases ws <;> rfl, hs⟩) ?_
    ⟨m4, .null, .u32 n, .u32 0, rfl, hs4⟩ h (fun σ' v ⟨e1, e2⟩ => ⟨_, e1, rfl, e2⟩) ?_
  · rintro ⟨H, cur, nb⟩ _ cr ⟨m', nx0, bd, i, rfl, hs⟩ hm
    rw [Rbtree.Tree.placeBody] at hm
    obtain ⟨kx, hkx, hm⟩ := bind_some hm
    obtain ⟨kc, hkc, hm⟩ := bind_some hm
    obtain ⟨kx64, hx1, hx2⟩ := ev_key (loc := frPlace ws (encPtr (some rh0.o)) (encPtr x) (encPtr cur) nx0 (encPtr nb) bd i)
      hs (x := "x") (by rfl) hkx
    obtain ⟨kc64, hc1, hc2⟩ := ev_key (loc := frPlace ws (encPtr (some rh0.o)) (encPtr x) (encPtr cur) nx0 (encPtr nb) bd i)
      hs (x := "cur") (by rfl) hkc
    refine ex_ifB (ev_bin_ok (by decide) (by decide) hx1 hc1 (key_lt hx2 hc2)) (fun hl => ?_)
      (fun hl => ?_)
    · rw [decide_eq_true_iff] at hl
      rw [if_pos hl] at hm
      dsimp only at hm
      obtain ⟨nx, hnx, hm⟩ := bind_some hm
      cases ws
      · simp only [Bool.false_eq_true, if_false, List.nil_append]
        refine s_ld (f := .left) hs (by rfl) (by rfl) hnx ?_
        refine ex_whenNull (by rfl) (fun hn => ?_) (fun a ha => ?_)
        · subst hn
          simp only [if_true] at hm
          obtain ⟨H5, h5, hm⟩ := bind_some hm
          obtain ⟨H6, h6, hm⟩ := bind_some hm
          simp only [pure, Option.some.injEq] at hm
          subst hm
          refine s_wr (f := .left) hs (by rfl) (ev_var (by rfl)) h5 fun m5 hs5 => ?_
          refine s_wr (f := .parent) hs5 (by rfl) (ev_var (by rfl)) h6 fun m6 hs6 => ?_
          exact ex_ret (x_ret_some (ev_var (by rfl))) ⟨_, rfl, rfl, hs6⟩
        · subst ha
          simp only [reduceCtorEq, if_false, pure, Option.some.injEq] at hm
          subst hm
          exact s_var (by rfl) (ev_var (by rfl)) (ex_nil ⟨rfl, m', _, _, _, rfl, hs⟩)
      · simp only [if_true, List.cons_append, List.nil_append]
        refine s_var (by rfl) (ev_var (by rfl)) ?_
        refine s_ld (f := .left) hs (by rfl) (by rfl) hnx ?_
        refine ex_whenNull (by rfl) (fun hn => ?_) (fun a ha => ?_)
        · subst hn
          simp only [if_true] at hm
          obtain ⟨H5, h5, hm⟩ := bind_some hm
          obtain ⟨H6, h6, hm⟩ := bind_some hm
          simp only [pure, Option.some.injEq] at hm
          subst hm
          refine s_wr (f := .left) hs (by rfl) (ev_var (by rfl)) h5 fun m5 hs5 => ?_
          refine s_wr (f := .parent) hs5 (by rfl) (ev_var (by rfl)) h6 fun m6 hs6 => ?_
          exact ex_ret (x_ret_some (ev_var (by rfl))) ⟨_, rfl, rfl, hs6⟩
        · subst ha
          simp only [reduceCtorEq, if_false, pure, Option.some.injEq] at hm
          subst hm
          exact s_var (by rfl) (ev_var (by rfl)) (ex_nil ⟨rfl, m', _, _, _, rfl, hs⟩)
    · rw [decide_eq_false_iff_not] at hl
      rw [if_neg hl] at hm
      dsimp only at hm
      obtain ⟨nx, hnx, hm⟩ := bind_some hm
      cases ws
      · simp only [Bool.false_eq_true, if_false, List.cons_append, List.nil_append]
        refine s_var (by rfl) (ev_var (by rfl)) ?_
        refine s_ld (f := .right) hs (by rfl) (by rfl) hnx ?_
        refine ex_whenNull (by rfl) (fun hn => ?_) (fun a ha => ?_)
        · subst hn
          simp only [if_true] at hm
          obtain ⟨H5, h5, hm⟩ := bind_some hm
          obtain ⟨H6, h6, hm⟩ := bind_some hm
          simp only [pure, Option.some.injEq] at hm
          subst hm
          refine s_wr (f := .right) hs (by rfl) (ev_var (by rfl)) h5 fun m5 hs5 => ?_
          refine s_wr (f := .parent) hs5 (by rfl) (ev_var (by rfl)) h6 fun m6 hs6 => ?_
          exact ex_ret (x_ret_some (ev_var (by rfl))) ⟨_, rfl, rfl, hs6⟩
        · subst ha
          simp only [reduceCtorEq, if_false, pure, Option.some.injEq] at hm
          subst hm
          exact s_var (by rfl) (ev_var (by rfl)) (ex_nil ⟨rfl, m', _, _, _, rfl, hs⟩)
      · simp only [if_true, List.nil_append]
        refine s_ld (f := .right) hs (by rfl) (by rfl) hnx ?_
        refine ex_whenNull (by rfl) (fun hn => ?_) (fun a ha => ?_)
        · subst hn
          simp only [if_true] at hm
          obtain ⟨H5, h5, hm⟩ := bind_some hm
          obtain ⟨H6, h6, hm⟩ := bind_some hm
          simp only [pure, Option.some.injEq] at hm
          subst hm
          refine s_wr (f := .right) hs (by rfl) (ev_var (by rfl)) h5 fun m5 hs5 => ?_
          refine s_wr (f := .parent) hs5 (by rfl) (ev_var (by rfl)) h6 fun m6 hs6 => ?_
          exact ex_ret (x_ret_some (ev_var (by rfl))) ⟨_, rfl, rfl, hs6⟩
        · subst ha
          simp only [reduceCtorEq, if_false, pure, Option.some.injEq] at hm
          subst hm
          exact s_var (by rfl) (ev_var (by rfl)) (ex_nil ⟨rfl, m', _, _, _, rfl, hs⟩)
  · rintro ⟨H, cur, nb'⟩ _ hf ⟨m', nx, bd, i, rfl, hs⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    exact ex_ret (x_ret_some (ev_var (by cases ws <;> rfl))) ⟨_, rfl, rfl, hs⟩

/-- **`place`.** -/
theorem place_sim (hlk : lookupFun prog (t.c.fn "Place") = .ok t.placeFn)
    {x nb : Ptr} (hs : L.St rh0 m H) (hc : H.cnt + 1 < 2 ^ 32)
    (h : Rbtree.Tree.placeF true H x = some (H', nb)) (dd : Nat) :
    ∃ m', callAt prog dd m (t.c.fn "Place") [encPtr (some rh0.o), encPtr x] = .ok (m', some (encPtr nb)) ∧
      L.St rh0 m' H' := by
  refine callAt_some (P := fun m' v => v = encPtr nb ∧ L.St rh0 m' H') (args := [encPtr (some rh0.o), encPtr x])
    (fr := frPlace true (encPtr (some rh0.o)) (encPtr x) .null .null .null (.u32 0) (.u32 0)) hlk (by rfl) rfl ?_
    |> fun ⟨m', v, hcall, e, hs'⟩ => ⟨m', e ▸ hcall, hs'⟩
  unfold_body
  rw [Rbtree.Tree.placeF] at h
  obtain ⟨H1, h1, h⟩ := bind_some h
  refine s_wr (f := .left) hs (by rfl) (ev_null _) h1 fun m1 hs1 => ?_
  obtain ⟨H2, h2, h⟩ := bind_some h
  refine s_wr (f := .right) hs1 (by rfl) (ev_null _) h2 fun m2 hs2 => ?_
  obtain ⟨H3, h3, h⟩ := bind_some h
  refine s_wr (f := .parent) hs2 (by rfl) (ev_null _) h3 fun m3 hs3 => ?_
  obtain ⟨H4, h4, h⟩ := bind_some h
  refine s_wrRed hs3 (by rfl) (ev_lit_bool _) h4 fun m4 hs4 => ?_
  dsimp only at h
  refine s_var (by rfl) (ev_root hs4) ?_
  refine ex_whenNull (by rfl) (fun hn => ?_) (fun a ha => ?_)
  · rw [hn] at h
    simp only [if_true, pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine s_setRoot hs4 (ev_var (by rfl)) fun m5 hs5 => ?_
    exact ex_ret (x_ret_some (ev_null _)) ⟨_, rfl, rfl, hs5⟩
  · rw [ha] at h
    simp only [reduceCtorEq, if_false] at h
    have hc4 : H4.cnt + 1 < 2 ^ 32 := by rw [hs4.cnt, ← hs.cnt]; exact hc
    refine s_setBound hs4 hc4 (by rfl) fun n hn => ?_
    rw [← hn, ← ha] at h
    have := place_loop (prog := prog) L true hs4 n hn dd h
    exact this
end place

section insfix
variable {t : Tr} (L : Lens t) {rh0 : Base} {m : Mem} {H H' : Heap Path}

/-- `ins_fix`'s frame. -/
def frIns (db z p gp u pk gl ured bd i : Value) : Env :=
  [(DB, db), ("z", z), ("p", p), ("gp", gp), ("u", u), ("pk", pk), ("gl", gl), ("ured", ured), ("bound", bd),
   ("i", i)]

/-- `ins_fix`'s loop state in C. -/
def insRel (rh0 : Base) (s : Heap Path × Ptr) (σ : CSubset.Store) : Prop :=
  ∃ m' p gp u pk gl ured bd i, σ = m'.toStore (frIns (encPtr (some rh0.o)) (encPtr s.2) p gp u pk gl ured bd i) ∧
    L.St rh0 m' s.1

/-- `ins_fix` returns nothing, in the model's heap. -/
def insQr (rh0 : Base) (r : Heap Path) (σ : CSubset.Store) (v : Option Value) : Prop :=
  v = none ∧ L.St rh0 σ.toMem r

/-- The tail of an `ins_fix` hand (`insFixFinish`): recolour, rotate the
grandparent, return. -/
theorem s_insFixFinish (d : Bool) (hrot : ∀ d, lookupFun prog (t.rot d) = .ok (t.rotFn d))
    {dd : Nat} {loc : Env} {p gp : Ptr} {Q : CSubset.Store → Outcome → Prop}
    {cr : Ctl (Heap Path × Option Path) (Heap Path)}
    (hs : L.St rh0 m H) (hp : loc.get? "p" = some (encPtr p)) (hgp : loc.get? "gp" = some (encPtr gp))
    (h : Rbtree.Tree.insFixFinish d H p gp = some cr)
    (k : ∀ m' H'', cr = .ret H'' → L.St rh0 m' H'' → Q (m'.toStore loc) (.ret none))
    (hdb : loc.get? DB = some (encPtr (some rh0.o)) := by db_rfl) :
    Ex prog (cl prog (dd + 1))
      [.assign (.fld (.deref "p") t.red) (.lit (.bool false)),
       .assign (.fld (.deref "gp") t.red) (.lit (.bool true)),
       .call none (t.rot !d) [.rd (.var DB), .rd (.var "gp")], .ret none] (m.toStore loc) Q := by
  rw [Rbtree.Tree.insFixFinish] at h
  obtain ⟨H1, h1, h⟩ := bind_some h
  obtain ⟨H2, h2, h⟩ := bind_some h
  obtain ⟨H3, h3, h⟩ := bind_some h
  simp only [pure, Option.some.injEq] at h
  refine s_wrRed hs hp (ev_lit_bool _) h1 fun m1 hs1 => ?_
  refine s_wrRed hs1 hgp (ev_lit_bool _) h2 fun m2 hs2 => ?_
  obtain ⟨m3, hc3, hs3⟩ := rot_sim L (!d) (hrot _) hs2 h3 dd
  refine ex_call (args2 (ev_var (by first | assumption | db_rfl)) (ev_var hgp)) hc3 ?_
  exact ex_ret (x_ret_none _) (k m3 H3 h.symm hs3)

/-- One hand of `ins_fix`, `p` the `d`-hand child of `gp`. -/
theorem s_insFixHand (d : Bool) (hrot : ∀ d, lookupFun prog (t.rot d) = .ok (t.rotFn d))
    {dd : Nat} {z p gp : Ptr} {u pk gl ured bd i : Value}
    {cr : Ctl (Heap Path × Option Path) (Heap Path)}
    (hs : L.St rh0 m H) (h : Rbtree.Tree.insFixHand d H z p gp = some cr) :
    Ex prog (cl prog (dd + 1)) (Rbtree.insFixHand t.c d ++ [])
      (m.toStore (frIns (encPtr (some rh0.o)) (encPtr z) (encPtr p) (encPtr gp) u pk gl ured bd i))
      (LoopPost (insRel L rh0) (insQr L rh0) cr) := by
  simp only [Rbtree.insFixHand, List.append_nil]
  unfold_body
  rw [Rbtree.Tree.insFixHand] at h
  obtain ⟨u', hu, h⟩ := bind_some h
  refine s_ld (kid !d) hs (by rfl) (by rfl) hu ?_
  obtain ⟨ur, hur, h⟩ := bind_some h
  refine s_redOf hs (by decide) (by rfl) (by rfl) hur ?_
  refine ex_ifB (ev_var (by rfl)) (fun hb => ?_) (fun hb => ?_)
  · subst hb
    simp only [if_true] at h
    obtain ⟨H1, h1, h⟩ := bind_some h
    obtain ⟨H2, h2, h⟩ := bind_some h
    obtain ⟨H3, h3, h⟩ := bind_some h
    simp only [pure, Option.some.injEq] at h
    subst h
    refine s_wrRed hs (by rfl) (ev_lit_bool _) h1 fun m1 hs1 => ?_
    refine s_wrRed hs1 (by rfl) (ev_lit_bool _) h2 fun m2 hs2 => ?_
    refine s_wrRed hs2 (by rfl) (ev_lit_bool _) h3 fun m3 hs3 => ?_
    exact s_var (by rfl) (ev_var (by rfl)) (ex_nil ⟨rfl, m3, _, _, _, _, _, _, _, _, rfl, hs3⟩)
  · subst hb
    simp only [Bool.false_eq_true, if_false] at h
    obtain ⟨pk', hpk, h⟩ := bind_some h
    refine s_ld (kid !d) hs (by rfl) (by rfl) hpk ?_
    refine ex_whenB (ev_bin_ok (by decide) (by decide) (ev_var (by rfl)) (ev_var (by rfl))
      (bin_eq_encPtr z pk')) (fun he => ?_) (fun he => ?_)
    · rw [decide_eq_true_iff] at he
      rw [if_pos he] at h
      obtain ⟨H1, h1, h⟩ := bind_some h
      obtain ⟨p', hp', h⟩ := bind_some h
      refine s_var (by rfl) (ev_var (by rfl)) ?_
      obtain ⟨m1, hc1, hs1⟩ := rot_sim L d (hrot _) hs h1 dd
      refine ex_call (args2 (ev_var (by first | assumption | db_rfl)) (ev_var (by rfl))) hc1 ?_
      refine s_ld (f := .parent) hs1 (by rfl) (by rfl) hp' ?_
      exact s_insFixFinish L d hrot hs1 (by rfl) (by rfl) h
        fun m' H'' e hs' => by subst e; exact ⟨_, rfl, rfl, hs'⟩
    · rw [decide_eq_false_iff_not] at he
      rw [if_neg he] at h
      exact s_insFixFinish L d hrot hs (by rfl) (by rfl) h
        fun m' H'' e hs' => by subst e; exact ⟨_, rfl, rfl, hs'⟩

/-- **`ins_fix`.** -/
theorem insFix_sim (hrot : ∀ d, lookupFun prog (t.rot d) = .ok (t.rotFn d))
    (hlk : lookupFun prog (t.c.fn "InsertFixup") = .ok t.insFixFn) {z : Ptr}
    (hs : L.St rh0 m H) (hc : H.cnt + 1 < 2 ^ 32) (h : Rbtree.Tree.insFixF H z = some H') (dd : Nat) :
    ∃ m', callAt prog (dd + 1) m (t.c.fn "InsertFixup") [encPtr (some rh0.o), encPtr z] = .ok (m', none) ∧
      L.St rh0 m' H' := by
  refine callAt_none (fr := frIns (encPtr (some rh0.o)) (encPtr z) .null .null .null .null .null (.bool false) (.u32 0)
    (.u32 0)) hlk (by rfl) rfl ?_
  unfold_body
  refine s_setBound hs hc (by rfl) fun n hn => ?_
  rw [Rbtree.Tree.insFixF, ← hn] at h
  refine ex_forN_sim Rbtree.Tree.insFixBody (fun s => some s.1) (insRel L rh0) (insQr L rh0)
    (evalIndex_var (by rfl))
    (fun _ _ w ⟨m', p, gp, u, pk, gl, ured, bd, _, e, hs⟩ =>
      ⟨m', p, gp, u, pk, gl, ured, bd, w, by subst e; rfl, hs⟩) ?_
    ⟨m, .null, .null, .null, .null, .null, .bool false, .u32 n, .u32 0, rfl, hs⟩ h
    (fun σ' v ⟨e1, e2⟩ => ⟨e1 ▸ rfl, e2⟩) ?_
  · rintro ⟨H, z⟩ _ cr ⟨m', p0, gp0, u, pk, gl, ured, bd, i, rfl, hs⟩ hm
    simp only [Rbtree.Tree.insFixBody] at hm
    obtain ⟨p, hp, hm⟩ := bind_some hm
    refine s_ld (f := .parent) hs (by rfl) (by rfl) hp ?_
    refine ex_whenNull (by rfl) (fun hn => ?_) (fun a ha => ?_)
    · subst hn
      simp only [if_true, pure, Option.some.injEq] at hm
      subst hm
      exact ex_ret (x_ret_none _) ⟨_, rfl, rfl, hs⟩
    · subst ha
      simp only [reduceCtorEq, if_false] at hm
      obtain ⟨pr, hpr, hm⟩ := bind_some hm
      refine ex_whenB (ev_lnot (ev_red hs (by rfl) hpr)) (fun hb => ?_) (fun hb => ?_)
      · rw [hb, if_pos rfl] at hm
        simp only [pure, Option.some.injEq] at hm
        subst hm
        exact ex_ret (x_ret_none _) ⟨_, rfl, rfl, hs⟩
      · rw [hb, if_neg (by decide)] at hm
        obtain ⟨gp, hgp, hm⟩ := bind_some hm
        refine s_ld (f := .parent) hs (by rfl) (by rfl) hgp ?_
        refine ex_whenNull (by rfl) (fun hn => ?_) (fun b hb' => ?_)
        · subst hn
          simp only [if_true, pure, Option.some.injEq] at hm
          subst hm
          exact ex_ret (x_ret_none _) ⟨_, rfl, rfl, hs⟩
        · subst hb'
          simp only [reduceCtorEq, if_false] at hm
          obtain ⟨gl', hgl, hm⟩ := bind_some hm
          refine s_ld (f := .left) hs (by rfl) (by rfl) hgl ?_
          refine ex_ifEq (by rfl) (by rfl) (fun he => ?_) (fun he => ?_)
          · rw [if_pos he] at hm
            exact s_insFixHand L true hrot hs hm
          · rw [if_neg he] at hm
            exact s_insFixHand L false hrot hs hm
  · rintro ⟨H, z⟩ _ hf ⟨m', p, gp, u, pk, gl, ured, bd, i, rfl, hs⟩
    simp only [Option.some.injEq] at hf
    subst hf
    exact ex_nil ⟨rfl, hs⟩

end insfix

theorem ev_land {m : Mem} {loc : Env} {a b : Expr} {x y : Bool}
    (ha : evalExpr (m.toStore loc) a = .ok (.bool x)) (hb : evalExpr (m.toStore loc) b = .ok (.bool y)) :
    evalExpr (m.toStore loc) (.bin .land a b) = .ok (.bool (x && y)) := by
  cases x
  · exact ev_land_false ha
  · exact ev_land_true ha hb

section delfix
variable {t : Tr} (L : Lens t) {rh0 : Base} {m : Mem} {H H' : Heap Path}

/-- `del_fix`'s frame. -/
def frDF (db x xp w wn wf xl xr wnr wfr bd i : Value) : Env :=
  [(DB, db), ("x", x), ("xp", xp), ("w", w), ("wn", wn), ("wf", wf), ("xl", xl), ("xr", xr), ("wnr", wnr),
   ("wfr", wfr), ("bound", bd), ("i", i)]

/-- `del_fix`'s loop state in C. -/
def dfRel (rh0 : Base) (s : Heap Path × Ptr × Ptr) (σ : CSubset.Store) : Prop :=
  ∃ m' w wn wf xl xr wnr wfr bd i,
    σ = m'.toStore (frDF (encPtr (some rh0.o)) (encPtr s.2.1) (encPtr s.2.2) w wn wf xl xr wnr wfr bd i) ∧ L.St rh0 m' s.1

/-- `del_fix` returns the node to paint black. -/
def dfQr (rh0 : Base) (r : Heap Path × Ptr) (σ : CSubset.Store) (v : Option Value) : Prop :=
  v = some (encPtr r.2) ∧ L.St rh0 σ.toMem r.1

variable (hrot : ∀ d, lookupFun prog (t.rot d) = .ok (t.rotFn d))

include hrot in
/-- The common end of `del_fix`'s second case (`delFixEnd`). -/
theorem s_delFixEnd (d : Bool) {dd : Nat} {loc : Env} {xp w wf : Ptr}
    {cr : Ctl (Heap Path × Ptr × Ptr) (Heap Path × Ptr)}
    (hs : L.St rh0 m H) (hxp : loc.get? "xp" = some (encPtr xp)) (hw : loc.get? "w" = some (encPtr w))
    (hwf : loc.get? "wf" = some (encPtr wf)) (h : Rbtree.Tree.delFixEnd d H xp w wf = some cr)
    (hdb : loc.get? DB = some (encPtr (some rh0.o)) := by db_rfl) :
    Ex prog (cl prog (dd + 1))
      [.assign (.fld (.deref "w") t.red) (.rd (.fld (.deref "xp") t.red)),
       .assign (.fld (.deref "xp") t.red) (.lit (.bool false)),
       Stmt.when (.bin .ne (.rd (.var "wf")) (.null (.strct t.st)))
         (Stmt.block [.assign (.fld (.deref "wf") t.red) (.lit (.bool false))]),
       .call none (t.rot d) [.rd (.var DB), .rd (.var "xp")],
       .ret (some (.rd t.tRoot))] (m.toStore loc) (LoopPost (dfRel L rh0) (dfQr L rh0) cr) := by
  rw [Rbtree.Tree.delFixEnd] at h
  obtain ⟨xpr, hxpr, h⟩ := bind_some h
  obtain ⟨H1, h1, h⟩ := bind_some h
  refine s_wrRed hs hw (ev_red hs hxp hxpr) h1 fun m1 hs1 => ?_
  obtain ⟨H2, h2, h⟩ := bind_some h
  refine s_wrRed hs1 hxp (ev_lit_bool _) h2 fun m2 hs2 => ?_
  simp only at h
  obtain ⟨H3, h3, h⟩ := ite_bind_some h
  refine ex_joinSt (L := L) (rh0 := rh0) (Hj := H3) ?_ (fun m3 hs3 => ?_)
  · refine ex_whenSome hwf (fun a ha => ?_) (fun hn => ?_)
    · subst ha
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, if_true] at h3
      exact s_wrRed hs2 hwf (ev_lit_bool _) h3 fun m' hs' => ex_nil ⟨rfl, rfl, hs'⟩
    · subst hn
      simp only [ne_eq, not_true_eq_false, if_false, pure, Option.some.injEq] at h3
      subst h3
      exact ex_nil ⟨rfl, rfl, hs2⟩
  obtain ⟨H4, h4, h⟩ := bind_some h
  simp only [pure, Option.some.injEq] at h
  subst h
  obtain ⟨m4, hc4, hs4⟩ := rot_sim L d (hrot _) hs3 h4 dd
  refine ex_call (args2 (ev_var (by first | assumption | db_rfl)) (ev_var hxp)) hc4 ?_
  exact ex_ret (x_ret_some (ev_root hs4 hdb)) ⟨_, rfl, rfl, hs4⟩

include hrot in
/-- `del_fix`'s hand once the sibling is known non-null (`delFixRest`). -/
theorem s_delFixRest (d : Bool) {dd : Nat} {x xp w : Ptr} {wn wf xl xr wnr wfr bd i : Value}
    {cr : Ctl (Heap Path × Ptr × Ptr) (Heap Path × Ptr)}
    (hs : L.St rh0 m H) (h : Rbtree.Tree.delFixRest d H xp w = some cr) :
    Ex prog (cl prog (dd + 1))
      [.assign (.var "wn") (.rd (.fld (.deref "w") (fname t (kid d)))),
       .assign (.var "wf") (.rd (.fld (.deref "w") (fname t (kid !d)))),
       .assign (.var "wnr") (.lit (.bool false)),
       Stmt.when (.bin .ne (.rd (.var "wn")) (.null (.strct t.st)))
         (Stmt.block [.assign (.var "wnr") (.rd (.fld (.deref "wn") t.red))]),
       .assign (.var "wfr") (.lit (.bool false)),
       Stmt.when (.bin .ne (.rd (.var "wf")) (.null (.strct t.st)))
         (Stmt.block [.assign (.var "wfr") (.rd (.fld (.deref "wf") t.red))]),
       .cond (.bin .land (.un .lnot (.rd (.var "wnr"))) (.un .lnot (.rd (.var "wfr"))))
         (Stmt.block [.assign (.fld (.deref "w") t.red) (.lit (.bool true)),
           .assign (.var "x") (.rd (.var "xp")),
           .assign (.var "xp") (.rd (.fld (.deref "x") t.parent))])
         (Stmt.block [
           Stmt.when (.un .lnot (.rd (.var "wfr")))
             (Stmt.block [.assign (.fld (.deref "wn") t.red) (.lit (.bool false)),
               .assign (.fld (.deref "w") t.red) (.lit (.bool true)),
               .call none (t.rot !d) [.rd (.var DB), .rd (.var "w")],
               .assign (.var "w") (.rd (.fld (.deref "xp") (fname t (kid !d)))),
               .assign (.var "wf") (.rd (.fld (.deref "w") (fname t (kid !d))))]),
           .assign (.fld (.deref "w") t.red) (.rd (.fld (.deref "xp") t.red)),
           .assign (.fld (.deref "xp") t.red) (.lit (.bool false)),
           Stmt.when (.bin .ne (.rd (.var "wf")) (.null (.strct t.st)))
             (Stmt.block [.assign (.fld (.deref "wf") t.red) (.lit (.bool false))]),
           .call none (t.rot d) [.rd (.var DB), .rd (.var "xp")],
           .ret (some (.rd t.tRoot))])]
      (m.toStore (frDF (encPtr (some rh0.o)) (encPtr x) (encPtr xp) (encPtr w) wn wf xl xr wnr wfr bd i))
      (LoopPost (dfRel L rh0) (dfQr L rh0) cr) := by
  rw [Rbtree.Tree.delFixRest] at h
  obtain ⟨wn', hwn, h⟩ := bind_some h
  refine s_ld (kid d) hs (by rfl) (by rfl) hwn ?_
  obtain ⟨wf', hwf, h⟩ := bind_some h
  refine s_ld (kid !d) hs (by rfl) (by rfl) hwf ?_
  obtain ⟨bn, hbn, h⟩ := bind_some h
  refine s_redOf hs (by decide) (by rfl) (by rfl) hbn ?_
  obtain ⟨bf, hbf, h⟩ := bind_some h
  refine s_redOf hs (by decide) (by rfl) (by rfl) hbf ?_
  refine ex_ifB (ev_land (ev_lnot (ev_var (by rfl))) (ev_lnot (ev_var (by rfl)))) (fun hb => ?_)
    (fun hb => ?_)
  · rw [if_pos hb] at h
    obtain ⟨H1, h1, h⟩ := bind_some h
    dsimp only at h
    obtain ⟨xp', hxp', h⟩ := bind_some h
    simp only [pure, Option.some.injEq] at h
    subst h
    refine s_wrRed hs (by rfl) (ev_lit_bool _) h1 fun m1 hs1 => ?_
    refine s_var (by rfl) (ev_var (by rfl)) ?_
    refine s_ld (f := .parent) hs1 (by rfl) (by rfl) hxp' ?_
    exact ex_nil ⟨rfl, m1, _, _, _, _, _, _, _, _, _, rfl, hs1⟩
  · rw [if_neg (by rw [hb]; decide)] at h
    refine ex_whenB (ev_lnot (ev_var (by rfl))) (fun hf => ?_) (fun hf => ?_)
    · rw [if_pos hf] at h
      obtain ⟨H1, h1, h⟩ := bind_some h
      obtain ⟨H2, h2, h⟩ := bind_some h
      obtain ⟨H3, h3, h⟩ := bind_some h
      obtain ⟨w2, hw2, h⟩ := bind_some h
      obtain ⟨wf2, hwf2, h⟩ := bind_some h
      refine s_wrRed hs (by rfl) (ev_lit_bool _) h1 fun m1 hs1 => ?_
      refine s_wrRed hs1 (by rfl) (ev_lit_bool _) h2 fun m2 hs2 => ?_
      obtain ⟨m3, hc3, hs3⟩ := rot_sim L (!d) (hrot _) hs2 h3 dd
      refine ex_call (args2 (ev_var (by first | assumption | db_rfl)) (ev_var (by rfl))) hc3 ?_
      refine s_ld (kid !d) hs3 (by rfl) (by rfl) hw2 ?_
      refine s_ld (kid !d) hs3 (by rfl) (by rfl) hwf2 ?_
      exact s_delFixEnd L hrot d hs3 (by rfl) (by rfl) (by rfl) h
    · rw [if_neg (by rw [hf]; decide)] at h
      exact s_delFixEnd L hrot d hs (by rfl) (by rfl) (by rfl) h

include hrot in
/-- One hand of `del_fix`, `x` the `d`-hand child of `xp`, with the two
guards on the sibling. -/
theorem s_delFixHand (d : Bool) {dd : Nat} {x xp : Ptr} {w wn wf xl xr wnr wfr bd i : Value}
    {cr : Ctl (Heap Path × Ptr × Ptr) (Heap Path × Ptr)}
    (hs : L.St rh0 m H) (h : Rbtree.Tree.delFixHand d H x xp = some cr) :
    Ex prog (cl prog (dd + 1)) (Rbtree.delFixHand t.c d ++ [])
      (m.toStore (frDF (encPtr (some rh0.o)) (encPtr x) (encPtr xp) w wn wf xl xr wnr wfr bd i))
      (LoopPost (dfRel L rh0) (dfQr L rh0) cr) := by
  simp only [Rbtree.delFixHand, List.append_nil]
  unfold_body
  rw [Rbtree.Tree.delFixHand] at h
  obtain ⟨w', hw, h⟩ := bind_some h
  refine s_ld (kid !d) hs (by rfl) (by rfl) hw ?_
  refine ex_whenNull (by rfl) (fun hn => ?_) (fun a ha => ?_)
  · subst hn
    simp only [if_true, pure, Option.some.injEq] at h
    subst h
    exact ex_ret (x_ret_some (ev_var (by rfl))) ⟨_, rfl, rfl, hs⟩
  subst ha
  simp only [reduceCtorEq, if_false] at h
  obtain ⟨wr, hwr, h⟩ := bind_some h
  refine ex_whenB (ev_red hs (by rfl) hwr) (fun hb => ?_) (fun hb => ?_)
  · rw [hb, if_pos rfl] at h
    obtain ⟨H1, h1, h⟩ := bind_some h
    obtain ⟨H2, h2, h⟩ := bind_some h
    obtain ⟨H3, h3, h⟩ := bind_some h
    obtain ⟨w2, hw2, h⟩ := bind_some h
    refine s_wrRed hs (by rfl) (ev_lit_bool _) h1 fun m1 hs1 => ?_
    refine s_wrRed hs1 (by rfl) (ev_lit_bool _) h2 fun m2 hs2 => ?_
    obtain ⟨m3, hc3, hs3⟩ := rot_sim L d (hrot _) hs2 h3 dd
    refine ex_call (args2 (ev_var (by first | assumption | db_rfl)) (ev_var (by rfl))) hc3 ?_
    refine s_ld (kid !d) hs3 (by rfl) (by rfl) hw2 ?_
    rw [Rbtree.Tree.delFixGuard] at h
    refine ex_whenNull (by rfl) (fun hn => ?_) (fun b hb' => ?_)
    · subst hn
      simp only [if_true, pure, Option.some.injEq] at h
      subst h
      exact ex_ret (x_ret_some (ev_var (by rfl))) ⟨_, rfl, rfl, hs3⟩
    · subst hb'
      simp only [reduceCtorEq, if_false] at h
      exact s_delFixRest L hrot d hs3 h
  · rw [hb, if_neg (by decide)] at h
    rw [Rbtree.Tree.delFixGuard] at h
    refine ex_whenNull (by rfl) (fun hn => ?_) (fun b hb' => ?_)
    · cases hn
    · cases hb'
      simp only [reduceCtorEq, if_false] at h
      exact s_delFixRest L hrot d hs h

include hrot in
/-- **`del_fix`.** -/
theorem delFix_sim (hlk : lookupFun prog (t.c.fn "RemoveFixup") = .ok t.delFixFn) {x xp r : Ptr}
    (hs : L.St rh0 m H) (hc : H.cnt + 1 < 2 ^ 32) (h : Rbtree.Tree.delFixF H x xp = some (H', r))
    (dd : Nat) :
    ∃ m', callAt prog (dd + 1) m (t.c.fn "RemoveFixup") [encPtr (some rh0.o), encPtr x, encPtr xp] =
      .ok (m', some (encPtr r)) ∧ L.St rh0 m' H' := by
  refine callAt_some (P := fun m' v => v = encPtr r ∧ L.St rh0 m' H') (args := [encPtr (some rh0.o), encPtr x, encPtr xp])
    (fr := frDF (encPtr (some rh0.o)) (encPtr x) (encPtr xp) .null .null .null .null (.bool false) (.bool false)
      (.bool false) (.u32 0) (.u32 0)) hlk (by rfl) rfl ?_
    |> fun ⟨m', v, hcall, e, hs'⟩ => ⟨m', e ▸ hcall, hs'⟩
  unfold_body
  refine s_setBound hs hc (by rfl) fun n hn => ?_
  rw [Rbtree.Tree.delFixF, ← hn] at h
  refine ex_forN_sim Rbtree.Tree.delFixBody (fun s => some (s.1, s.2.1)) (dfRel L rh0) (dfQr L rh0)
    (evalIndex_var (by rfl))
    (fun _ _ v ⟨m', w, wn, wf, xl, xr, wnr, wfr, bd, _, e, hs⟩ =>
      ⟨m', w, wn, wf, xl, xr, wnr, wfr, bd, v, by subst e; rfl, hs⟩) ?_
    ⟨m, .null, .null, .null, .null, .bool false, .bool false, .bool false, .u32 n, .u32 0, rfl, hs⟩ h
    (fun σ' v ⟨e1, e2⟩ => ⟨_, e1, rfl, e2⟩) ?_
  · rintro ⟨H, x, xp⟩ _ cr ⟨m', w, wn, wf, xl, xr, wnr, wfr, bd, i, rfl, hs⟩ hm
    simp only [Rbtree.Tree.delFixBody] at hm
    refine ex_whenNull (by rfl) (fun hn => ?_) (fun a ha => ?_)
    · subst hn
      simp only [if_true, pure, Option.some.injEq] at hm
      subst hm
      exact ex_ret (x_ret_some (ev_var (by rfl))) ⟨_, rfl, rfl, hs⟩
    subst ha
    simp only [reduceCtorEq, if_false] at hm
    obtain ⟨xr', hxr, hm⟩ := bind_some hm
    refine s_redOf hs (by decide) (by rfl) (by rfl) hxr ?_
    refine ex_whenB (ev_var (by rfl)) (fun hb => ?_) (fun hb => ?_)
    · rw [hb, if_pos rfl] at hm
      simp only [pure, Option.some.injEq] at hm
      subst hm
      exact ex_ret (x_ret_some (ev_var (by rfl))) ⟨_, rfl, rfl, hs⟩
    · rw [hb, if_neg (by decide)] at hm
      obtain ⟨xl', hxl, hm⟩ := bind_some hm
      refine s_ld (f := .left) hs (by rfl) (by rfl) hxl ?_
      refine ex_ifEq (by rfl) (by rfl) (fun he => ?_) (fun he => ?_)
      · rw [if_pos he] at hm
        exact s_delFixHand L hrot true hs hm
      · rw [if_neg he] at hm
        exact s_delFixHand L hrot false hs hm
  · rintro ⟨H, x, xp⟩ _ hf ⟨m', w, wn, wf, xl, xr, wnr, wfr, bd, i, rfl, hs⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    exact ex_ret (x_ret_some (ev_var (by rfl))) ⟨_, rfl, rfl, hs⟩

end delfix

section remove
variable {t : Tr} (L : Lens t) {rh0 : Base} {m : Mem} {H H' : Heap Path}

/-- `tree_remove`'s frame. -/
def frRem (db z y x xp zl zr yp yred : Value) : Env :=
  [(DB, db), ("z", z), ("y", y), ("x", x), ("xp", xp), ("zl", zl), ("zr", zr), ("yp", yp), ("yred", yred)]

/-- The end of `tree_remove` (`removeTail`): the fix-up when a black node
left, then `z`'s links cleared. -/
def remTail (t : Tr) : List Stmt :=
  [Stmt.when (.un .lnot (.rd (.var "yred"))) (Stmt.block [
     .call (some "x") (t.c.fn "RemoveFixup") [.rd (.var DB), .rd (.var "x"), .rd (.var "xp")],
     Stmt.when (.bin .ne (.rd (.var "x")) (.null (.strct t.st)))
       (Stmt.block [.assign (.fld (.deref "x") t.red) (.lit (.bool false))])]),
   .assign (.fld (.deref "z") t.left) (.null (.strct t.st)),
   .assign (.fld (.deref "z") t.right) (.null (.strct t.st)),
   .assign (.fld (.deref "z") t.parent) (.null (.strct t.st)),
   .assign (.fld (.deref "z") t.red) (.lit (.bool false))]

/-- What `tree_remove` establishes. -/
def RemPost (rh0 : Base) (H' : Heap Path) (σ : CSubset.Store) (o : Outcome) : Prop :=
  outV o = none ∧ L.St rh0 σ.toMem H'

variable (hrot : ∀ d, lookupFun prog (t.rot d) = .ok (t.rotFn d))
  (hdf : lookupFun prog (t.c.fn "RemoveFixup") = .ok t.delFixFn)
  (htr : lookupFun prog (t.c.fn "Transplant") = .ok t.transplantFn)
  (hmin : lookupFun prog (t.c.fn "FirstImpl") = .ok t.minFn)

/-- `z`'s links cleared, at the end of `tree_remove`. -/
theorem s_clearZ {c : Cl} {loc : Env} {z : Ptr} (hs : L.St rh0 m H)
    (hz : loc.get? "z" = some (encPtr z))
    (h : (do
      let H ← H.wr z .left none
      let H ← H.wr z .right none
      let H ← H.wr z .parent none
      H.wrRed z false) = some H') :
    Ex prog c [.assign (.fld (.deref "z") t.left) (.null (.strct t.st)),
      .assign (.fld (.deref "z") t.right) (.null (.strct t.st)),
      .assign (.fld (.deref "z") t.parent) (.null (.strct t.st)),
      .assign (.fld (.deref "z") t.red) (.lit (.bool false))] (m.toStore loc) (RemPost L rh0 H') := by
  obtain ⟨H2, h2, h⟩ := bind_some h
  refine s_wr (f := .left) hs hz (ev_null _) h2 fun m2 hs2 => ?_
  obtain ⟨H3, h3, h⟩ := bind_some h
  refine s_wr (f := .right) hs2 hz (ev_null _) h3 fun m3 hs3 => ?_
  obtain ⟨H4, h4, h⟩ := bind_some h
  refine s_wr (f := .parent) hs3 hz (ev_null _) h4 fun m4 hs4 => ?_
  exact s_wrRed hs4 hz (ev_lit_bool _) h fun m5 hs5 => ex_nil ⟨rfl, hs5⟩

include hrot hdf in
theorem s_removeTail {dd : Nat} {z x xp : Ptr} {y zl zr yp : Value} {yred : Bool}
    (hs : L.St rh0 m H) (hc : L.cnt0 rh0 + 1 < 2 ^ 32)
    (h : Rbtree.Tree.removeTail H z x xp yred = some H') :
    Ex prog (cl prog (dd + 2)) (remTail t)
      (m.toStore (frRem (encPtr (some rh0.o)) (encPtr z) y (encPtr x) (encPtr xp) zl zr yp (.bool yred))) (RemPost L rh0 H') := by
  unfold remTail
  rw [Rbtree.Tree.removeTail] at h
  simp only at h
  cases yred
  · rw [if_pos (show (!false) = true from rfl)] at h
    obtain ⟨⟨Hd, r⟩, hd, h⟩ := bind_some h
    refine ex_whenB (ev_lnot (ev_var (by rfl))) (fun _ => ?_) (fun hb => absurd hb (by decide))
    obtain ⟨m2, hc2, hs2⟩ := delFix_sim L hrot hdf hs (by rw [hs.cnt]; exact hc) hd dd
    refine ex_call_to (by rfl) (args3 (ev_var (by first | assumption | db_rfl)) (ev_var (by rfl)) (ev_var (by rfl))) hc2 ?_
    refine ex_whenSome (by rfl) (fun a ha => ?_) (fun hn => ?_)
    · subst ha
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, if_true] at h
      obtain ⟨H1, h1, h⟩ := bind_some h
      exact s_wrRed hs2 (by rfl) (ev_lit_bool _) h1 fun m3 hs3 => s_clearZ L hs3 (by rfl) h
    · subst hn
      simp only [ne_eq, not_true_eq_false, if_false] at h
      obtain ⟨a, ha, h⟩ := bind_some h
      simp only [pure, Option.some.injEq] at ha
      subst ha
      exact s_clearZ L hs2 (by rfl) h
  · rw [if_neg (by decide)] at h
    obtain ⟨a, ha, h⟩ := bind_some h
    simp only [pure, Option.some.injEq] at ha
    subst ha
    refine ex_whenB (ev_lnot (ev_var (by rfl))) (fun hb => absurd hb (by decide)) (fun _ => ?_)
    exact s_clearZ L hs (by rfl) h

include hrot hdf htr in
/-- `y` takes `z`'s place (`removeTwo`), then the end. -/
theorem s_removeTwo {dd : Nat} {z zl y x xp : Ptr} {zr yp : Value} {yred : Bool}
    (hs : L.St rh0 m H) (hc : L.cnt0 rh0 + 1 < 2 ^ 32)
    (h : Rbtree.Tree.removeTwo H z zl y x xp yred = some H') :
    Ex prog (cl prog (dd + 2))
      ([.call none (t.c.fn "Transplant") [.rd (.var DB), .rd (.var "z"), .rd (.var "y")],
        .assign (.fld (.deref "y") t.left) (.rd (.var "zl")),
        .assign (.fld (.deref "zl") t.parent) (.rd (.var "y")),
        .assign (.fld (.deref "y") t.red) (.rd (.fld (.deref "z") t.red))] ++ remTail t)
      (m.toStore (frRem (encPtr (some rh0.o)) (encPtr z) (encPtr y) (encPtr x) (encPtr xp) (encPtr zl) zr yp (.bool yred)))
      (RemPost L rh0 H') := by
  rw [Rbtree.Tree.removeTwo] at h
  obtain ⟨H1, h1, h⟩ := bind_some h
  obtain ⟨m1, hc1, hs1⟩ := transplant_sim L htr hs h1 (dd + 1)
  refine ex_call (args3 (ev_var (by first | assumption | db_rfl)) (ev_var (by rfl)) (ev_var (by rfl))) hc1 ?_
  obtain ⟨H2, h2, h⟩ := bind_some h
  refine s_wr (f := .left) hs1 (by rfl) (ev_var (by rfl)) h2 fun m2 hs2 => ?_
  obtain ⟨H3, h3, h⟩ := bind_some h
  refine s_wr (f := .parent) hs2 (by rfl) (ev_var (by rfl)) h3 fun m3 hs3 => ?_
  obtain ⟨zred, hzr, h⟩ := bind_some h
  obtain ⟨H4, h4, h⟩ := bind_some h
  refine s_wrRed hs3 (by rfl) (ev_red hs3 (by rfl) hzr) h4 fun m4 hs4 => ?_
  exact s_removeTail L hrot hdf hs4 hc h

include hrot hdf htr hmin in
/-- **`tree_remove`.** -/
theorem remove_sim (hlk : lookupFun prog (t.c.fn "TreeRemove") = .ok t.removeFn) {z : Ptr}
    (hs : L.St rh0 m H) (hc : H.cnt + 1 < 2 ^ 32) (h : Rbtree.Tree.treeRemoveF H z = some H') (dd : Nat) :
    ∃ m', callAt prog (dd + 2) m (t.c.fn "TreeRemove") [encPtr (some rh0.o), encPtr z] = .ok (m', none) ∧
      L.St rh0 m' H' := by
  have hc' : L.cnt0 rh0 + 1 < 2 ^ 32 := by rw [← hs.cnt]; exact hc
  refine callAt_none (fr := frRem (encPtr (some rh0.o)) (encPtr z) .null .null .null .null .null .null (.bool false))
    hlk (by rfl) rfl ?_
  unfold_body
  rw [Rbtree.Tree.treeRemoveF] at h
  dsimp only at h
  refine s_var (by rfl) (ev_var (by rfl)) ?_
  obtain ⟨yred, hyr, h⟩ := bind_some h
  refine s_ldRed hs (by rfl) (by rfl) hyr ?_
  obtain ⟨zl, hzl, h⟩ := bind_some h
  refine s_ld (f := .left) hs (by rfl) (by rfl) hzl ?_
  obtain ⟨zr, hzr, h⟩ := bind_some h
  refine s_ld (f := .right) hs (by rfl) (by rfl) hzr ?_
  refine ex_ifNull (by rfl) (fun hn => ?_) (fun a ha => ?_)
  · rw [if_pos hn] at h
    obtain ⟨xp, hxp, h⟩ := bind_some h
    obtain ⟨H1, h1, h⟩ := bind_some h
    refine s_var (by rfl) (ev_var (by rfl)) ?_
    refine s_ld (f := .parent) hs (by rfl) (by rfl) hxp ?_
    obtain ⟨m1, hc1, hs1⟩ := transplant_sim L htr hs h1 (dd + 1)
    refine ex_call (args3 (ev_var (by first | assumption | db_rfl)) (ev_var (by rfl)) (ev_var (by rfl))) hc1 ?_
    exact s_removeTail L hrot hdf hs1 hc' h
  rw [if_neg (by rw [ha]; exact Option.some_ne_none a)] at h
  refine ex_ifNull (by rfl) (fun hn => ?_) (fun b hb => ?_)
  · rw [if_pos hn] at h
    obtain ⟨xp, hxp, h⟩ := bind_some h
    obtain ⟨H1, h1, h⟩ := bind_some h
    refine s_var (by rfl) (ev_var (by rfl)) ?_
    refine s_ld (f := .parent) hs (by rfl) (by rfl) hxp ?_
    obtain ⟨m1, hc1, hs1⟩ := transplant_sim L htr hs h1 (dd + 1)
    refine ex_call (args3 (ev_var (by first | assumption | db_rfl)) (ev_var (by rfl)) (ev_var (by rfl))) hc1 ?_
    exact s_removeTail L hrot hdf hs1 hc' h
  rw [if_neg (by rw [hb]; exact Option.some_ne_none b)] at h
  obtain ⟨y, hy, h⟩ := bind_some h
  have hm := min_sim L hmin hs hc hy (dd + 1)
  refine ex_call_to (by rfl) (args2 (ev_var (by first | assumption | db_rfl)) (ev_var (by rfl))) hm ?_
  obtain ⟨yred', hyr', h⟩ := bind_some h
  refine s_ldRed hs (by rfl) (by rfl) hyr' ?_
  obtain ⟨x, hx, h⟩ := bind_some h
  refine s_ld (f := .right) hs (by rfl) (by rfl) hx ?_
  obtain ⟨yp, hyp, h⟩ := bind_some h
  refine s_ld (f := .parent) hs (by rfl) (by rfl) hyp ?_
  refine ex_ifEq (by rfl) (by rfl) (fun he => ?_) (fun he => ?_)
  · rw [if_pos he] at h
    refine s_var (by rfl) (ev_var (by rfl)) ?_
    exact s_removeTwo L hrot hdf htr hs hc' h
  · rw [if_neg he] at h
    refine s_var (by rfl) (ev_var (by rfl)) ?_
    obtain ⟨H1, h1, h⟩ := bind_some h
    obtain ⟨m1, hc1, hs1⟩ := transplant_sim L htr hs h1 (dd + 1)
    refine ex_call (args3 (ev_var (by first | assumption | db_rfl)) (ev_var (by rfl)) (ev_var (by rfl))) hc1 ?_
    obtain ⟨H2, h2, h⟩ := bind_some h
    refine s_wr (f := .right) hs1 (by rfl) (ev_var (by rfl)) h2 fun m2 hs2 => ?_
    obtain ⟨H3, h3, h⟩ := bind_some h
    refine s_wr (f := .parent) hs2 (by rfl) (ev_var (by rfl)) h3 fun m3 hs3 => ?_
    exact s_removeTwo L hrot hdf htr hs3 hc' h

end remove


end Amcc.Gen.RbtreeC
