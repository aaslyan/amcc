import Amcc.Logic.Ex

/-!
# The hash index's pointers: `NULL` or a heap block

The hash index (`Containers/HashIdx`) is proved over heap blocks: a pointer
is `NULL` or a block's root. These are its pointer helpers, moved out of
`Containers/OrdList/TreeC.lean` when the sorted index was ported to
`Rbtree` (whose rows are object paths, `Amcc/Gen/RbtreeC.lean`). They go
with the hash index when `Thash` is ported.
-/

namespace Amcc.Containers.HashPtr

open CSubset Amcc.Logic Amcc.Exec

/-- A pointer: `NULL` or a heap block. -/
abbrev Ptr := Option Nat

/-- A pointer as a C value. -/
def encPtr : Ptr → Value
  | none => .null
  | some h => .ptr ⟨.blk h, []⟩

/-- The parent parameter's name. -/
abbrev DB : String := "db"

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

theorem bin_eq_encPtr (a b : Ptr) : evalBin .eq (encPtr a) (encPtr b) = .ok (.bool (decide (a = b))) := by
  cases a <;> cases b <;> try rfl
  rename_i a b
  by_cases h : a = b
  · subst h; simp [encPtr, evalBin]
  · simp [encPtr, evalBin, h]

section conds
variable {prog : Program} {c : Cl} {Q : CSubset.Store → Outcome → Prop} {as : List Stmt} {m : Mem} {loc : Env}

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

end conds

theorem wrB_none {m : Mem} {a b : Nat} {f : Ident} {w : Value} (h : m.hp.get? a = none) :
    (wrB m b f w).hp.get? a = none := by
  show (m.hp.set b _).get? a = none
  by_cases e : a = b
  · subst e; rw [Heap.get?_set_self, h]; rfl
  · rw [Heap.get?_set_ne _ e]; exact h

end Amcc.Containers.HashPtr
