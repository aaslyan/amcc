import Amcc.View.Obj
import Amcc.View.Ix
import Amcc.Gen.TpoolProof
import Amcc.Gen.DeleteProof
import Amcc.Gen.TaryWrite

/-!
# The database view of a schema, and what it means for memory to hold it

`VSch p` is what the view needs to know about a generated program `p`: its
root global, its pools (`Tpool` fields of the root), its indexes (each an
`VIx` with its owner kind, its element pool and its key field), and the value
fields (`Val`, `Pkey`, `Upptr`, `Ptr`) of the root, of each pool's rows and of
the elements of the rows' inline arrays. Each schema's Lean file builds its
`VSch` from the fields' contexts; nothing here depends on a schema.

`State` is the database: each pool's live rows, every value field's value,
and each index's rows at each owner. It is pure: no memory, no ghost.

`Abs V m s`, "memory `m` holds `s`": each pool's `PoolRep` with `s`'s live
rows (the free lists hidden), every value field of every live object reads as
`s` says, every index's `Rep` at each of its owners holds `s`'s list, an index
is empty at a non-owner, its members are live rows of its element pool and
each is at one owner, a live row outside an index is ready for it, and
different index instances own different blocks.
-/

namespace Amcc.View

open CSubset Amcc.Logic Amcc.Gen
open Amcc.Gen.Tpool (rowP)

/-- Who owns an index's instances. -/
inductive Own (np : Nat) where
  /-- The root global: one instance. -/
  | root
  /-- Each live row of pool `t`. -/
  | rows (t : Fin np)
  /-- Each element `i < n` of the inline array `f` of each live row of pool `t`. -/
  | inl (t : Fin np) (f : Ident) (n : Nat)

/-- **The view of a generated program.** -/
structure VSch (p : Program) where
  /-- The root global. -/
  g : Ident
  np : Nat
  /-- Pool `t`'s field, and the structs (for its rows' zero values). -/
  pool : Fin np → FieldCtx
  structs : List StructDef
  ni : Nat
  ixc : Fin ni → FieldCtx
  ix : (k : Fin ni) → VIx p (ixc k)
  own : Fin ni → Own np
  /-- The pool index `k`'s rows come from. -/
  elem : Fin ni → Fin np
  /-- The key field of an ordered index, and how its value is a key. -/
  keyF : Fin ni → Option Ident
  keyN : Fin ni → Value → Nat
  rootVals : List Ident
  rowVals : Fin np → List Ident
  /-- The inline arrays of pool `t`'s rows: field and length. -/
  inls : Fin np → List (Ident × Nat)
  inlVals : Fin np → Ident → List Ident
  /-- The arrays (`Tary`): each field and who owns its instances. -/
  tarys : List (FieldCtx × Own np) := []
  /-- The program makes no host call: its calls keep the trace and the host. -/
  hf : p.hostFree = true

/-- **A database.** -/
structure State (np ni : Nat) where
  live : Fin np → List Nat
  /-- Each pool's free list, head first: the rows it hands out next. -/
  free : Fin np → List Nat
  val : Obj → Ident → Value
  ix : Fin ni → Obj → List Nat
  /-- Each index instance's room: how many rows it holds without growing. -/
  cap : Fin ni → Obj → Nat
  /-- Each array instance's rows, its block, and how many rows its block holds. -/
  ary : FieldCtx → Obj → List Tary.Row := fun _ _ => []
  ablk : FieldCtx → Obj → Option Nat := fun _ _ => none
  amax : FieldCtx → Obj → Nat := fun _ _ => 0

namespace VSch

variable {p : Program} (V : VSch p)

/-- The root's path. -/
def gP : Path := ⟨.glob V.g, []⟩

/-- `o` owns an instance of index `k` in `s`. -/
def Owner (s : State V.np V.ni) (k : Fin V.ni) (o : Obj) : Prop :=
  match V.own k with
  | .root => o = .glob V.g
  | .rows t => ∃ b ∈ s.live t, o = .row b
  | .inl t f n => ∃ b ∈ s.live t, ∃ i < n, o = .inl (.blk b) f i

/-- `o` owns an instance of the array of owner kind `w` in `s`. -/
def OwnerK (s : State V.np V.ni) (w : Own V.np) (o : Obj) : Prop :=
  match w with
  | .root => o = .glob V.g
  | .rows t => ∃ b ∈ s.live t, o = .row b
  | .inl t f n => ∃ b ∈ s.live t, ∃ i < n, o = .inl (.blk b) f i

/-- `f` is a value field of the live object `o`. -/
def ValAt (s : State V.np V.ni) : Obj → Ident → Prop
  | .glob g, f => g = V.g ∧ f ∈ V.rootVals
  | .row b, f => ∃ t, b ∈ s.live t ∧ f ∈ V.rowVals t
  | .inl (.blk b) a i, f => ∃ t, b ∈ s.live t ∧ ∃ n, (a, n) ∈ V.inls t ∧ i < n ∧ f ∈ V.inlVals t a
  | _, _ => False

end VSch

/-- The object a row's path names. -/
def Obj.ofPath : Path → Obj
  | ⟨.blk b, []⟩ => .row b
  | _ => .glob ""

@[simp] theorem Obj.ofPath_rowP (b : Nat) : Obj.ofPath (rowP b) = .row b := rfl

namespace VSch

variable {p : Program} (V : VSch p)

/-- Index `k`'s keys in `s`: its key field's value on each row. -/
def key (s : State V.np V.ni) (k : Fin V.ni) : Path → Nat := fun q =>
  match V.keyF k with
  | none => 0
  | some f => V.keyN k (s.val (Obj.ofPath q) f)

/-- Index `k`'s spec under `s`'s keys. -/
abbrev spec (s : State V.np V.ni) (k : Fin V.ni) : Xref.IxSpec p (V.ixc k) := (V.ix k).S (V.key s k)

/-- Index `k`'s list at `o`, as its spec's view. -/
abbrev viewOf (s : State V.np V.ni) (k : Fin V.ni) (o : Obj) : (V.spec s k).V :=
  (V.ix k).tv (V.key s k) ((s.ix k o).map rowP)

/-- A leaf of pool `t`'s rows: a field that is no inline array, or a field of an inline element. -/
def LeafB (t : Fin V.np) : List PathStep → Bool
  | [.fld g] => !(V.inls t).any (fun a => a.1 == g)
  | [.fld a, .idx i, .fld _] => (V.inls t).any (fun x => x.1 == a && decide (i < x.2))
  | _ => false

/-- Pool `t`'s rows are flat: every leaf the clearing writes is a field, or a field of an inline element. -/
def flatB (t : Fin V.np) : Bool := (Tpool.Zw V.structs (V.pool t).elem).all (fun w => V.LeafB t w.1)

theorem flat_leaf {t : Fin V.np} (h : V.flatB t = true) : ∀ w ∈ Tpool.Zw V.structs (V.pool t).elem, V.LeafB t w.1 = true := by
  simpa [flatB] using h

/-- **Memory `m` holds the database `s`**, with the pools' free lists `F`. -/
structure AbsF (m : Mem) (s : State V.np V.ni) (F : Fin V.np → List Nat) : Prop where
  fresh : m.Fresh
  pool : ∀ t, Tpool.PoolRep (V.pool t) V.structs m V.gP (F t) (s.live t)
  freeN : ∀ t, F t = s.free t
  /-- Every live row of a pool with flat rows can be cleared (every leaf the clearing writes is
  there), so it can go back to its pool. -/
  clear : ∀ t, V.flatB t = true → ∀ b ∈ s.live t, Tpool.Clearable (V.pool t) V.structs m b
  nodup : ((List.finRange V.np).flatMap fun t => F t ++ s.live t).Nodup
  val : ∀ o f, V.ValAt s o f → rdP m o.path f = some (s.val o f)
  rep : ∀ k o, V.Owner s k o → (V.spec s k).Rep m o.path (V.viewOf s k o)
  empty : ∀ k o, ¬ V.Owner s k o → s.ix k o = []
  live : ∀ k o b, b ∈ s.ix k o → b ∈ s.live (V.elem k)
  uniq : ∀ k o o' b, b ∈ s.ix k o → b ∈ s.ix k o' → o = o'
  ready : ∀ k b, b ∈ s.live (V.elem k) → (∀ o, b ∉ s.ix k o) → (V.ix k).RReady (V.key s k) m (rowP b)
  room : ∀ k o, V.Owner s k o → (V.ix k).room m o.path = s.cap k o
  /-- Every array instance holds its rows in its block; different instances have different blocks. -/
  ary : ∀ c w, (c, w) ∈ V.tarys → ∀ o, V.OwnerK s w o →
    Tary.RepB c V.structs m o.path (s.ablk c o) (s.amax c o) (s.ary c o)
  /-- An array with a block has room for a row in it. -/
  apos : ∀ c w, (c, w) ∈ V.tarys → ∀ o b, V.OwnerK s w o → s.ablk c o = some b → 0 < s.amax c o
  aapart : ∀ c w c' w' o o' b, (c, w) ∈ V.tarys → (c', w') ∈ V.tarys → V.OwnerK s w o → V.OwnerK s w' o' →
    (c, o) ≠ (c', o') → s.ablk c o = some b → s.ablk c' o' ≠ some b
  apart : ∀ k o k' o', V.Owner s k o → V.Owner s k' o' → (k, o) ≠ (k', o') →
    ∀ w, (V.ix k).aux m o.path w → (V.ix k').aux m o'.path w → False

/-- **Memory `m` holds the database `s`.** -/
def Abs (m : Mem) (s : State V.np V.ni) : Prop := ∃ F, V.AbsF m s F

end VSch

end Amcc.View
