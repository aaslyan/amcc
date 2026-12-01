import Amcc.View.Obj
import Amcc.View.Ix
import Amcc.Gen.TpoolProof
import Amcc.Gen.DeleteProof
import Amcc.Gen.TaryWrite
import Amcc.Gen.SmallstrProof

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

/-- Who owns an index's, array's, or pool's instances. -/
inductive Own (np : Nat) where
  /-- The root global: one instance. -/
  | root
  /-- Each element `i < n` of the root global's inline array `f`. -/
  | rootInl (f : Ident) (n : Nat)
  /-- Embedded struct chain `g.f.fs...` inside the root global: one instance. -/
  | rootSub (f : Ident) (fs : List Ident)
  /-- Each live row of pool `t`. -/
  | rows (t : Fin np)
  /-- Each element `i < n` of the inline array `f` of each live row of pool `t`. -/
  | inl (t : Fin np) (f : Ident) (n : Nat)
  /-- Embedded struct chain `row.f.fs...` inside each live row of pool `t`. -/
  | sub (t : Fin np) (f : Ident) (fs : List Ident)
  deriving DecidableEq, Repr

/-- The parent pool referenced by an owner kind (`none` for root-anchored owners). -/
def Own.parentPool {np : Nat} : Own np → Option (Fin np)
  | .root          => none
  | .rootInl _ _   => none
  | .rootSub _ _   => none
  | .rows t        => some t
  | .inl t _ _     => some t
  | .sub t _ _     => some t

/-- **The view of a generated program.** -/
structure VSch (p : Program) where
  /-- The root global. -/
  g : Ident
  np : Nat
  /-- Pool `t`'s field, and the structs (for its rows' zero values). -/
  pool : Fin np → FieldCtx
  /-- Who owns pool `t`'s instances (defaults to `.root` for root-only schemas). -/
  poolOwn : Fin np → Own np := fun _ => .root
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
  /-- The inline arrays of the root global: field and length. -/
  rootInls : List (Ident × Nat) := []
  /-- Prefix-closed non-empty embedded struct chains inside the root global. -/
  rootSubs : List (List Ident) := []
  /-- The inline arrays of pool `t`'s rows: field and length. -/
  inls : Fin np → List (Ident × Nat)
  /-- Prefix-closed non-empty embedded struct chains inside pool `t`'s rows. -/
  subs : Fin np → List (List Ident) := fun _ => []
  /-- Value fields of the elements of root inline array `a`. -/
  rootInlVals : Ident → List Ident := fun _ => []
  /-- Value fields of the root embedded struct at chain `p`. -/
  rootSubVals : List Ident → List Ident := fun _ => []
  inlVals : Fin np → Ident → List Ident
  /-- Value fields of pool `t`'s embedded struct at chain `p`. -/
  subVals : Fin np → List Ident → List Ident := fun _ _ => []
  /-- The arrays (`Tary`): each field and who owns its instances. -/
  tarys : List (FieldCtx × Own np) := []
  /-- Tracked `rpascal` `Smallstr` fields `(fld, cap)` on pool `t`'s rows (e.g. string hash keys). -/
  strFlds : Fin np → List (Ident × Nat) := fun _ => []
  /-- The program makes no host call: its calls keep the trace and the host. -/
  hf : p.hostFree = true

/-- **A database.** -/
structure State (np ni : Nat) where
  /-- Each pool's live rows at each owner object. -/
  live : Fin np → Obj → List Nat
  /-- Each pool's free list at each owner object, head first: the rows it hands out next. -/
  free : Fin np → Obj → List Nat
  val : Obj → Ident → Value
  /-- Tracked `rpascal` `Smallstr` byte-string field values (defaults to `[]`). -/
  sval : Obj → Ident → List UInt8 := fun _ _ => []
  ix : Fin ni → Obj → List Nat
  /-- Each index instance's room: how many rows it holds without growing. -/
  cap : Fin ni → Obj → Nat
  /-- Each index instance's backing array block (`none` when unallocated or non-growing). -/
  iblk : Fin ni → Obj → Option Nat := fun _ _ => none
  /-- Each array instance's rows, its block, and how many rows its block holds. -/
  ary : FieldCtx → Obj → List Tary.Row := fun _ _ => []
  ablk : FieldCtx → Obj → Option Nat := fun _ _ => none
  amax : FieldCtx → Obj → Nat := fun _ _ => 0

namespace VSch

variable {p : Program} (V : VSch p)

/-- The root's path. -/
def gP : Path := ⟨.glob V.g, []⟩

/-- Fuel-bounded enumeration of all live rows of pool `t` across all live owners.
Under `PoolOrd` (`parentPool < t`), fuel `t.val + 1` is exact; when `poolOwn t = .root`,
`allLiveFuel live (fuel + 1) t` is definitionally `live t (.glob V.g)`.
Taking `live` directly makes `allLive` definitionally invariant under updates that keep `s.live`. -/
def allLiveFuel (live : Fin V.np → Obj → List Nat) : Nat → Fin V.np → List Nat
  | 0, _ => []
  | fuel + 1, t =>
    match V.poolOwn t with
    | .root => live t (.glob V.g)
    | .rootInl f n => (List.range n).flatMap fun i => live t (.inl (.glob V.g) f i)
    | .rootSub f fs => live t (.sub (.glob V.g) f fs)
    | .rows pt => (allLiveFuel live fuel pt).flatMap fun b => live t (.row b)
    | .inl pt f n => (allLiveFuel live fuel pt).flatMap fun b =>
        (List.range n).flatMap fun i => live t (.inl (.blk b) f i)
    | .sub pt f fs => (allLiveFuel live fuel pt).flatMap fun b => live t (.sub (.blk b) f fs)

/-- Computable list of all live rows of pool `t` across all live owners of `t`.
When `V.poolOwn t = .root`, definitionally equal to `s.live t (.glob V.g)`. -/
def allLive (s : State V.np V.ni) (t : Fin V.np) : List Nat :=
  V.allLiveFuel s.live (t.val + 1) t

/-- Computable list of all live owner objects of kind `w`. -/
def ownersOf (s : State V.np V.ni) : Own V.np → List Obj
  | .root          => [.glob V.g]
  | .rootInl f n   => (List.range n).map fun i => .inl (.glob V.g) f i
  | .rootSub f fs  => [.sub (.glob V.g) f fs]
  | .rows t        => (V.allLive s t).map .row
  | .inl t f n     => (V.allLive s t).flatMap fun b => (List.range n).map fun i => .inl (.blk b) f i
  | .sub t f fs    => (V.allLive s t).map fun b => .sub (.blk b) f fs

/-- Pool ownership is acyclic in topological index order (`parentPool < t`). -/
def PoolOrd : Prop :=
  ∀ t : Fin V.np, ∀ pt, (V.poolOwn t).parentPool = some pt → pt.val < t.val

theorem allLive_root (s : State V.np V.ni) {t : Fin V.np} (h : V.poolOwn t = .root) :
    V.allLive s t = s.live t (.glob V.g) := by
  unfold allLive allLiveFuel; rw [h]

theorem allLiveFuel_eq_of_ge (hord : V.PoolOrd) (live : Fin V.np → Obj → List Nat) :
    ∀ (k : Nat) (t : Fin V.np) (fuel : Nat), t.val < k → t.val + 1 ≤ fuel →
      V.allLiveFuel live fuel t = V.allLiveFuel live (t.val + 1) t
  | 0, _, _, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | k + 1, t, fuel, hlt, hge => by
    cases fuel with
    | zero => omega
    | succ fuel' =>
      unfold allLiveFuel
      cases hpo : V.poolOwn t with
      | root | rootInl _ _ | rootSub _ _ => rfl
      | rows pt =>
        have hltp : pt.val < t.val := hord t pt (by simp [hpo, Own.parentPool])
        dsimp only
        rw [allLiveFuel_eq_of_ge hord live k pt fuel' (by omega) (by omega),
            allLiveFuel_eq_of_ge hord live k pt t.val (by omega) (by omega)]
      | inl pt f n =>
        have hltp : pt.val < t.val := hord t pt (by simp [hpo, Own.parentPool])
        dsimp only
        rw [allLiveFuel_eq_of_ge hord live k pt fuel' (by omega) (by omega),
            allLiveFuel_eq_of_ge hord live k pt t.val (by omega) (by omega)]
      | sub pt f fs =>
        have hltp : pt.val < t.val := hord t pt (by simp [hpo, Own.parentPool])
        dsimp only
        rw [allLiveFuel_eq_of_ge hord live k pt fuel' (by omega) (by omega),
            allLiveFuel_eq_of_ge hord live k pt t.val (by omega) (by omega)]

theorem allLive_eq_flatMap (hord : V.PoolOrd) (s : State V.np V.ni) (t : Fin V.np) :
    V.allLive s t = (V.ownersOf s (V.poolOwn t)).flatMap (fun o => s.live t o) := by
  unfold allLive allLiveFuel
  cases hpo : V.poolOwn t with
  | root => simp [ownersOf]
  | rootInl f n => simp [ownersOf, List.flatMap_map]
  | rootSub f fs => simp [ownersOf]
  | rows pt =>
    have hltp : pt.val < t.val := hord t pt (by simp [hpo, Own.parentPool])
    dsimp only
    simp only [ownersOf, List.flatMap_map]
    rw [allLiveFuel_eq_of_ge V hord s.live V.np pt t.val pt.isLt (by omega)]
    rfl
  | inl pt f n =>
    have hltp : pt.val < t.val := hord t pt (by simp [hpo, Own.parentPool])
    dsimp only
    simp only [ownersOf, List.flatMap_assoc, List.flatMap_map]
    rw [allLiveFuel_eq_of_ge V hord s.live V.np pt t.val pt.isLt (by omega)]
    rfl
  | sub pt f fs =>
    have hltp : pt.val < t.val := hord t pt (by simp [hpo, Own.parentPool])
    dsimp only
    simp only [ownersOf, List.flatMap_map]
    rw [allLiveFuel_eq_of_ge V hord s.live V.np pt t.val pt.isLt (by omega)]
    rfl

/-- `o` owns an instance of index `k` in `s`. -/
def Owner (s : State V.np V.ni) (k : Fin V.ni) (o : Obj) : Prop :=
  match V.own k with
  | .root          => o = .glob V.g
  | .rootInl f n   => ∃ i < n, o = .inl (.glob V.g) f i
  | .rootSub f fs  => o = .sub (.glob V.g) f fs
  | .rows t        => ∃ b ∈ V.allLive s t, o = .row b
  | .inl t f n     => ∃ b ∈ V.allLive s t, ∃ i < n, o = .inl (.blk b) f i
  | .sub t f fs    => ∃ b ∈ V.allLive s t, o = .sub (.blk b) f fs

/-- `o` owns an instance of a container of owner kind `w` in `s`. -/
def OwnerK (s : State V.np V.ni) (w : Own V.np) (o : Obj) : Prop :=
  match w with
  | .root          => o = .glob V.g
  | .rootInl f n   => ∃ i < n, o = .inl (.glob V.g) f i
  | .rootSub f fs  => o = .sub (.glob V.g) f fs
  | .rows t        => ∃ b ∈ V.allLive s t, o = .row b
  | .inl t f n     => ∃ b ∈ V.allLive s t, ∃ i < n, o = .inl (.blk b) f i
  | .sub t f fs    => ∃ b ∈ V.allLive s t, o = .sub (.blk b) f fs

theorem mem_ownersOf_iff' (s : State V.np V.ni) (w : Own V.np) (o : Obj) :
    o ∈ V.ownersOf s w ↔ V.OwnerK s w o := by
  cases w with
  | root => simp [ownersOf, OwnerK]
  | rootInl f n =>
    simp only [ownersOf, OwnerK, List.mem_map, List.mem_range]
    exact ⟨fun ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩, fun ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩⟩
  | rootSub f fs => simp [ownersOf, OwnerK]
  | rows t =>
    simp only [ownersOf, OwnerK, List.mem_map]
    exact ⟨fun ⟨b, hb, h⟩ => ⟨b, hb, h.symm⟩, fun ⟨b, hb, h⟩ => ⟨b, hb, h.symm⟩⟩
  | inl t f n =>
    simp only [ownersOf, OwnerK, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨fun ⟨b, hb, i, hi, h⟩ => ⟨b, hb, i, hi, h.symm⟩, fun ⟨b, hb, i, hi, h⟩ => ⟨b, hb, i, hi, h.symm⟩⟩
  | sub t f fs =>
    simp only [ownersOf, OwnerK, List.mem_map]
    exact ⟨fun ⟨b, hb, h⟩ => ⟨b, hb, h.symm⟩, fun ⟨b, hb, h⟩ => ⟨b, hb, h.symm⟩⟩

theorem mem_allLive_iff (hord : V.PoolOrd) (s : State V.np V.ni) (t : Fin V.np) (b : Nat) :
    b ∈ V.allLive s t ↔ ∃ o, V.OwnerK s (V.poolOwn t) o ∧ b ∈ s.live t o := by
  rw [allLive_eq_flatMap V hord s t, List.mem_flatMap]
  simp only [mem_ownersOf_iff' V s]

/-- `f` is a value field of the live object `o`. -/
def ValAt (s : State V.np V.ni) : Obj → Ident → Prop
  | .glob g, f => g = V.g ∧ f ∈ V.rootVals
  | .inl (.glob g) a i, f => g = V.g ∧ ∃ n, (a, n) ∈ V.rootInls ∧ i < n ∧ f ∈ V.rootInlVals a
  | .sub (.glob g) f1 fs, f => g = V.g ∧ (f1 :: fs) ∈ V.rootSubs ∧ f ∈ V.rootSubVals (f1 :: fs)
  | .row b, f => ∃ t, b ∈ V.allLive s t ∧ f ∈ V.rowVals t
  | .inl (.blk b) a i, f => ∃ t, b ∈ V.allLive s t ∧ ∃ n, (a, n) ∈ V.inls t ∧ i < n ∧ f ∈ V.inlVals t a
  | .sub (.blk b) f1 fs, f => ∃ t, b ∈ V.allLive s t ∧ (f1 :: fs) ∈ V.subs t ∧ f ∈ V.subVals t (f1 :: fs)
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

/-- Extract field names if every step in `st` is `.fld`. -/
def asFlds : List PathStep → Option (List Ident)
  | [] => some []
  | .fld f :: rest => (asFlds rest).map (f :: ·)
  | .idx _ :: _ => none

/-- A leaf of pool `t`'s rows: a top-level non-inline/non-sub/non-str field, a byte of a
tracked `Smallstr` field, a field of an inline element, or a field inside a declared
embedded struct chain. -/
def LeafB (t : Fin V.np) : List PathStep → Bool
  | [.fld g] => !(V.inls t).any (fun a => a.1 == g) && !(V.subs t).contains [g] &&
      !(V.strFlds t).any (fun x => x.1 == g)
  | [.fld f, .idx i] => (V.strFlds t).any (fun x => x.1 == f && decide (i < x.2 + 1))
  | [.fld a, .idx i, .fld _] => (V.inls t).any (fun x => x.1 == a && decide (i < x.2))
  | st =>
    match asFlds st with
    | some fs =>
      if fs.length ≥ 2 then
        (V.subs t).contains fs.dropLast && !(V.subs t).contains fs
      else false
    | none => false

/-- Pool `t`'s rows are flat: every leaf the clearing writes is a field, or a field of an inline element. -/
def flatB (t : Fin V.np) : Bool := (Tpool.Zw V.structs (V.pool t).elem).all (fun w => V.LeafB t w.1)

theorem flat_leaf {t : Fin V.np} (h : V.flatB t = true) : ∀ w ∈ Tpool.Zw V.structs (V.pool t).elem, V.LeafB t w.1 = true := by
  simpa [flatB] using h

/-- Flat list of every free and live row across every pool and every live pool owner. -/
def poolRows (s : State V.np V.ni) (F : Fin V.np → Obj → List Nat) : List Nat :=
  (List.finRange V.np).flatMap fun t =>
    (V.ownersOf s (V.poolOwn t)).flatMap fun o => F t o ++ s.live t o

/-- **Memory `m` holds the database `s`**, with the pools' free lists `F`. -/
structure AbsF (m : Mem) (s : State V.np V.ni) (F : Fin V.np → Obj → List Nat) : Prop where
  fresh : m.Fresh
  pool : ∀ t o, V.OwnerK s (V.poolOwn t) o → Tpool.PoolRep (V.pool t) V.structs m o.path (F t o) (s.live t o)
  pempty : ∀ t o, ¬ V.OwnerK s (V.poolOwn t) o → F t o = [] ∧ s.live t o = []
  freeN : ∀ t o, F t o = s.free t o
  /-- Every live row of a pool with flat rows can be cleared (every leaf the clearing writes is
  there), so it can go back to its pool. -/
  clear : ∀ t, V.flatB t = true → ∀ b ∈ V.allLive s t, Tpool.Clearable (V.pool t) V.structs m b
  nodup : (V.poolRows s F).Nodup
  val : ∀ o f, V.ValAt s o f → rdP m o.path f = some (s.val o f)
  /-- Every free row of pool `t` keeps its tracked `Smallstr` byte-array slot of length `N + 1`. -/
  sbytes : ∀ t o b, V.OwnerK s (V.poolOwn t) o → b ∈ F t o → ∀ f N, (f, N) ∈ V.strFlds t →
    ∃ vs, rdP m (rowP b) f = some (.arr vs) ∧ vs.length = N + 1
  /-- Every live row of pool `t` represents its tracked `Smallstr` fields as `s.sval (.row b) f`. -/
  sval : ∀ t b, b ∈ V.allLive s t → ∀ f N, (f, N) ∈ V.strFlds t →
    Smallstr.Rep f N m (rowP b) (s.sval (.row b) f)
  rep : ∀ k o, V.Owner s k o → (V.spec s k).Rep m o.path (V.viewOf s k o)
  empty : ∀ k o, ¬ V.Owner s k o → s.ix k o = []
  live : ∀ k o b, b ∈ s.ix k o → b ∈ V.allLive s (V.elem k)
  uniq : ∀ k o o' b, b ∈ s.ix k o → b ∈ s.ix k o' → o = o'
  ready : ∀ k b, b ∈ V.allLive s (V.elem k) → (∀ o, b ∉ s.ix k o) → (V.ix k).RReady (V.key s k) m (rowP b)
  room : ∀ k o, V.Owner s k o → (V.ix k).room m o.path = s.cap k o
  iblk : ∀ k o, V.Owner s k o → (V.ix k).blk m o.path = s.iblk k o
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
