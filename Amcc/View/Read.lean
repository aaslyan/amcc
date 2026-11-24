import Amcc.View.Triple
import Amcc.Gen.RbtreeRest
import Amcc.Gen.WinmmProof
import Amcc.Gen.WheelProof
import Amcc.Gen.RangemapProof
import Amcc.Gen.UfindProof

/-!
# Reads, on the database

A read is a call that returns a value and leaves memory as it was. The rule
`vex_read` continues a client's block with the value in its destination
local and the same database. Each reftype's reads give the value on the view:

* `Llist`: `First` is the list's head, `Next(b)` the row after `b`;
* `Rbtree`: `First`, `Next(b)` likewise (the list is in key order), `Find(k)`
  the first row whose key is `k`;
* open `Thash`: `Find(k)` the row whose key is `k`;
* chained `Thash`, `unique:N`: `Find(k)` `NULL` exactly when no row has key
  `k`, else one that has it;
* `Bheap`: `First` a row whose key is least (which one is not specified).

Each takes the fact that index `k`'s spec is that reftype's (`hR`), which a
schema's file gives by `fun _ _ _ _ h => h`.
-/

namespace Amcc.View

open CSubset Amcc.Logic Amcc.Gen Amcc.Exec Amcc.Containers
open Amcc.Gen.Tpool (rowP)

variable {p : Program}

/-- `find?` reads its predicate on the list's elements only. -/
theorem find?_congr {α : Type} {P Q : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, P x = Q x) → l.find? P = l.find? Q
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.find?_cons, h a (by simp)]
    split
    · rfl
    · exact find?_congr (fun x hx => h x (by simp [hx]))

/-- `filter` reads its predicate on the list's elements only. -/
theorem filter_congr {α : Type} {P Q : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, P x = Q x) → l.filter P = l.filter Q
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.filter_cons, h a (by simp)]
    split
    · exact congrArg (a :: ·) (filter_congr (fun x hx => h x (by simp [hx])))
    · exact filter_congr (fun x hx => h x (by simp [hx]))

variable {q : Program} {T : Nat → Prop}
variable {V : VSch p} {s : State V.np V.ni} {loc : Env} {Q : State V.np V.ni → Env → Outcome → Prop}
  {as : List Stmt}

/-- **A read**: in every memory holding `s`, the call returns some `w` with `P w` and changes nothing. -/
def VSch.VRead (V : VSch p) (d : Nat) (s : State V.np V.ni) (f : Ident) (vs : List Value) (P : Value → Prop) :
    Prop :=
  ∀ m, V.Abs m s → ∃ w, callAt p d m f vs = .ok (m, some w) ∧ P w

/-- **Calling a read.** -/
theorem vex_read (hE : ExtOf p q) {d : Nat} {x f : Ident} {args : List Expr} {vs : List Value} {P : Value → Prop}
    (hx : (loc.get? x).isSome) (hargs : V.VArgs s loc args vs) (hr : V.VRead d s f vs P)
    (hk : ∀ w, P w → V.VEx q (cl q (d + 1)) as s (loc.set x w) Q T) :
    V.VEx q (cl q (d + 1)) (.call (some x) f args :: as) s loc Q T := by
  intro m hA
  obtain ⟨w, hc, hw⟩ := hr m hA
  obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hx
  exact vex_step (x_call_some hv0 (hargs m hA) (callAt_extOf hE hc)) ⟨rfl, rfl⟩ hA (hk w hw)

variable (hN : V.NamesOk) {k : Fin V.ni} {o : Obj} (ho : V.Owner s k o) (d : Nat)

section llist
open Amcc.Gen.Llist

variable (hR : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → Llist.Rep (V.ixc k) m o v)
include hN ho hR

theorem llist_first (hlk : lookupFun p ((V.ixc k).fn "First") = .ok (firstDef (V.ixc k))) :
    V.VRead d s ((V.ixc k).fn "First") (argsV (V.ixc k) o.path)
      (· = encP ((s.ix k o).map rowP).head?) := fun m ⟨_, hA⟩ =>
  ⟨_, rep_first hlk (V.ownerAt hN ho) (hR _ _ _ _ (hA.rep k o ho)) d, rfl⟩

theorem llist_next (hlk : lookupFun p ((V.ixc k).fn "Next") = .ok (nextDef (V.ixc k))) {b : Nat}
    (hb : b ∈ s.ix k o) :
    V.VRead d s ((V.ixc k).fn "Next") [.ptr (rowP b)]
      (· = encP (nextAfter ((s.ix k o).map rowP) (rowP b))) := fun m ⟨_, hA⟩ =>
  ⟨_, rep_next hlk (hR _ _ _ _ (hA.rep k o ho)) (List.mem_map_of_mem hb) d, rfl⟩

end llist

section rbtree
open Amcc.Gen.Rbtree Amcc.Gen.RbtreeC

variable {t : Tr} (hc : V.ixc k = t.c)
  (hR : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → Xref.RRep t key m o v)
include hN ho hc hR

theorem rbtree_first (hlk : lookupFun p (t.c.fn "First") = .ok (firstDef t.c)) :
    V.VRead d s (t.c.fn "First") (argsV t.c o.path) (· = encPtr ((s.ix k o).map rowP).head?) :=
  fun m ⟨_, hA⟩ => ⟨_, rep_first hlk (hc ▸ V.ownerAt hN ho) (hR _ _ _ _ (hA.rep k o ho)).1 d, rfl⟩

theorem rbtree_last (hlk : lookupFun p (t.c.fn "Last") = .ok (lastDef t.c)) :
    V.VRead d s (t.c.fn "Last") (argsV t.c o.path) (· = encPtr ((s.ix k o).map rowP).getLast?) :=
  fun m ⟨_, hA⟩ => ⟨_, rep_last hlk (hc ▸ V.ownerAt hN ho) (hR _ _ _ _ (hA.rep k o ho)).1 d, rfl⟩

theorem rbtree_next (hlk : lookupFun p (t.c.fn "Next") = .ok (nextDef t.c)) {b : Nat} (hb : b ∈ s.ix k o) :
    V.VRead d s (t.c.fn "Next") [.ptr (rowP b)] (· = encPtr (nextAfter ((s.ix k o).map rowP) (rowP b))) :=
  fun m ⟨_, hA⟩ => ⟨_, rep_next hlk (hR _ _ _ _ (hA.rep k o ho)).1 (List.mem_map_of_mem hb) d, rfl⟩

theorem rbtree_prev (hlk : lookupFun p (t.c.fn "Prev") = .ok (prevDef t.c)) {b : Nat} (hb : b ∈ s.ix k o) :
    V.VRead d s (t.c.fn "Prev") [.ptr (rowP b)] (· = encPtr (prevB none ((s.ix k o).map rowP) (rowP b))) :=
  fun m ⟨_, hA⟩ => ⟨_, rep_prev hlk (hR _ _ _ _ (hA.rep k o ho)).1 (List.mem_map_of_mem hb) d, rfl⟩

/-- `N`: the number of rows in the tree. -/
theorem rbtree_n (hlk : lookupFun p (t.c.fn "N") = .ok (nDef t.c)) :
    V.VRead d s (t.c.fn "N") (argsV t.c o.path) (· = .u32 (UInt32.ofNat (s.ix k o).length)) :=
  fun m ⟨_, hA⟩ => ⟨_, by
    have hr := rep_n hlk (hc ▸ V.ownerAt hN ho) (hR _ _ _ _ (hA.rep k o ho)).1 d
    simpa [List.length_map] using hr, rfl⟩

/-- `Find(key)`: the first row (in key order) whose key, as the view has it, is `kk`. -/
theorem rbtree_find (hv : t.Valid) (hok : TreeNamesOk p t)
    (hlk : lookupFun p (t.c.fn "Find") = .ok (findDef t.c t.key t.kt))
    {kv : Value} {kk : Nat} (hk : decKey t.kt (some kv) = some kk) :
    V.VRead (d + 1) s (t.c.fn "Find") (argsV t.c o.path ++ [kv])
      (· = encPtr (((s.ix k o).map rowP).find? (fun b => V.key s k b == kk))) := by
  intro m ⟨_, hA⟩
  obtain ⟨hr, hkeys, hlen⟩ := hR _ _ _ _ (hA.rep k o ho)
  refine ⟨_, rep_find hv hok hlk (hc ▸ V.ownerAt hN ho) hr hlen hk d, ?_⟩
  congr 1
  exact find?_congr (fun b hb => by rw [hkeys b hb])

/-- `FirstGe(key)`: the first row (in key order) whose key, as the view has it, is at least `kk`. -/
theorem rbtree_firstGe (hv : t.Valid) (hok : TreeNamesOk p t)
    (hlk : lookupFun p (t.c.fn "FirstGe") = .ok (firstGeDef t.c t.kt))
    {kv : Value} {kk : Nat} (hk : decKey t.kt (some kv) = some kk) :
    V.VRead (d + 1) s (t.c.fn "FirstGe") (argsV t.c o.path ++ [kv])
      (· = encPtr (((s.ix k o).map rowP).find? (fun b => decide (kk ≤ V.key s k b)))) := by
  intro m ⟨_, hA⟩
  obtain ⟨hr, hkeys, hlen⟩ := hR _ _ _ _ (hA.rep k o ho)
  refine ⟨_, rep_firstGe hv hok hlk (hc ▸ V.ownerAt hN ho) hr hlen hk d, ?_⟩
  congr 1
  exact find?_congr (fun b hb => by rw [hkeys b hb])

/-- `LastLt(key)`: the last row (in key order) whose key, as the view has it, is below `kk`. -/
theorem rbtree_lastLt (hv : t.Valid) (hok : TreeNamesOk p t)
    (hlk : lookupFun p (t.c.fn "LastLt") = .ok (lastLtDef t.c t.kt))
    {kv : Value} {kk : Nat} (hk : decKey t.kt (some kv) = some kk) :
    V.VRead (d + 1) s (t.c.fn "LastLt") (argsV t.c o.path ++ [kv])
      (· = encPtr ((((s.ix k o).map rowP).filter (fun b => decide (V.key s k b < kk))).getLast?)) := by
  intro m ⟨_, hA⟩
  obtain ⟨hr, hkeys, hlen⟩ := hR _ _ _ _ (hA.rep k o ho)
  refine ⟨_, rep_lastLt hv hok hlk (hc ▸ V.ownerAt hN ho) hr hlen hk d, ?_⟩
  congr 2
  exact filter_congr (fun b hb => by rw [hkeys b hb])

end rbtree

section ohash
open Amcc.Gen.OhashC Amcc.Gen.RbtreeC

variable {t : Oh} (hc : V.ixc k = t.c)
  (hR : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → t.Rep m o v)
  (hkv : t.key ∈ V.rowVals (V.elem k))
include hN ho hc hR hkv

/-- `Find(key)`: the row whose key, as the view has it, is `kk` (`NULL` if none). -/
theorem ohash_find (hlk : lookupFun p (t.c.fn "Find") = .ok (Ohash.findDef t.c t.key t.kt))
    (hlkH : lookupFun p (t.c.fn "Hash") = .ok (Thash.hashDef t.c t.kt))
    {kv : Value} {kk : Nat} (hk : decKey t.kt (some kv) = some kk) :
    V.VRead (d + 1) s (t.c.fn "Find") (argsV t.c o.path ++ [kv])
      (· = encPtr (((s.ix k o).map rowP).find?
        (fun r => decKey t.kt (some (s.val (Obj.ofPath r) t.key)) == some kk))) := by
  intro m ⟨_, hA⟩
  refine ⟨_, t.find_spec hlk hlkH (hc ▸ V.ownerAt hN ho) (hR _ _ _ _ (hA.rep k o ho)) hk d, ?_⟩
  congr 1
  refine find?_congr (fun r hr => ?_)
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
  have hv : rdP m (rowP b) t.key = some (s.val (.row b) t.key) :=
    field_read hA (y := .row b) ⟨V.elem k, hA.live k o b hb, hkv⟩
  simp only [Oh.keyN, Obj.ofPath_rowP, hv]

end ohash

section thashNu
open Amcc.Gen.ThashC Amcc.Gen.RbtreeC

variable {t : Th} (hc : V.ixc k = t.c)
  (hR : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → (t.toGU false).Rep m o v)
  (hkv : t.key ∈ V.rowVals (V.elem k))
include hN ho hc hR hkv

/-- `Find(key)`, `unique:N` (card `thash-g-ixspec`): `NULL` exactly when no
row of the view has key `kk`, else a row of the view that has it. -/
theorem thash_find_nu (hlk : lookupFun p (t.c.fn "Find") = .ok (Thash.findDef t.c t.key t.kt))
    (hlkH : lookupFun p (t.c.fn "Hash") = .ok (Thash.hashDef t.c t.kt))
    {kv : Value} {kk : Nat} (hk : decKey t.kt (some kv) = some kk) :
    V.VRead (d + 1) s (t.c.fn "Find") (argsV t.c o.path ++ [kv]) (fun w =>
      (w = .null ↔ ∀ b ∈ s.ix k o, decKey t.kt (some (s.val (.row b) t.key)) ≠ some kk) ∧
      ∀ r, w = .ptr r → ∃ b ∈ s.ix k o, r = rowP b ∧ decKey t.kt (some (s.val (.row b) t.key)) = some kk) := by
  intro m ⟨_, hA⟩
  obtain ⟨x, hcall, hx0, hx1⟩ := (t.toGU false).find_spec_nu (kty := .scalar t.kt) hlk (t.findCodeU false hlkH)
    (show OwnerAt t.c o.path from hc ▸ V.ownerAt hN ho) (hR _ _ _ _ (hA.rep k o ho)) hk d
  have hv : ∀ b ∈ s.ix k o, (t.toGU false).kr.get m (rowP b) = decKey t.kt (some (s.val (.row b) t.key)) :=
    fun b hb => by
      have hr : rdP m (rowP b) t.key = some (s.val (.row b) t.key) :=
        field_read hA (y := .row b) ⟨V.elem k, hA.live k o b hb, hkv⟩
      show decKey t.kt (rdP m (rowP b) t.key) = _
      rw [hr]
  refine ⟨encPtr x, hcall, ⟨fun h b hb e => ?_, fun h => ?_⟩, fun r hr => ?_⟩
  · cases x with
    | none => exact hx0.mp rfl (rowP b) (List.mem_map_of_mem hb) (by rw [hv b hb]; exact e)
    | some _ => cases h
  · have : x = none := hx0.mpr (fun r hr e => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
      exact h b hb (by rw [← hv b hb]; exact e))
    rw [this]; rfl
  · cases x with
    | none => cases hr
    | some r' =>
      cases hr
      obtain ⟨hm, he⟩ := hx1 _ rfl
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
      exact ⟨b, hb, rfl, by rw [← hv b hb]; exact he⟩

end thashNu

section bheap
open Amcc.Gen.BheapC Amcc.Gen.RbtreeC

variable {t : Bh} (hc : V.ixc k = t.c)
  (hR : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → t.Rep m o v)
  (hkv : t.key ∈ V.rowVals (V.elem k))
include hN ho hc hR hkv

/-- A row's heap key, as the view has it. -/
def VSch.bhKey (t : Bh) (s : State V.np V.ni) (b : Nat) : Nat := (decKey t.kt (some (s.val (.row b) t.key))).getD 0

/-- `First`: `NULL` on an empty heap, else a member whose key is least. -/
theorem bheap_first (hlk : lookupFun p (t.c.fn "First") = .ok (Bheap.firstDef t.c)) :
    V.VRead d s (t.c.fn "First") (argsV t.c o.path) (fun w =>
      (s.ix k o = [] ∧ w = .null) ∨
      ∃ b ∈ s.ix k o, w = .ptr (rowP b) ∧ ∀ r ∈ s.ix k o, V.bhKey t s b ≤ V.bhKey t s r) := by
  intro m ⟨_, hA⟩
  obtain ⟨w, hcall, hw⟩ := t.first_spec hlk (hc ▸ V.ownerAt hN ho) (hR _ _ _ _ (hA.rep k o ho)) d
  have hkf : ∀ b ∈ s.ix k o, t.kf m (rowP b) = V.bhKey t s b := fun b hb => by
    have hv : rdP m (rowP b) t.key = some (s.val (.row b) t.key) :=
      field_read hA (y := .row b) ⟨V.elem k, hA.live k o b hb, hkv⟩
    simp only [Bh.kf, Bh.keyN, VSch.bhKey, hv]
  refine ⟨w, hcall, ?_⟩
  rcases hw with ⟨he, rfl⟩ | ⟨q, hq, rfl, hmin⟩
  · exact Or.inl ⟨List.map_eq_nil_iff.mp he, rfl⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
    exact Or.inr ⟨b, hb, rfl, fun r hr => by
      rw [← hkf b hb, ← hkf r hr]; exact hmin _ (List.mem_map_of_mem hr)⟩

end bheap

section winmm
open Amcc.Gen.Winmm

/-- `Best`: on a `VSch` state holding `Winmm.WRep cfg m o.path val qs`, returns
`(mono cfg.isMax val qs).head?` with memory unchanged (card `winmm`). -/
theorem winmm_best {cfg : Winmm.Cfg} (hv : cfg.Valid)
    (hlk : lookupFun p (cfg.c.fn "Best") = .ok (bestDef cfg))
    (hlkF : lookupFun p (cfg.mc.fn "First") = .ok (Llist.firstDef cfg.mc))
    {o : Path} (hown : OwnerAt cfg.c o) {val : Path → Nat} {qs : List Path}
    (hW : ∀ m, V.Abs m s → WRep cfg m o val qs) :
    V.VRead (d + 1) s (cfg.c.fn "Best") (argsV cfg.c o)
      (· = Llist.encP (mono cfg.isMax val qs).head?) := fun m hA =>
  ⟨_, best_spec hv hlk hlkF hown (hW m hA) d, rfl⟩

end winmm

section wheel
open Amcc.Gen.Wheel

/-- `NextDue`: on a `VSch` state holding `Wheel.WRep cfg m o due now v`, returns
`minDue due v` (`2^64 - 1` when `v = []`) with memory unchanged (card `wheel`). -/
theorem wheel_nextDue {cfg : Wheel.Cfg} (hv : cfg.Valid)
    (hlk : lookupFun p (cfg.c.fn "NextDue") = .ok (nextDueDef cfg))
    (hlkQ : lookupFun p (cfg.c.fn "qFind") = .ok (Inlary.qFindDef cfg.c))
    (hlkF : lookupFun p (cfg.lc.fn "First") = .ok (Llist.firstDef cfg.lc))
    {o : Path} (hown : OwnerAt cfg.c o) {due : Path → Nat} {now : Nat} {v : List Path}
    (hW : ∀ m, V.Abs m s → WRep cfg m o due now v) :
    V.VRead (d + 1) s (cfg.c.fn "NextDue") (argsV cfg.c o)
      (· = .u64 (UInt64.ofNat (minDue due v))) := fun m hA =>
  ⟨_, nextDue_spec hv hlk hlkQ hlkF hown (hW m hA) d, rfl⟩

/-- `PendingN`: on a `VSch` state holding `Wheel.WRep cfg m o due now v`, returns
`v.length` with memory unchanged (card `wheel`). -/
theorem wheel_pendingN {cfg : Wheel.Cfg}
    (hlk : lookupFun p (cfg.c.fn "PendingN") = .ok (nDef cfg))
    {o : Path} (hown : OwnerAt cfg.c o) {due : Path → Nat} {now : Nat} {v : List Path}
    (hW : ∀ m, V.Abs m s → WRep cfg m o due now v) :
    V.VRead d s (cfg.c.fn "PendingN") (argsV cfg.c o)
      (· = .u32 (UInt32.ofNat v.length)) := fun m hA =>
  ⟨_, n_spec hlk hown (hW m hA) d, rfl⟩

end wheel

section rangemap
open Amcc.Gen.Rangemap Amcc.Gen.RbtreeC

/-- `FindCover`: on a `VSch` state holding `Rangemap.RRep cfg m o lo hi zs`, returns
`zs.find? (covers lo hi x)` with memory unchanged (card `rangemap`). -/
theorem range_findCover {cfg : Rangemap.Cfg} (hv : cfg.Valid) (hok : TreeNamesOk p cfg.toTr)
    (hlk : lookupFun p (cfg.c.fn "FindCover") = .ok (findCoverDef cfg))
    (hlkFG : lookupFun p (cfg.c.fn "FirstGe") = .ok (Rbtree.firstGeDef cfg.c cfg.vt))
    (hlkP : lookupFun p (cfg.c.fn "Prev") = .ok (Rbtree.prevDef cfg.c))
    (hlkL : lookupFun p (cfg.c.fn "Last") = .ok (Rbtree.lastDef cfg.c))
    {o : Path} (hown : OwnerAt cfg.c o) {lo hi : Path → Nat} {zs : List Path}
    (hR : ∀ m, V.Abs m s → RRep cfg m o lo hi zs) (hc : zs.length + 1 < 2 ^ 32)
    {xv : Value} {x : Nat} (hx : decKey cfg.vt (some xv) = some x) :
    V.VRead (d + 2) s (cfg.c.fn "FindCover") (argsV cfg.c o ++ [xv])
      (· = encPtr (zs.find? (covers lo hi x))) := fun m hA =>
  ⟨_, findCover_spec hv hok hlk hlkFG hlkP hlkL hown (hR m hA) hc hx d, rfl⟩

/-- `FirstOverlap`: on a `VSch` state holding `Rangemap.RRep cfg m o lo hi zs`, returns
`zs.find? (meets lo hi a b)` with memory unchanged (card `rangemap`). -/
theorem range_firstOverlap {cfg : Rangemap.Cfg} (hv : cfg.Valid) (hok : TreeNamesOk p cfg.toTr)
    (hlk : lookupFun p (cfg.c.fn "FirstOverlap") = .ok (firstOverlapDef cfg))
    (hlkFG : lookupFun p (cfg.c.fn "FirstGe") = .ok (Rbtree.firstGeDef cfg.c cfg.vt))
    (hlkP : lookupFun p (cfg.c.fn "Prev") = .ok (Rbtree.prevDef cfg.c))
    (hlkL : lookupFun p (cfg.c.fn "Last") = .ok (Rbtree.lastDef cfg.c))
    {o : Path} (hown : OwnerAt cfg.c o) {lo hi : Path → Nat} {zs : List Path}
    (hR : ∀ m, V.Abs m s → RRep cfg m o lo hi zs) (hc : zs.length + 1 < 2 ^ 32)
    {av bv : Value} {a b : Nat}
    (ha : decKey cfg.vt (some av) = some a) (hb : decKey cfg.vt (some bv) = some b) :
    V.VRead (d + 2) s (cfg.c.fn "FirstOverlap") (argsV cfg.c o ++ [av, bv])
      (· = encPtr (zs.find? (meets lo hi a b))) := fun m hA =>
  ⟨_, firstOverlap_spec hv hok hlk hlkFG hlkP hlkL hown (hR m hA) hc ha hb d, rfl⟩

end rangemap

section ufind
open Amcc.Gen.Ufind

/-- `Root`: on a `VSch` state holding `Ufind.Rep c m o v`, returns the unique class
representative `rootOf c m q` with memory unchanged (card `ufind`). -/
theorem ufind_root {c : FieldCtx}
    (hlk : lookupFun p (c.fn "Root") = .ok (rootDef c))
    {o q : Path} (hown : OwnerAt c o) {v : List (List Path)}
    (hU : ∀ m, V.Abs m s → Rep c m o v) (hq : q ∈ members v)
    {r : Path} (hr : ∀ m, V.Abs m s → rootOf c m q = r) :
    V.VRead d s (c.fn "Root") (argsV c o ++ [.ptr q]) (· = .ptr r) := fun m hA =>
  ⟨_, by rw [← hr m hA]; exact root_spec c p hlk hown (hU m hA) hq d, rfl⟩

/-- `N`: on a `VSch` state holding `Ufind.Rep c m o v`, returns `(members v).length`
with memory unchanged (card `ufind`). -/
theorem ufind_n {c : FieldCtx}
    (hlk : lookupFun p (c.fn "N") = .ok (nDef c))
    {o : Path} (hown : OwnerAt c o) {v : List (List Path)}
    (hU : ∀ m, V.Abs m s → Rep c m o v) :
    V.VRead d s (c.fn "N") (argsV c o) (· = .u32 (UInt32.ofNat (members v).length)) := fun m hA =>
  ⟨_, n_spec c p hlk hown (hU m hA) d, rfl⟩

/-- `NClass`: on a `VSch` state holding `Ufind.Rep c m o v`, returns `v.length`
with memory unchanged (card `ufind`). -/
theorem ufind_nclass {c : FieldCtx}
    (hlk : lookupFun p (c.fn "NClass") = .ok (nclassDef c))
    {o : Path} (hown : OwnerAt c o) {v : List (List Path)}
    (hU : ∀ m, V.Abs m s → Rep c m o v) :
    V.VRead d s (c.fn "NClass") (argsV c o) (· = .u32 (UInt32.ofNat v.length)) := fun m hA =>
  ⟨_, nclass_spec c p hlk hown (hU m hA) d, rfl⟩

end ufind

end Amcc.View
