import Amcc.Containers.IList.Checks
import Amcc.Containers.OrdList.Checks
import Amcc.Containers.OrdList.Footprint
import Amcc.Containers.HashIdx.Checks
import Amcc.Containers.HashIdx.Footprint

/-!
# The book: its containers side by side

One order row sits in its level's queue, in the order index and possibly in
the stop list; one level row is a node of its side and the parent of its
queue; the database row is the parent of both sides, the index and the stop
list. Each container writes inside its footprint and reads inside its
representation's (`Writes`, `Reads`, `Amcc/Lens.lean`), so an operation of
one keeps every other when their field names differ (`Lens.frame_fields`).

The lemmas below take the writer's footprint, not a particular operation:
every operation of a container cites its footprint (`IList.rep_insert`,
`rep_remove`; `OrdList.insert_callAt`, `remove_callAt`;
`HashIdx.insert_writes`, `remove_writes`, `grow_granted`,
`insertGrow_spec`, `init_spec`). Each states its field-name condition as a
hypothesis, decidable on a concrete layout; the exchange's layouts
(`IList.Checks.queue`/`stops`, `OrdList.Checks.side`,
`HashIdx.Checks.orderIndex`) discharge them by `decide` at the end.

Two sides share their row fields (a level is in one side), so they are
kept apart by rows, not names: `OrdList.keeps_twin`, here `side_keeps_twin`.
-/

namespace Amcc.Containers.Book

open CSubset Amcc.Logic Amcc.Lens Amcc.Containers

/-- Two footprints whose fields come from disjoint name lists share no
(block, field) pair. -/
theorem names_disjoint {W R : Fp} (A B : List Ident) (hW : ∀ b f, W.fld b f → f ∈ A)
    (hR : ∀ b f, R.fld b f → f ∈ B) (h : ∀ f ∈ A, f ∉ B) : ∀ b f, W.fld b f → R.fld b f → False :=
  fun b f h1 h2 => h f (hW b f h1) (hR b f h2)

/-! ## The fields each footprint names -/

namespace Names

/-- What an index operation writes. -/
def ixW (L : HashIdx.Layout) : List Ident := [L.tab, L.mask, L.n, L.hash, L.inl]
/-- What the index reads. -/
def ixR (L : HashIdx.Layout) : List Ident := [L.tab, L.mask, L.n, L.key, L.hash, L.inl]

theorem ix_w (L : HashIdx.Layout) (m : Mem) (db o : Nat) : ∀ b f, (L.fp m db o).fld b f → f ∈ ixW L := by
  intro b f h
  rcases h with ⟨-, h | h | h⟩ | ⟨-, h | h⟩ <;> subst h <;> simp [ixW]

theorem ix_r (L : HashIdx.Layout) (db tb : Nat) (idx : List Nat) :
    ∀ b f, (L.repFp db tb idx).fld b f → f ∈ ixR L := by
  intro b f h
  rcases h with ⟨-, h | h | h⟩ | ⟨-, h | h | h⟩ <;> subst h <;> simp [ixR]

theorem ix_d (L : HashIdx.Layout) (db : Nat) : ∀ b f, (L.dbFp db).fld b f → f ∈ ixW L := by
  intro b f h
  rcases h with ⟨-, h | h | h⟩ <;> subst h <;> simp [ixW]

theorem list_w (L : IList.Layout) (S : Nat → Prop) :
    ∀ b f, (Fp.fields S (· ∈ L.allFields)).fld b f → f ∈ L.allFields := fun _ _ h => h.2

theorem list_r (L : IList.Layout) (pb : Nat) (qs : List Nat) :
    ∀ b f, (L.repFp pb qs).fld b f → f ∈ L.listFields := fun _ _ h => h.2

theorem side_w (t : OrdList.Layout) : ∀ b f, t.sideFp.fld b f → f ∈ t.wFields := fun _ _ h => h.2

theorem side_r (t : OrdList.Layout) (db : Nat) (zs : List Nat) :
    ∀ b f, (t.repFp db zs).fld b f → f ∈ t.parFields ++ t.rowFields := by
  intro b f h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ h

end Names

/-- A footprint of fields only owns no block. -/
theorem owns_fields (S : Nat → Prop) (F : Ident → Prop) (m m' : Mem) : Owns (Fp.fields S F) m m' :=
  fun _ h => (h : False).elim

/-- Readers without whole blocks. -/
theorem hbb_none {W R : Fp} {m : Mem} (hR : ∀ b, ¬ R.blk b) :
    ∀ b, R.blk b → ¬ W.blk b ∧ ((∀ f, ¬ W.fld b f) ∨ ∀ fs, m.hp.get? b ≠ some (.strct fs)) :=
  fun b h => (hR b h).elim

/-- The index's table, read whole, is no record. -/
theorem hbb_ix {L : HashIdx.Layout} {hf : UInt64 → UInt32} {W : Fp} {m : Mem} {db tb S : Nat}
    {idx : List Nat} (hr : L.RepIn hf tb m db S idx) (hW : ∀ b, ¬ W.blk b) :
    ∀ b, (L.repFp db tb idx).blk b → ¬ W.blk b ∧ ((∀ f, ¬ W.fld b f) ∨ ∀ fs, m.hp.get? b ≠ some (.strct fs)) := by
  intro b h
  have h' : b = tb := h
  subst h'
  obtain ⟨T, mk, n, hs, -⟩ := hr
  exact ⟨hW b, Or.inr (fun fs e => by rw [hs.blk] at e; cases e)⟩

theorem ilist_lt {L : IList.Layout} {m : Mem} {pb : Nat} {qs : List Nat} (hr : L.Rep m pb qs) (hfr : m.Fresh) :
    (∀ b f, (L.repFp pb qs).fld b f → b < m.next) ∧ (∀ b, (L.repFp pb qs).blk b → b < m.next) := by
  obtain ⟨h1, h2⟩ := hr.lt hfr
  exact ⟨fun b f h => by rcases h.1 with rfl | hb; exact h1; exact h2 b hb, fun b h => (h : False).elim⟩

/-! ## The index keeps the lists and the sides -/

/-- An index operation keeps a list on other fields. -/
theorem index_keeps_list {I : HashIdx.Layout} {L : IList.Layout} (hn : ∀ f ∈ Names.ixW I, f ∉ L.listFields)
    {m m' : Mem} (hfr : m.Fresh) {db o : Nat} (hw : Writes (I.fp m db o) m m') (ho : Owns (I.fp m db o) m m')
    {pb : Nat} {qs : List Nat} (hr : L.Rep m pb qs) : L.Rep m' pb qs :=
  frame_fields hw ho (IList.Layout.rep_reads (L := L) pb qs)
    (names_disjoint _ _ (Names.ix_w I m db o) (Names.list_r L pb qs) hn)
    (hbb_none (fun _ h => (h : False).elim)) (ilist_lt hr hfr).1 (ilist_lt hr hfr).2 hr

/-- An index operation keeps a side on other fields. -/
theorem index_keeps_side {I : HashIdx.Layout} {t : OrdList.Layout}
    (hn : ∀ f ∈ Names.ixW I, f ∉ t.parFields ++ t.rowFields)
    {m m' : Mem} (hfr : m.Fresh) {db o : Nat} (hw : Writes (I.fp m db o) m m') (ho : Owns (I.fp m db o) m m')
    {db' : Nat} {zs : List Nat} (hr : t.Rep m db' zs) : t.Rep m' db' zs :=
  frame_fields hw ho (OrdList.rep_reads t db' zs)
    (names_disjoint _ _ (Names.ix_w I m db o) (Names.side_r t db' zs) hn)
    (hbb_none (fun _ h => (h : False).elim)) (OrdList.repFp_lt hfr hr).1 (OrdList.repFp_lt hfr hr).2 hr

/-! ## The lists keep the index and the sides -/

/-- A list operation keeps the index on other fields. -/
theorem list_keeps_index {L : IList.Layout} {I : HashIdx.Layout} (hn : ∀ f ∈ L.allFields, f ∉ Names.ixR I)
    {m m' : Mem} (hfr : m.Fresh) {S : Nat → Prop} (hw : Writes (Fp.fields S (· ∈ L.allFields)) m m')
    {hf : UInt64 → UInt32} {db tb N : Nat} {idx : List Nat} (hr : I.RepIn hf tb m db N idx) :
    I.RepIn hf tb m' db N idx :=
  frame_fields hw (owns_fields _ _ m m') (HashIdx.rep_reads I hf db tb N idx)
    (names_disjoint _ _ (Names.list_w L S) (Names.ix_r I db tb idx) hn)
    (hbb_ix hr (fun _ h => (h : False).elim)) (HashIdx.repFp_lt hfr hr).1 (HashIdx.repFp_lt hfr hr).2 hr

/-- A list operation keeps a side on other fields. -/
theorem list_keeps_side {L : IList.Layout} {t : OrdList.Layout}
    (hn : ∀ f ∈ L.allFields, f ∉ t.parFields ++ t.rowFields)
    {m m' : Mem} (hfr : m.Fresh) {S : Nat → Prop} (hw : Writes (Fp.fields S (· ∈ L.allFields)) m m')
    {db : Nat} {zs : List Nat} (hr : t.Rep m db zs) : t.Rep m' db zs :=
  frame_fields hw (owns_fields _ _ m m') (OrdList.rep_reads t db zs)
    (names_disjoint _ _ (Names.list_w L S) (Names.side_r t db zs) hn)
    (hbb_none (fun _ h => (h : False).elim)) (OrdList.repFp_lt hfr hr).1 (OrdList.repFp_lt hfr hr).2 hr

/-- A list operation keeps another list on other fields. -/
theorem list_keeps_list {L L' : IList.Layout} (hn : ∀ f ∈ L.allFields, f ∉ L'.listFields)
    {m m' : Mem} (hfr : m.Fresh) {S : Nat → Prop} (hw : Writes (Fp.fields S (· ∈ L.allFields)) m m')
    {pb : Nat} {qs : List Nat} (hr : L'.Rep m pb qs) : L'.Rep m' pb qs :=
  frame_fields hw (owns_fields _ _ m m') (IList.Layout.rep_reads (L := L') pb qs)
    (names_disjoint _ _ (Names.list_w L S) (Names.list_r L' pb qs) hn)
    (hbb_none (fun _ h => (h : False).elim)) (ilist_lt hr hfr).1 (ilist_lt hr hfr).2 hr

/-! ## The sides keep the index and the lists -/

/-- A side operation keeps the index on other fields. -/
theorem side_keeps_index {t : OrdList.Layout} {I : HashIdx.Layout} (hn : ∀ f ∈ t.wFields, f ∉ Names.ixR I)
    {m m' : Mem} (hfr : m.Fresh) (hw : Writes t.sideFp m m')
    {hf : UInt64 → UInt32} {db tb N : Nat} {idx : List Nat} (hr : I.RepIn hf tb m db N idx) :
    I.RepIn hf tb m' db N idx :=
  frame_fields hw (t.owns_sideFp m m') (HashIdx.rep_reads I hf db tb N idx)
    (names_disjoint _ _ (Names.side_w t) (Names.ix_r I db tb idx) hn)
    (hbb_ix hr (fun _ h => (h : False).elim)) (HashIdx.repFp_lt hfr hr).1 (HashIdx.repFp_lt hfr hr).2 hr

/-- A side operation keeps a list on other fields. -/
theorem side_keeps_list {t : OrdList.Layout} {L : IList.Layout} (hn : ∀ f ∈ t.wFields, f ∉ L.listFields)
    {m m' : Mem} (hfr : m.Fresh) (hw : Writes t.sideFp m m')
    {pb : Nat} {qs : List Nat} (hr : L.Rep m pb qs) : L.Rep m' pb qs :=
  frame_fields hw (t.owns_sideFp m m') (IList.Layout.rep_reads (L := L) pb qs)
    (names_disjoint _ _ (Names.side_w t) (Names.list_r L pb qs) hn)
    (hbb_none (fun _ h => (h : False).elim)) (ilist_lt hr hfr).1 (ilist_lt hr hfr).2 hr

/-! ## The exchange's book -/

open Amcc.Containers.IList.Checks (queue stops)
open Amcc.Containers.OrdList.Checks (side Side)
open Amcc.Containers.HashIdx.Checks (orderIndex)

/-- The other side. -/
def opp : Side → Side
  | .buy => .sell
  | .sell => .buy

theorem sideValid (s : Side) : (side s).Valid := by cases s <;> decide

/-- The book's field names: every pair of containers is apart, except the
two sides, which share their row fields.

checked by: `lake build` -/
theorem book_names :
    (∀ f ∈ Names.ixW orderIndex, f ∉ queue.listFields) ∧
    (∀ f ∈ Names.ixW orderIndex, f ∉ stops.listFields) ∧
    (∀ s, ∀ f ∈ Names.ixW orderIndex, f ∉ (side s).parFields ++ (side s).rowFields) ∧
    (∀ f ∈ queue.allFields, f ∉ Names.ixR orderIndex) ∧
    (∀ f ∈ stops.allFields, f ∉ Names.ixR orderIndex) ∧
    (∀ s, ∀ f ∈ queue.allFields, f ∉ (side s).parFields ++ (side s).rowFields) ∧
    (∀ s, ∀ f ∈ stops.allFields, f ∉ (side s).parFields ++ (side s).rowFields) ∧
    (∀ f ∈ queue.allFields, f ∉ stops.listFields) ∧ (∀ f ∈ stops.allFields, f ∉ queue.listFields) ∧
    (∀ s, ∀ f ∈ (side s).wFields, f ∉ Names.ixR orderIndex) ∧
    (∀ s, ∀ f ∈ (side s).wFields, f ∉ queue.listFields) ∧
    (∀ s, ∀ f ∈ (side s).wFields, f ∉ stops.listFields) := by
  refine ⟨by decide, by decide, fun s => ?_, by decide, by decide, fun s => ?_, fun s => ?_, by decide, by decide,
    fun s => ?_, fun s => ?_, fun s => ?_⟩ <;> cases s <;> decide

/-- The two sides share their row fields; each one's parent fields are
outside the other's writes.

checked by: `lake build` -/
theorem twin_names (s : Side) :
    (side (opp s)).rowFields = (side s).rowFields ∧ ∀ f ∈ (side (opp s)).parFields, f ∉ (side s).wFields := by
  cases s <;> decide

/-- **A side operation keeps the other side.** The insert or remove of one
side (its writes, node frame and link frame, as `OrdList.insert_callAt`
and `remove_callAt` state them) keeps the opposite side, whose levels are
not among its rows. -/
theorem side_keeps_twin (s : Side) {m m' : Mem} (hfr : m.Fresh) {db l : Nat} {zs zs' : List Nat}
    (hw : Writes (side s).sideFp m m')
    (hnode : ∀ a, a ∉ l :: zs → OrdList.TreeC.node (side s) m' a = OrdList.TreeC.node (side s) m a)
    (hlink : ∀ a f, a ∉ l :: zs → (f = (side s).next ∨ f = (side s).prev ∨ f = (side s).inl) →
      rdB m' a f = rdB m a f)
    (hr' : (side (opp s)).Rep m db zs') (hdis : ∀ a ∈ zs', a ∉ l :: zs) : (side (opp s)).Rep m' db zs' :=
  OrdList.keeps_twin (sideValid s).distinct (twin_names s).1 (twin_names s).2 hfr hw hnode
    hlink hr' hdis

/-- **One order row in three containers.** Inserting an order into the
exchange's index keeps every queue, the stop list and both sides.

checked by: `lake build` -/
theorem indexInsert_keeps_book {prog : Program} {hf : UInt64 → UInt32}
    (hlk : lookupFun prog (orderIndex.f "insert") = .ok orderIndex.insertFn)
    {m : Mem} (hfr : m.Fresh) {db S : Nat} {idx : List Nat} (hr : orderIndex.Rep hf m db S idx)
    {o : Nat} {ko : UInt64} (hoi : o ∉ idx) (hko : rdB m o orderIndex.key = some (.u64 ko))
    (hoh : (rdB m o orderIndex.hash).isSome) (hol : (rdB m o orderIndex.inl).isSome)
    (hroom : idx.length + 1 < S) {lv : Nat} {qs sts zb za : List Nat}
    (hq : queue.Rep m lv qs) (hs : stops.Rep m db sts)
    (hb : (side .buy).Rep m db zb) (ha : (side .sell).Rep m db za) (dd : Nat) :
    ∃ m', callAt prog dd m (orderIndex.f "insert") [OrdList.TreeC.encPtr (some db),
        OrdList.TreeC.encPtr (some o), .u32 (hf ko)] = .ok (m', none) ∧
      orderIndex.Rep hf m' db S (idx ++ [o]) ∧ queue.Rep m' lv qs ∧ stops.Rep m' db sts ∧
      (side .buy).Rep m' db zb ∧ (side .sell).Rep m' db za := by
  have hd : orderIndex.Distinct := HashIdx.Layout.Valid.distinct (by decide)
  obtain ⟨m', hc, hr', -⟩ := HashIdx.insert_spec hd hlk hr hoi hko hoh hol hroom dd
  obtain ⟨hw, ho⟩ := HashIdx.insert_writes hd hlk hr hoi hoh hol hroom hc
  obtain ⟨n1, n2, n3, -⟩ := book_names
  exact ⟨m', hc, hr', index_keeps_list n1 hfr hw ho hq, index_keeps_list n2 hfr hw ho hs,
    index_keeps_side (n3 .buy) hfr hw ho hb, index_keeps_side (n3 .sell) hfr hw ho ha⟩

end Amcc.Containers.Book
