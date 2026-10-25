import Amcc.Containers.HashIdx.Proof
import Amcc.Lens
import Amcc.Logic.Fresh

/-!
# `HashIdx`: footprints, for composition

An indexed row is also in other containers (an order row in a queue and the
stop list), so the index states what it writes and what it reads at the
granularity of (block, field) pairs (`Amcc/Lens.lean`):

* `Layout.parFp m db`: the parent's `tab`, `mask` and `n`, and the table
  block the parent points at in `m`; `Layout.fp m db o` adds the row's
  `hash` and `inl`. Every index operation writes inside `fp`
  (`insert_writes`, `remove_writes`; grow, the growing insert and init in
  `GrowProof.lean`).
* `Layout.repFp db tb idx`: the parent's three fields, the rows' `key`,
  `hash` and `inl`, and the table block `tb`. The index `Rep` at table `tb`
  (`RepIn`) reads only those (`rep_reads`).

The table block is the only block the index owns whole; a footprint names
it through the parent's pointer, so it is fixed by the memory before the
call.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Containers.HashIdx

open CSubset Amcc.Logic Amcc.Lens Amcc.Containers
open Amcc.Containers.OrdList.TreeC (Ptr encPtr)
open Amcc.Containers.Hash (HashOK)

variable {prog : Program}

namespace Layout

variable (L : Layout)

/-- The parent `db` points at table block `b`. -/
def TabIs (m : Mem) (db b : Nat) : Prop := rdB m db L.tab = some (.ptr ⟨.blk b, []⟩)

/-- What the index writes of its parent: `tab`, `mask`, `n`, and the table. -/
def parFp (m : Mem) (db : Nat) : Fp :=
  ⟨fun b f => b = db ∧ (f = L.tab ∨ f = L.mask ∨ f = L.n), L.TabIs m db⟩

/-- What `<pfx>_init` writes: the parent's three fields (its table is new). -/
def dbFp (db : Nat) : Fp := Fp.fields (· = db) (fun f => f = L.tab ∨ f = L.mask ∨ f = L.n)

/-- What an index operation on row `o` writes. -/
def fp (m : Mem) (db o : Nat) : Fp :=
  Fp.union (L.parFp m db) (Fp.fields (· = o) (fun f => f = L.hash ∨ f = L.inl))

theorem parFp_le_fp (m : Mem) (db o : Nat) : (L.parFp m db).Le (L.fp m db o) :=
  ⟨fun _ _ h => Or.inl h, fun _ h => Or.inl h⟩

/-- What the index at table `tb` reads. -/
def repFp (db tb : Nat) (idx : List Nat) : Fp :=
  ⟨fun b f => (b = db ∧ (f = L.tab ∨ f = L.mask ∨ f = L.n)) ∨
      (b ∈ idx ∧ (f = L.key ∨ f = L.hash ∨ f = L.inl)), (· = tb)⟩

/-- The index at a named table block. -/
def RepIn (hf : UInt64 → UInt32) (tb : Nat) (m : Mem) (db S : Nat) (idx : List Nat) : Prop :=
  ∃ T mk n, L.Shp m db tb S T mk n ∧ HashOK T n.toNat (L.hvM m) idx ∧
    (∀ a ∈ idx, ∃ k : UInt64, rdB m a L.key = some (.u64 k) ∧ rdB m a L.hash = some (.u32 (hf k))) ∧
    (∀ a ∈ idx, (rdB m a L.inl).isSome)

theorem rep_iff {hf : UInt64 → UInt32} {m : Mem} {db S : Nat} {idx : List Nat} :
    L.Rep hf m db S idx ↔ ∃ tb, L.RepIn hf tb m db S idx := Iff.rfl

end Layout

/-- **The index reads only its footprint.** -/
theorem rep_reads (L : Layout) (hf : UInt64 → UInt32) (db tb S : Nat) (idx : List Nat) :
    Reads (L.repFp db tb idx) (fun m => L.RepIn hf tb m db S idx) := by
  intro m m' hf' hb ⟨T, mk, n, hs, hok, hrows, hinl⟩
  have hP : ∀ f, f = L.tab ∨ f = L.mask ∨ f = L.n → rdB m' db f = rdB m db f :=
    fun f h => hf' db f (Or.inl ⟨rfl, h⟩)
  have hR : ∀ a f, a ∈ idx → f = L.key ∨ f = L.hash ∨ f = L.inl → rdB m' a f = rdB m a f :=
    fun a f ha h => hf' a f (Or.inr ⟨ha, h⟩)
  refine ⟨T, mk, n, ⟨?_, ?_, ?_, ?_, hs.pow, hs.len, hs.maskv, hs.nlt⟩, ?_, ?_, ?_⟩
  · rw [hP _ (Or.inl rfl)]; exact hs.tab
  · rw [hb tb rfl]; exact hs.blk
  · rw [hP _ (Or.inr (Or.inl rfl))]; exact hs.mask
  · rw [hP _ (Or.inr (Or.inr rfl))]; exact hs.cnt
  · refine hok.congr (fun a ha => ?_)
    simp only [Layout.hvM, hR a _ ha (Or.inr (Or.inl rfl))]
  · intro a ha
    rw [hR a _ ha (Or.inl rfl), hR a _ ha (Or.inr (Or.inl rfl))]; exact hrows a ha
  · intro a ha; rw [hR a _ ha (Or.inr (Or.inr rfl))]; exact hinl a ha

/-- The index's footprint lies below the counter of a fresh memory. -/
theorem repFp_lt {L : Layout} {hf : UInt64 → UInt32} {m : Mem} (hfr : m.Fresh) {db tb S : Nat}
    {idx : List Nat} (hr : L.RepIn hf tb m db S idx) :
    (∀ b f, (L.repFp db tb idx).fld b f → b < m.next) ∧ (∀ b, (L.repFp db tb idx).blk b → b < m.next) := by
  obtain ⟨T, mk, n, hs, -, hrows, -⟩ := hr
  have hsome : ∀ a f w, rdB m a f = some w → a < m.next := fun a f w h =>
    hfr.lt (by unfold rdB at h; cases e : m.hp.get? a <;> simp_all)
  refine ⟨fun b f h => ?_, fun b h => ?_⟩
  · rcases h with ⟨rfl, -⟩ | ⟨hb, -⟩
    · exact hsome _ _ _ hs.tab
    · obtain ⟨k, hk, -⟩ := hrows b hb; exact hsome _ _ _ hk
  · have h' : b = tb := h
    subst h'; exact hfr.lt (by rw [hs.blk]; rfl)

theorem rdB_arr {m : Mem} {b : Nat} {vs : List Value} (h : m.hp.get? b = some (.arr vs)) (f : Ident) :
    rdB m b f = none := by
  simp [rdB, h, getF, Value.getStep]

/-- The footprint owns only the table: field-less before, and after when
the table block is still an array or gone. -/
theorem owns_fp {L : Layout} {m m' : Mem} {db tb S : Nat} {T : List Ptr} {mk n : UInt32} {o : Nat}
    (hs : L.Shp m db tb S T mk n) (h' : ∀ f, rdB m' tb f = none) : Owns (L.fp m db o) m m' := by
  intro b hb f
  have hbt : b = tb := by
    rcases hb with hb | hb
    · have h2 : rdB m db L.tab = some (.ptr ⟨.blk b, []⟩) := hb
      rw [hs.tab] at h2; cases h2; rfl
    · exact hb.elim
  subst hbt
  exact ⟨rdB_arr hs.blk f, h' f⟩

/-- **The insert writes inside `fp`.** -/
theorem insert_writes {L : Layout} {hf : UInt64 → UInt32} (hd : L.Distinct)
    {nm : String} (hlk : lookupFun prog nm = .ok { L.insertFn with name := nm })
    {m : Mem} {db S : Nat} {idx : List Nat} (hr : L.Rep hf m db S idx) {o : Nat} {ko : UInt64}
    (hoi : o ∉ idx) (hoh : (rdB m o L.hash).isSome)
    (hol : (rdB m o L.inl).isSome) (hroom : idx.length + 1 < S) {dd : Nat} {m' : Mem} {r : Option Value}
    (hc : callAt prog dd m nm [encPtr (some db), encPtr (some o), .u32 (hf ko)] = .ok (m', r)) :
    Writes (L.fp m db o) m m' ∧ Owns (L.fp m db o) m m' := by
  obtain ⟨tb, T, mk, n, hs, hok, -, -⟩ := hr
  let hv' : Nat → Nat := fun a => if a = o then (hf ko).toNat else L.hvM m a
  have hok' : HashOK T n.toNat hv' idx := hok.congr (fun a ha => by
    simp only [hv', if_neg (fun e : a = o => hoi (e ▸ ha))])
  have hnl : n.toNat + 1 < T.length := by rw [hok.cnt, hs.len]; exact hroom
  obtain ⟨p, hp, -, -, -⟩ := Hash.insert_spec hok' hoi hnl
  simp only [hv', if_pos rfl] at hp
  obtain ⟨m'', hc'', rfl⟩ := insert_sim hd hlk hs hoh hol hp dd
  rw [hc''] at hc
  cases hc
  have w3 := (((Writes.refl (L.fp m db o) m).wrB (Or.inr ⟨rfl, Or.inl rfl⟩) (.u32 (hf ko))).wrB
    (Or.inr ⟨rfl, Or.inr rfl⟩) (.bool true)).wrB (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩) (.u32 (n + Nat.toUInt32 1))
  refine ⟨w3.step (Nat.le_refl _) rfl (fun b _ hw => ?_),
    owns_fp hs (fun f => rdB_arr (vs := (T.map encPtr).set p (encPtr (some o))) ?_ f)⟩
  · have hbt : b ≠ tb := fun e => hw (Or.inl (e ▸ hs.tab))
    exact Heap.get?_set_ne _ hbt _
  · show (Heap.set _ tb _).get? tb = _
    rw [Heap.get?_set_self, show (insPre L m db o (hf ko) n).hp.get? tb = _ from
      get?_wrB_arr (get?_wrB_arr (get?_wrB_arr hs.blk))]; rfl

/-- **The remove writes inside `fp`.** -/
theorem remove_writes {L : Layout} {hf : UInt64 → UInt32} (hd : L.Distinct)
    (hlk : lookupFun prog (L.f "remove") = .ok L.removeFn) (hlks : lookupFun prog (L.f "slot") = .ok L.slotFn)
    {m : Mem} {db S : Nat} {idx : List Nat} (hr : L.Rep hf m db S idx) {o : Nat} (hoi : o ∈ idx)
    {dd : Nat} {m' : Mem} {r : Option Value}
    (hc : callAt prog (dd + 1) m (L.f "remove") [encPtr (some db), encPtr (some o)] = .ok (m', r)) :
    Writes (L.fp m db o) m m' ∧ Owns (L.fp m db o) m m' := by
  obtain ⟨tb, T, mk, n, hs, hok, hrows, hinl⟩ := hr
  have hn1 : 1 ≤ n.toNat := by rw [hok.cnt]; exact List.length_pos_of_mem hoi
  obtain ⟨i0, hi, hsl⟩ := Hash.slot_spec hok hoi
  obtain ⟨T', hT', -, -⟩ := Hash.shift_spec hok hsl
  have hi0 : i0 < S := by rw [← hs.len]; exact Hash.slot_some hsl
  obtain ⟨ko, -, hho⟩ := hrows o hoi
  obtain ⟨m'', hc'', rfl⟩ := remove_sim hd hlk hlks hs hho (hinl o hoi)
    (fun y a hy => by obtain ⟨k, -, h⟩ := hrows a (hok.mem.mpr ⟨y, hy⟩); exact ⟨_, h⟩) hn1 hi0 hi hT' dd
  rw [hc''] at hc
  cases hc
  have w2 := ((Writes.refl (L.fp m db o) m).wrB (Or.inr ⟨rfl, Or.inr rfl⟩) (.bool false)).wrB
    (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩) (.u32 (n - Nat.toUInt32 1))
  refine ⟨w2.step (Nat.le_refl _) rfl (fun b _ hw => ?_),
    owns_fp hs (fun f => rdB_arr (vs := T'.map encPtr) ?_ f)⟩
  · have hbt : b ≠ tb := fun e => hw (Or.inl (e ▸ hs.tab))
    exact Heap.get?_set_ne _ hbt _
  · show (Heap.set _ tb _).get? tb = _
    rw [Heap.get?_set_self, show (remPre L m db o n).hp.get? tb = _ from
      get?_wrB_arr (get?_wrB_arr hs.blk)]; rfl

end Amcc.Containers.HashIdx
