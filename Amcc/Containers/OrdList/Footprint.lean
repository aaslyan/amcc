import Amcc.Containers.OrdList.Proof
import Amcc.Logic.Fresh

/-!
# `OrdList`: footprints, for composition

A level row is a node of its side and the parent of its queue at once, and
the database row is the parent of both sides and of the order index; the
side states what it writes and reads at (block, field) granularity
(`Amcc/Lens.lean`).

* `Layout.sideFp`: the side's fields but the key, on any block. Insert and
  remove write inside it (`insert_callAt`, `remove_callAt`); it owns no
  block whole (`owns_sideFp`).
* `Layout.repFp db zs`: the parent's four fields and the listed rows' eight.
  `Rep` reads only those (`rep_reads`): the tree's shape and the threading
  depend on the links of the listed rows only (`Tree.isTree_congr`,
  `Side.seg_congr`).
-/

set_option linter.unusedSectionVars false

namespace Amcc.Containers.OrdList

open CSubset Amcc.Logic Amcc.Lens Amcc.Containers
open Amcc.Containers.OrdList.TreeC
open Amcc.Containers.Tree (Heap Node Shape)
open Amcc.Containers.Side (SideHeap SLink SideOK Threaded)

namespace Layout

variable (t : Layout)

/-- What the side at `db` holding `zs` reads. -/
def repFp (db : Nat) (zs : List Nat) : Fp :=
  ⟨fun b f => (b = db ∧ f ∈ t.parFields) ∨ (b ∈ zs ∧ f ∈ t.rowFields), fun _ => False⟩

theorem owns_sideFp (m m' : Mem) : Owns t.sideFp m m' := fun _ h => (h : False).elim

end Layout

/-- **The side reads only its footprint.** -/
theorem rep_reads (t : Layout) (db : Nat) (zs : List Nat) :
    Reads (t.repFp db zs) (fun m => t.Rep m db zs) := by
  intro m m' hag _ ⟨⟨hsh, hT, hcnt⟩, hok⟩
  have hP : ∀ f, f ∈ t.parFields → rdB m' db f = rdB m db f := fun f h => hag db f (Or.inl ⟨rfl, h⟩)
  have hR : ∀ a, a ∈ zs → ∀ f, f ∈ t.rowFields → rdB m' a f = rdB m a f :=
    fun a ha f h => hag a f (Or.inr ⟨ha, h⟩)
  have hroot := hP t.root (by simp [Layout.parFields])
  have hcnt' := hP t.cnt (by simp [Layout.parFields])
  have hhead := hP t.head (by simp [Layout.parFields])
  have htail := hP t.tail (by simp [Layout.parFields])
  have hnode : ∀ a, a ∈ zs → node t m' a = node t m a := by
    intro a ha
    simp only [node, hR a ha t.key (by simp [Layout.rowFields]), hR a ha t.left (by simp [Layout.rowFields]),
      hR a ha t.right (by simp [Layout.rowFields]), hR a ha t.parent (by simp [Layout.rowFields]),
      hR a ha t.red (by simp [Layout.rowFields])]
  have hlink : ∀ a, a ∈ zs → t.link m' a = t.link m a := by
    intro a ha
    simp only [Layout.link, hR a ha t.next (by simp [Layout.rowFields]),
      hR a ha t.prev (by simp [Layout.rowFields]), hR a ha t.inl (by simp [Layout.rowFields])]
  have hmem : ∀ a, a ∈ (if t.wantSucc then zs else zs.reverse) → a ∈ zs := by
    intro a; cases t.wantSucc <;> simp
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨tr, ht, e⟩ := hsh
    refine ⟨tr, Tree.isTree_congr ht (fun a ha => ?_) ?_, e⟩
    · have : a ∈ zs := hmem a (e ▸ ha)
      show (node t m' a).map Node.lk = (node t m a).map Node.lk
      rw [hnode a this]
    · show dP (rdB m' db t.root) = dP (rdB m db t.root)
      rw [hroot]
  · refine ⟨?_, ?_, ?_, hT.nodup⟩
    · have h := hT.fwd
      show Side.Seg (fun a => (t.link m' a).next) (dP (rdB m' db t.head)) zs none
      rw [hhead]
      exact Side.seg_congr zs (fun a ha => by rw [hlink a ha]; rfl) h
    · exact Side.bseg_congr zs (fun a ha => by
        show (t.link m' a).prev = (t.link m a).prev
        rw [hlink a ha]) hT.bwd
    · show dP (rdB m' db t.tail) = _
      rw [htail]; exact hT.tail
  · show dC (rdB m' db t.cnt) = zs.length
    rw [hcnt']; exact hcnt
  · refine ⟨?_, ?_, ?_, ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
    · rw [hroot]; exact hok.root
    · rw [hcnt']; exact hok.cnt
    · rw [hhead]; exact hok.head
    · rw [htail]; exact hok.tail
    · rw [hR a ha t.next (by simp [Layout.rowFields])]; exact hok.next a ha
    · rw [hR a ha t.prev (by simp [Layout.rowFields])]; exact hok.prev a ha
    · rw [hR a ha t.inl (by simp [Layout.rowFields])]; exact hok.inl a ha

/-- The side's footprint lies below the counter of a fresh memory. -/
theorem repFp_lt {t : Layout} {m : Mem} (hfr : m.Fresh) {db : Nat} {zs : List Nat} (hr : t.Rep m db zs) :
    (∀ b f, (t.repFp db zs).fld b f → b < m.next) ∧ (∀ b, (t.repFp db zs).blk b → b < m.next) := by
  have hsome : ∀ a f w, rdB m a f = some w → a < m.next := fun a f w h =>
    hfr.lt (by unfold rdB at h; cases e : m.hp.get? a <;> simp_all)
  obtain ⟨-, ⟨r, hr0⟩, -, -, -, hn, -, -⟩ := hr
  refine ⟨fun b f h => ?_, fun b h => (h : False).elim⟩
  rcases h with ⟨rfl, -⟩ | ⟨hb, -⟩
  · exact hsome _ _ _ hr0
  · obtain ⟨v, hv⟩ := hn b hb; exact hsome _ _ _ hv

/-- A listed row is a node. -/
theorem Rep.node_some {t : Layout} {m : Mem} {db : Nat} {zs : List Nat} (hr : t.Rep m db zs) {a : Nat}
    (ha : a ∈ zs) : ∃ n, node t m a = some n := by
  obtain ⟨⟨⟨tr, ht, e⟩, -, -⟩, -⟩ := hr
  have : a ∈ tr.toList := by rw [e]; cases t.wantSucc <;> simp [ha]
  exact Tree.rep_mem ht.rep this

/-- **A side operation keeps a twin side.** Two sides on the same row fields
(the exchange's bids and asks), different parent fields: an operation of
one that writes inside `sideFp`, changes no node and no link outside its
rows `l :: zs`, keeps the other side, whose rows are not among them. -/
theorem keeps_twin {t t' : Layout} (hd : t.Distinct) (hrow : t'.rowFields = t.rowFields)
    (hpar : ∀ f ∈ t'.parFields, f ∉ t.wFields) {m m' : Mem} (hfr : m.Fresh) {db l : Nat}
    {zs zs' : List Nat} (hw : Writes t.sideFp m m') (hnode : ∀ a, a ∉ l :: zs → node t m' a = node t m a)
    (hlink : ∀ a f, a ∉ l :: zs → (f = t.next ∨ f = t.prev ∨ f = t.inl) → rdB m' a f = rdB m a f)
    (hr' : t'.Rep m db zs') (hdis : ∀ a ∈ zs', a ∉ l :: zs) : t'.Rep m' db zs' := by
  have hrow' := hrow
  simp only [Layout.rowFields, List.cons.injEq] at hrow'
  obtain ⟨ek, el, er, ep, ed, en, ev, ei, -⟩ := hrow'
  have hnt : node t' = node t := by
    funext m a; simp only [node, ek, el, er, ep, ed]
  have hlt := repFp_lt hfr hr'
  -- a field outside `sideFp` reads as before
  have hout : ∀ b f, b < m.next → f ∉ t.wFields → rdB m' b f = rdB m b f := fun b f hb hf =>
    (OAgree.rd (fun h => hf h.2) (hw.2.2 b hb (fun h => h.elim))).symm
  refine rep_reads t' db zs' m m' (fun b f h => ?_) (fun b h => (h : False).elim) hr'
  rcases h with ⟨rfl, hf⟩ | ⟨hb, hf⟩
  · exact hout _ _ (hlt.1 _ f (Or.inl ⟨rfl, hf⟩)) (hpar f hf)
  · have hbn := hlt.1 b f (Or.inr ⟨hb, hf⟩)
    rw [hrow] at hf
    obtain ⟨n, hn⟩ := Rep.node_some hr' hb
    rw [hnt] at hn
    have hn' : node t m' b = some n := (hnode b (hdis b hb)).trans hn
    obtain ⟨⟨k, hk, hkn⟩, hl1, hr1, hp1, hd1⟩ := TreeC.Lens.node_some hn
    obtain ⟨⟨k', hk', hkn'⟩, hl2, hr2, hp2, hd2⟩ := TreeC.Lens.node_some hn'
    simp only [Layout.rowFields, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hout _ _ hbn (by simp [Layout.wFields, hd.key_left, hd.key_right, hd.key_parent, hd.key_red,
        hd.key_next, hd.key_prev, hd.key_inl, hd.key_root, hd.key_cnt, hd.key_head, hd.key_tail])
    · rw [hl1, hl2]
    · rw [hr1, hr2]
    · rw [hp1, hp2]
    · rw [hd1, hd2]
    · exact hlink b _ (hdis b hb) (Or.inl rfl)
    · exact hlink b _ (hdis b hb) (Or.inr (Or.inl rfl))
    · exact hlink b _ (hdis b hb) (Or.inr (Or.inr rfl))

end Amcc.Containers.OrdList
