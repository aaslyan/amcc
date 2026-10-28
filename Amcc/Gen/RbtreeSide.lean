import Amcc.Gen.RbtreeModel

/-!
# `OrdList`: a tree threaded by a sorted list, as a model

An ordered list is a tree of rows keyed by the layout's key, threaded by a
doubly linked list through `next`/`prev`, headed by the parent's
`head`/`tail`. A new row goes into the list just before the neighbour
`place` returns: its successor when the list ascends (`ws = true`), its
predecessor when it descends.

This file models `<pfx>_insert` and `<pfx>_remove` over `SideHeap` (the tree
heap of `Tree.lean` plus the list fields), statement by statement, and
proves:

* `Threaded`: the list from the head, with consistent back links and tail;
* `sideInsertF_spec`, `sideInsertF_insertBy`: the insert keeps tree and list
  in step, and the new list is `insertBy` in the layout's direction;
* `sideRemoveF_spec`: the remove leaves `zs.erase l`;
* `sideFindF_eq`: the tree search answers `find?` on the list.

Moved from the multi-asset exchange's `Store/C/Side.lean` (the generic
part); its contract's `ahead`/`insertBy` are restated here on `Nat` keys.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.Rbtree.Side

open Amcc.Gen.Rbtree.Tree
open Amcc.Containers (upd upd_same upd_other)

variable {α : Type} [DecidableEq α]

/-! ## The model -/

/-- The list fields of a level row: `side_next`, `side_prev`, `side_in`. -/
structure SLink (α : Type) where
  next : Option α
  prev : Option α
  inS : Bool

/-- A side: its tree (`t_*` fields, root, `*_n`) and its list. -/
structure SideHeap (α : Type) where
  tree : Heap α
  link : α → SLink α
  head : Option α
  tail : Option α

namespace SideHeap

def setNext (S : SideHeap α) (a : α) (v : Option α) : SideHeap α :=
  { S with link := upd S.link a { S.link a with next := v } }
def setPrev (S : SideHeap α) (a : α) (v : Option α) : SideHeap α :=
  { S with link := upd S.link a { S.link a with prev := v } }
def setIn (S : SideHeap α) (a : α) (b : Bool) : SideHeap α :=
  { S with link := upd S.link a { S.link a with inS := b } }
def setHead (S : SideHeap α) (v : Option α) : SideHeap α := { S with head := v }
def setTail (S : SideHeap α) (v : Option α) : SideHeap α := { S with tail := v }

end SideHeap

/-- `if (q != NULL) q->side_next = v; else head = v;` -/
def setNextOrHead (S : SideHeap α) (q : Option α) (v : Option α) : SideHeap α :=
  match q with
  | some q => S.setNext q v
  | none => S.setHead v

/-- `if (q != NULL) q->side_prev = v; else tail = v;` -/
def setPrevOrTail (S : SideHeap α) (q : Option α) (v : Option α) : SideHeap α :=
  match q with
  | some q => S.setPrev q v
  | none => S.setTail v

/-- The list half of `db_{nm}_insert`: put `l` before `pos`, or at the tail
when `pos` is `NULL`:
```
if (pos == NULL) { t = tail; l->prev = t; l->next = NULL;
                   if (t) t->next = l; else head = l;  tail = l; }
else { prev = pos->prev; l->prev = prev; l->next = pos; pos->prev = l;
       if (prev) prev->next = l; else head = l; }
``` -/
def spliceF (S : SideHeap α) (l : α) : Option α → SideHeap α
  | none =>
    (setNextOrHead ((S.setPrev l S.tail).setNext l none) S.tail (some l)).setTail (some l)
  | some p =>
    setNextOrHead ((((S.setPrev l (S.link p).prev).setNext l (some p)).setPrev p (some l)))
      (S.link p).prev (some l)

/-- `db_{nm}_insert(l)`: count it, insert it in the tree (`place` returns the
neighbour `pos`), splice it into the list, mark it. Asks: `ws = true`. -/
def sideInsertF (ws : Bool) (S : SideHeap α) (l : α) : Option (SideHeap α) := do
  let T : Heap α := { S.tree with cnt := S.tree.cnt + 1 }
  let r ← insertF ws T (some l)
  let S := spliceF { S with tree := r.1 } l r.2
  pure (S.setIn l true)

/-- The list half of `db_{nm}_remove` (`_prev`, `_next` read first). -/
def unlinkF (S : SideHeap α) (l : α) : SideHeap α :=
  ((((setPrevOrTail (setNextOrHead S (S.link l).prev (S.link l).next) (S.link l).next
    (S.link l).prev).setNext l none).setPrev l none).setIn l false)

/-- `db_{nm}_remove(l)`: out of the tree, out of the list, uncounted. -/
def sideRemoveF (S : SideHeap α) (l : α) : Option (SideHeap α) := do
  let T ← treeRemoveF S.tree (some l)
  let S := unlinkF { S with tree := T } l
  pure { S with tree := { S.tree with cnt := S.tree.cnt - 1 } }

/-- `db_{nm}_find(k)`: the tree's search. -/
def sideLbF (S : SideHeap α) (k : Nat) : Option (Option α) := lbF S.tree k

/-! ## The threaded list -/

/-- A forward segment: from pointer `p`, through `xs`, arriving at `q`. -/
def Seg (nx : α → Option α) : Option α → List α → Option α → Prop
  | p, [], q => p = q
  | p, a :: r, q => p = some a ∧ Seg nx (nx a) r q

/-- Back links: the first element's `prev` is `q`, each next one's the one
before. -/
def BSeg (pv : α → Option α) : Option α → List α → Prop
  | _, [] => True
  | q, a :: r => pv a = q ∧ BSeg pv (some a) r

/-- **The list invariant**: from `head` the `next` links run through `zs` to
`NULL`, the `prev` links run back, `tail` is the last, no row twice. -/
structure Threaded (S : SideHeap α) (zs : List α) : Prop where
  fwd : Seg (fun a => (S.link a).next) S.head zs none
  bwd : BSeg (fun a => (S.link a).prev) none zs
  tail : S.tail = zs.getLast?
  nodup : zs.Nodup

theorem seg_append {nx : α → Option α} : ∀ {p q : Option α} (xs ys : List α),
    Seg nx p (xs ++ ys) q ↔ ∃ m, Seg nx p xs m ∧ Seg nx m ys q
  | p, q, [], ys => by simp [Seg]
  | p, q, a :: xs, ys => by
    simp only [List.cons_append, Seg, seg_append xs ys]
    constructor
    · rintro ⟨h1, m, h2, h3⟩; exact ⟨m, ⟨h1, h2⟩, h3⟩
    · rintro ⟨m, ⟨h1, h2⟩, h3⟩; exact ⟨h1, m, h2, h3⟩

theorem bseg_append {pv : α → Option α} : ∀ {q : Option α} (xs ys : List α),
    BSeg pv q (xs ++ ys) ↔ BSeg pv q xs ∧ BSeg pv (xs.getLast?.or q) ys
  | q, [], ys => by simp [BSeg]
  | q, a :: xs, ys => by
    simp only [List.cons_append, BSeg, bseg_append xs ys]
    have : (a :: xs).getLast?.or q = xs.getLast?.or (some a) := by
      rw [List.getLast?_cons]; cases xs.getLast? <;> rfl
    rw [this]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩

theorem seg_congr {nx nx' : α → Option α} : ∀ {p q : Option α} (xs : List α),
    (∀ a ∈ xs, nx' a = nx a) → Seg nx p xs q → Seg nx' p xs q
  | _, _, [], _, h => h
  | _, _, a :: xs, hag, ⟨h1, h2⟩ =>
    ⟨h1, by rw [hag a (by simp)]; exact seg_congr xs (fun b hb => hag b (by simp [hb])) h2⟩

theorem bseg_congr {pv pv' : α → Option α} : ∀ {q : Option α} (xs : List α),
    (∀ a ∈ xs, pv' a = pv a) → BSeg pv q xs → BSeg pv' q xs
  | _, [], _, _ => trivial
  | _, a :: xs, hag, ⟨h1, h2⟩ =>
    ⟨by rw [hag a (by simp)]; exact h1, bseg_congr xs (fun b hb => hag b (by simp [hb])) h2⟩

theorem seg_end {nx : α → Option α} {p : Option α} {xs : List α} {a : α}
    (h : Seg nx p (xs ++ [a]) none) : Seg nx p xs (some a) ∧ nx a = none := by
  obtain ⟨m, h1, h2⟩ := (seg_append xs [a]).mp h
  simp only [Seg] at h2
  obtain ⟨rfl, h3⟩ := h2
  exact ⟨h1, h3⟩

/-! ### Reading and writing the links -/

section links
variable (S : SideHeap α) (a b : α) (q v : Option α) (c : Bool)

@[simp] theorem next_setNext :
    ((S.setNext a v).link b).next = if b = a then v else (S.link b).next := by
  by_cases h : b = a
  · subst h; simp [SideHeap.setNext]
  · simp [SideHeap.setNext, upd_other _ _ h, h]
@[simp] theorem prev_setNext : ((S.setNext a v).link b).prev = (S.link b).prev := by
  by_cases h : b = a
  · subst h; simp [SideHeap.setNext]
  · simp [SideHeap.setNext, upd_other _ _ h]
@[simp] theorem prev_setPrev :
    ((S.setPrev a v).link b).prev = if b = a then v else (S.link b).prev := by
  by_cases h : b = a
  · subst h; simp [SideHeap.setPrev]
  · simp [SideHeap.setPrev, upd_other _ _ h, h]
@[simp] theorem next_setPrev : ((S.setPrev a v).link b).next = (S.link b).next := by
  by_cases h : b = a
  · subst h; simp [SideHeap.setPrev]
  · simp [SideHeap.setPrev, upd_other _ _ h]
@[simp] theorem next_setIn : ((S.setIn a c).link b).next = (S.link b).next := by
  by_cases h : b = a
  · subst h; simp [SideHeap.setIn]
  · simp [SideHeap.setIn, upd_other _ _ h]
@[simp] theorem prev_setIn : ((S.setIn a c).link b).prev = (S.link b).prev := by
  by_cases h : b = a
  · subst h; simp [SideHeap.setIn]
  · simp [SideHeap.setIn, upd_other _ _ h]
@[simp] theorem inS_setIn_same : ((S.setIn a c).link a).inS = c := by simp [SideHeap.setIn]
@[simp] theorem setNext_head : (S.setNext a v).head = S.head := rfl
@[simp] theorem setNext_tail : (S.setNext a v).tail = S.tail := rfl
@[simp] theorem setNext_tree : (S.setNext a v).tree = S.tree := rfl
@[simp] theorem setPrev_head : (S.setPrev a v).head = S.head := rfl
@[simp] theorem setPrev_tail : (S.setPrev a v).tail = S.tail := rfl
@[simp] theorem setPrev_tree : (S.setPrev a v).tree = S.tree := rfl
@[simp] theorem setIn_head : (S.setIn a c).head = S.head := rfl
@[simp] theorem setIn_tail : (S.setIn a c).tail = S.tail := rfl
@[simp] theorem setIn_tree : (S.setIn a c).tree = S.tree := rfl
@[simp] theorem setHead_link : (S.setHead v).link = S.link := rfl
@[simp] theorem setHead_head : (S.setHead v).head = v := rfl
@[simp] theorem setHead_tail : (S.setHead v).tail = S.tail := rfl
@[simp] theorem setHead_tree : (S.setHead v).tree = S.tree := rfl
@[simp] theorem setTail_link : (S.setTail v).link = S.link := rfl
@[simp] theorem setTail_head : (S.setTail v).head = S.head := rfl
@[simp] theorem setTail_tail : (S.setTail v).tail = v := rfl
@[simp] theorem setTail_tree : (S.setTail v).tree = S.tree := rfl

@[simp] theorem next_setNextOrHead :
    ((setNextOrHead S q v).link b).next = if q = some b then v else (S.link b).next := by
  cases q with
  | none => simp [setNextOrHead]
  | some q => by_cases h : b = q <;> simp [setNextOrHead, h, eq_comm]
@[simp] theorem prev_setNextOrHead : ((setNextOrHead S q v).link b).prev = (S.link b).prev := by
  cases q <;> simp [setNextOrHead]
@[simp] theorem head_setNextOrHead :
    (setNextOrHead S q v).head = if q = none then v else S.head := by
  cases q <;> simp [setNextOrHead]
@[simp] theorem tail_setNextOrHead : (setNextOrHead S q v).tail = S.tail := by
  cases q <;> simp [setNextOrHead]
@[simp] theorem tree_setNextOrHead : (setNextOrHead S q v).tree = S.tree := by
  cases q <;> simp [setNextOrHead]
@[simp] theorem prev_setPrevOrTail :
    ((setPrevOrTail S q v).link b).prev = if q = some b then v else (S.link b).prev := by
  cases q with
  | none => simp [setPrevOrTail]
  | some q => by_cases h : b = q <;> simp [setPrevOrTail, h, eq_comm]
@[simp] theorem next_setPrevOrTail : ((setPrevOrTail S q v).link b).next = (S.link b).next := by
  cases q <;> simp [setPrevOrTail]
@[simp] theorem tail_setPrevOrTail :
    (setPrevOrTail S q v).tail = if q = none then v else S.tail := by
  cases q <;> simp [setPrevOrTail]
@[simp] theorem head_setPrevOrTail : (setPrevOrTail S q v).head = S.head := by
  cases q <;> simp [setPrevOrTail]
@[simp] theorem tree_setPrevOrTail : (setPrevOrTail S q v).tree = S.tree := by
  cases q <;> simp [setPrevOrTail]

end links

theorem spliceF_tree (S : SideHeap α) (l : α) (pos : Option α) :
    (spliceF S l pos).tree = S.tree := by
  cases pos <;> simp [spliceF]

theorem unlinkF_tree (S : SideHeap α) (l : α) : (unlinkF S l).tree = S.tree := by
  simp [unlinkF]

theorem getLast?_or_none (xs : List α) : xs.getLast?.or none = xs.getLast? := by
  cases xs.getLast? <;> rfl

theorem not_mem_of_nodup_append_left {xs ys : List α} {a : α} (h : (xs ++ ys).Nodup)
    (ha : a ∈ ys) : a ∉ xs := fun hx => (List.nodup_append.mp h).2.2 a hx a ha rfl

/-! ### Splicing and unlinking keep the list -/

/-- Appending at the tail (`pos == NULL`). -/
theorem threaded_splice_none {S : SideHeap α} {zs : List α} {l : α} (h : Threaded S zs)
    (hl : l ∉ zs) : Threaded (spliceF S l none) (zs ++ [l]) := by
  obtain ⟨hf, hb, ht, hn⟩ := h
  refine ⟨?_, ?_, by simp [spliceF], ?_⟩
  · rcases List.eq_nil_or_concat zs with rfl | ⟨zs0, t0, rfl⟩
    · simp [spliceF, ht, Seg]
    · simp only [List.concat_eq_append] at *
      obtain ⟨hf0, ht0⟩ := seg_end hf
      have hlt : l ≠ t0 := fun e => hl (by simp [e])
      have ht0z : t0 ∉ zs0 := not_mem_of_nodup_append_left hn (by simp)
      rw [List.append_assoc, seg_append]
      refine ⟨some t0, ?_, ?_⟩
      · have hh : (spliceF S l none).head = S.head := by simp [spliceF, ht]
        rw [hh]
        refine seg_congr zs0 (fun a ha => ?_) hf0
        have hat : a ≠ t0 := fun e => ht0z (e ▸ ha)
        have hal : a ≠ l := fun e => hl (by simp [← e, ha])
        simp [spliceF, ht, hat, hal, Ne.symm hat]
      · simp [spliceF, ht, Seg, Ne.symm hlt]
  · rw [bseg_append]
    refine ⟨bseg_congr zs (fun a ha => ?_) hb, ?_⟩
    · have hal : a ≠ l := fun e => hl (by simp [← e, ha])
      simp [spliceF, hal]
    · simp [BSeg, spliceF, ht, getLast?_or_none]
  · rw [List.nodup_append]; exact ⟨hn, by simp, by simp; intro a ha e; exact hl (e ▸ ha)⟩

/-- Inserting before `p` (`pos == p`). -/
theorem threaded_splice_some {S : SideHeap α} {pre post : List α} {p l : α}
    (h : Threaded S (pre ++ p :: post)) (hl : l ∉ pre ++ p :: post) :
    Threaded (spliceF S l (some p)) (pre ++ l :: p :: post) := by
  obtain ⟨hf, hb, ht, hn⟩ := h
  have hnd := hn
  simp only [List.nodup_append, List.nodup_cons, List.mem_cons] at hnd
  simp only [List.mem_append, List.mem_cons, not_or] at hl
  obtain ⟨hlpre, hlp, hlpost⟩ := hl
  rw [bseg_append] at hb
  obtain ⟨hb1, hpp, hb2⟩ := hb
  rw [seg_append] at hf
  obtain ⟨m, hf1, hpm, hf2⟩ := hf
  subst hpm
  have hpprev : (S.link p).prev = pre.getLast? := by
    simp only at hpp; rw [hpp, getLast?_or_none]
  have hppre : p ∉ pre := fun h => hnd.2.2 p h p (Or.inl rfl) rfl
  have hpost_pre : ∀ a ∈ post, a ∉ pre := fun a ha h => hnd.2.2 a h a (Or.inr ha) rfl
  have hppost : p ∉ post := hnd.2.1.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [seg_append]
    refine ⟨some l, ?_, ?_⟩
    · rcases List.eq_nil_or_concat pre with rfl | ⟨pre0, q, rfl⟩
      · simp [spliceF, hpprev, Seg]
      · simp only [List.concat_eq_append] at *
        obtain ⟨m, hf0, hq⟩ := (seg_append pre0 [q]).mp hf1
        simp only [Seg] at hq
        obtain ⟨rfl, hqp⟩ := hq
        simp only [List.getLast?_concat] at hpprev
        have hqpre0 : q ∉ pre0 := not_mem_of_nodup_append_left hnd.1 (by simp)
        rw [seg_append]
        have hh : (spliceF S l (some p)).head = S.head := by simp [spliceF, hpprev]
        rw [hh]
        refine ⟨some q, seg_congr pre0 (fun a ha => ?_) hf0, ?_⟩
        · have haq : a ≠ q := fun e => hqpre0 (e ▸ ha)
          have hal : a ≠ l := fun e => hlpre (by simp [← e, ha])
          simp [spliceF, hpprev, haq, hal, Ne.symm haq]
        · simp [spliceF, hpprev, Seg]
    · simp only [Seg]
      have hlq : pre.getLast? ≠ some l := fun e => hlpre (List.mem_of_getLast? e)
      have hpq : pre.getLast? ≠ some p := fun e => hppre (List.mem_of_getLast? e)
      refine ⟨trivial, by simp [spliceF, hpprev, hlq], ?_⟩
      have hpn : ((spliceF S l (some p)).link p).next = (S.link p).next := by
        simp [spliceF, hpprev, hpq, Ne.symm hlp]
      rw [hpn]
      refine seg_congr post (fun a ha => ?_) hf2
      have hal : a ≠ l := fun e => hlpost (e ▸ ha)
      have haq : pre.getLast? ≠ some a := fun e => hpost_pre a ha (List.mem_of_getLast? e)
      simp [spliceF, hpprev, haq, hal]
  · rw [bseg_append]
    refine ⟨bseg_congr pre (fun a ha => ?_) hb1, ?_⟩
    · have hal : a ≠ l := fun e => hlpre (e ▸ ha)
      have hap : a ≠ p := fun e => hppre (e ▸ ha)
      simp [spliceF, hal, hap]
    simp only [BSeg]
    refine ⟨by simp [spliceF, hlp, hpprev, getLast?_or_none], by simp [spliceF], ?_⟩
    refine bseg_congr post (fun a ha => ?_) hb2
    have hap : a ≠ p := fun e => hppost (e ▸ ha)
    have hal : a ≠ l := fun e => hlpost (e ▸ ha)
    simp [spliceF, hal, hap]
  · simp only [spliceF, tail_setNextOrHead, setPrev_tail, setNext_tail, ht]
    simp [List.getLast?_append]
  · rw [List.nodup_append]
    refine ⟨hnd.1, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, not_or]; exact ⟨⟨hlp, hlpost⟩, hnd.2.1.1, hnd.2.1.2⟩
    · intro a ha b hb e; subst e
      simp only [List.mem_cons] at hb
      rcases hb with e | e | hb
      · exact hlpre (e ▸ ha)
      · exact hppre (e ▸ ha)
      · exact hpost_pre a hb ha

/-- Unlinking `l` from the list. -/
theorem threaded_unlink {S : SideHeap α} {pre post : List α} {l : α}
    (h : Threaded S (pre ++ l :: post)) : Threaded (unlinkF S l) (pre ++ post) := by
  obtain ⟨hf, hb, ht, hn⟩ := h
  have hnd := hn
  simp only [List.nodup_append, List.nodup_cons, List.mem_cons] at hnd
  rw [bseg_append] at hb
  obtain ⟨hb1, hlp, hb2⟩ := hb
  rw [seg_append] at hf
  obtain ⟨m, hf1, hlm, hf2⟩ := hf
  subst hlm
  have hlprev : (S.link l).prev = pre.getLast? := by
    simp only at hlp; rw [hlp, getLast?_or_none]
  have hlpre : l ∉ pre := fun h => hnd.2.2 l h l (Or.inl rfl) rfl
  have hlpost : l ∉ post := hnd.2.1.1
  have hpost_pre : ∀ a ∈ post, a ∉ pre := fun a ha h => hnd.2.2 a h a (Or.inr ha) rfl
  have hlnext : (S.link l).next = post.head? := by
    cases post with
    | nil => simp only [Seg] at hf2; exact hf2
    | cons n post' => simp only [Seg] at hf2; simpa using hf2.1
  have hlq : pre.getLast? ≠ some l := fun e => hlpre (List.mem_of_getLast? e)
  have hln : post.head? ≠ some l := fun e => hlpost (List.mem_of_head? e)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [seg_append]
    refine ⟨post.head?, ?_, ?_⟩
    · rcases List.eq_nil_or_concat pre with rfl | ⟨pre0, q, rfl⟩
      · simp [unlinkF, hlprev, hlnext, Seg]
      · simp only [List.concat_eq_append] at *
        obtain ⟨m, hf0, hq⟩ := (seg_append pre0 [q]).mp hf1
        simp only [Seg] at hq
        obtain ⟨rfl, hql⟩ := hq
        simp only [List.getLast?_concat] at hlprev hlq
        have hqpre0 : q ∉ pre0 := not_mem_of_nodup_append_left hnd.1 (by simp)
        have hql' : q ≠ l := fun e => hlpre (by simp [e])
        rw [seg_append]
        have hh : (unlinkF S l).head = S.head := by simp [unlinkF, hlprev]
        rw [hh]
        refine ⟨some q, seg_congr pre0 (fun a ha => ?_) hf0, ?_⟩
        · have haq : a ≠ q := fun e => hqpre0 (e ▸ ha)
          have hal : a ≠ l := fun e => hlpre (by simp [← e, ha])
          simp [unlinkF, hlprev, haq, hal, Ne.symm haq]
        · simp [unlinkF, hlprev, hlnext, Seg, hql']
    · cases post with
      | nil => simp [Seg]
      | cons n post' =>
        simp only [Seg] at hf2 ⊢
        have hnl : n ≠ l := by intro e; subst e; simp at hlpost
        have hqn : pre.getLast? ≠ some n := fun e =>
          hpost_pre n (by simp) (List.mem_of_getLast? e)
        have hnn : ((unlinkF S l).link n).next = (S.link n).next := by
          simp [unlinkF, hlprev, hqn, hnl]
        rw [hnn]
        refine ⟨rfl, seg_congr post' (fun a ha => ?_) hf2.2⟩
        have hal : a ≠ l := fun e => hlpost (List.mem_cons_of_mem _ (e ▸ ha))
        have haq : pre.getLast? ≠ some a := fun e =>
          hpost_pre a (by simp [ha]) (List.mem_of_getLast? e)
        simp [unlinkF, hlprev, haq, hal]
  · rw [bseg_append]
    refine ⟨bseg_congr pre (fun a ha => ?_) hb1, ?_⟩
    · have hal : a ≠ l := fun e => hlpre (e ▸ ha)
      have hna : post.head? ≠ some a := fun e => hpost_pre a (List.mem_of_head? e) ha
      simp [unlinkF, hlnext, hal, hna]
    · cases post with
      | nil => trivial
      | cons n post' =>
        simp only [BSeg] at hb2 ⊢
        have hnl : n ≠ l := by intro e; subst e; simp at hlpost
        refine ⟨by simp [unlinkF, hlnext, hlprev, hnl, getLast?_or_none], ?_⟩
        refine bseg_congr post' (fun a ha => ?_) hb2.2
        have hal : a ≠ l := fun e => hlpost (List.mem_cons_of_mem _ (e ▸ ha))
        have han : a ≠ n := fun e => (List.nodup_cons.mp hnd.2.1.2).1 (e ▸ ha)
        simp [unlinkF, hlnext, hal, han, Ne.symm han]
  · cases post with
    | nil => simp [unlinkF, hlnext, hlprev]
    | cons n post' => simp [unlinkF, hlnext, ht, List.getLast?_append]
  · rw [List.nodup_append]
    exact ⟨hnd.1, hnd.2.1.2, fun a ha b hb e => hpost_pre b hb (e ▸ ha)⟩


theorem threaded_setIn {S : SideHeap α} {zs : List α} (a : α) (b : Bool) (h : Threaded S zs) :
    Threaded (S.setIn a b) zs :=
  ⟨seg_congr zs (fun _ _ => by simp) h.fwd, bseg_congr zs (fun _ _ => by simp) h.bwd,
    by simpa using h.tail, h.nodup⟩

theorem threaded_tree {S : SideHeap α} {zs : List α} (T : Heap α) (h : Threaded S zs) :
    Threaded { S with tree := T } zs := ⟨h.fwd, h.bwd, h.tail, h.nodup⟩

/-! ## The sides keep tree and list in step -/

/-- **The side invariant.** The tree holds the levels in key order; the list
holds them in book order: the tree's in-order list for asks (`ws = true`),
its reverse for bids; the count is the size. -/
def SideOK (ws : Bool) (S : SideHeap α) (zs : List α) : Prop :=
  Shape S.tree (if ws then zs else zs.reverse) ∧ Threaded S zs ∧ S.tree.cnt = zs.length

theorem shape_cnt {H : Heap α} {xs : List α} (k : Nat) (h : Shape H xs) :
    Shape { H with cnt := k } xs := by
  obtain ⟨t, ht, e⟩ := h
  exact ⟨t, ⟨ht.rep, ht.root, ht.nodup, ht.sorted⟩, e⟩

theorem reverse_reverse_if (ws : Bool) (xs : List α) :
    (if ws then (if ws then xs else xs.reverse) else (if ws then xs else xs.reverse).reverse) =
      xs := by cases ws <;> simp

/-- **Side insert.** On a good side, inserting a fresh row (resolved, not on
the side) splices it into the list exactly where the tree puts it: the
in-order list `pre ++ post` becomes `pre ++ l :: post` (keys at most its
before, larger after), and the list follows (reversed when descending). -/
theorem sideInsertF_spec (ws : Bool) {S : SideHeap α} {zs : List α} {l : α} {nl : Node α}
    (hS : SideOK ws S zs) (hl : S.tree.nodes l = some nl) (hlz : l ∉ zs) :
    ∃ S' pre post, sideInsertF ws S l = some S' ∧
      (if ws then zs else zs.reverse) = pre ++ post ∧
      (∀ a ∈ pre, keyOf S.tree.nodes a ≤ nl.key) ∧ (∀ a ∈ post, nl.key < keyOf S.tree.nodes a) ∧
      SideOK ws S' (if ws then pre ++ l :: post else (pre ++ l :: post).reverse) ∧
      (S'.link l).inS = true ∧ KeysEq S.tree S'.tree ∧
      (∀ a, a ∉ l :: zs → S'.tree.nodes a = S.tree.nodes a) := by
  obtain ⟨hsh, hT, hcnt⟩ := hS
  let T : Heap α := { S.tree with cnt := S.tree.cnt + 1 }
  have hmem : ∀ a, a ∈ (if ws then zs else zs.reverse) ↔ a ∈ zs := by
    intro a; cases ws <;> simp
  have hlen : (if ws then zs else zs.reverse).length = zs.length := by cases ws <;> simp
  obtain ⟨H', nb, h1, pre, post, e, hs', hp, hq, hnb, hf⟩ :=
    insertF_shape ws (H := T) (shape_cnt _ hsh) hl (fun h => hlz ((hmem l).mp h))
      (by simp [T, hlen, hcnt])
  have hT' : Threaded { S with tree := H' } zs := threaded_tree H' hT
  have hspl : Threaded (spliceF { S with tree := H' } l nb)
      (if ws then pre ++ l :: post else (pre ++ l :: post).reverse) := by
    cases ws with
    | true =>
      simp only [if_true] at e hnb ⊢
      subst e
      cases post with
      | nil => subst hnb; simpa using threaded_splice_none hT' hlz
      | cons p post' =>
        simp at hnb; subst hnb
        exact threaded_splice_some hT' hlz
    | false =>
      simp only [Bool.false_eq_true, if_false] at e hnb ⊢
      have hz : zs = post.reverse ++ pre.reverse := by
        rw [← List.reverse_reverse zs, e]; simp
      subst hz
      rcases List.eq_nil_or_concat pre with rfl | ⟨pre0, p, rfl⟩
      · simp at hnb; subst hnb; simpa using threaded_splice_none hT' hlz
      · simp only [List.concat_eq_append, List.getLast?_concat] at hnb ⊢
        subst hnb
        have := threaded_splice_some (pre := post.reverse) (post := pre0.reverse) (p := p)
          (by simpa using hT') (by simpa using hlz)
        simpa using this
  refine ⟨(spliceF { S with tree := H' } l nb).setIn l true, pre, post, ?_, e, ?_, ?_, ⟨?_, ?_, ?_⟩,
    by simp, ?_⟩
  · simp only [sideInsertF, Option.bind_eq_bind]
    rw [show ({ S.tree with cnt := S.tree.cnt + 1 } : Heap α) = T from rfl, h1]; rfl
  · intro a ha; have := hp a ha; simpa [keyOf, T] using this
  · intro a ha; have := hq a ha; simpa [keyOf, T] using this
  · simp only [setIn_tree, spliceF_tree]; rw [reverse_reverse_if]; exact hs'
  · exact threaded_setIn l true hspl
  · simp only [setIn_tree, spliceF_tree]
    rw [hf.cnt]; simp only [T, hcnt]
    have hl2 := congrArg List.length e
    rw [hlen] at hl2
    cases ws <;> simp at hl2 ⊢ <;> omega
  · simp only [setIn_tree, spliceF_tree]
    refine ⟨fun a => (hf.keys a).trans (by simp [keyOf, T]), fun a ha => ?_⟩
    rw [hf.out a (fun h => ha (by
      rcases List.mem_cons.mp h with h | h
      · simp [h]
      · exact List.mem_cons_of_mem _ ((hmem a).mp h)))]


theorem reverse_erase_nodup {zs : List α} {l : α} (h : zs.Nodup) :
    zs.reverse.erase l = (zs.erase l).reverse := by
  by_cases hl : l ∈ zs
  · obtain ⟨pre, post, rfl⟩ := List.append_of_mem hl
    have hnd := h
    simp only [List.nodup_append, List.nodup_cons] at hnd
    have hpre : l ∉ pre := fun h' => hnd.2.2 l h' l (by simp) rfl
    have hpost : l ∉ post := hnd.2.1.1
    rw [erase_mid rfl hpre]
    rw [erase_mid (pre := post.reverse) (post := pre.reverse) (by simp) (by simpa using hpost)]
    simp
  · rw [List.erase_of_not_mem hl, List.erase_of_not_mem (by simpa using hl)]

/-- **Side remove.** On a good side, removing a level on it leaves the side
holding `zs.erase l` (tree and list), with `l` unmarked. -/
theorem sideRemoveF_spec (ws : Bool) {S : SideHeap α} {zs : List α} {l : α}
    (hS : SideOK ws S zs) (hl : l ∈ zs) :
    ∃ S', sideRemoveF S l = some S' ∧ SideOK ws S' (zs.erase l) ∧ (S'.link l).inS = false ∧
      KeysEq S.tree S'.tree ∧ (∀ a, a ∉ zs → S'.tree.nodes a = S.tree.nodes a) := by
  obtain ⟨hsh, hT, hcnt⟩ := hS
  have hmem : ∀ a, a ∈ (if ws then zs else zs.reverse) ↔ a ∈ zs := by
    intro a; cases ws <;> simp
  have hlen : (if ws then zs else zs.reverse).length = zs.length := by cases ws <;> simp
  obtain ⟨T, h1, hs1, hf1, -⟩ := treeRemoveF_shape hsh ((hmem l).mpr hl) (by simp [hlen, hcnt])
  obtain ⟨pre, post, hzs⟩ := List.append_of_mem hl
  have hnd := hT.nodup
  have hlpre : l ∉ pre := by
    rw [hzs] at hnd; simp only [List.nodup_append] at hnd
    exact fun h' => hnd.2.2 l h' l (by simp) rfl
  have her : zs.erase l = pre ++ post := erase_mid hzs hlpre
  rw [hzs] at hT
  have hU := threaded_unlink (threaded_tree T hT)
  rw [← her] at hU
  refine ⟨{ unlinkF { S with tree := T } l with
      tree := { (unlinkF { S with tree := T } l).tree with
        cnt := (unlinkF { S with tree := T } l).tree.cnt - 1 } }, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [sideRemoveF, h1]
  · simp only [unlinkF_tree]
    apply shape_cnt
    cases ws with
    | true => simpa using hs1
    | false => simpa [reverse_erase_nodup hT.nodup |>.symm, hzs] using
        (show Shape T (zs.reverse.erase l) by simpa using hs1)
  · exact ⟨hU.fwd, hU.bwd, hU.tail, hU.nodup⟩
  · simp only [unlinkF_tree]; rw [hf1.cnt, hcnt, List.length_erase_of_mem hl]
  · simp [unlinkF]
  · simp only [unlinkF_tree]; exact hf1.keys
  · intro a ha; simp only [unlinkF_tree]; exact hf1.out a (fun h => ha ((hmem a).mp h))

/-- **Side lower bound.** On a good ascending side the tree's lower-bound walk
finds the first row of the list whose key is at least `k`. -/
theorem sideLbF_eq {S : SideHeap α} {zs : List α} (hS : SideOK true S zs) (k : Nat) :
    sideLbF S k = some (zs.find? (Ge S.tree k)) := by
  obtain ⟨hsh, -, hcnt⟩ := hS
  exact lbF_eq hsh (by simp [hcnt]) k

/-! ## The ordered list's view

The list order of an `OrdList` is one comparator, `ahead ws`: a key is
ahead of another when it is smaller (`ws = true`, ascending) or larger
(`ws = false`, descending). `insertBy` puts an element before the first
element it is ahead of. Moved from the exchange's contract (`ahead`,
`insertBy`), where the side's two directions are `sell` (ascending) and
`buy` (descending), keyed by `Nat` here. -/

/-- `k` comes before `k'` in the list: smaller when ascending, larger when
descending. -/
def ahead (ws : Bool) (k k' : Nat) : Prop := if ws then k < k' else k' < k

instance (ws : Bool) (k k' : Nat) : Decidable (ahead ws k k') := by
  unfold ahead; cases ws <;> exact inferInstance

/-- Insert `l` before the first element it is ahead of. -/
def insertBy (key : α → Nat) (ws : Bool) (l : α) : List α → List α
  | [] => [l]
  | x :: rest => if ahead ws (key l) (key x) then l :: x :: rest else x :: insertBy key ws l rest

theorem mem_insertBy {key : α → Nat} {ws : Bool} {l x : α} :
    ∀ {xs : List α}, x ∈ insertBy key ws l xs ↔ x = l ∨ x ∈ xs
  | [] => by simp [insertBy]
  | y :: rest => by
    simp only [insertBy]
    split
    · simp
    · simp only [List.mem_cons, mem_insertBy (xs := rest)]
      constructor
      · rintro (h | h | h) <;> simp [h]
      · rintro (h | h | h) <;> simp [h]

/-- Inserting by key into a list ascending by key keeps it ascending. -/
theorem insertBy_sorted {key : α → Nat} (l : α) :
    ∀ xs : List α, xs.Pairwise (fun a b => key a ≤ key b) →
      (insertBy key true l xs).Pairwise (fun a b => key a ≤ key b)
  | [], _ => by simp [insertBy]
  | x :: xs, hp => by
    rw [List.pairwise_cons] at hp
    simp only [insertBy]
    split
    · next hc =>
      simp only [ahead, if_true] at hc
      refine List.pairwise_cons.mpr ⟨fun b hb => ?_, List.pairwise_cons.mpr hp⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · omega
      · have := hp.1 b hb; omega
    · next hc =>
      simp only [ahead, if_true] at hc
      refine List.pairwise_cons.mpr ⟨fun b hb => ?_, insertBy_sorted l xs hp.2⟩
      rcases mem_insertBy.mp hb with rfl | hb
      · omega
      · exact hp.1 b hb

/-- The keyed insert is a permutation of the row and the list. -/
theorem insertBy_perm {key : α → Nat} {ws : Bool} {l : α} :
    ∀ (xs : List α), (insertBy key ws l xs).Perm (l :: xs)
  | [] => .refl _
  | y :: rest => by
    simp only [insertBy]
    split
    · exact .refl _
    · exact ((insertBy_perm rest).cons y).trans (.swap l y rest)

theorem length_insertBy {key : α → Nat} {ws : Bool} {l : α} :
    ∀ (xs : List α), (insertBy key ws l xs).length = xs.length + 1
  | [] => rfl
  | y :: rest => by
    simp only [insertBy]
    split
    · simp
    · simp [length_insertBy rest]

/-- `insertBy` reads the key only on the list and the new element. -/
theorem insertBy_congr {key key' : α → Nat} {ws : Bool} {l : α} :
    ∀ {xs : List α}, (∀ a, a = l ∨ a ∈ xs → key a = key' a) → insertBy key ws l xs = insertBy key' ws l xs
  | [], _ => rfl
  | y :: rest, h => by
    simp only [insertBy]
    rw [h l (Or.inl rfl), h y (Or.inr (List.mem_cons_self ..)),
      insertBy_congr (xs := rest) (fun a ha => h a (by
        rcases ha with ha | ha
        · exact Or.inl ha
        · exact Or.inr (List.mem_cons_of_mem _ ha)))]

/-- `insertBy` puts `l` after every element it is not ahead of and before
the first it is ahead of. -/
theorem insertBy_split (key : α → Nat) (ws : Bool) (l : α) :
    ∀ (pre post : List α), (∀ b ∈ pre, ¬ ahead ws (key l) (key b)) →
      (∀ b ∈ post.head?, ahead ws (key l) (key b)) →
      insertBy key ws l (pre ++ post) = pre ++ l :: post
  | [], [], _, _ => rfl
  | [], b :: post, _, hq => by simp [insertBy, hq b rfl]
  | a :: pre, post, hp, hq => by
    simp only [List.cons_append, insertBy, hp a (by simp), if_false]
    rw [insertBy_split key ws l pre post (fun b hb => hp b (by simp [hb])) hq]

/-- **Insert, on the view.** The ascending side insert leaves the list
`insertBy` makes, keyed by the tree's keys: the new row goes after every row
of key at most its own, so equal keys keep insertion order. (Descending, the
reversed in-order list would put it before its equals; `Rbtree` ascends.) -/
theorem sideInsertF_insertBy {S : SideHeap α} {zs : List α} {l : α}
    {nl : Node α} (hS : SideOK true S zs) (hl : S.tree.nodes l = some nl) (hlz : l ∉ zs) :
    ∃ S', sideInsertF true S l = some S' ∧ SideOK true S' (insertBy (keyOf S.tree.nodes) true l zs) ∧
      (S'.link l).inS = true ∧ KeysEq S.tree S'.tree ∧
      (∀ a, a ∉ l :: zs → S'.tree.nodes a = S.tree.nodes a) := by
  obtain ⟨S', pre, post, h, e, hp, hq, hok, hin, hkeys, hout⟩ := sideInsertF_spec true hS hl hlz
  have hkl : keyOf S.tree.nodes l = nl.key := by simp [keyOf, hl]
  refine ⟨S', h, ?_, hin, hkeys, hout⟩
  simp only [if_true] at e hok
  have := insertBy_split (keyOf S.tree.nodes) true l pre post
    (fun b hb => by have := hp b hb; simp only [ahead, if_true, hkl]; omega)
    (fun b hb => by
      have := hq b (List.mem_of_head? hb); simp only [ahead, if_true, hkl]; omega)
  rw [e, this]; exact hok

theorem find?_congr {p q : α → Bool} : ∀ {l : List α}, (∀ a ∈ l, p a = q a) →
    l.find? p = l.find? q
  | [], _ => rfl
  | a :: l, h => by
    rw [List.find?_cons, List.find?_cons, h a (by simp),
      find?_congr (fun b hb => h b (by simp [hb]))]

end Amcc.Gen.Rbtree.Side
