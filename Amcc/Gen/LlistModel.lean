import Amcc.Containers.Basic

/-!
# `Llist`: the intrusive doubly linked list, as a lens model

One list over an abstract state `σ`: each element's links
(`next`/`prev`/`inl`) and the parent's head fields (`head`/`tail`/`n`), as two
lenses with their four laws (`ListLens`). Its two operations are the C's
statement lists, one field write per assignment, in the C's order
(`insertTailF`, `removeF`); `Amcc/Gen/LlistProof.lean` shows that the
generated functions compute them on memory, through the lens that reads a
field's names at object paths.

Ported from `Containers/IList/Model.lean` (itself the multi-asset exchange's
`Store/C/List.lean`): the handle type is now any `H` with decidable equality
(here object paths), and `prevB`/`Chain.prev_eq` were added for `Prev`. The
text is otherwise unchanged.

## What a client cites

* `chain_insertTailF`: `Chain L s qs → o ∉ qs →
  Chain L (L.insertTailF s o) (qs ++ [o])` (insert at the tail; the list is
  in arrival order).
* `chain_removeF`: `Chain L s qs → o ∈ qs → Chain L (L.removeF s o)
  (qs.erase o)`; and `chainInv_*`, with the membership flag exact over a
  universe of rows.
* reads: `Chain.head_eq` (the head is `qs.head?`), `Chain.next_eq`
  (`next q = nextAfter qs q`), `Chain.prev_eq` (`prev q = prevB none qs q`);
* frame within the list's own fields: `insertTailF_elem_not_mem`,
  `removeF_elem_not_mem` (rows not on the list, and not `o`, keep their
  links), `insertTailF_frame`, `removeF_frame` (anything the two setters leave
  alone);
* field by field: `insertTailF_next`/`_prev`/`_inl`/`_head`/`_tail`/`_n`, and
  the same for `removeF`.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.Llist

open Amcc.Containers

-- A handle `H`: whatever names a row (an object path, in the generated code).
variable {H : Type} [DecidableEq H]

/-! ## Links and heads -/

/-- An element's links in one list (`*_next`, `*_prev`, `*_in`). -/
@[ext] structure Link (H : Type) where
  next : Option H
  prev : Option H
  inl  : Bool

/-- A parent's fields for one list (`*_head`, `*_tail`, `*_n`). -/
@[ext] structure Head (H : Type) where
  head : Option H
  tail : Option H
  n    : UInt32


/-! ## A list over a state: two lenses -/

/-- One intrusive list over a state `σ`: the element's links and the parent's
head fields, each a lens. -/
structure ListLens (H : Type) [DecidableEq H] (σ : Type) where
  elem    : σ → H → Link H
  setElem : σ → H → Link H → σ
  par     : σ → Head H
  setPar  : σ → Head H → σ
  elem_setElem : ∀ s p k q, elem (setElem s p k) q = if q = p then k else elem s q
  par_setElem  : ∀ s p k, par (setElem s p k) = par s
  elem_setPar  : ∀ s k q, elem (setPar s k) q = elem s q
  par_setPar   : ∀ s k, par (setPar s k) = k

namespace ListLens

variable {σ : Type} (L : ListLens H σ)

/-! ### Single-field assignments -/

/-- `p->nx = v` -/
def wNext (s : σ) (p : H) (v : Option H) : σ := L.setElem s p { L.elem s p with next := v }
/-- `p->pv = v` -/
def wPrev (s : σ) (p : H) (v : Option H) : σ := L.setElem s p { L.elem s p with prev := v }
/-- `p->in = b` -/
def wIn (s : σ) (p : H) (b : Bool) : σ := L.setElem s p { L.elem s p with inl := b }
/-- `hd = v` -/
def wHead (s : σ) (v : Option H) : σ := L.setPar s { L.par s with head := v }
/-- `tl = v` -/
def wTail (s : σ) (v : Option H) : σ := L.setPar s { L.par s with tail := v }
/-- `cnt = v` -/
def wN (s : σ) (v : UInt32) : σ := L.setPar s { L.par s with n := v }

/-! ### The two statement lists -/

/-- `listInsertTail`:
```c
_old = tl; o->nx = NULL; o->pv = _old; o->in = true;
if (_old != NULL) { _old->nx = o; } else { hd = o; }
tl = o; cnt = cnt + 1;
``` -/
def insertTailF (s : σ) (o : H) : σ :=
  let old := (L.par s).tail
  let s := L.wNext s o none
  let s := L.wPrev s o old
  let s := L.wIn s o true
  let s := match old with
    | some t => L.wNext s t (some o)
    | none => L.wHead s (some o)
  let s := L.wTail s (some o)
  L.wN s ((L.par s).n + 1)

/-- `listRemove`:
```c
_prev = o->pv; _next = o->nx;
if (_prev != NULL) { _prev->nx = _next; } else { hd = _next; }
if (_next != NULL) { _next->pv = _prev; } else { tl = _prev; }
o->nx = NULL; o->pv = NULL; o->in = false; cnt = cnt - 1;
``` -/
def removeF (s : σ) (o : H) : σ :=
  let prv := (L.elem s o).prev
  let nxt := (L.elem s o).next
  let s := match prv with
    | some p => L.wNext s p nxt
    | none => L.wHead s nxt
  let s := match nxt with
    | some n => L.wPrev s n prv
    | none => L.wTail s prv
  let s := L.wNext s o none
  let s := L.wPrev s o none
  let s := L.wIn s o false
  L.wN s ((L.par s).n - 1)

/-! ### What each assignment does -/

section fields
variable (s : σ) (p q : H)

@[simp] theorem elem_wNext (v) : L.elem (L.wNext s p v) q = if q = p then { L.elem s p with next := v } else L.elem s q := L.elem_setElem ..
@[simp] theorem elem_wPrev (v) : L.elem (L.wPrev s p v) q = if q = p then { L.elem s p with prev := v } else L.elem s q := L.elem_setElem ..
@[simp] theorem elem_wIn (b) : L.elem (L.wIn s p b) q = if q = p then { L.elem s p with inl := b } else L.elem s q := L.elem_setElem ..
@[simp] theorem elem_wHead (v) : L.elem (L.wHead s v) q = L.elem s q := L.elem_setPar ..
@[simp] theorem elem_wTail (v) : L.elem (L.wTail s v) q = L.elem s q := L.elem_setPar ..
@[simp] theorem elem_wN (v) : L.elem (L.wN s v) q = L.elem s q := L.elem_setPar ..
@[simp] theorem par_wNext (v) : L.par (L.wNext s p v) = L.par s := L.par_setElem ..
@[simp] theorem par_wPrev (v) : L.par (L.wPrev s p v) = L.par s := L.par_setElem ..
@[simp] theorem par_wIn (b) : L.par (L.wIn s p b) = L.par s := L.par_setElem ..
@[simp] theorem par_wHead (v) : L.par (L.wHead s v) = { L.par s with head := v } := L.par_setPar ..
@[simp] theorem par_wTail (v) : L.par (L.wTail s v) = { L.par s with tail := v } := L.par_setPar ..
@[simp] theorem par_wN (v) : L.par (L.wN s v) = { L.par s with n := v } := L.par_setPar ..

theorem next_wNext (v) : (L.elem (L.wNext s p v) q).next = if q = p then v else (L.elem s q).next := by
  rw [elem_wNext]; split <;> rfl
theorem next_wPrev (v) : (L.elem (L.wPrev s p v) q).next = (L.elem s q).next := by
  rw [elem_wPrev]; split <;> simp_all
theorem next_wIn (v) : (L.elem (L.wIn s p v) q).next = (L.elem s q).next := by
  rw [elem_wIn]; split <;> simp_all
theorem prev_wNext (v) : (L.elem (L.wNext s p v) q).prev = (L.elem s q).prev := by
  rw [elem_wNext]; split <;> simp_all
theorem prev_wPrev (v) : (L.elem (L.wPrev s p v) q).prev = if q = p then v else (L.elem s q).prev := by
  rw [elem_wPrev]; split <;> rfl
theorem prev_wIn (v) : (L.elem (L.wIn s p v) q).prev = (L.elem s q).prev := by
  rw [elem_wIn]; split <;> simp_all
theorem inl_wNext (v) : (L.elem (L.wNext s p v) q).inl = (L.elem s q).inl := by
  rw [elem_wNext]; split <;> simp_all
theorem inl_wPrev (v) : (L.elem (L.wPrev s p v) q).inl = (L.elem s q).inl := by
  rw [elem_wPrev]; split <;> simp_all
theorem inl_wIn (v) : (L.elem (L.wIn s p v) q).inl = if q = p then v else (L.elem s q).inl := by
  rw [elem_wIn]; split <;> rfl

end fields

/-! ### The state after each function, field by field

These hold unconditionally: they are what the statement lists compute. -/

section after
variable (s : σ) (o q : H)

theorem insertTailF_next : (L.elem (L.insertTailF s o) q).next =
    if (L.par s).tail = some q then some o else if q = o then none else (L.elem s q).next := by
  unfold insertTailF
  cases ht : (L.par s).tail with
  | none => by_cases hq : q = o <;> simp [hq]
  | some t =>
    by_cases hqt : q = t
    · subst hqt; by_cases hq : q = o <;> simp_all
    · have := Ne.symm hqt
      by_cases hq : q = o <;> simp_all

theorem insertTailF_prev : (L.elem (L.insertTailF s o) q).prev =
    if q = o then (L.par s).tail else (L.elem s q).prev := by
  unfold insertTailF
  cases ht : (L.par s).tail with
  | none => by_cases hq : q = o <;> simp [hq]
  | some t => by_cases hq : q = o <;> by_cases ht' : q = t <;> simp_all

theorem insertTailF_inl : (L.elem (L.insertTailF s o) q).inl =
    if q = o then true else (L.elem s q).inl := by
  unfold insertTailF
  cases ht : (L.par s).tail with
  | none => by_cases hq : q = o <;> simp [hq]
  | some t => by_cases hq : q = o <;> by_cases ht' : q = t <;> simp_all

theorem insertTailF_head : (L.par (L.insertTailF s o)).head =
    if (L.par s).tail = none then some o else (L.par s).head := by
  unfold insertTailF
  cases ht : (L.par s).tail <;> simp

theorem insertTailF_tail : (L.par (L.insertTailF s o)).tail = some o := by
  unfold insertTailF
  cases ht : (L.par s).tail <;> simp

theorem insertTailF_n : (L.par (L.insertTailF s o)).n = (L.par s).n + 1 := by
  unfold insertTailF
  cases ht : (L.par s).tail <;> simp

theorem removeF_next : (L.elem (L.removeF s o) q).next =
    if q = o then none else if (L.elem s o).prev = some q then (L.elem s o).next
    else (L.elem s q).next := by
  unfold removeF
  rcases hp : (L.elem s o).prev with _ | p <;> rcases hn : (L.elem s o).next with _ | n <;>
    simp only [next_wNext, next_wPrev, next_wIn, elem_wHead, elem_wTail, elem_wN,
      Option.some.injEq, reduceCtorEq, if_false] <;>
    by_cases hq : q = o <;> simp only [hq, if_true, if_false] <;>
    first | rfl | (by_cases h : p = q <;> first | (subst h; simp) | simp [h, Ne.symm h])

theorem removeF_prev : (L.elem (L.removeF s o) q).prev =
    if q = o then none else if (L.elem s o).next = some q then (L.elem s o).prev
    else (L.elem s q).prev := by
  unfold removeF
  rcases hp : (L.elem s o).prev with _ | p <;> rcases hn : (L.elem s o).next with _ | n <;>
    simp only [prev_wNext, prev_wPrev, prev_wIn, elem_wHead, elem_wTail, elem_wN,
      Option.some.injEq, reduceCtorEq, if_false] <;>
    by_cases hq : q = o <;> simp only [hq, if_true, if_false] <;>
    first | rfl | (by_cases h : n = q <;> first | (subst h; simp) | simp [h, Ne.symm h])

theorem removeF_inl : (L.elem (L.removeF s o) q).inl =
    if q = o then false else (L.elem s q).inl := by
  unfold removeF
  rcases hp : (L.elem s o).prev with _ | p <;> rcases hn : (L.elem s o).next with _ | n <;>
    simp only [inl_wNext, inl_wPrev, inl_wIn, elem_wHead, elem_wTail, elem_wN] <;>
    by_cases hq : q = o <;> simp [hq]

theorem removeF_head : (L.par (L.removeF s o)).head =
    if (L.elem s o).prev = none then (L.elem s o).next else (L.par s).head := by
  unfold removeF
  cases hp : (L.elem s o).prev <;> cases hn : (L.elem s o).next <;> simp

theorem removeF_tail : (L.par (L.removeF s o)).tail =
    if (L.elem s o).next = none then (L.elem s o).prev else (L.par s).tail := by
  unfold removeF
  cases hp : (L.elem s o).prev <;> cases hn : (L.elem s o).next <;> simp

theorem removeF_n : (L.par (L.removeF s o)).n = (L.par s).n - 1 := by
  unfold removeF
  cases hp : (L.elem s o).prev <;> cases hn : (L.elem s o).next <;> simp

end after

/-! ### Frame -/

/-- Any observation that neither lens's setter changes is unchanged by the
insert: the function writes only the list's own fields. -/
theorem insertTailF_frame {τ : Type} (obs : σ → τ)
    (hE : ∀ s p k, obs (L.setElem s p k) = obs s) (hP : ∀ s k, obs (L.setPar s k) = obs s)
    (s : σ) (o : H) : obs (L.insertTailF s o) = obs s := by
  unfold insertTailF
  cases (L.par s).tail <;> simp [wNext, wPrev, wIn, wHead, wTail, wN, hE, hP]

theorem removeF_frame {τ : Type} (obs : σ → τ)
    (hE : ∀ s p k, obs (L.setElem s p k) = obs s) (hP : ∀ s k, obs (L.setPar s k) = obs s)
    (s : σ) (o : H) : obs (L.removeF s o) = obs s := by
  unfold removeF
  cases (L.elem s o).prev <;> cases (L.elem s o).next <;>
    simp [wNext, wPrev, wIn, wHead, wTail, wN, hE, hP]

/-- The insert writes the links of `o` and of the old tail only. -/
theorem insertTailF_elem_other (s : σ) {o q : H} (hq : q ≠ o)
    (ht : (L.par s).tail ≠ some q) : L.elem (L.insertTailF s o) q = L.elem s q := by
  ext
  · rw [insertTailF_next]; simp [hq, ht]
  · rw [insertTailF_prev]; simp [hq]
  · rw [insertTailF_inl]; simp [hq]

/-- The remove writes the links of `o` and of its two neighbours only. -/
theorem removeF_elem_other (s : σ) {o q : H} (hq : q ≠ o)
    (hp : (L.elem s o).prev ≠ some q) (hn : (L.elem s o).next ≠ some q) :
    L.elem (L.removeF s o) q = L.elem s q := by
  ext
  · rw [removeF_next]; simp [hq, hp]
  · rw [removeF_prev]; simp [hq, hn]
  · rw [removeF_inl]; simp [hq]

/-! ## The chain predicates -/

/-- `Seg nx qs e`: following `nx` from each element of `qs` gives the next
one, and from the last gives `e`. -/
def Seg (nx : H → Option H) : List H → Option H → Prop
  | [], _ => True
  | a :: r, e => nx a = r.head?.or e ∧ Seg nx r e

/-- `Bwd pv b qs`: `pv` of each element of `qs` is the one before it, and of
the first is `b`. -/
def Bwd (pv : H → Option H) : Option H → List H → Prop
  | _, [] => True
  | b, a :: r => pv a = b ∧ Bwd pv (some a) r

theorem seg_congr {nx nx' : H → Option H} :
    ∀ {qs : List H} {e : Option H}, (∀ q ∈ qs, nx' q = nx q) → Seg nx qs e → Seg nx' qs e
  | [], _, _, _ => trivial
  | a :: r, _, h, ⟨h1, h2⟩ =>
    ⟨by rw [h a (by simp)]; exact h1, seg_congr (fun q hq => h q (List.mem_cons_of_mem _ hq)) h2⟩

theorem bwd_congr {pv pv' : H → Option H} :
    ∀ {qs : List H} {b : Option H}, (∀ q ∈ qs, pv' q = pv q) → Bwd pv b qs → Bwd pv' b qs
  | [], _, _, _ => trivial
  | a :: r, _, h, ⟨h1, h2⟩ =>
    ⟨by rw [h a (by simp)]; exact h1, bwd_congr (fun q hq => h q (List.mem_cons_of_mem _ hq)) h2⟩

theorem seg_append (nx : H → Option H) (B : List H) (e : Option H) :
    ∀ A : List H, Seg nx (A ++ B) e ↔ Seg nx A (B.head?.or e) ∧ Seg nx B e
  | [] => by simp [Seg]
  | a :: A => by
    have ih := seg_append nx B e A
    have hh : (A ++ B).head?.or e = A.head?.or (B.head?.or e) := by cases A <;> simp
    simp only [List.cons_append, Seg, ih, hh, and_assoc]

theorem bwd_append (pv : H → Option H) (B : List H) :
    ∀ (A : List H) (b : Option H), Bwd pv b (A ++ B) ↔ Bwd pv b A ∧ Bwd pv (A.getLast?.or b) B
  | [], b => by simp [Bwd]
  | a :: A, b => by
    have ih := bwd_append pv B A (some a)
    have hh : A.getLast?.or (some a) = (a :: A).getLast?.or b := by
      rw [List.getLast?_cons]; cases A.getLast? <;> simp
    simp only [List.cons_append, Bwd, ih, hh, and_assoc]

/-- Redirecting the last element's link: the rest of the segment stands. -/
theorem seg_retarget {nx nx' : H → Option H} {e' : Option H} :
    ∀ {A : List H} {e : Option H}, A.Nodup → Seg nx A e →
      (∀ q ∈ A, A.getLast? ≠ some q → nx' q = nx q) →
      (∀ q, A.getLast? = some q → nx' q = e') → Seg nx' A e'
  | [], _, _, _, _, _ => trivial
  | [a], _, _, _, _, hl => ⟨by simp [hl a (by simp)], trivial⟩
  | a :: b :: r, e, hnd, ⟨h1, h2⟩, ho, hl => by
    have hnd' := List.nodup_cons.mp hnd
    have hlast : (a :: b :: r).getLast? = (b :: r).getLast? := List.getLast?_cons_cons
    have hne : (b :: r).getLast? ≠ some a := by
      intro e; exact hnd'.1 (List.mem_of_getLast? e)
    refine ⟨?_, seg_retarget hnd'.2 h2 (fun q hq hq' => ho q (List.mem_cons_of_mem _ hq)
      (by rw [hlast]; exact hq')) (fun q hq => hl q (by rw [hlast]; exact hq))⟩
    rw [ho a (by simp) (by rw [hlast]; exact hne), h1]; simp

/-- Redirecting the first element's back link: the rest stands. -/
theorem bwd_retarget {pv pv' : H → Option H} {b' : Option H} :
    ∀ {A : List H} {b : Option H}, A.Nodup → Bwd pv b A →
      (∀ q ∈ A, A.head? ≠ some q → pv' q = pv q) →
      (∀ q, A.head? = some q → pv' q = b') → Bwd pv' b' A
  | [], _, _, _, _, _ => trivial
  | a :: r, _, hnd, ⟨_, h2⟩, ho, hh => by
    have hnd' := List.nodup_cons.mp hnd
    refine ⟨hh a rfl, bwd_congr (fun q hq => ho q (List.mem_cons_of_mem _ hq) ?_) h2⟩
    intro e; simp at e; subst e; exact hnd'.1 hq

theorem seg_next {nx : H → Option H} :
    ∀ {qs : List H}, qs.Nodup → Seg nx qs none → ∀ q ∈ qs, nx q = nextAfter qs q
  | [], _, _, q, hq => by cases hq
  | a :: r, hnd, ⟨h1, h2⟩, q, hq => by
    by_cases e : a = q
    · subst e; simp [nextAfter, h1]
    · have hq' : q ∈ r := by
        rcases List.mem_cons.mp hq with h | h
        · exact absurd h.symm e
        · exact h
      simp only [nextAfter, e, if_false]
      exact seg_next (List.nodup_cons.mp hnd).2 h2 q hq'

/-- **The list invariant**: the parent's head, tail and count, and the
elements' `next`, `prev` and membership flag, are those of the list `qs` of
distinct handles. -/
structure Chain (s : σ) (qs : List H) : Prop where
  nodup : qs.Nodup
  head  : (L.par s).head = qs.head?
  tail  : (L.par s).tail = qs.getLast?
  count : (L.par s).n = UInt32.ofNat qs.length
  fwd   : Seg (fun q => (L.elem s q).next) qs none
  bwd   : Bwd (fun q => (L.elem s q).prev) none qs
  flag  : ∀ q ∈ qs, (L.elem s q).inl = true

/-- The membership flag is exact over a universe of rows. -/
def Flagged (s : σ) (rows qs : List H) : Prop :=
  ∀ q ∈ rows, (L.elem s q).inl = true ↔ q ∈ qs

/-- `Chain`, with the list inside the universe `rows` and the flag exact
over it (AMCC's `TailListInv` shape). -/
structure ChainInv (s : σ) (rows qs : List H) : Prop where
  chain : L.Chain s qs
  sub   : ∀ q ∈ qs, q ∈ rows
  flags : L.Flagged s rows qs

theorem uint32_ofNat_succ (a : Nat) : UInt32.ofNat a + 1 = UInt32.ofNat (a + 1) := by
  apply UInt32.toNat.inj
  simp [UInt32.toNat_ofNat', UInt32.toNat_add, Nat.add_mod]

theorem uint32_ofNat_pred (a : Nat) (h : 0 < a) :
    UInt32.ofNat a - 1 = UInt32.ofNat (a - 1) := by
  have hs := uint32_ofNat_succ (a - 1)
  rw [Nat.sub_add_cancel h] at hs
  rw [← hs]
  simp

/-- `Chain` depends only on the list's fields of the rows on it. -/
theorem chain_congr {s s' : σ} {qs : List H} (h : L.Chain s qs)
    (he : ∀ q ∈ qs, L.elem s' q = L.elem s q) (hp : L.par s' = L.par s) : L.Chain s' qs where
  nodup := h.nodup
  head := by rw [hp]; exact h.head
  tail := by rw [hp]; exact h.tail
  count := by rw [hp]; exact h.count
  fwd := seg_congr (fun q hq => by rw [he q hq]) h.fwd
  bwd := bwd_congr (fun q hq => by rw [he q hq]) h.bwd
  flag := fun q hq => by rw [he q hq]; exact h.flag q hq

theorem chainInv_congr {s s' : σ} {rows qs : List H} (h : L.ChainInv s rows qs)
    (he : ∀ q, L.elem s' q = L.elem s q) (hp : L.par s' = L.par s) : L.ChainInv s' rows qs where
  chain := L.chain_congr h.chain (fun q _ => he q) hp
  sub := h.sub
  flags := fun q hq => by rw [he q]; exact h.flags q hq

/-! ## Reads -/

/-- The first element (`*_head`) is the list's head. -/
theorem Chain.head_eq {L : ListLens H σ} {s : σ} {qs : List H} (h : L.Chain s qs) :
    (L.par s).head = qs.head? := h.head

/-- The element after `q` (`q->*_next`) is the list's next one. -/
theorem Chain.next_eq {L : ListLens H σ} {s : σ} {qs : List H} (h : L.Chain s qs) :
    ∀ q ∈ qs, (L.elem s q).next = nextAfter qs q :=
  seg_next h.nodup h.fwd

/-- The element before `q` in `qs` (`b` before the first). -/
def prevB : Option H → List H → H → Option H
  | _, [], _ => none
  | b, a :: r, q => if a = q then b else prevB (some a) r q

theorem bwd_prev {pv : H → Option H} :
    ∀ {qs : List H} {b : Option H}, qs.Nodup → Bwd pv b qs → ∀ q ∈ qs, pv q = prevB b qs q
  | [], _, _, _, q, hq => by cases hq
  | a :: r, b, hnd, ⟨h1, h2⟩, q, hq => by
    by_cases e : a = q
    · subst e; simp [prevB, h1]
    · have hq' : q ∈ r := by
        rcases List.mem_cons.mp hq with h | h
        · exact absurd h.symm e
        · exact h
      simp only [prevB, e, if_false]
      exact bwd_prev (List.nodup_cons.mp hnd).2 h2 q hq'

/-- The element before `q` (`q->*_prev`) is the list's previous one. -/
theorem Chain.prev_eq {L : ListLens H σ} {s : σ} {qs : List H} (h : L.Chain s qs) :
    ∀ q ∈ qs, (L.elem s q).prev = prevB none qs q :=
  bwd_prev h.nodup h.bwd

/-! ## Insert at the tail -/

theorem chain_insertTailF {s : σ} {qs : List H} {o : H} (h : L.Chain s qs)
    (ho : o ∉ qs) : L.Chain (L.insertTailF s o) (qs ++ [o]) := by
  have hto : (L.par s).tail ≠ some o := by
    rw [h.tail]; intro e; exact ho (List.mem_of_getLast? e)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact List.nodup_append.mpr ⟨h.nodup, by simp, fun a ha b hb => by
      simp at hb; subst hb; intro e; subst e; exact ho ha⟩
  · rw [insertTailF_head, h.tail, h.head]
    cases qs with
    | nil => simp
    | cons a r => simp
  · rw [insertTailF_tail]; simp
  · rw [insertTailF_n, h.count, List.length_append, uint32_ofNat_succ]; rfl
  · refine (seg_append _ [o] none qs).mpr ⟨?_, ?_⟩
    · refine seg_retarget h.nodup h.fwd (fun q hq hq' => ?_) (fun q hq => ?_)
      · have hqo : q ≠ o := fun e => ho (e ▸ hq)
        rw [insertTailF_next, h.tail]; simp [hq', hqo]
      · rw [insertTailF_next, h.tail, hq]; simp
    · refine ⟨?_, trivial⟩
      dsimp only; rw [insertTailF_next]; simp [hto]
  · refine (bwd_append _ [o] qs none).mpr ⟨?_, ?_, trivial⟩
    · refine bwd_congr (fun q hq => ?_) h.bwd
      have hqo : q ≠ o := fun e => ho (e ▸ hq)
      rw [insertTailF_prev]; simp [hqo]
    · dsimp only; rw [insertTailF_prev, h.tail]; simp
  · intro q hq
    rw [insertTailF_inl]
    by_cases hqo : q = o
    · simp [hqo]
    · have : q ∈ qs := by simpa [hqo] using hq
      simp [hqo, h.flag q this]

theorem chainInv_insertTailF {s : σ} {rows qs : List H} {o : H}
    (h : L.ChainInv s rows qs) (hr : o ∈ rows) (ho : o ∉ qs) :
    L.ChainInv (L.insertTailF s o) rows (qs ++ [o]) where
  chain := L.chain_insertTailF h.chain ho
  sub := fun q hq => by
    rcases List.mem_append.mp hq with hq | hq
    · exact h.sub q hq
    · simp at hq; subst hq; exact hr
  flags := fun q hq => by
    rw [insertTailF_inl]
    by_cases hqo : q = o
    · simp [hqo]
    · simp [hqo, h.flags q hq]

/-- Rows neither on the list nor `o` keep their links. -/
theorem insertTailF_elem_not_mem {s : σ} {qs : List H} {o q : H} (h : L.Chain s qs)
    (hq : q ∉ qs) (hqo : q ≠ o) : L.elem (L.insertTailF s o) q = L.elem s q :=
  L.insertTailF_elem_other s hqo (by rw [h.tail]; intro e; exact hq (List.mem_of_getLast? e))

/-! ## Remove -/

/-- Splitting the list at `o`: the neighbours `remove` reads are the end of
the part before and the start of the part after. -/
theorem Chain.split {L : ListLens H σ} {s : σ} {A B : List H} {o : H} (h : L.Chain s (A ++ o :: B)) :
    (L.elem s o).prev = A.getLast? ∧ (L.elem s o).next = B.head? ∧
    Seg (fun q => (L.elem s q).next) A (some o) ∧ Seg (fun q => (L.elem s q).next) B none ∧
    Bwd (fun q => (L.elem s q).prev) none A ∧ Bwd (fun q => (L.elem s q).prev) (some o) B := by
  have hf := (seg_append _ (o :: B) none A).mp h.fwd
  have hb := (bwd_append _ (o :: B) A none).mp h.bwd
  simp only [List.head?_cons, Option.some_or, Seg] at hf
  simp only [Bwd, Option.or_none] at hb
  exact ⟨hb.2.1, by simpa using hf.2.1, hf.1, hf.2.2, hb.1, hb.2.2⟩

theorem chain_removeF {s : σ} {qs : List H} {o : H} (h : L.Chain s qs)
    (ho : o ∈ qs) : L.Chain (L.removeF s o) (qs.erase o) := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem ho
  have hnd := h.nodup
  have hnd2 := List.nodup_append.mp hnd
  have hB := List.nodup_cons.mp hnd2.2.1
  have hoA : o ∉ A := fun hm => hnd2.2.2 o hm o (by simp) rfl
  have hoB : o ∉ B := hB.1
  have hAB : ∀ q ∈ A, q ∉ B := fun q hq hq' => hnd2.2.2 q hq q (by simp [hq']) rfl
  have her : (A ++ o :: B).erase o = A ++ B := by
    rw [List.erase_append_right _ hoA, List.erase_cons_head]
  rw [her]
  obtain ⟨hpv, hnx, hfA, hfB, hbA, hbB⟩ := h.split
  have hnot_lastA : ∀ q ∈ B, A.getLast? ≠ some q := fun q hq e => hAB q (List.mem_of_getLast? e) hq
  have hnot_headB : ∀ q ∈ A, B.head? ≠ some q := fun q hq e =>
    hAB q hq (List.mem_of_mem_head? e)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact List.nodup_append.mpr ⟨hnd2.1, hB.2, fun a ha b hb e => hAB a ha (e ▸ hb)⟩
  · rw [removeF_head, hpv, hnx, h.head]
    cases A with
    | nil => simp
    | cons a r => simp
  · rw [removeF_tail, hpv, hnx, h.tail]
    cases B with
    | nil => simp
    | cons b r =>
      simp only [List.head?_cons, reduceCtorEq, if_false, List.getLast?_append]
      rw [List.getLast?_cons, List.getLast?_cons]; simp
  · rw [removeF_n, h.count]
    simp only [List.length_append, List.length_cons]
    rw [uint32_ofNat_pred _ (by omega)]
    congr 1
  · refine (seg_append _ B none A).mpr ⟨?_, ?_⟩
    · refine seg_retarget hnd2.1 hfA (fun q hq hq' => ?_) (fun q hq => ?_)
      · have hqo : q ≠ o := fun e => hoA (e ▸ hq)
        rw [removeF_next, hpv]; simp [hqo, hq']
      · have hqo : q ≠ o := fun e => hoA (e ▸ List.mem_of_getLast? hq)
        rw [removeF_next, hpv, hnx, hq]; simp [hqo]
    · refine seg_congr (fun q hq => ?_) hfB
      have hqo : q ≠ o := fun e => hoB (e ▸ hq)
      rw [removeF_next, hpv]; simp [hqo, hnot_lastA q hq]
  · refine (bwd_append _ B A none).mpr ⟨?_, ?_⟩
    · refine bwd_congr (fun q hq => ?_) hbA
      have hqo : q ≠ o := fun e => hoA (e ▸ hq)
      rw [removeF_prev, hnx]; simp [hqo, hnot_headB q hq]
    · refine bwd_retarget hB.2 hbB (fun q hq hq' => ?_) (fun q hq => ?_)
      · have hqo : q ≠ o := fun e => hoB (e ▸ hq)
        rw [removeF_prev, hnx]; simp [hqo, hq']
      · have hqo : q ≠ o := fun e => hoB (e ▸ List.mem_of_mem_head? hq)
        rw [removeF_prev, hnx, hpv, hq]; simp [hqo]
  · intro q hq
    have hqo : q ≠ o := by
      rcases List.mem_append.mp hq with hq | hq
      · exact fun e => hoA (e ▸ hq)
      · exact fun e => hoB (e ▸ hq)
    rw [removeF_inl]; simp only [hqo, if_false]
    exact h.flag q (by rcases List.mem_append.mp hq with hq | hq <;> simp [hq])

theorem chainInv_removeF {s : σ} {rows qs : List H} {o : H}
    (h : L.ChainInv s rows qs) (ho : o ∈ qs) :
    L.ChainInv (L.removeF s o) rows (qs.erase o) where
  chain := L.chain_removeF h.chain ho
  sub := fun q hq => h.sub q (List.mem_of_mem_erase hq)
  flags := fun q hq => by
    rw [removeF_inl, List.Nodup.mem_erase_iff h.chain.nodup]
    by_cases hqo : q = o
    · simp [hqo]
    · simp [hqo, h.flags q hq]

/-- The neighbours `remove` writes are on the list. -/
theorem Chain.neighbours_mem {L : ListLens H σ} {s : σ} {qs : List H} {o q : H} (h : L.Chain s qs)
    (ho : o ∈ qs) : ((L.elem s o).prev = some q ∨ (L.elem s o).next = some q) → q ∈ qs := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem ho
  obtain ⟨hpv, hnx, -⟩ := h.split
  rintro (e | e)
  · rw [hpv] at e; simp [List.mem_of_getLast? e]
  · rw [hnx] at e; simp [List.mem_of_mem_head? e]

/-- Rows not on the list keep their links. -/
theorem removeF_elem_not_mem {s : σ} {qs : List H} {o q : H} (h : L.Chain s qs)
    (ho : o ∈ qs) (hq : q ∉ qs) : L.elem (L.removeF s o) q = L.elem s q :=
  L.removeF_elem_other s (fun e => hq (e ▸ ho))
    (fun e => hq (h.neighbours_mem ho (Or.inl e))) (fun e => hq (h.neighbours_mem ho (Or.inr e)))

end ListLens

end Amcc.Gen.Llist
