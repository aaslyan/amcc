/-!
# Lists as container views

A container's abstract view is a list of handles (heap block identities):
the order a walk visits them in. `nextAfter xs a` is the element after `a`,
what a `next` link must hold; the walk facts below are what a client cites
to prove that a first/next loop visits exactly the list, in order.

Moved from the multi-asset exchange (`Store/Contract.lean`'s `nextAfter`,
`Refine/Walks.lean`'s lemmas).
-/

namespace Amcc.Containers

/-- The element after `a` in `xs` (after its first occurrence). -/
def nextAfter {α : Type} [DecidableEq α] : List α → α → Option α
  | [], _ => none
  | x :: rest, a => if x = a then rest.head? else nextAfter rest a

/-- The element before `q` in `qs` (`b` before the first). -/
def prevB {α : Type} [DecidableEq α] : Option α → List α → α → Option α
  | _, [], _ => none
  | b, a :: r, q => if a = q then b else prevB (some a) r q

theorem nextAfter_app {α : Type} [DecidableEq α] {r : α} :
    ∀ {A : List α} (B : List α), r ∉ A → nextAfter (A ++ r :: B) r = B.head?
  | [], B, _ => by simp [nextAfter]
  | a :: A, B, hn => by
    have har : a ≠ r := fun e => hn (e ▸ List.mem_cons_self ..)
    simp only [List.cons_append, nextAfter, har, if_false]
    exact nextAfter_app B (fun hm => hn (List.mem_cons_of_mem _ hm))

theorem not_mem_pre {α : Type} {pre suf : List α} {x : α} (h : (pre ++ x :: suf).Nodup) : x ∉ pre :=
  fun hm => (List.nodup_append.mp h).2.2 x hm x (by simp) rfl

/-- **Walk order.** On a list without repeats, the element after `x` is the
head of what follows `x`. -/
theorem nextAfter_mid {α : Type} [DecidableEq α] {x : α} :
    ∀ {pre rest : List α}, (pre ++ x :: rest).Nodup → nextAfter (pre ++ x :: rest) x = rest.head?
  | _, rest, hn => nextAfter_app rest (not_mem_pre hn)

/-- What `nextAfter` returns is on the list. -/
theorem nextAfter_mem {α : Type} [DecidableEq α] {b : α} :
    ∀ {xs : List α} {a : α}, nextAfter xs a = some b → b ∈ xs
  | [], _, h => by cases h
  | x :: rest, a, h => by
    simp only [nextAfter] at h
    split at h
    · exact List.mem_cons_of_mem _ (List.mem_of_mem_head? h)
    · exact List.mem_cons_of_mem _ (nextAfter_mem h)

/-- What `prevB` returns is the start or on the list. -/
theorem prevB_mem {α : Type} [DecidableEq α] {x : α} :
    ∀ {b : Option α} {xs : List α} {q : α}, prevB b xs q = some x → b = some x ∨ x ∈ xs
  | _, [], _, h => by cases h
  | b, a :: r, q, h => by
    simp only [prevB] at h
    split at h
    · exact Or.inl h
    · rcases prevB_mem h with h | h
      · cases h; exact Or.inr (List.mem_cons_self ..)
      · exact Or.inr (List.mem_cons_of_mem _ h)

/-- A total function updated at one point. -/
def upd {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : α → β :=
  fun x => if x = a then b else f x

@[simp] theorem upd_same {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) :
    upd f a b a = b := by simp [upd]

theorem upd_other {α β : Type} [DecidableEq α] (f : α → β) {a x : α} (b : β)
    (h : x ≠ a) : upd f a b x = f x := by simp [upd, h]

theorem upd_ne {α β : Type} [DecidableEq α] (f : α → β) {a x : α} (h : x ≠ a) (b : β) :
    upd f a b x = f x := by simp [upd, h]

end Amcc.Containers
