import Amcc.Gen.Llist

/-!
# `amcc.lru`: recency and age order over a doubly-linked `Llist` (card `lru`)

An `amcc.lru` record on a `Llist` field `c` adds up to three composite
operations over the list's existing functions (and, for `MakeRoom`/`Expire`,
the element's root `Tpool` `Delete`):

* `Touch(parent?, row [, now])` — with optional `agefld`, writes `row->agefld = now`,
  then moves `row` to the tail (`Remove` followed by `Insert`).
* `MakeRoom(parent?) -> uint32_t` (when `maxfld` is given) — while the list is
  non-empty and its count `n >= max`, deletes the head (`First` + `Delete`),
  returning the number of rows deleted.
* `Expire(parent?, cutoff) -> uint32_t` (when `agefld` is given) — while the head
  exists and `head->agefld < cutoff`, deletes the head, returning the number
  of rows deleted.

Pure models and algebraic laws (`touchL`, `makeRoomCount`, `makeRoomL`,
`expireL`, `Aged`, `touch_aged`, `expire_exact`, `makeRoom_len`, `first_oldest`)
live here alongside the CSubset definitions; the call specifications live in
`Amcc/Gen/LruProof.lean`.
-/

namespace Amcc.Gen.Lru

open CSubset Amcc.Gen

/-- Resolved configuration for an `amcc.lru` record on a `Llist` field. -/
structure Cfg where
  /-- The underlying `Llist` field context. -/
  c : FieldCtx
  /-- Optional mangled `u64` timestamp field on the element (`agefld`). -/
  agefld : Option Ident := none
  /-- Optional mangled `u32` capacity field on the owner (`max`). -/
  maxfld : Option Ident := none
  /-- Root `Tpool` `Delete` function of the element, needed for `MakeRoom`/`Expire`. -/
  del : Option Ident := none
  deriving DecidableEq, Repr

/-! ## Generated CSubset functions -/

/-- `Touch`: optionally update `row->agefld = now`, then `Remove(row)` + `Insert(row)`. -/
def touchDef (c : FieldCtx) (agefld : Option Ident) : FunDef :=
  let ps := [("row", c.eT)] ++ (if agefld.isSome then [("now", .scalar .u64)] else [])
  let wrAge := match agefld with
    | some af => [set (fx "row" af) (rv "now")]
    | none => []
  c.fnP "Touch" ps none [] (
    wrAge ++
    [ call (c.fn "Remove") (c.args ++ [rv "row"])
    , call (c.fn "Insert") (c.args ++ [rv "row"]) ])

/-- `MakeRoom`: read `max = parent->maxfld`, then while `0 < n && max <= n`,
delete `First()` and increment `_del`. Returns `_del`. -/
def makeRoomDef (c : FieldCtx) (maxfld del : Ident) : FunDef :=
  c.fnP "MakeRoom" [] (some (.scalar .u32))
    [u32L "_k", u32L "_max", u32L "_i", u32L "_del", ptrL "_r" c.elem]
    [ set (lv "_k") (c.rpf "n")
    , set (lv "_max") (.rd (fx "parent" maxfld))
    , loopW "_i" (.var "_k") (land (lt (u32l 0) (c.rpf "n")) (le (rv "_max") (c.rpf "n")))
        [ callTo "_r" (c.fn "First") c.args
        , call del [rv "_r"]
        , set (lv "_del") (add (rv "_del") (u32l 1)) ]
    , ret (rv "_del") ]

/-- `Expire`: while `First()` is non-null and its `agefld < cutoff`, delete it
and increment `_del`. Returns `_del`. -/
def expireDef (c : FieldCtx) (agefld del : Ident) : FunDef :=
  c.fnP "Expire" [("cutoff", .scalar .u64)] (some (.scalar .u32))
    [u32L "_k", u32L "_i", u32L "_del", ptrL "_r" c.elem]
    [ set (lv "_k") (c.rpf "n")
    , callTo "_r" (c.fn "First") c.args
    , loopW "_i" (.var "_k") (land (notNull "_r" c.elem) (lt (rf "_r" agefld) (rv "cutoff")))
        [ call del [rv "_r"]
        , set (lv "_del") (add (rv "_del") (u32l 1))
        , callTo "_r" (c.fn "First") c.args ]
    , ret (rv "_del") ]

/-- All functions emitted for an `amcc.lru` record. -/
def funs (cfg : Cfg) : List FunDef :=
  [touchDef cfg.c cfg.agefld]
  ++ (match cfg.maxfld, cfg.del with | some mf, some d => [makeRoomDef cfg.c mf d] | _, _ => [])
  ++ (match cfg.agefld, cfg.del with | some af, some d => [expireDef cfg.c af d] | _, _ => [])

/-! ## Abstract model and algebraic laws -/

/-- `Touch` on the list model: move `q` to the tail. -/
def touchL {α : Type} [BEq α] (qs : List α) (q : α) : List α := qs.erase q ++ [q]

/-- Number of elements `MakeRoom` deletes from a list of length `n` with limit `max`. -/
def makeRoomCount (n max : Nat) : Nat := if max = 0 then n else n + 1 - max

/-- Remaining list after `MakeRoom` with limit `max`. -/
def makeRoomL {α : Type} (qs : List α) (max : Nat) : List α :=
  qs.drop (makeRoomCount qs.length max)

/-- Remaining list after `Expire` with cutoff `c` under timestamp map `age`. -/
def expireL {α : Type} (age : α → Nat) (c : Nat) (qs : List α) : List α :=
  qs.dropWhile (fun x => decide (age x < c))

/-- Number of elements deleted by `Expire` with cutoff `c` under timestamp map `age`. -/
def expireCount {α : Type} (age : α → Nat) (c : Nat) (qs : List α) : Nat :=
  (qs.takeWhile (fun x => decide (age x < c))).length

/-- **Aging invariant**: timestamps are non-decreasing from head to tail. -/
def Aged {α : Type} (age : α → Nat) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => age a ≤ age b ∧ Aged age (b :: rest)

theorem aged_of_le_all {α : Type} {age : α → Nat} {a : α} {xs : List α}
    (ha : ∀ x ∈ xs, age a ≤ age x) (hxs : Aged age xs) : Aged age (a :: xs) := by
  cases xs with
  | nil => trivial
  | cons b rest => exact ⟨ha b List.mem_cons_self, hxs⟩

theorem aged_head_le {α : Type} {age : α → Nat} {a : α} {xs : List α}
    (h : Aged age (a :: xs)) : ∀ x ∈ xs, age a ≤ age x := by
  induction xs generalizing a with
  | nil => intro x hx; cases hx
  | cons b rest ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact h.1
    · exact Nat.le_trans h.1 (ih h.2 x hmem)

theorem aged_erase {α : Type} [BEq α] [LawfulBEq α] {age : α → Nat} {qs : List α}
    (h : Aged age qs) (q : α) : Aged age (qs.erase q) := by
  induction qs with
  | nil => trivial
  | cons a rest ih =>
    simp only [List.erase_cons]
    by_cases heq : (a == q) = true
    · rw [if_pos heq]
      cases rest with
      | nil => trivial
      | cons _ _ => exact h.2
    · rw [if_neg heq]
      refine aged_of_le_all (fun x hx => aged_head_le h x (List.mem_of_mem_erase hx)) ?_
      cases rest with
      | nil => trivial
      | cons _ _ => exact ih h.2

theorem aged_append_one {α : Type} {age : α → Nat} {qs : List α} {q : α}
    (h : Aged age qs) (hle : ∀ x ∈ qs, age x ≤ age q) : Aged age (qs ++ [q]) := by
  induction qs with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => exact ⟨hle a List.mem_cons_self, trivial⟩
    | cons b rest' =>
      exact ⟨h.1, ih h.2 (fun x hx => hle x (List.mem_cons_of_mem _ hx))⟩

theorem aged_congr {α : Type} {f g : α → Nat} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → Aged f xs → Aged g xs
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | a :: b :: rest, heq, ⟨hle, hrest⟩ =>
    ⟨by rw [← heq a (by simp), ← heq b (by simp)]; exact hle,
     aged_congr (fun x hx => heq x (List.mem_cons_of_mem _ hx)) hrest⟩

/-- **`touch_aged`**: if `qs` is `Aged` under `age`, updating `q`'s timestamp to `now`
at or above every element in `qs` and moving `q` to the tail preserves `Aged`. -/
theorem touch_aged {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α] {age : α → Nat} {qs : List α} {q : α} {now : Nat}
    (h : Aged age qs) (hnd : qs.Nodup)
    (hle : ∀ x ∈ qs, x ≠ q → age x ≤ now) :
    Aged (fun x => if x = q then now else age x) (touchL qs q) := by
  unfold touchL
  have hnotmem : q ∉ qs.erase q := hnd.not_mem_erase (a := q)
  have haged_er : Aged (fun x => if x = q then now else age x) (qs.erase q) :=
    aged_congr (fun x hx => by
      have hne : x ≠ q := fun e => hnotmem (e ▸ hx)
      simp [hne]) (aged_erase h q)
  refine aged_append_one haged_er (fun x hx => ?_)
  have hxne : x ≠ q := fun e => hnotmem (e ▸ hx)
  simp only [if_neg hxne, if_true]
  exact hle x (List.mem_of_mem_erase hx) hxne

/-- **`expire_exact`**: when `qs` is `Aged`, `dropWhile (age < c)` equals `filter (c ≤ age)` —
`Expire` deletes every row older than `c` and keeps every row at or newer than `c`. -/
theorem expire_exact {α : Type} {age : α → Nat} {c : Nat} {qs : List α} (h : Aged age qs) :
    expireL age c qs = qs.filter (fun x => decide (c ≤ age x)) := by
  induction qs with
  | nil => rfl
  | cons a rest ih =>
    unfold expireL
    simp only [List.dropWhile_cons, List.filter_cons]
    by_cases hlt : age a < c
    · have h1 : decide (age a < c) = true := decide_eq_true hlt
      have h2 : decide (c ≤ age a) = false := decide_eq_false (by omega)
      rw [h1, h2]
      cases rest with
      | nil => rfl
      | cons _ _ => exact ih h.2
    · have h1 : decide (age a < c) = false := decide_eq_false hlt
      have h2 : decide (c ≤ age a) = true := decide_eq_true (by omega)
      rw [h1, h2]
      have hall : ∀ x ∈ rest, decide (c ≤ age x) = true := fun x hx =>
        decide_eq_true (Nat.le_trans (by omega) (aged_head_le h x hx))
      have hfilt : rest.filter (fun x => decide (c ≤ age x)) = rest := List.filter_eq_self.mpr hall
      simp [hfilt]

/-- **`makeRoom_len`**: after `MakeRoom`, for `max > 0`, the length is strictly below `max`. -/
theorem makeRoom_len {α : Type} (qs : List α) {max : Nat} (hmax : 0 < max) :
    (makeRoomL qs max).length < max := by
  unfold makeRoomL makeRoomCount
  rw [if_neg (by omega), List.length_drop]
  omega

/-- Operations on an abstract LRU sequence (tail insert or touch). -/
inductive LruOp (α : Type) where
  | insert (x : α)
  | touch (x : α)

/-- Apply one LRU operation to a sequence. -/
def applyOp {α : Type} [BEq α] (qs : List α) : LruOp α → List α
  | .insert x => qs ++ [x]
  | .touch x => touchL qs x

/-- Apply a trace of LRU operations, starting from `[]`. -/
def runOps {α : Type} [BEq α] (ops : List (LruOp α)) : List α :=
  ops.foldl applyOp []

/-- The index (1-based step number) of the most recent insert/touch of `x` in `ops`, or `0` if none. -/
def lastUse {α : Type} [DecidableEq α] (ops : List (LruOp α)) (x : α) : Nat :=
  let rec go : Nat → List (LruOp α) → Nat → Nat
    | _, [], acc => acc
    | t, .insert y :: rest, acc => go (t + 1) rest (if y = x then t else acc)
    | t, .touch y :: rest, acc => go (t + 1) rest (if y = x then t else acc)
  go 1 ops 0

private theorem lastUse_go_append {α : Type} [DecidableEq α] (x : α) :
    ∀ (t acc : Nat) (ops : List (LruOp α)) (op : LruOp α),
      lastUse.go x t (ops ++ [op]) acc =
        match op with
        | .insert y | .touch y => if y = x then t + ops.length else lastUse.go x t ops acc
  | t, acc, [], .insert y => by simp [lastUse.go]
  | t, acc, [], .touch y => by simp [lastUse.go]
  | t, acc, .insert z :: rest, op => by
      simp only [List.cons_append, lastUse.go, List.length_cons]
      rw [lastUse_go_append x (t + 1) _ rest op]
      cases op <;> simp [Nat.add_assoc, Nat.add_comm]
  | t, acc, .touch z :: rest, op => by
      simp only [List.cons_append, lastUse.go, List.length_cons]
      rw [lastUse_go_append x (t + 1) _ rest op]
      cases op <;> simp [Nat.add_assoc, Nat.add_comm]

private theorem lastUse_go_le {α : Type} [DecidableEq α] (x : α) :
    ∀ (t acc : Nat) (ops : List (LruOp α)), acc < t → lastUse.go x t ops acc < t + ops.length
  | t, acc, [], h => by simp [lastUse.go]; omega
  | t, acc, .insert z :: rest, h => by
      simp only [lastUse.go, List.length_cons]
      have h1 : (if z = x then t else acc) < t + 1 := by split <;> omega
      have := lastUse_go_le x (t + 1) _ rest h1; omega
  | t, acc, .touch z :: rest, h => by
      simp only [lastUse.go, List.length_cons]
      have h1 : (if z = x then t else acc) < t + 1 := by split <;> omega
      have := lastUse_go_le x (t + 1) _ rest h1; omega

/-- A trace of LRU operations is valid if every `insert x` adds a fresh element and
every `touch x` touches an element currently present. -/
def ValidTrace {α : Type} [BEq α] : List α → List (LruOp α) → Prop
  | _, [] => True
  | qs, .insert x :: rest => x ∉ qs ∧ ValidTrace (qs ++ [x]) rest
  | qs, .touch x :: rest => x ∈ qs ∧ ValidTrace (touchL qs x) rest

private theorem validTrace_snoc {α : Type} [BEq α] :
    ∀ (qs : List α) (ops : List (LruOp α)) (op : LruOp α),
      ValidTrace qs (ops ++ [op]) →
      ValidTrace qs ops ∧ ValidTrace (ops.foldl applyOp qs) [op]
  | qs, [], op, h => ⟨trivial, h⟩
  | qs, .insert x :: rest, op, ⟨hx, hrest⟩ => by
      have ⟨h1, h2⟩ := validTrace_snoc (qs ++ [x]) rest op hrest
      exact ⟨⟨hx, h1⟩, h2⟩
  | qs, .touch x :: rest, op, ⟨hx, hrest⟩ => by
      have ⟨h1, h2⟩ := validTrace_snoc (touchL qs x) rest op hrest
      exact ⟨⟨hx, h1⟩, h2⟩

private theorem snoc_rec {β : Type} {P : List β → Prop}
    (hnil : P []) (hsnoc : ∀ xs x, P xs → P (xs ++ [x])) : ∀ xs, P xs := by
  intro xs
  suffices ∀ (r : List β), P r.reverse by simpa using this xs.reverse
  intro r
  induction r with
  | nil => exact hnil
  | cons a r ih => simpa [List.reverse_cons] using hsnoc r.reverse a ih

private theorem runOps_nodup {α : Type} [DecidableEq α] :
    ∀ (ops : List (LruOp α)), ValidTrace [] ops → (runOps ops).Nodup := by
  refine snoc_rec (P := fun ops => ValidTrace [] ops → (runOps ops).Nodup)
    (fun _ => List.nodup_nil) (fun ops op ih hv => ?_)
  obtain ⟨hv1, hv2⟩ := validTrace_snoc [] ops op hv
  have hnd := ih hv1
  have hsing : ∀ z : α, ([z] : List α).Nodup := fun _ => List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  unfold runOps at hnd ⊢
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases op with
  | insert x =>
    simp only [applyOp]
    exact List.nodup_append.mpr ⟨hnd, hsing x, fun a ha b hb => by
      simp only [List.mem_singleton] at hb; subst hb; intro e; subst e; exact hv2.1 ha⟩
  | touch x =>
    simp only [applyOp, touchL]
    have hndE : (ops.foldl applyOp []).erase x |>.Nodup := hnd.erase x
    have hnot : x ∉ (ops.foldl applyOp []).erase x := hnd.not_mem_erase (a := x)
    exact List.nodup_append.mpr ⟨hndE, hsing x, fun a ha b hb => by
      simp only [List.mem_singleton] at hb; subst hb; intro e; subst e; exact hnot ha⟩

/-- A valid LRU sequence is always ordered by `lastUse`: earlier in the list means
earlier last insert-or-touch. -/
theorem runOps_aged {α : Type} [DecidableEq α] (ops : List (LruOp α))
    (hv : ValidTrace [] ops) : Aged (lastUse ops) (runOps ops) := by
  revert hv
  refine snoc_rec (P := fun ops => ValidTrace [] ops → Aged (lastUse ops) (runOps ops))
    (fun _ => trivial) (fun ops op ih hv => ?_) ops
  obtain ⟨hv1, hv2⟩ := validTrace_snoc [] ops op hv
  have h1 := ih hv1
  have hnd := runOps_nodup ops hv1
  have hlt : ∀ x, lastUse ops x < 1 + ops.length := fun x =>
    lastUse_go_le x 1 0 ops (by decide)
  unfold runOps at h1 hnd ⊢
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases op with
  | insert x =>
    have hlu : ∀ y, lastUse (ops ++ [.insert x]) y = if x = y then 1 + ops.length else lastUse ops y :=
      fun y => lastUse_go_append y 1 0 ops (.insert x)
    simp only [applyOp]
    have hsame : Aged (lastUse (ops ++ [.insert x])) (ops.foldl applyOp []) :=
      aged_congr (fun y hy => by
        have hne : x ≠ y := fun e => hv2.1 (e ▸ hy)
        rw [hlu y]; simp [hne]) h1
    refine aged_append_one hsame (fun y hy => ?_)
    have hne : x ≠ y := fun e => hv2.1 (e ▸ hy)
    rw [hlu y, hlu x]; simp only [if_neg hne, if_true]
    exact Nat.le_of_lt (hlt y)
  | touch x =>
    have hlu : ∀ y, lastUse (ops ++ [.touch x]) y = if x = y then 1 + ops.length else lastUse ops y :=
      fun y => lastUse_go_append y 1 0 ops (.touch x)
    simp only [applyOp]
    refine aged_congr (fun y _ => ?_) (touch_aged h1 hnd (fun y _ _ => Nat.le_of_lt (hlt y)))
    rw [hlu y]; by_cases e : y = x <;> simp [e, Ne.symm]

/-- **`first_oldest`**: for any list built by valid tail inserts and `Touch`es, the head
is the element whose last insert-or-touch is earliest among all elements in the list. -/
theorem first_oldest {α : Type} [DecidableEq α] (ops : List (LruOp α))
    (hv : ValidTrace [] ops) {h : α} (hhead : (runOps ops).head? = some h) :
    ∀ x ∈ runOps ops, lastUse ops h ≤ lastUse ops x := by
  have ha := runOps_aged ops hv
  cases hqs : runOps ops with
  | nil => rw [hqs] at hhead; cases hhead
  | cons a rest =>
    rw [hqs] at hhead ha
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Nat.le_refl _
    · exact aged_head_le ha x hmem

end Amcc.Gen.Lru
