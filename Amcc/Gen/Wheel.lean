import Amcc.Gen.Llist
import Amcc.Gen.Seq

/-!
# `amcc.wheel`: O(1) timing wheel over an `Inlary` of `Llist` slots (card `wheel`, Stage A)

An `amcc.wheel` record wires a fixed-size `Inlary` of `S` slot structs (`c`),
each slot owning a doubly-linked `Llist` of timers (`lc`), together with a
`u64` due-time field (`duefld`) on the timer, a `u64` current-tick field
(`nowfld`) on the owner, and a `u32` pending-count field (`cntfld`) on the
owner.

Emitted functions (named on the `Inlary` field `c`):

* `Add(parent?, row) -> bool`: if `now ≤ row->due < now + S`, inserts `row` at
  the tail of slot `row->due % S`, increments `cntfld`, returns `true`; else
  returns `false` with no memory change.
* `Cancel(parent?, row)`: removes pending `row` from slot `row->due % S` and
  decrements `cntfld`.
* `PopDue(parent?) -> E *`: removes and returns the head of slot `now % S`
  (decrementing `cntfld`), or `NULL` if empty.
* `Tick(parent?) -> bool`: if slot `now % S` is empty, increments `nowfld` and
  returns `true`; else returns `false` with no memory change.
* `NextDue(parent?) -> uint64_t`: scans slots from `now % S` for the earliest
  non-empty slot and returns its head's `duefld`, or `2^64 - 1` if empty.
* `N(parent?) -> uint32_t`: returns `cntfld`.

Here: the CSubset definitions, the pure timing-wheel model (`wheelPop`,
`minDue`, `WheelOp`, `runWheel`), and the algebraic laws (`fires_at_due`,
`fires_in_order`, `none_early`). The call specifications live in
`Amcc/Gen/WheelProof.lean`.
-/

namespace Amcc.Gen.Wheel

open CSubset Amcc.Gen

/-- Resolved configuration for an `amcc.wheel` record (Stage A, one level). -/
structure Cfg where
  /-- The fixed `Inlary` of `slots` slot structs on the wheel owner. -/
  c : FieldCtx
  /-- The `Llist` field inside each slot struct (`lc.glob = none`). -/
  lc : FieldCtx
  /-- Number of slots `S` (`0 < S`, `S < 2^32`). -/
  slots : Nat
  /-- Mangled `u64` due-time field on the timer (`lc.elem`). -/
  duefld : Ident
  /-- Mangled `u64` current-tick field on the wheel owner (`c.owner`). -/
  nowfld : Ident
  /-- Mangled `u32` pending-timer count field on the wheel owner (`c.owner`). -/
  cntfld : Ident
  deriving DecidableEq, Repr

/-! ## Generated CSubset functions -/

/-- `Add`: overflow-free window check `now ≤ row->due < now + S`, then insert into
slot `row->due % S` and increment `cntfld`. -/
def addDef (cfg : Cfg) : FunDef :=
  cfg.c.fnP "Add" [("row", ptrT cfg.lc.elem)] (some (.scalar .bool))
    [u64L "_now", u64L "_due", u64L "_diff", u32L "_idx", ptrL "_s" cfg.c.elem]
    [ set (lv "_now") (rf "parent" cfg.nowfld)
    , set (lv "_due") (rf "row" cfg.duefld)
    , when (lt (rv "_due") (rv "_now")) [ret (bl false)]
    , set (lv "_diff") (sub (rv "_due") (rv "_now"))
    , when (le (u64l cfg.slots) (rv "_diff")) [ret (bl false)]
    , set (lv "_idx") (.cast .u32 (.bin .mod (rv "_due") (u64l cfg.slots)))
    , callTo "_s" (cfg.c.fn "qFind") (cfg.c.args ++ [rv "_idx"])
    , call (cfg.lc.fn "Insert") [rv "_s", rv "row"]
    , set (fx "parent" cfg.cntfld) (add (rf "parent" cfg.cntfld) (u32l 1))
    , ret (bl true) ]

/-- `Cancel`: remove pending `row` from slot `row->due % S` and decrement `cntfld`. -/
def cancelDef (cfg : Cfg) : FunDef :=
  cfg.c.fnP "Cancel" [("row", ptrT cfg.lc.elem)] none
    [u32L "_idx", ptrL "_s" cfg.c.elem]
    [ set (lv "_idx") (.cast .u32 (.bin .mod (rf "row" cfg.duefld) (u64l cfg.slots)))
    , callTo "_s" (cfg.c.fn "qFind") (cfg.c.args ++ [rv "_idx"])
    , call (cfg.lc.fn "Remove") [rv "_s", rv "row"]
    , set (fx "parent" cfg.cntfld) (sub (rf "parent" cfg.cntfld) (u32l 1)) ]

/-- `PopDue`: pop the first timer in slot `now % S`, decrementing `cntfld` if non-null. -/
def popDueDef (cfg : Cfg) : FunDef :=
  cfg.c.fnP "PopDue" [] (some (ptrT cfg.lc.elem))
    [u32L "_idx", ptrL "_s" cfg.c.elem, ptrL "_r" cfg.lc.elem]
    [ set (lv "_idx") (.cast .u32 (.bin .mod (rf "parent" cfg.nowfld) (u64l cfg.slots)))
    , callTo "_s" (cfg.c.fn "qFind") (cfg.c.args ++ [rv "_idx"])
    , callTo "_r" (cfg.lc.fn "RemoveFirst") [rv "_s"]
    , when (notNull "_r" cfg.lc.elem)
        [ set (fx "parent" cfg.cntfld) (sub (rf "parent" cfg.cntfld) (u32l 1)) ]
    , ret (rv "_r") ]

/-- `Tick`: advance `nowfld` by 1 if slot `now % S` is empty. -/
def tickDef (cfg : Cfg) : FunDef :=
  cfg.c.fnP "Tick" [] (some (.scalar .bool))
    [u32L "_idx", ptrL "_s" cfg.c.elem, boolL "_em"]
    [ set (lv "_idx") (.cast .u32 (.bin .mod (rf "parent" cfg.nowfld) (u64l cfg.slots)))
    , callTo "_s" (cfg.c.fn "qFind") (cfg.c.args ++ [rv "_idx"])
    , callTo "_em" (cfg.lc.fn "EmptyQ") [rv "_s"]
    , when (lnot (rv "_em")) [ret (bl false)]
    , set (fx "parent" cfg.nowfld) (add (rf "parent" cfg.nowfld) (u64l 1))
    , ret (bl true) ]

/-- `NextDue`: scan slots `0..S-1` starting from `now % S`; return the first non-empty
slot head's `duefld`, or `2^64 - 1` (`0xFFFFFFFFFFFFFFFF`) if no timer is pending. -/
def nextDueDef (cfg : Cfg) : FunDef :=
  cfg.c.fnP "NextDue" [] (some (.scalar .u64))
    [u64L "_base", u32L "_i", u32L "_idx", ptrL "_s" cfg.c.elem, ptrL "_r" cfg.lc.elem]
    [ set (lv "_base") (.bin .mod (rf "parent" cfg.nowfld) (u64l cfg.slots))
    , .forN "_i" (.lit cfg.slots) (blk
        [ set (lv "_idx") (.cast .u32 (.bin .mod (add (rv "_base") (.cast .u64 (rv "_i"))) (u64l cfg.slots)))
        , callTo "_s" (cfg.c.fn "qFind") (cfg.c.args ++ [rv "_idx"])
        , callTo "_r" (cfg.lc.fn "First") [rv "_s"]
        , when (notNull "_r" cfg.lc.elem) [ret (rf "_r" cfg.duefld)] ])
    , ret (.lit (.u64 0xFFFFFFFFFFFFFFFF)) ]

/-- `PendingN`: return the pending timer count `cntfld` (distinct from `Inlary`'s slot-count `N`). -/
def nDef (cfg : Cfg) : FunDef :=
  cfg.c.fnP "PendingN" [] (some (.scalar .u32)) []
    [ ret (rf "parent" cfg.cntfld) ]

/-- All six functions emitted for an `amcc.wheel` record. -/
def funs (cfg : Cfg) : List FunDef :=
  [addDef cfg, cancelDef cfg, popDueDef cfg, tickDef cfg, nextDueDef cfg, nDef cfg]

/-! ## Abstract model and algebraic laws -/

/-- `2^64 - 1`, returned by `NextDue` on an empty wheel. -/
def maxU64 : Nat := 0xFFFFFFFFFFFFFFFF

/-- Least `due` over `v`, or `2^64 - 1` when `v = []`. -/
def minDue {α : Type} (due : α → Nat) : List α → Nat
  | [] => maxU64
  | x :: xs =>
    match xs with
    | [] => due x
    | _ => Nat.min (due x) (minDue due xs)

theorem minDue_le {α : Type} {due : α → Nat} {v : List α} {x : α} (hx : x ∈ v) :
    minDue due v ≤ due x := by
  induction v with
  | nil => cases hx
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at hx; subst hx; exact Nat.le_refl _
    | cons b bs =>
      simp only [minDue]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Nat.min_le_left _ _
      · exact Nat.le_trans (Nat.min_le_right _ _) (ih hmem)

theorem minDue_mem {α : Type} {due : α → Nat} {v : List α} (hne : v ≠ []) :
    ∃ x ∈ v, due x = minDue due v := by
  induction v with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil => exact ⟨a, List.mem_cons_self, rfl⟩
    | cons b bs =>
      obtain ⟨y, hy, hyeq⟩ := ih (List.cons_ne_nil b bs)
      rw [show minDue due (a :: b :: bs) = Nat.min (due a) (minDue due (b :: bs)) from rfl]
      rcases Nat.le_total (due a) (minDue due (b :: bs)) with h | h
      · exact ⟨a, List.mem_cons_self, by simp [Nat.min]; omega⟩
      · exact ⟨y, List.mem_cons_of_mem _ hy, by simp [Nat.min]; omega⟩

/-- Window uniqueness: if `now ≤ d < now + S` and `0 < S`, then `d % S = (now + i) % S`
with `i < S` uniquely determines `d = now + i`. -/
theorem mod_eq_window {now d S i : Nat} (hS : 0 < S)
    (h1 : now ≤ d) (h2 : d < now + S) (hi : i < S)
    (hmod : d % S = (now + i) % S) : d = now + i := by
  have hdiff1 : d - now < S := by omega
  have h1' : (now + (d - now)) % S = (now + i) % S := by
    rw [Nat.add_sub_of_le h1]; exact hmod
  have hmod1 := Nat.div_add_mod now S
  have hadd : ∀ k < S, (now + k) % S = (now % S + k) % S := fun k _ => by
    rw [Nat.add_mod, Nat.mod_eq_of_lt ‹k < S›]
  rw [hadd (d - now) hdiff1, hadd i hi] at h1'
  have hnm : now % S < S := Nat.mod_lt now hS
  have heq : ∀ x y, x < S → y < S → (now % S + x) % S = (now % S + y) % S → x = y := by
    intro x y hx hy hxy
    have hwrap : ∀ z, z < S → ¬ (now % S + z < S) → (now % S + z) % S = now % S + z - S := fun z hz hge => by
      have h1 : now % S + z - S < S := by omega
      have h2 : now % S + z = (now % S + z - S) + S := by omega
      calc (now % S + z) % S = ((now % S + z - S) + S) % S := congrArg (· % S) h2
        _ = (now % S + z - S) % S := Nat.add_mod_right _ _
        _ = now % S + z - S := Nat.mod_eq_of_lt h1
    by_cases c1 : now % S + x < S <;> by_cases c2 : now % S + y < S
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hxy; omega
    · rw [Nat.mod_eq_of_lt c1, hwrap y hy c2] at hxy; omega
    · rw [hwrap x hx c1, Nat.mod_eq_of_lt c2] at hxy; omega
    · rw [hwrap x hx c1, hwrap y hy c2] at hxy; omega
  have := heq (d - now) i hdiff1 hi h1'
  omega

/-- Inside the window `[now, now + S)`, filtering by slot `(now + i) % S` is identical to
filtering by exact due time `now + i`. -/
theorem filter_slot_eq_due {α : Type} {due : α → Nat} {now S i : Nat} (hS : 0 < S) (hi : i < S)
    {v : List α} (hwin : ∀ q ∈ v, now ≤ due q ∧ due q < now + S) :
    v.filter (fun q => decide (due q % S = (now + i) % S)) =
      v.filter (fun q => decide (due q = now + i)) := by
  induction v with
  | nil => rfl
  | cons a rest ih =>
    have ha := hwin a List.mem_cons_self
    have hrest := fun q hq => hwin q (List.mem_cons_of_mem _ hq)
    simp only [List.filter_cons, ih hrest]
    have hiff : (due a % S = (now + i) % S) ↔ due a = now + i :=
      ⟨mod_eq_window hS ha.1 ha.2 hi, fun h => by rw [h]⟩
    have hdec : decide (due a % S = (now + i) % S) = decide (due a = now + i) :=
      Bool.eq_iff_iff.mpr (by simpa using hiff)
    rw [hdec]

/-- Abstract state of a Stage-A timing wheel: current tick `now` and pending timers `v`
in insertion order. -/
structure WState (α : Type) where
  now : Nat
  v   : List α
  deriving DecidableEq, Repr

/-- Abstract timing-wheel operations. -/
inductive WheelOp (α : Type) where
  | add (q : α)
  | cancel (q : α)
  | popDue
  | tick

/-- One abstract step of the timing wheel: returns the new state and any popped timer
(tagged with the tick `now` at which it fired). -/
def stepWheel {α : Type} [BEq α] (due : α → Nat) (S : Nat) (st : WState α) :
    WheelOp α → WState α × Option (Nat × α)
  | .add q =>
    if st.now ≤ due q && due q < st.now + S then ({ st with v := st.v ++ [q] }, none)
    else (st, none)
  | .cancel q => ({ st with v := st.v.erase q }, none)
  | .popDue =>
    match (st.v.filter (fun r => decide (due r = st.now))).head? with
    | none => (st, none)
    | some q => ({ st with v := st.v.erase q }, some (st.now, q))
  | .tick =>
    if (st.v.filter (fun r => decide (due r = st.now))).isEmpty then
      ({ st with now := st.now + 1 }, none)
    else (st, none)

/-- Run a sequence of timing-wheel operations, collecting `(fireTick, timer)` pairs
emitted by `PopDue`. -/
def runWheel {α : Type} [BEq α] (due : α → Nat) (S : Nat) (st : WState α) :
    List (WheelOp α) → WState α × List (Nat × α)
  | [] => (st, [])
  | op :: rest =>
    let (st1, out1) := stepWheel due S st op
    let (st2, outs) := runWheel due S st1 rest
    (st2, match out1 with | none => outs | some x => x :: outs)

/-- Window invariant of an abstract wheel state. -/
def WinInv {α : Type} (due : α → Nat) (S : Nat) (st : WState α) : Prop :=
  ∀ q ∈ st.v, st.now ≤ due q ∧ due q < st.now + S

theorem stepWheel_winInv {α : Type} [BEq α] [LawfulBEq α] {due : α → Nat} {S : Nat}
    {st : WState α} (h : WinInv due S st) (op : WheelOp α) :
    WinInv due S (stepWheel due S st op).1 := by
  cases op with
  | add q =>
    simp only [stepWheel]
    split
    · next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      intro r hr
      rcases List.mem_append.mp hr with h1 | h1
      · exact h r h1
      · simp at h1; subst h1; exact hc
    · exact h
  | cancel q =>
    intro r hr; exact h r (List.mem_of_mem_erase hr)
  | popDue =>
    simp only [stepWheel]
    cases hhd : (st.v.filter (fun r => decide (due r = st.now))).head? with
    | none => exact h
    | some q => intro r hr; exact h r (List.mem_of_mem_erase hr)
  | tick =>
    simp only [stepWheel]
    split
    · next hem =>
      intro r hr
      have ⟨h1, h2⟩ := h r hr
      have hne : due r ≠ st.now := by
        intro heq
        have hmem : r ∈ st.v.filter (fun x => decide (due x = st.now)) :=
          List.mem_filter.mpr ⟨hr, decide_eq_true heq⟩
        cases hf : st.v.filter (fun x => decide (due x = st.now)) with
        | nil => rw [hf] at hmem; cases hmem
        | cons _ _ => rw [hf] at hem; cases hem
      dsimp only
      omega
    · exact h

/-- **`none_early`**: `PopDue` never returns a timer whose `due ≠ now` (every fired
`(t, q)` pair in any run satisfies `t = due q`). -/
theorem none_early {α : Type} [BEq α] (due : α → Nat) (S : Nat) :
    ∀ (st : WState α) (ops : List (WheelOp α)) (t : Nat) (q : α),
      (t, q) ∈ (runWheel due S st ops).2 → t = due q
  | _, [], _, _, h => by cases h
  | st, op :: rest, t, q, h => by
    simp only [runWheel] at h
    cases hop : stepWheel due S st op with
    | mk st1 out1 =>
      rw [hop] at h
      cases out1 with
      | none => exact none_early due S st1 rest t q h
      | some p =>
        simp only [List.mem_cons] at h
        rcases h with heq | hmem
        · cases op <;> simp only [stepWheel] at hop
          · split at hop <;> cases hop
          · cases hop
          · cases hhd : (st.v.filter (fun r => decide (due r = st.now))).head? with
            | none => rw [hhd] at hop; cases hop
            | some x =>
              rw [hhd] at hop; cases hop; cases heq
              have hx := List.mem_filter.mp (List.mem_of_head? hhd)
              exact (of_decide_eq_true hx.2).symm
          · split at hop <;> cases hop
        · exact none_early due S st1 rest t q hmem

/-- **`fires_in_order`**: timers with the same due time `d = st.now` are returned by
`PopDue` in exact insertion order: the head of `st.v.filter (due · = st.now)` is fired first. -/
theorem fires_in_order {α : Type} [BEq α] (due : α → Nat) (S : Nat) (st : WState α)
    {q1 q2 : α} {pre mid suf : List α}
    (hv : st.v = pre ++ q1 :: mid ++ q2 :: suf)
    (hd1 : due q1 = st.now) (_hd2 : due q2 = st.now)
    (hpre : ∀ x ∈ pre, due x ≠ st.now) :
    (stepWheel due S st .popDue).2 = some (st.now, q1) := by
  have hpf : pre.filter (fun r => decide (due r = st.now)) = [] := by
    have : ∀ (xs : List α), (∀ x ∈ xs, due x ≠ st.now) → xs.filter (fun r => decide (due r = st.now)) = [] := fun xs => by
      induction xs with
      | nil => intro _; rfl
      | cons a as ih =>
        intro h
        simp only [List.filter_cons, decide_eq_false (h a List.mem_cons_self)]
        exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact this pre hpre
  simp only [stepWheel, hv, List.filter_append, hpf, List.nil_append, List.filter_cons,
    decide_eq_true hd1, ↓reduceIte, List.cons_append, List.head?_cons]

/-- **`fires_at_due`**: starting from `WinInv`, if `q ∈ st.v` is never cancelled during `ops`
and `now` advances strictly past `due q` at the end of `ops`, then `(due q, q)` MUST have
been emitted by `PopDue` during `ops` (and `q` is no longer pending). -/
theorem fires_at_due {α : Type} [BEq α] [LawfulBEq α] (due : α → Nat) (S : Nat) :
    ∀ (st : WState α) (ops : List (WheelOp α)) (q : α),
      WinInv due S st →
      q ∈ st.v →
      (∀ op ∈ ops, op ≠ .cancel q) →
      due q < (runWheel due S st ops).1.now →
      (due q, q) ∈ (runWheel due S st ops).2
  | st, [], q, hwin, hq, _, hlt => by
    simp only [runWheel] at hlt
    have := (hwin q hq).1
    omega
  | st, op :: rest, q, hwin, hq, hnc, hlt => by
    simp only [runWheel] at hlt ⊢
    have hwin1 := stepWheel_winInv hwin op
    have hnc_rest : ∀ op' ∈ rest, op' ≠ .cancel q := fun op' ho => hnc op' (List.mem_cons_of_mem _ ho)
    cases op with
    | add r =>
      simp only [stepWheel] at hwin1 hlt ⊢
      by_cases hc : (st.now ≤ due r && due r < st.now + S) = true
      · simp only [hc] at hwin1 hlt ⊢
        exact fires_at_due due S _ rest q hwin1 (List.mem_append_left [r] hq) hnc_rest hlt
      · simp only [hc] at hwin1 hlt ⊢
        exact fires_at_due due S _ rest q hwin1 hq hnc_rest hlt
    | cancel r =>
      have hne : r ≠ q := fun e => hnc (.cancel r) List.mem_cons_self (by rw [e])
      have hmem : q ∈ st.v.erase r := by
        have : ∀ (xs : List α), q ∈ xs → q ∈ xs.erase r := fun xs => by
          induction xs with
          | nil => intro h; cases h
          | cons a as ih =>
            intro h
            simp only [List.erase_cons]
            by_cases har : (a == r) = true
            · have hae : a = r := eq_of_beq har
              rw [if_pos har]
              rcases List.mem_cons.mp h with rfl | hm
              · exact absurd hae.symm hne
              · exact hm
            · rw [if_neg har]
              rcases List.mem_cons.mp h with rfl | hm
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (ih hm)
        exact this st.v hq
      exact fires_at_due due S _ rest q hwin1 hmem hnc_rest hlt
    | popDue =>
      simp only [stepWheel] at hwin1 hlt ⊢
      cases hhd : (st.v.filter (fun r => decide (due r = st.now))).head? with
      | none =>
        rw [hhd] at hwin1 hlt
        exact fires_at_due due S st rest q hwin1 hq hnc_rest hlt
      | some x =>
        rw [hhd] at hwin1 hlt
        by_cases hxq : x = q
        · subst hxq
          have hx := List.mem_filter.mp (List.mem_of_head? hhd)
          have hd : due x = st.now := of_decide_eq_true hx.2
          rw [hd]; exact List.mem_cons_self
        · have hmem : q ∈ st.v.erase x := by
            have : ∀ (xs : List α), q ∈ xs → q ∈ xs.erase x := fun xs => by
              induction xs with
              | nil => intro h; cases h
              | cons a as ih =>
                intro h
                simp only [List.erase_cons]
                by_cases hax : (a == x) = true
                · have hae : a = x := eq_of_beq hax
                  rw [if_pos hax]
                  rcases List.mem_cons.mp h with rfl | hm
                  · exact absurd hae.symm hxq
                  · exact hm
                · rw [if_neg hax]
                  rcases List.mem_cons.mp h with rfl | hm
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (ih hm)
            exact this st.v hq
          exact List.mem_cons_of_mem _ (fires_at_due due S _ rest q hwin1 hmem hnc_rest hlt)
    | tick =>
      simp only [stepWheel] at hwin1 hlt ⊢
      by_cases hem : (st.v.filter (fun r => decide (due r = st.now))).isEmpty = true
      · simp only [hem] at hwin1 hlt ⊢
        exact fires_at_due due S _ rest q hwin1 hq hnc_rest hlt
      · simp only [hem] at hwin1 hlt ⊢
        exact fires_at_due due S _ rest q hwin1 hq hnc_rest hlt

end Amcc.Gen.Wheel
