import Amcc.Gen.ThashFind
import Amcc.Gen.ThashInsert

/-!
# The rest of `Thash` (card `thash-rest`): `EmptyQ`, `FindX`, `FindRemove`

Over any key and either uniqueness (`ThashC.G`). `FindX` and `FindRemove`
call `Find` and (`FindRemove`) `Remove`; their specifications are those of
`G.find_spec_nu` and `G.remove_spec`, composed.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.ThashC

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.RbtreeC (encPtr Ptr decKey)

namespace G

variable (t : G)

theorem len_beq_zero {rs : List Path} (h : rs.length < 2 ^ 32) : (UInt32.ofNat rs.length == 0) = rs.isEmpty := by
  cases rs with
  | nil => rfl
  | cons a l =>
    show (UInt32.ofNat (a :: l).length == 0) = false
    rw [beq_eq_false_iff_ne]
    intro e
    have := congrArg UInt32.toNat e
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt h] at this
    simp at this

theorem rep_len {m : Mem} {o : Path} {rs : List Path} (hr : t.Rep m o rs) : rs.length < 2 ^ 32 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := hr; omega

theorem ev_n_zero {m : Mem} {loc : Env} {o : Path} {rs : List Path} (hr : t.Rep m o rs)
    (hpar : loc.get? "parent" = some (.ptr o)) :
    evalExpr (m.toStore loc) (eq (t.c.rpf "n") (u32l 0)) = .ok (.bool rs.isEmpty) := by
  have hcnt : rdP m o t.cnt = some (.u32 (UInt32.ofNat rs.length)) := by obtain ⟨_, _, _, h, -⟩ := hr; exact h
  rw [← len_beq_zero (t.rep_len hr)]
  exact ev_bin_ok (by decide) (by decide) (ev_pq hpar hcnt) rfl rfl

/-- **`EmptyQ(o)`**: whether the set is empty. -/
theorem emptyQ_spec {p : Program} (hlk : lookupFun p (t.c.fn "EmptyQ") = .ok (Thash.emptyQDef t.c))
    {m : Mem} {o : Path} {rs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (d : Nat) :
    callAt p d m (t.c.fn "EmptyQ") (argsV t.c o) = .ok (m, some (.bool rs.isEmpty)) := by
  obtain ⟨loc, hfr, hpar⟩ := reader_frame (c := t.c) hown (t.rep_glob hr hown) (op := "EmptyQ")
    (r := some (.scalar .bool)) (body := [ret (eq (t.c.rpf "n") (u32l 0))]) rfl
  exact callAt_ret_read hlk hfr rfl (t.ev_n_zero hr hpar) d

/-- The frame of `FindX` and `FindRemove`. -/
theorem fr_find1 {m : Mem} {o : Path} (hown : OwnerAt t.c o) {rs : List Path} (hr : t.Rep m o rs)
    {op : String} {kty : ValTy} {body : List Stmt} (hm : stmtMentions "parent" (blk body) = true)
    {kv : Value} :
    ∃ loc, buildFrame m (t.c.fnP op [("key", kty)] (some t.c.eT) [ptrL "_r" t.c.elem] body)
        (argsV t.c o ++ [kv]) = .ok loc ∧
      loc.get? "parent" = some (.ptr o) ∧ loc.get? "key" = some kv ∧ (loc.get? "_r").isSome := by
  have hfr := frame_fnPV (c := t.c) (m := m) hown (t.rep_glob hr hown) (op := op) (ps := [("key", kty)])
    (r := some t.c.eT) (ls := [ptrL "_r" t.c.elem]) (body := body) hm
    (by intro ld hld; simp only [List.mem_singleton] at hld; subst hld; exact Or.inr ⟨_, rfl⟩) (vs := [kv]) rfl
  refine ⟨_, hfr, ?_, ?_, ?_⟩
  · th_get hown
  · th_get hown
  · apply frameOfV_isSome; simp [ptrL, LocalDef.zeroed]

theorem ev_isNull_encPtr {loc : Env} {m : Mem} {x : Ptr} (h : loc.get? "_r" = some (encPtr x)) (e : Ident) :
    evalExpr (m.toStore loc) (isNull "_r" e) = .ok (.bool x.isNone) := by
  refine (ev_bin (by decide) (by decide) (ev_var h) rfl).trans ?_
  cases x <;> rfl

theorem ev_notNull_encPtr {loc : Env} {m : Mem} {x : Ptr} (h : loc.get? "_r" = some (encPtr x)) (e : Ident) :
    evalExpr (m.toStore loc) (notNull "_r" e) = .ok (.bool x.isSome) := by
  refine (ev_bin (by decide) (by decide) (ev_var h) rfl).trans ?_
  cases x <;> rfl

/-- **`FindX(o, kv)`**: as `Find`, but a trap when no row has the key: for an
argument standing for `k`, a row of `rs` with key `k` (`FindRel`), or a trap
exactly when there is none; nothing is written. -/
theorem findX_spec {p : Program} {kty : ValTy} {scan : List Stmt} {xs : List LocalDef}
    {KA : Mem → Value → t.kr.K → Prop}
    (hlkX : lookupFun p (t.c.fn "FindX") = .ok (Thash.findXG t.c kty))
    (hlk : lookupFun p (t.c.fn "Find") = .ok (Thash.findG t.c kty scan xs)) (hcode : t.FindCode p scan xs KA)
    {m : Mem} {o : Path} {rs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs)
    {kv : Value} {k : t.kr.K} (hk : KA m kv k) (d : Nat) :
    ∃ x, t.FindRel m rs k x ∧
      (x = none → ∃ kt, callAt p (d + 2) m (t.c.fn "FindX") (argsV t.c o ++ [kv]) = .error (.trap kt)) ∧
      ∀ r, x = some r → callAt p (d + 2) m (t.c.fn "FindX") (argsV t.c o ++ [kv]) = .ok (m, some (.ptr r)) := by
  obtain ⟨x, hc, hx⟩ := t.find_spec_nu hlk hcode hown hr hk d
  obtain ⟨loc, hfr, hpar, hkey, hr0⟩ := t.fr_find1 hown hr (op := "FindX") (kty := kty) (kv := kv)
    (body := [when (eq (t.c.rpf "n") (u32l 0)) [.trap Thash.trapKey],
      callTo "_r" (t.c.fn "Find") (t.c.args ++ [rv "key"]), when (isNull "_r" t.c.elem) [.trap Thash.trapKey],
      ret (rv "_r")]) rfl
  have hargs := t.args_eval_e (m := m) hown hpar (ev_var hkey)
  obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hr0
  have h1 : (loc.set "_r" (encPtr x)).get? "_r" = some (encPtr x) := by rw [Env.get?_set_self, hv0]; rfl
  have hz := t.ev_n_zero (loc := loc) hr hpar
  refine ⟨x, hx, fun hn => ?_, fun r hs => ?_⟩
  · subst hn
    refine callAt_tp hlkX hfr rfl ?_
    cases he : rs.isEmpty
    · rw [he] at hz
      refine tp_when hz ?_
      simp only [Bool.false_eq_true, if_false, List.nil_append]
      refine tp_cons (x_call_some hv0 hargs hc) (tp_when (ev_isNull_encPtr h1 _) ?_)
      exact tp_head rfl
    · rw [he] at hz
      exact tp_when hz (tp_head rfl)
  · subst hs
    have hne : rs.isEmpty = false := by
      cases rs with
      | nil => exact absurd (hx.2 r rfl).1 (by simp)
      | cons _ _ => rfl
    obtain ⟨m', v, hc', rfl, rfl⟩ := callAt_some (P := fun m' v => m' = m ∧ v = .ptr r) hlkX hfr rfl
      (ex_whenB hz (fun h => nomatch hne.symm.trans h) (fun _ => ex_call_to (d := d + 1) hr0 hargs hc
        (ex_whenB (ev_isNull_encPtr h1 _) (fun h => nomatch h)
          (fun _ => ex_ret (x_ret_some (ev_var h1)) ⟨_, rfl, rfl, rfl⟩))))
    exact hc'

/-- **`FindRemove(o, kv)`**: `Find`, then `Remove` of the row it answers: for
an argument standing for `k`, `NULL` with nothing written when no row of `rs`
has key `k`; else a row `r` of `rs` with key `k`, the memory holding
`rs.erase r`, `r`'s flag clear, written as `Remove` writes. -/
theorem findRemove_spec (hv : t.Valid) {p : Program} {kty : ValTy} {scan : List Stmt} {xs : List LocalDef}
    {KA : Mem → Value → t.kr.K → Prop}
    (hlkR : lookupFun p (t.c.fn "FindRemove") = .ok (Thash.findRemoveG t.c kty))
    (hlk : lookupFun p (t.c.fn "Find") = .ok (Thash.findG t.c kty scan xs)) (hcode : t.FindCode p scan xs KA)
    (hlkD : lookupFun p (t.c.fn "Remove") = .ok (Thash.removeDef t.c))
    {m : Mem} {o : Path} {rs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs)
    {kv : Value} {k : t.kr.K} (hk : KA m kv k) (d : Nat) :
    ∃ x, t.FindRel m rs k x ∧
      (x = none → callAt p (d + 2) m (t.c.fn "FindRemove") (argsV t.c o ++ [kv]) = .ok (m, some .null)) ∧
      ∀ r, x = some r → ∃ m', callAt p (d + 2) m (t.c.fn "FindRemove") (argsV t.c o ++ [kv]) = .ok (m', some (.ptr r)) ∧
        t.Rep m' o (rs.erase r) ∧ rdP m' r t.inl = some (.bool false) ∧ PWrites (t.opW m o (· ∈ rs)) m m' := by
  obtain ⟨x, hc, hx⟩ := t.find_spec_nu hlk hcode hown hr hk d
  obtain ⟨loc, hfr, hpar, hkey, hr0⟩ := t.fr_find1 hown hr (op := "FindRemove") (kty := kty) (kv := kv)
    (body := [when (eq (t.c.rpf "n") (u32l 0)) [ret t.c.enul], callTo "_r" (t.c.fn "Find") (t.c.args ++ [rv "key"]),
      when (notNull "_r" t.c.elem) [call (t.c.fn "Remove") (t.c.args ++ [rv "_r"])], ret (rv "_r")]) rfl
  have hargs := t.args_eval_e (m := m) hown hpar (ev_var hkey)
  obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hr0
  have h1 : (loc.set "_r" (encPtr x)).get? "_r" = some (encPtr x) := by rw [Env.get?_set_self, hv0]; rfl
  have hpar1 : (loc.set "_r" (encPtr x)).get? "parent" = some (.ptr o) := by
    rw [Env.get?_set_ne _ (by decide)]; exact hpar
  have hz := t.ev_n_zero (loc := loc) hr hpar
  refine ⟨x, hx, fun hn => ?_, fun r hs => ?_⟩
  · subst hn
    obtain ⟨m', v, hc', rfl, rfl⟩ := callAt_some (P := fun m' v => m' = m ∧ v = .null) hlkR hfr rfl
      (ex_whenB hz (fun _ => ex_ret (x_ret_some (ev_null _)) ⟨_, rfl, rfl, rfl⟩)
        (fun _ => ex_call_to (d := d + 1) hr0 hargs hc (ex_whenB (ev_notNull_encPtr h1 _) (fun h => nomatch h)
          (fun _ => ex_ret (x_ret_some (ev_var h1)) ⟨_, rfl, rfl, rfl⟩))))
    exact hc'
  · subst hs
    have hrin := (hx.2 r rfl).1
    have hne : rs.isEmpty = false := by
      cases rs with
      | nil => exact absurd hrin (by simp)
      | cons _ _ => rfl
    obtain ⟨m1, hc1, hr1, hfl1, hpw1, -⟩ := t.remove_spec hv hlkD hown hr hrin (d + 1)
    have hargs1 := t.args_eval_e (m := m) hown hpar1 (ev_var h1)
    obtain ⟨m', v, hc', rfl, rfl⟩ := callAt_some (P := fun m' v => m' = m1 ∧ v = .ptr r) hlkR hfr rfl
      (ex_whenB hz (fun h => nomatch hne.symm.trans h) (fun _ => ex_call_to (d := d + 1) hr0 hargs hc
        (ex_whenB (ev_notNull_encPtr h1 _)
          (fun _ => ex_call hargs1 hc1 (ex_ret (x_ret_some (ev_var h1)) ⟨_, rfl, rfl, rfl⟩)) (fun h => nomatch h))))
    exact ⟨_, hc', hr1, hfl1, hpw1⟩

end G

namespace Th

variable (t : Th)

/-- **`EmptyQ(o)`**, scalar key: `G.emptyQ_spec` at `toG`. -/
theorem emptyQ_spec {p : Program} (hlk : lookupFun p (t.c.fn "EmptyQ") = .ok (Thash.emptyQDef t.c))
    {m : Mem} {o : Path} {rs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (d : Nat) :
    callAt p d m (t.c.fn "EmptyQ") (argsV t.c o) = .ok (m, some (.bool rs.isEmpty)) :=
  t.toG.emptyQ_spec hlk hown (t.rep_iff.mp hr) d

/-- **`FindX(o, kv)`**, scalar key: `G.findX_spec` at `toG`. -/
theorem findX_spec {p : Program} (hlkX : lookupFun p (t.c.fn "FindX") = .ok (Thash.findXG t.c (.scalar t.kt)))
    (hlk : lookupFun p (t.c.fn "Find") = .ok (Thash.findDef t.c t.key t.kt))
    (hlkH : lookupFun p (t.c.fn "Hash") = .ok (Thash.hashDef t.c t.kt))
    {m : Mem} {o : Path} {rs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs)
    {kv : Value} {k : Nat} (hk : decKey t.kt (some kv) = some k) (d : Nat) :
    ∃ x, t.toG.FindRel m rs k x ∧
      (x = none → ∃ kt, callAt p (d + 2) m (t.c.fn "FindX") (argsV t.c o ++ [kv]) = .error (.trap kt)) ∧
      ∀ r, x = some r → callAt p (d + 2) m (t.c.fn "FindX") (argsV t.c o ++ [kv]) = .ok (m, some (.ptr r)) :=
  t.toG.findX_spec (kty := .scalar t.kt) hlkX hlk (t.findCode hlkH) hown (t.rep_iff.mp hr) hk d

/-- **`FindRemove(o, kv)`**, scalar key: `G.findRemove_spec` at `toG`. -/
theorem findRemove_spec (hv : t.Valid) {p : Program}
    (hlkR : lookupFun p (t.c.fn "FindRemove") = .ok (Thash.findRemoveG t.c (.scalar t.kt)))
    (hlk : lookupFun p (t.c.fn "Find") = .ok (Thash.findDef t.c t.key t.kt))
    (hlkH : lookupFun p (t.c.fn "Hash") = .ok (Thash.hashDef t.c t.kt))
    (hlkD : lookupFun p (t.c.fn "Remove") = .ok (Thash.removeDef t.c))
    {m : Mem} {o : Path} {rs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs)
    {kv : Value} {k : Nat} (hk : decKey t.kt (some kv) = some k) (d : Nat) :
    ∃ x, t.toG.FindRel m rs k x ∧
      (x = none → callAt p (d + 2) m (t.c.fn "FindRemove") (argsV t.c o ++ [kv]) = .ok (m, some .null)) ∧
      ∀ r, x = some r → ∃ m', callAt p (d + 2) m (t.c.fn "FindRemove") (argsV t.c o ++ [kv]) = .ok (m', some (.ptr r)) ∧
        t.Rep m' o (rs.erase r) ∧ rdP m' r t.inl = some (.bool false) ∧ PWrites (t.toG.opW m o (· ∈ rs)) m m' := by
  obtain ⟨x, hx, h1, h2⟩ := t.toG.findRemove_spec (kty := .scalar t.kt) hv hlkR hlk (t.findCode hlkH) hlkD hown
    (t.rep_iff.mp hr) hk d
  exact ⟨x, hx, h1, fun r e => by
    obtain ⟨m', hc, hr', hf, hw⟩ := h2 r e
    exact ⟨m', hc, t.rep_iff.mpr hr', hf, hw⟩⟩

end Th

end Amcc.Gen.ThashC
