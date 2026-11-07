import Amcc.Gen.CursA
import Amcc.Gen.LaryC
import Amcc.Gen.TaryC
import Amcc.Gen.InlaryProof
import Amcc.Gen.InlaryVarProof
import Amcc.Gen.PtraryC
import Amcc.Gen.PtraryH
import Amcc.Gen.BheapProof

/-!
# The array cursors of each reftype (card `cursors`)

`CursA`'s four theorems at each array's `N` and `qFind`: the view is the
array's list (`Ptrary`: its rows; `Lary`, `Tary`: its row values, `Access`
returning the address of the row whose leaves are the head; `Inlary`: its
element addresses; `Bheap`'s `unordcurs`: the heap array, a permutation of
its set, `bheap_arr`).
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.Curs

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen

theorem drop_head {β : Type} {v rest : List β} {x : β} {i : Nat} (hi : i < v.length) (h : x :: rest = v.drop i) :
    x = v[i] := by
  rw [List.drop_eq_getElem_cons hi] at h; exact (List.cons.inj h).1

/-! ## `Ptrary` -/

namespace Ptr

open PtraryC

variable (t : Pa)

theorem reset {p : Program} (hlk : lookupFun p (fnN t.c "curs" "Reset") = .ok (aResetDef t.c "curs"))
    {m : Mem} {cp o : Path} {A : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o A) (hok : AOk m cp) (d : Nat) :
    ∃ m', callAt p d m (fnN t.c "curs" "Reset") (.ptr cp :: argsV t.c o) = .ok (m', none) ∧ ACur m' cp o A A ∧
      CW cp ["parent", "index"] m m' :=
  aReset_spec hlk hown (t.rep_glob hr hown) hok A d

theorem validQ {p : Program} (hlk : lookupFun p (fnN t.c "curs" "ValidQ") = .ok (aValidQDef t.c "curs" t.c.args))
    (hlkN : lookupFun p (t.c.fn "N") = .ok (Ptrary.nDef t.c))
    {m : Mem} {cp o : Path} {A rest : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o A)
    (hc : ACur m cp o A rest) (d : Nat) :
    callAt p (d + 1) m (fnN t.c "curs" "ValidQ") [.ptr cp] = .ok (m, some (.bool !rest.isEmpty)) :=
  aValidQ_spec hlk hown (t.rep_glob hr hown) (by have := t.rep_len hr; omega) (t.n_spec hlkN hown hr) hc d

theorem access {p : Program} (hlk : lookupFun p (fnN t.c "curs" "Access") = .ok (aAccessDef t.c "curs"))
    (hlkQ : lookupFun p (t.c.fn "qFind") = .ok (Ptrary.qFindDef t.c))
    {m : Mem} {cp o : Path} {A rest : List Path} {x : Path} (hown : OwnerAt t.c o) (hr : t.Rep m o A)
    (hc : ACur m cp o A (x :: rest)) (d : Nat) :
    callAt p (d + 1) m (fnN t.c "curs" "Access") [.ptr cp] = .ok (m, some (.ptr x)) := by
  have hl := t.rep_len hr
  obtain ⟨i, hi, hdr, h⟩ := aAccess_spec (at_ := fun i => .ptr A[i]!) hlk hown (t.rep_glob hr hown)
    (fun i hi d => by
      have hu : (UInt32.ofNat i).toNat = i := Tary.u32_toNat (by omega)
      have e := t.qFind_spec hlkQ hown hr (UInt32.ofNat i) (by rw [hu]; exact hi) d
      rw [e]; simp [hu, getElem!_pos A i hi]) hc d
  rw [h, getElem!_pos A i hi, ← drop_head hi hdr]

theorem next {p : Program} (hlk : lookupFun p (fnN t.c "curs" "Next") = .ok (aNextDef t.c "curs"))
    {m : Mem} {cp o : Path} {A rest : List Path} {x : Path} (hr : t.Rep m o A)
    (hc : ACur m cp o A (x :: rest)) (d : Nat) :
    ∃ m', callAt p d m (fnN t.c "curs" "Next") [.ptr cp] = .ok (m', none) ∧ ACur m' cp o A rest ∧
      CW cp ["index"] m m' :=
  aNext_spec hlk (by have := t.rep_len hr; omega) hc d

/-- **The array is kept by the cursor's writes**, when the cursor's fields
are apart from what it reads. -/
theorem keeps {m m' : Mem} {o cp : Path} {A : List Path} {fs : List Ident} (hr : t.Rep m o A)
    (hw : CW cp fs m m') (hsep : ∀ r, t.repFp m o A r → ∀ f ∈ fs, (fldPath cp f).overlaps r = false) :
    t.Rep m' o A :=
  t.rep_frame hr (fun r h => hw r (hsep r h))

end Ptr

/-! ## Heap-like `Ptrary`: `unique:Y`'s at `ph.pa` -/

namespace PtrH

open PtraryC

variable (t : Ph)

theorem reset {p : Program} (hlk : lookupFun p (fnN t.c "curs" "Reset") = .ok (aResetDef t.c "curs"))
    {m : Mem} {cp o : Path} {A : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o A) (hok : AOk m cp) (d : Nat) :
    ∃ m', callAt p d m (fnN t.c "curs" "Reset") (.ptr cp :: argsV t.c o) = .ok (m', none) ∧ ACur m' cp o A A ∧
      CW cp ["parent", "index"] m m' :=
  Ptr.reset t.pa hlk hown (t.rep_pa hr) hok d

theorem validQ {p : Program} (hlk : lookupFun p (fnN t.c "curs" "ValidQ") = .ok (aValidQDef t.c "curs" t.c.args))
    (hlkN : lookupFun p (t.c.fn "N") = .ok (Ptrary.nDef t.c))
    {m : Mem} {cp o : Path} {A rest : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o A)
    (hc : ACur m cp o A rest) (d : Nat) :
    callAt p (d + 1) m (fnN t.c "curs" "ValidQ") [.ptr cp] = .ok (m, some (.bool !rest.isEmpty)) :=
  Ptr.validQ t.pa hlk hlkN hown (t.rep_pa hr) hc d

theorem access {p : Program} (hlk : lookupFun p (fnN t.c "curs" "Access") = .ok (aAccessDef t.c "curs"))
    (hlkQ : lookupFun p (t.c.fn "qFind") = .ok (Ptrary.qFindDef t.c))
    {m : Mem} {cp o : Path} {A rest : List Path} {x : Path} (hown : OwnerAt t.c o) (hr : t.Rep m o A)
    (hc : ACur m cp o A (x :: rest)) (d : Nat) :
    callAt p (d + 1) m (fnN t.c "curs" "Access") [.ptr cp] = .ok (m, some (.ptr x)) :=
  Ptr.access t.pa hlk hlkQ hown (t.rep_pa hr) hc d

theorem next {p : Program} (hlk : lookupFun p (fnN t.c "curs" "Next") = .ok (aNextDef t.c "curs"))
    {m : Mem} {cp o : Path} {A rest : List Path} {x : Path} (hr : t.Rep m o A)
    (hc : ACur m cp o A (x :: rest)) (d : Nat) :
    ∃ m', callAt p d m (fnN t.c "curs" "Next") [.ptr cp] = .ok (m', none) ∧ ACur m' cp o A rest ∧
      CW cp ["index"] m m' :=
  Ptr.next t.pa hlk (t.rep_pa hr) hc d

theorem keeps {m m' : Mem} {o cp : Path} {A : List Path} {fs : List Ident} (hr : t.Rep m o A)
    (hw : CW cp fs m m') (hsep : ∀ r, t.repFp m o A r → ∀ f ∈ fs, (fldPath cp f).overlaps r = false) :
    t.Rep m' o A :=
  t.rep_frame hr (fun r h => hw r (hsep r h))

end PtrH

/-! ## `Bheap`'s `unordcurs`: the heap array as a `unique:N` `Ptrary` -/

namespace Bh

open BheapC PtraryC

variable (t : BheapC.Bh)

/-- The heap's array, as a `Ptrary` of the same names. -/
def pa : Pa := ⟨t.c, false⟩

/-- **The heap array**: a `Bheap` holding the set `rs` holds, in its block,
an array `hs` that is a permutation of `rs`. -/
theorem bheap_arr {m : Mem} {o : Path} {rs : List Path} (hr : t.Rep m o rs) :
    ∃ hs, hs.Perm rs ∧ (pa t).Rep m o hs := by
  obtain ⟨hs, mx, hn, hmx, hcase, hle, hbd, hperm, -⟩ := hr
  refine ⟨hs, hperm, mx, hn, hmx, ?_, hle, hbd, fun h => nomatch h⟩
  rcases hcase with h | ⟨h0, b, hE, ⟨vs, hvs, hl, hp, hA, hcs⟩, hob⟩
  · exact Or.inl h
  · exact Or.inr ⟨h0, b, hE, ⟨vs, hvs, hl, hp, hA, fun i hi => (hcs i hi (by omega)).1⟩, hob⟩

theorem reset {p : Program}
    (hlk : lookupFun p (fnN t.c "unordcurs" "Reset") = .ok (aResetDef t.c "unordcurs"))
    {m : Mem} {cp o : Path} {rs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (hok : AOk m cp) (d : Nat) :
    ∃ hs, hs.Perm rs ∧ (pa t).Rep m o hs ∧ ∃ m', callAt p d m (fnN t.c "unordcurs" "Reset") (.ptr cp :: argsV t.c o) =
      .ok (m', none) ∧ ACur m' cp o hs hs ∧ CW cp ["parent", "index"] m m' := by
  obtain ⟨hs, hp, ha⟩ := bheap_arr t hr
  exact ⟨hs, hp, ha, aReset_spec hlk hown (t.rep_glob hr hown) hok hs d⟩

theorem validQ {p : Program}
    (hlk : lookupFun p (fnN t.c "unordcurs" "ValidQ") = .ok (aValidQDef t.c "unordcurs" t.c.args))
    (hlkN : lookupFun p (t.c.fn "N") = .ok (Bheap.nDef t.c))
    {m : Mem} {cp o : Path} {hs rest : List Path} (hown : OwnerAt t.c o) (hr : (pa t).Rep m o hs)
    (hc : ACur m cp o hs rest) (d : Nat) :
    callAt p (d + 1) m (fnN t.c "unordcurs" "ValidQ") [.ptr cp] = .ok (m, some (.bool !rest.isEmpty)) :=
  aValidQ_spec hlk hown ((pa t).rep_glob hr hown) (by have := (pa t).rep_len hr; omega)
    ((pa t).n_spec hlkN hown hr) hc d

theorem access {p : Program}
    (hlk : lookupFun p (fnN t.c "unordcurs" "Access") = .ok (aAccessDef t.c "unordcurs"))
    (hlkQ : lookupFun p (t.c.fn "qFind") = .ok (Ptrary.qFindDef t.c))
    {m : Mem} {cp o : Path} {hs rest : List Path} {x : Path} (hown : OwnerAt t.c o) (hr : (pa t).Rep m o hs)
    (hc : ACur m cp o hs (x :: rest)) (d : Nat) :
    callAt p (d + 1) m (fnN t.c "unordcurs" "Access") [.ptr cp] = .ok (m, some (.ptr x)) := by
  have hl := (pa t).rep_len hr
  obtain ⟨i, hi, hdr, h⟩ := aAccess_spec (at_ := fun i => .ptr hs[i]!) hlk hown ((pa t).rep_glob hr hown)
    (fun i hi d => by
      have hu : (UInt32.ofNat i).toNat = i := Tary.u32_toNat (by omega)
      have e := (pa t).qFind_spec hlkQ hown hr (UInt32.ofNat i) (by rw [hu]; exact hi) d
      exact e.trans (by simp [hu, getElem!_pos hs i hi])) hc d
  rw [h, getElem!_pos hs i hi, ← drop_head hi hdr]

theorem next {p : Program}
    (hlk : lookupFun p (fnN t.c "unordcurs" "Next") = .ok (aNextDef t.c "unordcurs"))
    {m : Mem} {cp o : Path} {hs rest : List Path} {x : Path} (hr : (pa t).Rep m o hs)
    (hc : ACur m cp o hs (x :: rest)) (d : Nat) :
    ∃ m', callAt p d m (fnN t.c "unordcurs" "Next") [.ptr cp] = .ok (m', none) ∧ ACur m' cp o hs rest ∧
      CW cp ["index"] m m' :=
  aNext_spec hlk (by have := (pa t).rep_len hr; omega) hc d

theorem keeps {m m' : Mem} {o cp : Path} {hs : List Path} {fs : List Ident} (hr : (pa t).Rep m o hs)
    (hw : CW cp fs m m') (hsep : ∀ r, (pa t).repFp m o hs r → ∀ f ∈ fs, (fldPath cp f).overlaps r = false) :
    (pa t).Rep m' o hs :=
  (pa t).rep_frame hr (fun r h => hw r (hsep r h))

end Bh

/-! ## `Lary`: the rows' values; `Access` is the address of the head's row -/

namespace La

variable {c : FieldCtx} {structs : List StructDef}

theorem reset {p : Program} (hlk : lookupFun p (fnN c "curs" "Reset") = .ok (aResetDef c "curs"))
    {m : Mem} {cp o : Path} {es : List Tary.Row} (hown : OwnerAt c o) (hr : Lary.Rep c structs m o es)
    (hok : AOk m cp) (d : Nat) :
    ∃ m', callAt p d m (fnN c "curs" "Reset") (.ptr cp :: argsV c o) = .ok (m', none) ∧ ACur m' cp o es es ∧
      CW cp ["parent", "index"] m m' := by
  obtain ⟨Ls, hr⟩ := hr
  exact aReset_spec hlk hown (hr.glob hown) hok es d

theorem validQ {p : Program} (hlk : lookupFun p (fnN c "curs" "ValidQ") = .ok (aValidQDef c "curs" c.args))
    (hlkN : lookupFun p (c.fn "N") = .ok (Lary.nDef c))
    {m : Mem} {cp o : Path} {es rest : List Tary.Row} (hown : OwnerAt c o) (hr : Lary.Rep c structs m o es)
    (hc : ACur m cp o es rest) (d : Nat) :
    callAt p (d + 1) m (fnN c "curs" "ValidQ") [.ptr cp] = .ok (m, some (.bool !rest.isEmpty)) := by
  obtain ⟨Ls, hr⟩ := hr
  exact aValidQ_spec hlk hown (hr.glob hown) (by have := hr.bound; simp [Lary.maxRows] at this; omega)
    (Lary.n_spec hlkN hown hr) hc d

theorem access {p : Program} (hlk : lookupFun p (fnN c "curs" "Access") = .ok (aAccessDef c "curs"))
    (hlkQ : lookupFun p (c.fn "qFind") = .ok (Lary.qFindDef c))
    {m : Mem} {cp o : Path} {es rest : List Tary.Row} {x : Tary.Row} (hown : OwnerAt c o)
    (hr : Lary.Rep c structs m o es) (hc : ACur m cp o es (x :: rest)) (d : Nat) :
    ∃ q, callAt p (d + 1) m (fnN c "curs" "Access") [.ptr cp] = .ok (m, some (.ptr q)) ∧
      Tary.leaves c structs m q = x := by
  obtain ⟨Ls, hr⟩ := hr
  have hl : es.length < 2 ^ 32 := by have := hr.bound; simp [Lary.maxRows] at this; omega
  obtain ⟨i, hi, hdr, h⟩ := aAccess_spec (at_ := Lary.atL Ls) hlk hown (hr.glob hown)
    (fun i hi d => by
      have e := Lary.qFind_spec hlkQ hown hr (UInt32.ofNat i) (by rw [Tary.u32_toNat (by omega)]; exact hi) d
      rw [Tary.u32_toNat (by omega)] at e; exact e) hc d
  obtain ⟨b, -, ha, hl'⟩ := hr.atL_row hi
  exact ⟨_, h.trans (by rw [ha]), by rw [hl', drop_head hi hdr]⟩

theorem next {p : Program} (hlk : lookupFun p (fnN c "curs" "Next") = .ok (aNextDef c "curs"))
    {m : Mem} {cp o : Path} {es rest : List Tary.Row} {x : Tary.Row} (hr : Lary.Rep c structs m o es)
    (hc : ACur m cp o es (x :: rest)) (d : Nat) :
    ∃ m', callAt p d m (fnN c "curs" "Next") [.ptr cp] = .ok (m', none) ∧ ACur m' cp o es rest ∧
      CW cp ["index"] m m' := by
  obtain ⟨Ls, hr⟩ := hr
  exact aNext_spec hlk (by have := hr.bound; simp [Lary.maxRows] at this; omega) hc d

end La

/-! ## `Tary` -/

namespace Ta

variable {c : FieldCtx} {structs : List StructDef}

theorem reset {p : Program} (hlk : lookupFun p (fnN c "curs" "Reset") = .ok (aResetDef c "curs"))
    {m : Mem} {cp o : Path} {es : List Tary.Row} (hown : OwnerAt c o) (hr : Tary.Rep c structs m o es)
    (hok : AOk m cp) (d : Nat) :
    ∃ m', callAt p d m (fnN c "curs" "Reset") (.ptr cp :: argsV c o) = .ok (m', none) ∧ ACur m' cp o es es ∧
      CW cp ["parent", "index"] m m' := by
  obtain ⟨B, mx, hr⟩ := hr
  exact aReset_spec hlk hown (hr.glob hown) hok es d

theorem validQ {p : Program} (hlk : lookupFun p (fnN c "curs" "ValidQ") = .ok (aValidQDef c "curs" c.args))
    (hlkN : lookupFun p (c.fn "N") = .ok (Tary.nDef c))
    {m : Mem} {cp o : Path} {es rest : List Tary.Row} (hown : OwnerAt c o) (hr : Tary.Rep c structs m o es)
    (hc : ACur m cp o es rest) (d : Nat) :
    callAt p (d + 1) m (fnN c "curs" "ValidQ") [.ptr cp] = .ok (m, some (.bool !rest.isEmpty)) := by
  obtain ⟨B, mx, hr⟩ := hr
  exact aValidQ_spec hlk hown (hr.glob hown) (by have := hr.le; have := hr.bound; omega)
    (Tary.n_spec hlkN hown hr) hc d

theorem access {p : Program} (hlk : lookupFun p (fnN c "curs" "Access") = .ok (aAccessDef c "curs"))
    (hlkQ : lookupFun p (c.fn "qFind") = .ok (Tary.qFindDef c))
    {m : Mem} {cp o : Path} {es rest : List Tary.Row} {x : Tary.Row} (hown : OwnerAt c o)
    (hr : Tary.Rep c structs m o es) (hc : ACur m cp o es (x :: rest)) (d : Nat) :
    ∃ q, callAt p (d + 1) m (fnN c "curs" "Access") [.ptr cp] = .ok (m, some (.ptr q)) ∧
      Tary.leaves c structs m q = x := by
  obtain ⟨B, mx, hr⟩ := hr
  have hl : es.length < 2 ^ 32 := by have := hr.le; have := hr.bound; omega
  obtain ⟨i, hi, hdr, h⟩ := aAccess_spec (at_ := Tary.atV B) hlk hown (hr.glob hown)
    (fun i hi d => by
      have e := Tary.qFind_spec hlkQ hown hr (UInt32.ofNat i) (by rw [Tary.u32_toNat (by omega)]; exact hi) d
      rw [Tary.u32_toNat (by omega)] at e; exact e) hc d
  obtain ⟨q, ha, hl'⟩ := hr.atV_row hi
  exact ⟨q, h.trans (by rw [ha]), by rw [hl', drop_head hi hdr]⟩

theorem next {p : Program} (hlk : lookupFun p (fnN c "curs" "Next") = .ok (aNextDef c "curs"))
    {m : Mem} {cp o : Path} {es rest : List Tary.Row} {x : Tary.Row} (hr : Tary.Rep c structs m o es)
    (hc : ACur m cp o es (x :: rest)) (d : Nat) :
    ∃ m', callAt p d m (fnN c "curs" "Next") [.ptr cp] = .ok (m', none) ∧ ACur m' cp o es rest ∧
      CW cp ["index"] m m' := by
  obtain ⟨B, mx, hr⟩ := hr
  exact aNext_spec hlk (by have := hr.le; have := hr.bound; omega) hc d

end Ta

/-! ## `Inlary`: the element addresses; fixed (`N` the bound) and counted -/

namespace In

variable {c : FieldCtx} {bound : Nat}

/-- The first `n` element addresses of the inline array at `o`. -/
def elems (c : FieldCtx) (o : Path) (n : Nat) : List Path := (List.range n).map (Inlary.elemP o c.fld)

theorem elems_length (o : Path) (n : Nat) : (elems c o n).length = n := by simp [elems]

theorem reset {p : Program} (hlk : lookupFun p (fnN c "curs" "Reset") = .ok (aResetDef c "curs"))
    {m : Mem} {cp o : Path} {w : Value} (hown : OwnerAt c o) (hA : rdP m o c.fld = some w) (n : Nat)
    (hok : AOk m cp) (d : Nat) :
    ∃ m', callAt p d m (fnN c "curs" "Reset") (.ptr cp :: argsV c o) = .ok (m', none) ∧
      ACur m' cp o (elems c o n) (elems c o n) ∧ CW cp ["parent", "index"] m m' :=
  aReset_spec hlk hown (Inlary.glob_of hown hA) hok _ d

/-- A fixed `Inlary`: `N` is the bound. -/
theorem validQ {p : Program} (hlk : lookupFun p (fnN c "curs" "ValidQ") = .ok (aValidQDef c "curs" []))
    (hlkN : lookupFun p (c.fn "N") = .ok (Inlary.nDef c bound)) (hb : bound < 2 ^ 32)
    {m : Mem} {cp o : Path} {rest : List Path} (hc : ACur m cp o (elems c o bound) rest) (d : Nat) :
    callAt p (d + 1) m (fnN c "curs" "ValidQ") [.ptr cp] = .ok (m, some (.bool !rest.isEmpty)) :=
  aValidQ0_spec hlk (by rw [elems_length]; exact hb)
    (fun d => by rw [elems_length]; exact Inlary.n_spec hlkN m d) hc d

/-- A counted `Inlary`: `N` is the count `n`. -/
theorem validQV {p : Program} (hlk : lookupFun p (fnN c "curs" "ValidQ") = .ok (aValidQDef c "curs" c.args))
    (hlkN : lookupFun p (c.fn "N") = .ok (Inlary.nVDef c))
    {m : Mem} {cp o : Path} {n : Nat} {rest : List Path} (hown : OwnerAt c o) (hr : Inlary.RepN c bound m o n)
    (hc : ACur m cp o (elems c o n) rest) (d : Nat) :
    callAt p (d + 1) m (fnN c "curs" "ValidQ") [.ptr cp] = .ok (m, some (.bool !rest.isEmpty)) :=
  aValidQ_spec hlk hown (hr.glob hown) (by rw [elems_length]; have := hr.cnt_le; have := hr.room; omega)
    (fun d => by rw [elems_length]; exact Inlary.nV_spec hlkN hown hr d) hc d

/-- `Access`: the head's address, for an array of `vs` with `n ≤ |vs|`. -/
theorem access {p : Program} (hlk : lookupFun p (fnN c "curs" "Access") = .ok (aAccessDef c "curs"))
    (hlkQ : lookupFun p (c.fn "qFind") = .ok (Inlary.qFindDef c))
    {m : Mem} {cp o : Path} {vs : List Value} (hown : OwnerAt c o) (hA : rdP m o c.fld = some (.arr vs))
    {n : Nat} (hn : n ≤ vs.length) (hb : n < 2 ^ 32) {rest : List Path} {x : Path}
    (hc : ACur m cp o (elems c o n) (x :: rest)) (d : Nat) :
    callAt p (d + 1) m (fnN c "curs" "Access") [.ptr cp] = .ok (m, some (.ptr x)) := by
  obtain ⟨i, hi, hdr, h⟩ := aAccess_spec (at_ := fun i => .ptr (Inlary.elemP o c.fld i)) hlk hown
    (Inlary.glob_of hown hA)
    (fun i hi d => by
      rw [elems_length] at hi
      have e := Inlary.qFind_spec hlkQ hown hA (UInt32.ofNat i) (by rw [Tary.u32_toNat (by omega)]; omega) d
      rw [Tary.u32_toNat (by omega)] at e; exact e) hc d
  rw [h, drop_head hi hdr]; simp [elems]

theorem next {p : Program} (hlk : lookupFun p (fnN c "curs" "Next") = .ok (aNextDef c "curs"))
    {m : Mem} {cp o : Path} {n : Nat} (hb : n < 2 ^ 32) {rest : List Path} {x : Path}
    (hc : ACur m cp o (elems c o n) (x :: rest)) (d : Nat) :
    ∃ m', callAt p d m (fnN c "curs" "Next") [.ptr cp] = .ok (m', none) ∧ ACur m' cp o (elems c o n) rest ∧
      CW cp ["index"] m m' :=
  aNext_spec hlk (by rw [elems_length]; exact hb) hc d

end In

end Amcc.Gen.Curs
