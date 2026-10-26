import Amcc.Gen.OhashInsCore
import Amcc.Gen.OhashReserve

/-!
# The open `Thash`: `InsertMaybe`'s call specifications

`insertMaybe_core` (`Amcc/Gen/OhashInsCore.lean`) with `Reserve` given by its
call specification (`reserve_spec`, `Amcc/Gen/OhashReserve.lean`):

* `insertMaybe_spec`: it traps only when the growth it needs is refused, and
  only when the slots were fewer than `2 (|rs| + 1)`; otherwise `true`
  exactly when no row of `rs` has `q`'s key, the memory then holding
  `q :: rs`, else still `rs`; with enough slots before, their count is
  unchanged.
* `insertMaybe_reserved`: with that many slots already (as after
  `Reserve(k)`, `k ≥ 1`, on the same set), it cannot trap and no allocation
  happens.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.OhashC

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.Rbtree (SepOn)

namespace Oh

variable (t : Oh)

/-- **`InsertMaybe(o, q)`**, `q` not in the set and ready. -/
theorem insertMaybe_spec (hv : t.Valid) {p : Program}
    (hlkI : lookupFun p (t.c.fn "InsertMaybe") = .ok (Ohash.insertMaybeDef t.c t.key))
    (hlkH : lookupFun p (t.c.fn "Hash") = .ok (Thash.hashDef t.c t.kt))
    (hlkR : lookupFun p (t.c.fn "Reserve") = .ok (Ohash.reserveDef t.c))
    (hlkA : lookupFun p (t.c.fn "AbsReserve") = .ok (Ohash.absReserveDef t.c)) (hz : t.SlotZero p)
    {m : Mem} {o : Path} {rs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (hfresh : m.Fresh)
    {q : Path} (hq : q ∉ rs) (hrdy : t.Ready m q) (hsq : SepOn o (q :: rs)) (hcap : rs.length + 3 < 2 ^ 29) (d : Nat) :
    (∃ kt nb', callAt p (d + 2) m (t.c.fn "InsertMaybe") (argsV t.c o ++ [.ptr q]) = .error (.trap kt) ∧
      m.al.grant m.ah ⟨.strct (Ohash.slotS t.c), some nb'⟩ = false ∧
      ∀ S0 : UInt32, rdP m o t.sN = some (.u32 S0) → S0.toNat < 2 * (rs.length + 1)) ∨
    ∃ m' w, callAt p (d + 2) m (t.c.fn "InsertMaybe") (argsV t.c o ++ [.ptr q]) = .ok (m', some (.bool w)) ∧
      (w = true ↔ ∀ r ∈ rs, t.keyN m r ≠ t.keyN m q) ∧
      (w = true → t.Rep m' o (q :: rs)) ∧ (w = false → t.Rep m' o rs) ∧
      PWrites (t.opW m o (fun x => x = q ∨ x ∈ rs)) m m' ∧
      (∀ b', rdP m' o t.sE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
      ∀ S0 : UInt32, rdP m o t.sN = some (.u32 S0) → 2 * (rs.length + 1) ≤ S0.toNat → rdP m' o t.sN = rdP m o t.sN :=
  t.insertMaybe_core hv hlkI hlkH hown hr hfresh hq hrdy hsq hcap d
    (fun _ hr1 hf1 => t.reserve_spec hv hlkR hlkA hz hown hr1 hf1 1 (by simp; omega) d)

/-- **A reserved `InsertMaybe` cannot trap**: under `insertMaybe_spec`'s
hypotheses, when the slots already number at least `2 (|rs| + 1)`, the call
returns, as `insertMaybe_spec` says, and the slot count is unchanged. -/
theorem insertMaybe_reserved (hv : t.Valid) {p : Program}
    (hlkI : lookupFun p (t.c.fn "InsertMaybe") = .ok (Ohash.insertMaybeDef t.c t.key))
    (hlkH : lookupFun p (t.c.fn "Hash") = .ok (Thash.hashDef t.c t.kt))
    (hlkR : lookupFun p (t.c.fn "Reserve") = .ok (Ohash.reserveDef t.c))
    (hlkA : lookupFun p (t.c.fn "AbsReserve") = .ok (Ohash.absReserveDef t.c)) (hz : t.SlotZero p)
    {m : Mem} {o : Path} {rs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (hfresh : m.Fresh)
    {q : Path} (hq : q ∉ rs) (hrdy : t.Ready m q) (hsq : SepOn o (q :: rs)) (hcap : rs.length + 3 < 2 ^ 29)
    {S : UInt32} (hsN : rdP m o t.sN = some (.u32 S)) (hroom : 2 * (rs.length + 1) ≤ S.toNat) (d : Nat) :
    ∃ m' w, callAt p (d + 2) m (t.c.fn "InsertMaybe") (argsV t.c o ++ [.ptr q]) = .ok (m', some (.bool w)) ∧
      (w = true ↔ ∀ r ∈ rs, t.keyN m r ≠ t.keyN m q) ∧
      (w = true → t.Rep m' o (q :: rs)) ∧ (w = false → t.Rep m' o rs) ∧
      PWrites (t.opW m o (fun x => x = q ∨ x ∈ rs)) m m' ∧ rdP m' o t.sN = rdP m o t.sN := by
  rcases t.insertMaybe_spec hv hlkI hlkH hlkR hlkA hz hown hr hfresh hq hrdy hsq hcap d with
    ⟨-, -, -, -, hfew⟩ | ⟨m', w, hc, h1, h2, h3, h4, -, h6⟩
  · exact absurd (hfew S hsN) (by omega)
  · exact ⟨m', w, hc, h1, h2, h3, h4, h6 S hsN hroom⟩

end Oh

end Amcc.Gen.OhashC
