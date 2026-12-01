import Amcc.View.Ary
import Amcc.Gen.TaryGrow

/-!
# Reserving room in an array, or a refusal, on the database

`AbsReserveMaybe(n)` is `AbsReserve(n)` that answers instead of stopping
(`Tary.absReserveMaybe_spec`). On the database (`V.AbsF`, `V.Abs`):

* `false`: the allocator refused; **the database is the same** (`s`), and the
  array had room for fewer than `n` rows;
* `true`: the array's rows are the same, and its room is at least `n` and did
  not shrink.

With `ary_alloc_room` (an append into room neither traps nor allocates), this
is what a client needs to refuse an input instead of trapping: reserve first,
and append only after `true`.
-/

namespace Amcc.View

open CSubset Amcc.Logic Amcc.Gen Amcc.Exec
open Amcc.Gen.Tpool (rowP Zw)

variable {p : Program} {V : VSch p} {m : Mem} {s : State V.np V.ni} {F : Fin V.np → Obj → List Nat}

/-- **`AbsReserveMaybe(n)`, on the database**: `false` and the database unchanged (the array had
room for fewer than `n`), or `true` with the same rows and room for at least `n`. Never traps. -/
theorem ary_absReserveMaybe (hN : V.NamesOk) (hA : V.AbsF m s F) {c : FieldCtx} {w : Own V.np}
    (hcw : (c, w) ∈ V.tarys) {o : Obj} (ho : V.OwnerK s w o) (hown : OwnerAt c o.path)
    (hlk : lookupFun p (c.fn "AbsReserveMaybe") = .ok (Tary.absReserveMaybeDef c V.structs))
    (hz : Tpool.ZOk c V.structs p) (n : UInt32) (hn : n.toNat ≤ 2 ^ 29) (d : Nat) :
    (∃ m', callAt p d m (c.fn "AbsReserveMaybe") (argsV c o.path ++ [.u32 n]) = .ok (m', some (.bool false)) ∧
      s.amax c o < n.toNat ∧ V.AbsF m' s F) ∨
    ∃ m' B' mx', callAt p d m (c.fn "AbsReserveMaybe") (argsV c o.path ++ [.u32 n]) = .ok (m', some (.bool true)) ∧
      n.toNat ≤ mx' ∧ s.amax c o ≤ mx' ∧ V.AbsF m' (V.tupd s c o (s.ary c o) B' mx') F := by
  rcases Tary.absReserveMaybe_spec hlk hz hown (hA.ary c w hcw o ho) hA.fresh n hn d with
    ⟨nm, hc, -, hlt⟩ | ⟨m', B', mx', hc, hT', hnmx, hmx, hpw, hf', heq, hB'⟩
  · refine Or.inl ⟨_, hc, hlt, abs_nowrite hA ⟨Nat.le_refl _, fun r _ _ => Tpool.readMem_refuse _ r⟩
      (fun x hx => hA.fresh x hx)⟩
  refine Or.inr ⟨m', B', mx', hc, hnmx, hmx, ary_op hN hA hcw ho hT' hpw hf' hB' (fun b' hb' => ?_)⟩
  by_cases hle : n.toNat ≤ s.amax c o
  · obtain ⟨-, rfl, rfl⟩ := heq hle
    exact hA.apos c w hcw o b' ho hb'
  · omega

/-- **`AbsReserveMaybe(n)` lifted to `V.Abs`.** -/
theorem ary_absReserveMaybe_callAt (hN : V.NamesOk) (hA : V.Abs m s) {c : FieldCtx} {w : Own V.np}
    (hcw : (c, w) ∈ V.tarys) {o : Obj} (ho : V.OwnerK s w o) (hown : OwnerAt c o.path)
    (hlk : lookupFun p (c.fn "AbsReserveMaybe") = .ok (Tary.absReserveMaybeDef c V.structs))
    (hz : Tpool.ZOk c V.structs p) (n : UInt32) (hn : n.toNat ≤ 2 ^ 29) (d : Nat) :
    (∃ m', callAt p d m (c.fn "AbsReserveMaybe") (argsV c o.path ++ [.u32 n]) = .ok (m', some (.bool false)) ∧
      s.amax c o < n.toNat ∧ V.Abs m' s) ∨
    ∃ m' B' mx', callAt p d m (c.fn "AbsReserveMaybe") (argsV c o.path ++ [.u32 n]) = .ok (m', some (.bool true)) ∧
      n.toNat ≤ mx' ∧ s.amax c o ≤ mx' ∧ V.Abs m' (V.tupd s c o (s.ary c o) B' mx') := by
  obtain ⟨F, hAF⟩ := hA
  rcases ary_absReserveMaybe hN hAF hcw ho hown hlk hz n hn d with ⟨m', hc, hlt, h'⟩ | ⟨m', B', mx', hc, h1, h2, h'⟩
  · exact Or.inl ⟨m', hc, hlt, F, h'⟩
  · exact Or.inr ⟨m', B', mx', hc, h1, h2, F, h'⟩

end Amcc.View
