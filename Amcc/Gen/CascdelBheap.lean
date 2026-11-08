import Amcc.Gen.CascdelProof
import Amcc.Gen.BheapReheap

/-!
# `Cascdel` of a `Bheap`, proved (card `tier3-last`)

`Cascdel.bheapDef` is `llistDef`'s loop over the heap's `First`: `n` rounds of
the top, then `Delete` of it. As for the other indexes (`CascdelProof.lean`),
what `Delete` does to the database is a hypothesis on an invariant `I` of the
client's choosing: `I m rs` says (at least) that the heap holds the set `rs`,
and `Delete` of any of its rows returns with `I` of `rs.erase q`. Then
`Cascdel` returns with `I m' []`.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.Cascdel

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.BheapC

section bheap

variable {t : Bh} {del : Ident}

theorem bheapDef_body : (bheapDef t.c del).body = Stmt.block
    [set (lv "_k") (t.c.rpf "n"),
     .forN "_i" (.var "_k") (blk [callTo "_r" (t.c.fn "First") t.c.args, call del [rv "_r"]])] := rfl

/-- **`Cascdel()` of a `Bheap`**: given that `Delete` of a row of the heap
takes it out (`I m rs` to `I m' (rs.erase q)`), every row goes and the heap is
empty. -/
theorem bheap_after {p : Program}
    (hlk : lookupFun p (t.c.fn "Cascdel") = .ok (bheapDef t.c del))
    (hlkF : lookupFun p (t.c.fn "First") = .ok (Bheap.firstDef t.c))
    {o : Path} (hown : OwnerAt t.c o) {d : Nat}
    (I : Mem → List Path → Prop) (hI : ∀ m rs, I m rs → t.Rep m o rs)
    (hD : ∀ m rs q, I m rs → q ∈ rs → ∃ m', callAt p d m del [.ptr q] = .ok (m', none) ∧ I m' (rs.erase q))
    {m : Mem} {rs : List Path} (h0 : I m rs) :
    ∃ m', callAt p (d + 1) m (t.c.fn "Cascdel") (argsV t.c o) = .ok (m', none) ∧ I m' [] := by
  have hr := hI m rs h0
  have hfr := frame_fnPV (c := t.c) (m := m) hown (t.rep_glob hr hown) (op := "Cascdel") (ps := [])
    (r := none) (ls := [u32L "_k", u32L "_i", ptrL "_r" t.c.elem])
    (body := [set (lv "_k") (t.c.rpf "n"),
      .forN "_i" (.var "_k") (blk [callTo "_r" (t.c.fn "First") t.c.args, call del [rv "_r"]])])
    rfl (by
      intro ld hld
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := []) rfl
  rw [List.append_nil] at hfr
  generalize hloc : frameOfV t.c o [] [] [u32L "_k", u32L "_i", ptrL "_r" t.c.elem] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; bh_get hown
  have hk : (loc.get? "_k").isSome := by rw [← hloc]; bh_get hown
  have hr0 : (loc.get? "_r").isSome := by rw [← hloc]; bh_get hown
  obtain ⟨hs, mx, hnN, -, -, -, -, hperm, -, -, -, -, -, hlen⟩ := hr
  have hn : rdP m o (t.c.pfN "n") = some (.u32 (UInt32.ofNat rs.length)) := by
    rw [← hperm.length_eq]; exact hnN
  let n := rs.length
  have hnk : (UInt32.ofNat n).toNat = n := Bh.toNat_ofNat (by omega)
  let J : Nat → CSubset.Store → Prop := fun i σ => ∃ mi l xs, σ = mi.toStore l ∧
    l.get? "parent" = some (.ptr o) ∧ (l.get? "_r").isSome ∧ I mi xs ∧ xs.length = n - i
  have hk1 : (loc.set "_k" (.u32 (UInt32.ofNat n))).get? "_k" = some (.u32 (UInt32.ofNat n)) := by
    obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hk
    rw [Env.get?_set_self, hv0]; rfl
  refine callAt_none (P := fun m' => I m' []) hlk hfr bheapDef_body ?_
  refine s_var hk (ev_pq hpar hn) ?_
  refine ex_forN_inv (evalIndex_var hk1) J (fun i σ hi hJ => ?_) ?_ (fun σ' hJ => ?_)
  · obtain ⟨mi, l, xs, rfl, hpl, hrl, hIi, hxl⟩ := hJ
    rw [toStore_setLocal]
    have hpl' : (l.set "_i" (.u32 (UInt32.ofNat i))).get? "parent" = some (.ptr o) := by
      rw [Env.get?_set_ne _ (by decide)]; exact hpl
    have hrl' : ((l.set "_i" (.u32 (UInt32.ofNat i))).get? "_r").isSome := get?_set_isSome hrl
    rw [hnk] at hi
    have hne : xs ≠ [] := by intro e; rw [e] at hxl; simp at hxl; omega
    obtain ⟨q, hq, hF, -, -⟩ := t.first_top hlkF hown (hI _ _ hIi) hne d
    refine ex_call_to hrl' (Llist.args_own (fun _ => hpl')) hF ?_
    obtain ⟨m1, hc1, hI1⟩ := hD mi xs q hIi hq
    have hrq : ((l.set "_i" (.u32 (UInt32.ofNat i))).set "_r" (.ptr q)).get? "_r" = some (.ptr q) := by
      rw [Env.get?_set_self]
      obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hrl'; rw [hv0]; rfl
    refine ex_call (args1 (ev_var hrq)) hc1 (ex_nil ⟨rfl, m1, _, xs.erase q, rfl, ?_, ?_, hI1, ?_⟩)
    · rw [Env.get?_set_ne _ (by decide)]; exact hpl'
    · rw [hrq]; rfl
    · rw [List.length_erase_of_mem hq]; omega
  · exact ⟨m, _, rs, rfl, by rw [Env.get?_set_ne _ (by decide)]; exact hpar, get?_set_isSome hr0, h0, by simp [n]⟩
  · obtain ⟨mi, l, xs, rfl, -, -, hIi, hxl⟩ := hJ
    rw [hnk, Nat.sub_self, List.length_eq_zero_iff] at hxl
    subst hxl
    rw [toStore_setLocal]
    exact ex_nil ⟨rfl, hIi⟩

end bheap

end Amcc.Gen.Cascdel
