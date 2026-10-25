import Amcc.Containers.HashIdx.Model

/-!
# `HashIdx`: growing the table, as a model

The insert of a growing index doubles the table when it is half full:
it allocates a table twice the size (every slot `NULL`), puts every row of
the old table into it by the insert's probe, and frees the old table
(`Amcc/Containers/HashIdx/Template.lean`, `growFn`). This file models the
rehash as the C runs it, one old slot per iteration (`rehashF`), and proves
that from a good table of `n` rows it builds a good table of the same rows
(`rehash_spec`): a new table holding the index, by the same hash.

* `loopN_none_mono`: a probe that found its slot within `n` steps finds the
  same slot with more steps; the C's probe in `put` uses the index's whole
  count as its bound, the model's insert the count so far.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Containers.Hash

open Amcc.Containers.Tree (Ctl loopN)

/-- A loop that returned (its final step gives nothing) returns the same
with more iterations. -/
theorem loopN_none_mono {σ ρ : Type} (body : σ → Option (Ctl σ ρ)) :
    ∀ (n n' : Nat) (s : σ) (r : ρ), loopN body (fun _ => none) n s = some r → n ≤ n' →
      loopN body (fun _ => none) n' s = some r
  | 0, _, _, _, h, _ => by cases h
  | n + 1, 0, _, _, _, hn => by omega
  | n + 1, n' + 1, s, r, h, hn => by
    simp only [loopN] at h ⊢
    cases hb : body s with
    | none => rw [hb] at h; cases h
    | some c =>
      rw [hb] at h
      cases c with
      | ret r' => exact h
      | next s' => exact loopN_none_mono body n n' s' r h (by omega)

variable {α : Type} [DecidableEq α]

/-- One iteration of the rehash: the old slot `i`, if a row, is put into the
new table by the probe from its home slot (at most `N + 1` steps). -/
def rehashBody (old : List (Option α)) (hv : α → Nat) (N : Nat) (s : Nat × List (Option α)) :
    Option (Ctl (Nat × List (Option α)) (List (Option α))) :=
  match old[s.1]? with
  | none => none
  | some none => some (.next (s.1 + 1, s.2))
  | some (some a) => (emptyF s.2 (hv a) N).map (fun p => .next (s.1 + 1, s.2.set p (some a)))

/-- The rehash: every slot of the old table, in order, into `T0`. -/
def rehashF (old : List (Option α)) (hv : α → Nat) (N : Nat) (T0 : List (Option α)) :
    Option (List (Option α)) :=
  loopN (rehashBody old hv N) (fun s => some s.2) old.length (0, T0)

theorem filterMap_take_succ {old : List (Option α)} {i : Nat} {v : Option α} (h : old[i]? = some v) :
    (old.take (i + 1)).filterMap id = (old.take i).filterMap id ++ v.toList := by
  rw [List.take_succ, h]
  cases v <;> simp

theorem nodup_filterMap_take {old : List (Option α)} (h : (old.filterMap id).Nodup) (i : Nat) :
    ((old.take i).filterMap id ++ (old.drop i).filterMap id).Nodup := by
  rw [← List.filterMap_append, List.take_append_drop]; exact h

/-- **The rehash keeps the index.** From a good table `old` of `n` rows into an
empty table of `S'` slots, `n < S'`, with probes of `N + 1` steps (`n ≤ N`),
the rehash returns a table of `S'` slots that is good for the same rows. -/
theorem rehash_spec {old : List (Option α)} {n : Nat} {hv : α → Nat} {idx : List α}
    (hok : HashOK old n hv idx) {S' N : Nat} (hS : n < S') (hN : n ≤ N) :
    ∃ T', rehashF old hv N (List.replicate S' none) = some T' ∧ T'.length = S' ∧ HashOK T' n hv idx := by
  have hnd : (old.filterMap id).Nodup := hok.perm.nodup_iff.mpr hok.nodup
  have hlen : (old.filterMap id).length = n := hok.rows
  -- after `i` slots, the new table is good for the rows of the first `i` slots
  have key : ∀ k i T, i + k = old.length → T.length = S' →
      HashOK T ((old.take i).filterMap id).length hv ((old.take i).filterMap id) →
      ∃ T', loopN (rehashBody old hv N) (fun s => some s.2) k (i, T) = some T' ∧ T'.length = S' ∧
        HashOK T' (old.filterMap id).length hv (old.filterMap id) := by
    intro k
    induction k with
    | zero =>
      intro i T hi hT hok'
      have : old.take i = old := List.take_of_length_le (by omega)
      rw [this] at hok'
      exact ⟨T, rfl, hT, hok'⟩
    | succ k ih =>
      intro i T hi hT hok'
      have hil : i < old.length := by omega
      obtain ⟨v, hv0⟩ : ∃ v, old[i]? = some v := ⟨old[i], List.getElem?_eq_getElem hil⟩
      simp only [loopN, rehashBody, hv0]
      cases v with
      | none =>
        simp only
        refine ih (i + 1) T (by omega) hT ?_
        rw [filterMap_take_succ hv0]; simpa using hok'
      | some a =>
        have hdis := nodup_filterMap_take hnd i
        have hai : old[i] = some a := by
          rw [List.getElem?_eq_getElem hil] at hv0; exact Option.some.inj hv0
        have ha_rest : a ∈ (old.drop i).filterMap id := by
          rw [List.drop_eq_getElem_cons hil]; simp [hai]
        have hanot : a ∉ (old.take i).filterMap id := fun h =>
          (List.nodup_append.mp hdis).2.2 a h a ha_rest rfl
        have hle : ((old.take i).filterMap id).length + 1 ≤ n := by
          have hsum : ((old.take i).filterMap id).length + ((old.drop i).filterMap id).length = n := by
            rw [← List.length_append, ← List.filterMap_append, List.take_append_drop, hlen]
          have : 0 < ((old.drop i).filterMap id).length := List.length_pos_of_mem ha_rest
          omega
        obtain ⟨p, hp, hpl, -, hok2⟩ := insert_spec hok' hanot (by rw [hT]; omega)
        simp only [emptyF] at hp
        have hp' := loopN_none_mono (emptyBody T) _ (N + 1) _ p hp (by omega)
        simp only [emptyF]
        rw [hp']
        simp only [Option.map_some]
        refine ih (i + 1) _ (by omega) (by rw [List.length_set, hT]) ?_
        rw [filterMap_take_succ hv0]; simpa using hok2
  obtain ⟨T', h1, h2, h3⟩ := key old.length 0 (List.replicate S' none) (by omega) (by simp)
    (by simpa using hashOK_empty (S := S') (by omega) hv)
  refine ⟨T', h1, h2, ?_⟩
  exact { len := by rw [h2]; omega, cnt := hok.cnt, perm := h3.perm.trans hok.perm,
          nodup := hok.nodup, pc := h3.pc }

end Amcc.Containers.Hash
