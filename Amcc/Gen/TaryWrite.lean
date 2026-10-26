import Amcc.Gen.TaryGrow

/-!
# `Tary`: what the representation reads, and writing a row through `Find`

A client reads and writes a `Tary` row through the pointer `Find`/`qFind`
returns (`atV B i`, element `i` of the block). This module says what such a
write does to the representation (`Amcc/Gen/TaryC.lean`):

* `rep_reads`: `RepB` reads only the owner's three fields and, in the block,
  the `mx` elements and their leaves (`repFp`) — any memory change under
  which those read the same keeps it, as `rep_reads` says for `Llist`.
* `RepB.row_frame`: a change that leaves the owner's fields and every other
  element as they were, and row `i`'s leaves readable, keeps the
  representation with row `i` replaced by what it now holds.
* `wrP_row`: the case a client writes — field `f` of row `i`, a leaf of the
  element (a scalar or pointer field), set through `Find`'s pointer: row `i`
  becomes `setLeaf es[i] f v`, every other row unchanged. It uses that the
  element's leaves are pairwise apart, the first half of `Tpool.ZOk`,
  decidable per schema.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.Tary

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen

variable (c : FieldCtx) (structs : List StructDef)

/-- What `RepB` reads: the owner's fields and, in block `B`, every element
below `mx` and its leaves. -/
def repFp (o : Path) (B : Option Nat) (mx : Nat) : Path → Prop := fun r =>
  r = fldPath o (nF c) ∨ r = fldPath o (mF c) ∨ r = fldPath o (eF c) ∨
  ∃ b, B = some b ∧ ∃ i < mx, (r = elemP b i ∨ ∃ w ∈ Tpool.Zw structs c.elem, r = pathApp (elemP b i) w.1)

/-- Row `r` with its leaf `f` set to `v`. -/
def setLeaf (r : Row) (f : Ident) (v : Value) : Row :=
  ((Tpool.Zw structs c.elem).zip r).map (fun x => if x.1.1 = [.fld f] then some v else x.2)

variable {c structs}

/-- **The representation reads only `repFp`.** -/
theorem rep_reads (o : Path) (B : Option Nat) (mx : Nat) (es : List Row) :
    PReads (repFp c structs o B mx) (fun m => RepB c structs m o B mx es) := by
  intro m m' hag hr
  have hel : ∀ b, B = some b → ∀ i < mx, readMem m' (elemP b i) = readMem m (elemP b i) ∧
      ∀ w ∈ Tpool.Zw structs c.elem, readMem m' (pathApp (elemP b i) w.1) = readMem m (pathApp (elemP b i) w.1) :=
    fun b hB i hi => ⟨hag _ (Or.inr (Or.inr (Or.inr ⟨b, hB, i, hi, Or.inl rfl⟩))),
      fun w hw => hag _ (Or.inr (Or.inr (Or.inr ⟨b, hB, i, hi, Or.inr ⟨w, hw, rfl⟩⟩)))⟩
  refine ⟨?_, ?_, ?_, hr.le, hr.bound, hr.none, fun b hB => ⟨fun i hi => ?_, (hr.arr b hB).2⟩, fun b hB i hi => ?_⟩
  · rw [show rdP m' o (nF c) = readMem m' (fldPath o (nF c)) from rfl, hag _ (Or.inl rfl)]; exact hr.n
  · rw [show rdP m' o (mF c) = readMem m' (fldPath o (mF c)) from rfl, hag _ (Or.inr (Or.inl rfl))]; exact hr.max
  · rw [show rdP m' o (eF c) = readMem m' (fldPath o (eF c)) from rfl, hag _ (Or.inr (Or.inr (Or.inl rfl)))]
    exact hr.elems
  · obtain ⟨h1, h2⟩ := (hr.arr b hB).1 i hi
    obtain ⟨e1, e2⟩ := hel b hB i hi
    exact ⟨by rw [e1]; exact h1, fun w hw => by rw [e2 w hw]; exact h2 w hw⟩
  · rw [← hr.rows b hB i hi]
    exact List.map_congr_left (fun w hw => (hel b hB i (by have := hr.le; omega)).2 w hw)

/-- **A change inside row `i`**: the owner's fields and the other elements
read as before, and row `i`'s element and leaves can still be read. Row `i`
is then what it now holds. -/
theorem RepB.row_frame {m m' : Mem} {o : Path} {b mx : Nat} {es : List Row}
    (hr : RepB c structs m o (some b) mx es) {i : Nat} (hi : i < es.length)
    (ho : ∀ f, f = nF c ∨ f = mF c ∨ f = eF c → rdP m' o f = rdP m o f)
    (hj : ∀ j < mx, j ≠ i → readMem m' (elemP b j) = readMem m (elemP b j) ∧
      ∀ w ∈ Tpool.Zw structs c.elem, readMem m' (pathApp (elemP b j) w.1) = readMem m (pathApp (elemP b j) w.1))
    (hrd : (readMem m' (elemP b i)).isSome ∧
      ∀ w ∈ Tpool.Zw structs c.elem, (readMem m' (pathApp (elemP b i) w.1)).isSome) :
    RepB c structs m' o (some b) mx (es.set i (leaves c structs m' (elemP b i))) := by
  have hle := hr.le
  refine ⟨?_, ?_, ?_, (by simp; omega), hr.bound, (fun h => by cases h), fun b' hB => ?_, fun b' hB j hj' => ?_⟩
  · rw [ho _ (Or.inl rfl), List.length_set]; exact hr.n
  · rw [ho _ (Or.inr (Or.inl rfl))]; exact hr.max
  · rw [ho _ (Or.inr (Or.inr rfl))]; exact hr.elems
  · cases hB
    refine ⟨fun j hj' => ?_, (hr.arr b rfl).2⟩
    by_cases hji : j = i
    · subst hji; exact hrd
    · obtain ⟨e1, e2⟩ := hj j hj' hji
      obtain ⟨h1, h2⟩ := (hr.arr b rfl).1 j hj'
      exact ⟨by rw [e1]; exact h1, fun w hw => by rw [e2 w hw]; exact h2 w hw⟩
  · cases hB
    simp only [List.length_set] at hj'
    by_cases hji : j = i
    · subst hji; simp
    · rw [List.getElem_set_ne (Ne.symm hji), ← hr.rows b rfl j hj']
      exact List.map_congr_left (fun w hw => (hj j (by omega) hji).2 w hw)

theorem pairwise_ne {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) :
    ∀ {l : List α}, l.Pairwise R → ∀ {a b : α}, a ∈ l → b ∈ l → a ≠ b → R a b
  | [], _, _, _, ha, _, _ => by simp at ha
  | x :: l, h, a, b, ha, hb, hne => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact absurd rfl hne
    · exact h.1 b hb'
    · exact hs _ _ (h.1 a ha')
    · exact pairwise_ne hs h.2 ha' hb' hne

theorem zip_map_self {α β γ : Type} (g : α → β) (h : α × β → γ) :
    ∀ l : List α, (l.zip (l.map g)).map h = l.map (fun w => h (w, g w))
  | [] => rfl
  | w :: l => by simp [zip_map_self g h l]

/-- **Writing leaf `f` of row `i`** through the pointer `Find(i)` returns:
the representation holds, row `i` with that leaf set to `v` and every other
row as it was. -/
theorem wrP_row {p : Program} (hzok : Tpool.ZOk c structs p) {m : Mem} {o : Path} {b mx : Nat} {es : List Row}
    (hr : RepB c structs m o (some b) mx es) {i : Nat} (hi : i < es.length)
    {f : Ident} (hf : ∃ e v0, ([.fld f], e, v0) ∈ Tpool.Zw structs c.elem) (v : Value) :
    RepB c structs (wrP m (elemP b i) f v) o (some b) mx (es.set i (setLeaf c structs es[i] f v)) := by
  have hz := hzok.1
  obtain ⟨e0, v0, hw0⟩ := hf
  have hle := hr.le
  have hix : i < mx := by omega
  have hroot : o.root ≠ .blk b := (hr.arr b rfl).2
  obtain ⟨-, hlv⟩ := (hr.arr b rfl).1 i hix
  have hfrd : (rdP m (elemP b i) f).isSome := hlv _ hw0
  -- every other leaf of the element is apart from `f`
  have hdisj : ∀ w ∈ Tpool.Zw structs c.elem, w.1 ≠ [.fld f] → Disj [.fld f] w.1 := fun w hw hne =>
    pairwise_ne (R := fun a b => Disj a.1 b.1) (fun _ _ h => h.symm) hz hw0 hw (fun e => hne (by rw [← e]))
  have hfp : fldPath (elemP b i) f = pathApp (elemP b i) ([] ++ [.fld f]) := rfl
  have hother : ∀ w ∈ Tpool.Zw structs c.elem, w.1 ≠ [.fld f] →
      readMem (wrP m (elemP b i) f v) (pathApp (elemP b i) w.1) = readMem m (pathApp (elemP b i) w.1) :=
    fun w hw hne => readMem_wrP_of (by rw [hfp]; exact overlaps_pathApp (fs := []) (hdisj w hw hne))
  have hleaf : ∀ w ∈ Tpool.Zw structs c.elem, readMem (wrP m (elemP b i) f v) (pathApp (elemP b i) w.1) =
      if w.1 = [.fld f] then some v else readMem m (pathApp (elemP b i) w.1) := fun w hw => by
    split
    · rename_i h
      rw [show pathApp (elemP b i) w.1 = fldPath (elemP b i) f by rw [h]; rfl]
      exact rdP_wrP_self hfrd v
    · rename_i h; exact hother w hw h
  have hrow : leaves c structs (wrP m (elemP b i) f v) (elemP b i) = setLeaf c structs es[i] f v := by
    rw [← hr.rows b rfl i hi]
    unfold leaves setLeaf
    rw [zip_map_self]
    exact List.map_congr_left (fun w hw => hleaf w hw)
  rw [← hrow]
  refine hr.row_frame hi (fun g _ => readMem_wrP_of ?_) (fun j _ hji => ⟨readMem_wrP_of ?_, fun w _ => readMem_wrP_of ?_⟩)
    ⟨?_, fun w hw => ?_⟩
  · simp [Path.overlaps, fldPath, elemP, Ne.symm hroot]
  · simp [Path.overlaps, fldPath, elemP, List.isPrefixOf, hji]
  · simp [Path.overlaps, fldPath, elemP, pathApp, List.isPrefixOf, hji, Ne.symm hji]
  · have h := (show (readMem (wrP m (elemP b i) f v) (fldPath (elemP b i) f)).isSome by
      show (rdP (wrP m (elemP b i) f v) (elemP b i) f).isSome; rw [rdP_wrP_self hfrd v]; rfl)
    exact readMem_prefix (s := [.idx i]) (t := [.fld f]) h
  · rw [hleaf w hw]; split
    · rfl
    · exact hlv w hw

end Amcc.Gen.Tary
