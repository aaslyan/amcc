import Amcc.Containers.IList.Model
import Amcc.Containers.IList.Template
import Amcc.Lens
import Amcc.Logic.Fresh

/-!
# `IList`: the template meets the model

The template's C, run by AMCC's evaluator, computes the model's statement
lists on memory: every assignment is one lens write. The state the lens
works on is `LView` (every row's links, the parent's head); a memory
**encodes** a view on a set of rows `S` (`Enc`) when the parent's head
fields and each row of `S`'s link fields hold the view's values, encoded
(`NULL` or a pointer to a block's root). Then:

* `insert_callAt`: from a memory encoding `s` on `S` (with `o` and the old
  tail in `S`), `<insert>(par, o)` returns, leaving a memory encoding
  `insertTailF s o` on `S`; it writes only the layout's fields of `o`, the
  parent and the old tail (`Lens.Writes`), and sets the back pointer and the
  sum when the layout has them;
* `remove_callAt`: the same for `<remove>(par, o)` and `removeF s o`, with
  `o`'s neighbours in `S`;
* `Rep L m pb qs`: memory `m` holds the list `qs` headed at block `pb` (some
  view is a `Chain` of `qs` and is encoded on `qs`). `rep_insert`,
  `rep_remove` carry it through the calls; `rep_reads` says what it reads,
  for `Lens.frame_disjoint`.

Every precondition is about the rows the C dereferences; nothing about the
rest of memory is assumed.
-/

set_option linter.unusedSimpArgs false

namespace Amcc.Containers.IList

open CSubset Amcc.Logic Amcc.Lens Amcc.Containers

/-! ## Encoding -/

/-- A handle as a C pointer: `NULL`, or a pointer to the block's root. -/
def encP : Option H → Value
  | none => .null
  | some b => .ptr ⟨.blk b, []⟩

@[simp] theorem encP_none : encP none = .null := rfl
@[simp] theorem encP_some (b : H) : encP (some b) = .ptr ⟨.blk b, []⟩ := rfl

theorem encP_inj {x y : Option H} (h : encP x = encP y) : x = y := by
  cases x <;> cases y <;> simp_all [encP]

/-- The state the lens works on: every row's links and the parent's head. -/
structure LView where
  elem : H → Link
  par  : Head

/-- The lens on `LView` (lawful by construction). -/
def vlens : ListLens LView where
  elem s p := s.elem p
  setElem s p k := { s with elem := upd s.elem p k }
  par s := s.par
  setPar s k := { s with par := k }
  elem_setElem s p k q := by by_cases h : q = p <;> simp [upd, h]
  par_setElem _ _ _ := rfl
  elem_setPar _ _ _ := rfl
  par_setPar _ _ := rfl

namespace Layout

variable (L : Layout)

/-- The list's own six fields. -/
def listFields : List Ident := [L.next, L.prev, L.inl, L.head, L.tail, L.n]

/-- Every field a list operation writes: its six, the back pointer, the sum
and the value. -/
def allFields : List Ident :=
  L.listFields ++ L.back.toList ++ (match L.agg with | some (s, v) => [s, v] | none => [])

/-- **A usable layout**: the fields it writes are distinct, and the parent's
parameter name is none of the template's own names. Decidable; a concrete
layout discharges it with `decide`. -/
def Valid : Prop :=
  L.allFields.Nodup ∧ L.parVar ∉ ["o", "_old", "_prev", "_next", "_l", "v"]

instance : Decidable L.Valid := by unfold Valid; exact inferInstance

/-- Row `q`'s link fields hold `k`. -/
def EncE (m : Mem) (q : H) (k : Link) : Prop :=
  rdB m q L.next = some (encP k.next) ∧ rdB m q L.prev = some (encP k.prev) ∧
    rdB m q L.inl = some (.bool k.inl)

/-- The parent's head fields hold `h`. -/
def EncH (m : Mem) (pb : H) (h : Head) : Prop :=
  rdB m pb L.head = some (encP h.head) ∧ rdB m pb L.tail = some (encP h.tail) ∧
    rdB m pb L.n = some (.u32 h.n)

/-- **Memory `m` encodes view `s` on rows `S`**, the parent at block `pb`. -/
def Enc (m : Mem) (pb : H) (s : LView) (S : H → Prop) : Prop :=
  L.EncH m pb s.par ∧ ∀ q, S q → L.EncE m q (s.elem q)

/-- **Memory `m` holds the list `qs` headed at block `pb`.** -/
def Rep (m : Mem) (pb : H) (qs : List H) : Prop :=
  ∃ s : LView, vlens.Chain s qs ∧ L.Enc m pb s (· ∈ qs)

end Layout

/-! ## Reading after a field write -/

/-- A field write is seen at its own (block, field) when the field was
there, and nowhere else. -/
theorem rdB_wrB (m : Mem) (b : Nat) (f : Ident) (w : Value) (q : Nat) (g : Ident) :
    rdB (wrB m b f w) q g =
      if q = b ∧ g = f ∧ (rdB m b f).isSome then some w else rdB m q g := by
  by_cases hg : g = f
  · subst hg
    by_cases hq : q = b
    · subst hq
      cases h : rdB m q g with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, and_false, if_false]
        unfold rdB at h
        unfold rdB wrB
        rw [Heap.get?_set_self]
        cases hb : m.hp.get? q with
        | none => rfl
        | some v =>
          rw [hb] at h
          simp only [Option.map_some, Option.getD_some, Option.bind_some] at h ⊢
          cases v with
          | strct fs =>
            simp only [getF, setF, Value.getStep] at h ⊢
            rw [Env.get?_set_self, h]; rfl
          | _ => exact h
      | some w0 => simp only [Option.isSome_some, and_self, if_true]; exact rdB_wrB_self h w
    · simp only [hq, false_and, if_false]; exact rdB_wrB_ne_blk m hq _ _ w
  · simp only [hg, false_and, and_false, if_false]; exact rdB_wrB_ne_fld m b q hg w

namespace Layout

variable {L : Layout}

/-- The distinctness facts the proofs use, from `Valid`. -/
structure Distinct (L : Layout) : Prop where
  np : L.next ≠ L.prev
  ni : L.next ≠ L.inl
  nh : L.next ≠ L.head
  nt : L.next ≠ L.tail
  nn : L.next ≠ L.n
  pi : L.prev ≠ L.inl
  ph : L.prev ≠ L.head
  pt : L.prev ≠ L.tail
  pn : L.prev ≠ L.n
  ih : L.inl ≠ L.head
  it : L.inl ≠ L.tail
  inn : L.inl ≠ L.n
  ht : L.head ≠ L.tail
  hn : L.head ≠ L.n
  tn : L.tail ≠ L.n
  /-- The back pointer is none of the list's fields. -/
  bk : ∀ b, L.back = some b → b ∉ L.listFields
  /-- The sum and the value are none of the list's fields, nor each other,
  nor the back pointer. -/
  ag : ∀ s v, L.agg = some (s, v) → s ∉ L.listFields ∧ v ∉ L.listFields ∧ s ≠ v ∧
    ∀ b, L.back = some b → b ≠ s ∧ b ≠ v
  /-- The parent's parameter is none of the template's own names. -/
  po : L.parVar ≠ "o"
  pold : L.parVar ≠ "_old"
  pprev : L.parVar ≠ "_prev"
  pnext : L.parVar ≠ "_next"

theorem Valid.distinct (hv : L.Valid) : L.Distinct := by
  obtain ⟨hnd, hpv⟩ := hv
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hpv
  obtain ⟨h1, h2, h3, h4, -, -⟩ := hpv
  unfold allFields listFields at hnd
  cases hb : L.back with
  | none =>
    cases ha : L.agg with
    | none =>
      simp only [hb, ha, Option.toList, List.append_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or] at hnd
      exact { np := by grind, ni := by grind, nh := by grind, nt := by grind, nn := by grind,
              pi := by grind, ph := by grind, pt := by grind, pn := by grind, ih := by grind,
              it := by grind, inn := by grind, ht := by grind, hn := by grind, tn := by grind,
              bk := by simp [hb], ag := by simp [ha], po := h1, pold := h2, pprev := h3, pnext := h4 }
    | some sv =>
      obtain ⟨as, av⟩ := sv
      simp only [hb, ha, Option.toList, List.nil_append, List.append_nil, List.cons_append,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      exact { np := by grind, ni := by grind, nh := by grind, nt := by grind, nn := by grind,
              pi := by grind, ph := by grind, pt := by grind, pn := by grind, ih := by grind,
              it := by grind, inn := by grind, ht := by grind, hn := by grind, tn := by grind,
              bk := by simp [hb],
              ag := by
                intro s v e
                rw [ha] at e
                simp only [Option.some.injEq, Prod.mk.injEq] at e
                obtain ⟨rfl, rfl⟩ := e
                simp only [listFields, List.mem_cons, List.not_mem_nil, or_false, not_or]
                grind,
              po := h1, pold := h2, pprev := h3, pnext := h4 }
  | some bb =>
    cases ha : L.agg with
    | none =>
      simp only [hb, ha, Option.toList, List.append_nil, List.cons_append, List.nil_append,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      exact { np := by grind, ni := by grind, nh := by grind, nt := by grind, nn := by grind,
              pi := by grind, ph := by grind, pt := by grind, pn := by grind, ih := by grind,
              it := by grind, inn := by grind, ht := by grind, hn := by grind, tn := by grind,
              bk := by
                intro b e
                rw [hb] at e
                simp only [Option.some.injEq] at e
                subst e
                simp only [listFields, List.mem_cons, List.not_mem_nil, or_false, not_or]
                grind,
              ag := by simp [ha], po := h1, pold := h2, pprev := h3, pnext := h4 }
    | some sv =>
      obtain ⟨as, av⟩ := sv
      simp only [hb, ha, Option.toList, List.cons_append, List.nil_append,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      exact { np := by grind, ni := by grind, nh := by grind, nt := by grind, nn := by grind,
              pi := by grind, ph := by grind, pt := by grind, pn := by grind, ih := by grind,
              it := by grind, inn := by grind, ht := by grind, hn := by grind, tn := by grind,
              bk := by
                intro b e
                rw [hb] at e
                simp only [Option.some.injEq] at e
                subst e
                simp only [listFields, List.mem_cons, List.not_mem_nil, or_false, not_or]
                grind,
              ag := by
                intro s v e
                rw [ha] at e
                simp only [Option.some.injEq, Prod.mk.injEq] at e
                obtain ⟨rfl, rfl⟩ := e
                simp only [listFields, List.mem_cons, List.not_mem_nil, or_false, not_or]
                grind,
              po := h1, pold := h2, pprev := h3, pnext := h4 }

end Layout

/-! ## One assignment, one lens write -/

namespace Layout

variable {L : Layout} {m : Mem} {pb : H} {s : LView} {S : H → Prop}

theorem Enc.mono (he : L.Enc m pb s S) {S' : H → Prop} (h : ∀ q, S' q → S q) : L.Enc m pb s S' :=
  ⟨he.1, fun q hq => he.2 q (h q hq)⟩

theorem Enc.isSome_next (he : L.Enc m pb s S) {b : H} (hb : S b) : (rdB m b L.next).isSome := by
  rw [(he.2 b hb).1]; rfl
theorem Enc.isSome_prev (he : L.Enc m pb s S) {b : H} (hb : S b) : (rdB m b L.prev).isSome := by
  rw [(he.2 b hb).2.1]; rfl
theorem Enc.isSome_inl (he : L.Enc m pb s S) {b : H} (hb : S b) : (rdB m b L.inl).isSome := by
  rw [(he.2 b hb).2.2]; rfl

/-- `b->next = x` is `wNext`. -/
theorem Enc.wNext (hd : L.Distinct) (he : L.Enc m pb s S) {b : H} (hb : S b) (x : Option H) :
    L.Enc (wrB m b L.next (encP x)) pb (vlens.wNext s b x) S := by
  have hsb := he.isSome_next hb
  refine ⟨?_, fun q hq => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := he.1
    refine ⟨?_, ?_, ?_⟩ <;> simp only [rdB_wrB, hd.nh.symm, hd.nt.symm, hd.nn.symm, false_and,
      and_false, if_false] <;> assumption
  · obtain ⟨h1, h2, h3⟩ := he.2 q hq
    simp only [vlens, ListLens.wNext, upd]
    by_cases e : q = b
    · subst e
      simp only [if_true]
      refine ⟨?_, ?_, ?_⟩ <;> simp only [rdB_wrB, hsb, hd.np.symm, hd.ni.symm, and_self, true_and,
        and_false, if_true, if_false] <;> assumption
    · simp only [e, if_false]
      refine ⟨?_, ?_, ?_⟩ <;> simp only [rdB_wrB, e, false_and, if_false] <;> assumption

/-- `b->prev = x` is `wPrev`. -/
theorem Enc.wPrev (hd : L.Distinct) (he : L.Enc m pb s S) {b : H} (hb : S b) (x : Option H) :
    L.Enc (wrB m b L.prev (encP x)) pb (vlens.wPrev s b x) S := by
  have hsb := he.isSome_prev hb
  refine ⟨?_, fun q hq => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := he.1
    refine ⟨?_, ?_, ?_⟩ <;> simp only [rdB_wrB, hd.ph.symm, hd.pt.symm, hd.pn.symm, false_and,
      and_false, if_false] <;> assumption
  · obtain ⟨h1, h2, h3⟩ := he.2 q hq
    simp only [vlens, ListLens.wPrev, upd]
    by_cases e : q = b
    · subst e
      simp only [if_true]
      refine ⟨?_, ?_, ?_⟩ <;> simp only [rdB_wrB, hsb, hd.np, hd.pi.symm, and_self, true_and,
        and_false, if_true, if_false] <;> assumption
    · simp only [e, if_false]
      refine ⟨?_, ?_, ?_⟩ <;> simp only [rdB_wrB, e, false_and, if_false] <;> assumption

/-- `b->inl = y` is `wIn`. -/
theorem Enc.wIn (hd : L.Distinct) (he : L.Enc m pb s S) {b : H} (hb : S b) (y : Bool) :
    L.Enc (wrB m b L.inl (.bool y)) pb (vlens.wIn s b y) S := by
  have hsb := he.isSome_inl hb
  refine ⟨?_, fun q hq => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := he.1
    refine ⟨?_, ?_, ?_⟩ <;> simp only [rdB_wrB, hd.ih.symm, hd.it.symm, hd.inn.symm, false_and,
      and_false, if_false] <;> assumption
  · obtain ⟨h1, h2, h3⟩ := he.2 q hq
    simp only [vlens, ListLens.wIn, upd]
    by_cases e : q = b
    · subst e
      simp only [if_true]
      refine ⟨?_, ?_, ?_⟩ <;> simp only [rdB_wrB, hsb, hd.ni, hd.pi, and_self, true_and,
        and_false, if_true, if_false] <;> assumption
    · simp only [e, if_false]
      refine ⟨?_, ?_, ?_⟩ <;> simp only [rdB_wrB, e, false_and, if_false] <;> assumption

/-- `par->head = x` is `wHead`. -/
theorem Enc.wHead (hd : L.Distinct) (he : L.Enc m pb s S) (x : Option H) :
    L.Enc (wrB m pb L.head (encP x)) pb (vlens.wHead s x) S := by
  obtain ⟨h1, h2, h3⟩ := he.1
  have hs : (rdB m pb L.head).isSome := by rw [h1]; rfl
  refine ⟨?_, fun q hq => ?_⟩
  · refine ⟨?_, ?_, ?_⟩ <;> simp only [vlens, ListLens.wHead, rdB_wrB, hs, hd.ht.symm, hd.hn.symm,
      and_self, true_and, false_and, and_false, if_true, if_false] <;> assumption
  · obtain ⟨k1, k2, k3⟩ := he.2 q hq
    refine ⟨?_, ?_, ?_⟩ <;> simp only [vlens, ListLens.wHead, rdB_wrB, hd.nh, hd.ph, hd.ih,
      false_and, and_false, if_false] <;> assumption

/-- `par->tail = x` is `wTail`. -/
theorem Enc.wTail (hd : L.Distinct) (he : L.Enc m pb s S) (x : Option H) :
    L.Enc (wrB m pb L.tail (encP x)) pb (vlens.wTail s x) S := by
  obtain ⟨h1, h2, h3⟩ := he.1
  have hs : (rdB m pb L.tail).isSome := by rw [h2]; rfl
  refine ⟨?_, fun q hq => ?_⟩
  · refine ⟨?_, ?_, ?_⟩ <;> simp only [vlens, ListLens.wTail, rdB_wrB, hs, hd.ht, hd.tn.symm,
      and_self, true_and, false_and, and_false, if_true, if_false] <;> assumption
  · obtain ⟨k1, k2, k3⟩ := he.2 q hq
    refine ⟨?_, ?_, ?_⟩ <;> simp only [vlens, ListLens.wTail, rdB_wrB, hd.nt, hd.pt, hd.it,
      false_and, and_false, if_false] <;> assumption

/-- `par->n = k` is `wN`. -/
theorem Enc.wN (hd : L.Distinct) (he : L.Enc m pb s S) (k : UInt32) :
    L.Enc (wrB m pb L.n (.u32 k)) pb (vlens.wN s k) S := by
  obtain ⟨h1, h2, h3⟩ := he.1
  have hs : (rdB m pb L.n).isSome := by rw [h3]; rfl
  refine ⟨?_, fun q hq => ?_⟩
  · refine ⟨?_, ?_, ?_⟩ <;> simp only [vlens, ListLens.wN, rdB_wrB, hs, hd.hn, hd.tn,
      and_self, true_and, false_and, and_false, if_true, if_false] <;> assumption
  · obtain ⟨k1, k2, k3⟩ := he.2 q hq
    refine ⟨?_, ?_, ?_⟩ <;> simp only [vlens, ListLens.wN, rdB_wrB, hd.nn, hd.pn, hd.inn,
      false_and, and_false, if_false] <;> assumption

/-- A write to a field none of the list's six keeps the encoding. -/
theorem Enc.wOther (he : L.Enc m pb s S) {f : Ident} (hf : f ∉ L.listFields) (b : H) (w : Value) :
    L.Enc (wrB m b f w) pb s S := by
  simp only [listFields, List.mem_cons, List.not_mem_nil, or_false, not_or] at hf
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hf
  obtain ⟨h1, h2, h3⟩ := he.1
  refine ⟨⟨?_, ?_, ?_⟩, fun q hq => ?_⟩
  · rw [rdB_wrB_ne_fld _ _ _ (Ne.symm f4)]; exact h1
  · rw [rdB_wrB_ne_fld _ _ _ (Ne.symm f5)]; exact h2
  · rw [rdB_wrB_ne_fld _ _ _ (Ne.symm f6)]; exact h3
  · obtain ⟨k1, k2, k3⟩ := he.2 q hq
    refine ⟨?_, ?_, ?_⟩
    · rw [rdB_wrB_ne_fld _ _ _ (Ne.symm f1)]; exact k1
    · rw [rdB_wrB_ne_fld _ _ _ (Ne.symm f2)]; exact k2
    · rw [rdB_wrB_ne_fld _ _ _ (Ne.symm f3)]; exact k3

end Layout

/-! ## Insert -/

namespace Layout

variable {L : Layout}

theorem mem_allFields_of_list {f : Ident} (h : f ∈ L.listFields) : f ∈ L.allFields := by
  unfold allFields; simp [h]

theorem next_mem : L.next ∈ L.listFields := by simp [listFields]
theorem prev_mem : L.prev ∈ L.listFields := by simp [listFields]
theorem inl_mem : L.inl ∈ L.listFields := by simp [listFields]
theorem head_mem : L.head ∈ L.listFields := by simp [listFields]
theorem tail_mem : L.tail ∈ L.listFields := by simp [listFields]
theorem n_mem : L.n ∈ L.listFields := by simp [listFields]

theorem back_mem {b : Ident} (h : L.back = some b) : b ∈ L.allFields := by
  unfold allFields; simp [h]

theorem agg_mem {sf vf : Ident} (h : L.agg = some (sf, vf)) : sf ∈ L.allFields ∧ vf ∈ L.allFields := by
  unfold allFields; simp [h]

/-- A write to one of the list's fields leaves every other field. -/
theorem rdB_wrB_notin {m : Mem} {f g : Ident} (hf : f ∉ L.listFields) (hg : g ∈ L.listFields)
    (b q : H) (w : Value) : rdB (wrB m b g w) q f = rdB m q f :=
  rdB_wrB_ne_fld _ _ _ (fun e => hf (by subst e; exact hg)) _

/-- The frame `<insert>` starts in. -/
theorem insert_frame (m : Mem) (pb o : H) :
    buildFrame m L.insertFn [encP (some pb), encP (some o)] =
      .ok [(L.parVar, encP (some pb)), ("o", encP (some o)), ("_old", .null)] := rfl

/-- **The insert's list statements.** From a memory encoding `s` on `S`
(`o` and the old tail in `S`), the seven statements of `listInsertTail` run
to a memory encoding `insertTailF s o` on `S`, writing only the list's
fields of `o`, the parent and the old tail; what follows runs from there. -/
theorem insert_base {p : Program} {c : Stmt → Store → Except Err (Store × Outcome)}
    (hd : L.Distinct) {m : Mem} {pb o : H} {s : LView} {S : H → Prop}
    (he : L.Enc m pb s S) (ho : S o) (ht : ∀ t, s.par.tail = some t → S t)
    {as : List Stmt} {P : Mem → Prop}
    (k : ∀ m6 : Mem, L.Enc m6 pb (vlens.insertTailF s o) S →
      Writes (Fp.fields (fun b => b = o ∨ b = pb ∨ s.par.tail = some b) (· ∈ L.allFields)) m m6 →
      (∀ q f, f ∉ L.listFields → rdB m6 q f = rdB m q f) →
      ∃ m' loc', execAt p c (Stmt.block as)
        (m6.toStore [(L.parVar, encP (some pb)), ("o", encP (some o)), ("_old", encP s.par.tail)])
          = .ok (m'.toStore loc', .normal) ∧ P m') :
    ∃ m' loc', execAt p c (Stmt.block (L.insertTailBody ++ as))
      (m.toStore [(L.parVar, encP (some pb)), ("o", encP (some o)), ("_old", .null)])
        = .ok (m'.toStore loc', .normal) ∧ P m' := by
  have hpar0 : Env.get? [(L.parVar, encP (some pb)), ("o", encP (some o)), ("_old", Value.null)]
      L.parVar = some (encP (some pb)) := by simp [Env.get?]
  have hold0 : Env.get? [(L.parVar, encP (some pb)), ("o", encP (some o)), ("_old", Value.null)]
      "_old" = some .null := by simp [Env.get?, hd.pold]
  have hset : Env.set [(L.parVar, encP (some pb)), ("o", encP (some o)), ("_old", Value.null)]
      "_old" (encP s.par.tail) =
      [(L.parVar, encP (some pb)), ("o", encP (some o)), ("_old", encP s.par.tail)] := by
    simp [Env.set, hd.pold]
  have hpar1 : Env.get? [(L.parVar, encP (some pb)), ("o", encP (some o)), ("_old", encP s.par.tail)]
      L.parVar = some (encP (some pb)) := by simp [Env.get?]
  have ho1 : Env.get? [(L.parVar, encP (some pb)), ("o", encP (some o)), ("_old", encP s.par.tail)]
      "o" = some (encP (some o)) := by simp [Env.get?, hd.po]
  have hold1 : Env.get? [(L.parVar, encP (some pb)), ("o", encP (some o)), ("_old", encP s.par.tail)]
      "_old" = some (encP s.par.tail) := by simp [Env.get?, hd.pold]
  unfold insertTailBody
  simp only [List.cons_append, List.nil_append]
  -- _old = par->tail;
  refine ex_step (x_set_var hold0 (ev_pf hpar0 he.1.2.1)) ?_
  rw [hset]
  -- o->next = NULL; o->prev = _old; o->inl = true;
  have e1 : L.Enc (wrB m o L.next .null) pb (vlens.wNext s o none) S := he.wNext hd ho none
  refine ex_step (x_set_pf ho1 (he.2 o ho).1 (ev_null _)) ?_
  have e2 := e1.wPrev hd ho s.par.tail
  refine ex_step (x_set_pf ho1 (e1.2 o ho).2.1 (ev_var hold1)) ?_
  have e3 := e2.wIn hd ho true
  refine ex_step (x_set_pf ho1 (e2.2 o ho).2.2 (ev_lit_bool true)) ?_
  have w3 : Writes (Fp.fields (fun b => b = o ∨ b = pb ∨ s.par.tail = some b) (· ∈ L.allFields)) m (wrB (wrB (wrB m o L.next .null) o L.prev (encP s.par.tail)) o L.inl (.bool true)) :=
    (((Writes.refl (Fp.fields (fun b => b = o ∨ b = pb ∨ s.par.tail = some b) (· ∈ L.allFields)) m).wrB ⟨Or.inl rfl, mem_allFields_of_list next_mem⟩ _).wrB
      ⟨Or.inl rfl, mem_allFields_of_list prev_mem⟩ _).wrB ⟨Or.inl rfl, mem_allFields_of_list inl_mem⟩ _
  have r3 : ∀ q f, f ∉ L.listFields →
      rdB (wrB (wrB (wrB m o L.next .null) o L.prev (encP s.par.tail)) o L.inl (.bool true)) q f = rdB m q f := by
    intro q f hf
    rw [rdB_wrB_notin hf inl_mem, rdB_wrB_notin hf prev_mem, rdB_wrB_notin hf next_mem]
  generalize hm3 : wrB (wrB (wrB m o L.next .null) o L.prev (encP s.par.tail)) o L.inl (.bool true) = m3
    at e3 w3 r3
  -- if (_old != NULL) { _old->next = o; } else { par->head = o; }
  cases ht' : s.par.tail with
  | none =>
    rw [ht'] at hold1 hpar1 ho1 w3 k
    refine ex_if_false (by simp only [ne, rd, nullE]; rw [ev_ne_null hold1]; rfl) ?_
    simp only [List.cons_append, List.nil_append]
    have e4 := e3.wHead hd (some o)
    refine ex_step (x_set_pf hpar1 e3.1.1 (ev_var ho1)) ?_
    have e5 := e4.wTail hd (some o)
    refine ex_step (x_set_pf hpar1 e4.1.2.1 (ev_var ho1)) ?_
    have e6 := e5.wN hd ((vlens.par (vlens.wTail (vlens.wHead (vlens.wIn (vlens.wPrev
      (vlens.wNext s o none) o s.par.tail) o true) (some o)) (some o))).n + 1)
    refine ex_step (x_set_pf hpar1 e5.1.2.2
      (ev_bin_ok (by decide) (by decide) (ev_pf hpar1 e5.1.2.2) (ev_lit_u32 1) rfl)) ?_
    refine k _ ?_ ?_ ?_
    · have : vlens.insertTailF s o = vlens.wN (vlens.wTail (vlens.wHead (vlens.wIn (vlens.wPrev
          (vlens.wNext s o none) o s.par.tail) o true) (some o)) (some o))
          ((vlens.par (vlens.wTail (vlens.wHead (vlens.wIn (vlens.wPrev
            (vlens.wNext s o none) o s.par.tail) o true) (some o)) (some o))).n + 1) := by
        simp only [ListLens.insertTailF, vlens, ht']
      rw [this]; exact e6
    · exact ((w3.wrB ⟨Or.inr (Or.inl rfl), mem_allFields_of_list head_mem⟩ _).wrB
        ⟨Or.inr (Or.inl rfl), mem_allFields_of_list tail_mem⟩ _).wrB
        ⟨Or.inr (Or.inl rfl), mem_allFields_of_list n_mem⟩ _
    · intro q f hf
      rw [rdB_wrB_notin hf n_mem, rdB_wrB_notin hf tail_mem, rdB_wrB_notin hf head_mem, r3 q f hf]
  | some t =>
    have htS := ht t ht'
    rw [ht'] at hold1 hpar1 ho1 w3 k
    refine ex_if_true (by simp only [ne, rd, nullE]; rw [ev_ne_null hold1]; rfl) ?_
    simp only [List.cons_append, List.nil_append]
    have e4 := e3.wNext hd htS (some o)
    refine ex_step (x_set_pf hold1 (e3.2 t htS).1 (ev_var ho1)) ?_
    have e5 := e4.wTail hd (some o)
    refine ex_step (x_set_pf hpar1 e4.1.2.1 (ev_var ho1)) ?_
    have e6 := e5.wN hd ((vlens.par (vlens.wTail (vlens.wNext (vlens.wIn (vlens.wPrev
      (vlens.wNext s o none) o s.par.tail) o true) t (some o)) (some o))).n + 1)
    refine ex_step (x_set_pf hpar1 e5.1.2.2
      (ev_bin_ok (by decide) (by decide) (ev_pf hpar1 e5.1.2.2) (ev_lit_u32 1) rfl)) ?_
    refine k _ ?_ ?_ ?_
    · have : vlens.insertTailF s o = vlens.wN (vlens.wTail (vlens.wNext (vlens.wIn (vlens.wPrev
          (vlens.wNext s o none) o s.par.tail) o true) t (some o)) (some o))
          ((vlens.par (vlens.wTail (vlens.wNext (vlens.wIn (vlens.wPrev
            (vlens.wNext s o none) o s.par.tail) o true) t (some o)) (some o))).n + 1) := by
        simp only [ListLens.insertTailF, vlens, ht']
      rw [this]; exact e6
    · exact ((w3.wrB ⟨Or.inr (Or.inr rfl), mem_allFields_of_list next_mem⟩ _).wrB
        ⟨Or.inr (Or.inl rfl), mem_allFields_of_list tail_mem⟩ _).wrB
        ⟨Or.inr (Or.inl rfl), mem_allFields_of_list n_mem⟩ _
    · intro q f hf
      rw [rdB_wrB_notin hf n_mem, rdB_wrB_notin hf tail_mem, rdB_wrB_notin hf next_mem, r3 q f hf]

/-- **`<insert>(par, o)`.** From a memory encoding `s` on `S`, with `o` and
the old tail in `S` (and, for a layout with them, `o`'s back pointer field
and the parent's sum and `o`'s value as words): the call returns, leaving a
memory that encodes `insertTailF s o` on `S`; it writes only the layout's
fields of `o`, the parent and the old tail; `o` points back at the parent;
the parent's sum gains `o`'s value. -/
theorem insert_callAt {p : Program} (hd : L.Distinct) (hlk : lookupFun p L.insertName = .ok L.insertFn)
    {m : Mem} {pb o : H} {s : LView} {S : H → Prop} (he : L.Enc m pb s S) (ho : S o)
    (ht : ∀ t, s.par.tail = some t → S t)
    (hback : ∀ b, L.back = some b → (rdB m o b).isSome)
    (hagg : ∀ sf vf, L.agg = some (sf, vf) →
      (∃ a, rdB m pb sf = some (.u64 a)) ∧ ∃ c, rdB m o vf = some (.u64 c))
    (d : Nat) :
    ∃ m', callAt p d m L.insertName [encP (some pb), encP (some o)] = .ok (m', none) ∧
      L.Enc m' pb (vlens.insertTailF s o) S ∧
      Writes (Fp.fields (fun b => b = o ∨ b = pb ∨ s.par.tail = some b) (· ∈ L.allFields)) m m' ∧
      (∀ b, L.back = some b → rdB m' o b = some (encP (some pb))) ∧
      (∀ sf vf a c, L.agg = some (sf, vf) → rdB m pb sf = some (.u64 a) → rdB m o vf = some (.u64 c) →
        rdB m' pb sf = some (.u64 (a + c)) ∧ rdB m' o vf = some (.u64 c)) := by
  refine callAt_of_exec (fd := L.insertFn) hlk (insert_frame m pb o) (fun c => ?_) d
  show ∃ m' loc', execAt p c (Stmt.block (L.insertTailBody ++ L.insertExtra)) _ = _ ∧ _
  refine insert_base hd he ho ht (fun m6 e6 w6 r6 => ?_)
  have hpar1 : Env.get? [(L.parVar, encP (some pb)), ("o", encP (some o)), ("_old", encP s.par.tail)]
      L.parVar = some (encP (some pb)) := by simp [Env.get?]
  have ho1 : Env.get? [(L.parVar, encP (some pb)), ("o", encP (some o)), ("_old", encP s.par.tail)]
      "o" = some (encP (some o)) := by simp [Env.get?, hd.po]
  cases hb : L.back with
  | none =>
    cases ha : L.agg with
    | none =>
      simp only [insertExtra, hb, ha, List.append_nil]
      exact ex_nil ⟨e6, w6, (fun _ e => by cases e), (fun _ _ _ _ e => by cases e)⟩
    | some sv =>
      obtain ⟨sf, vf⟩ := sv
      simp only [insertExtra, hb, ha, List.nil_append]
      obtain ⟨hs, hv, hsv, -⟩ := hd.ag sf vf ha
      obtain ⟨⟨a, hra⟩, ⟨c₀, hrc⟩⟩ := hagg sf vf ha
      have h6a : rdB m6 pb sf = some (.u64 a) := (r6 pb sf hs).trans hra
      have h6c : rdB m6 o vf = some (.u64 c₀) := (r6 o vf hv).trans hrc
      refine ex_step (x_set_pf hpar1 h6a (ev_bin_ok (by decide) (by decide) (ev_pf hpar1 h6a)
        (ev_pf ho1 h6c) rfl)) ?_
      refine ex_nil ⟨e6.wOther hs pb _, w6.wrB ⟨Or.inr (Or.inl rfl), (agg_mem ha).1⟩ _,
        (fun _ e => by cases e), fun sf' vf' a' c' e ha' hc' => ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
      rw [hra] at ha'; rw [hrc] at hc'
      cases ha'; cases hc'
      exact ⟨rdB_wrB_self h6a _, (rdB_wrB_ne_fld _ _ _ (Ne.symm hsv) _).trans h6c⟩
  | some bk =>
    have hbk := hd.bk bk hb
    obtain ⟨w0, hw0⟩ := Option.isSome_iff_exists.mp (hback bk hb)
    have h6b : rdB m6 o bk = some w0 := (r6 o bk hbk).trans hw0
    cases ha : L.agg with
    | none =>
      simp only [insertExtra, hb, ha, List.append_nil]
      refine ex_step (x_set_pf ho1 h6b (ev_var hpar1)) ?_
      exact ex_nil ⟨e6.wOther hbk o _, w6.wrB ⟨Or.inl rfl, back_mem hb⟩ _,
        (fun b' e => by cases e; exact rdB_wrB_self h6b _), (fun _ _ _ _ e => by cases e)⟩
    | some sv =>
      obtain ⟨sf, vf⟩ := sv
      simp only [insertExtra, hb, ha, List.singleton_append]
      obtain ⟨hs, hv, hsv, hbsv⟩ := hd.ag sf vf ha
      obtain ⟨hbs, hbv⟩ := hbsv bk hb
      obtain ⟨⟨a, hra⟩, ⟨c₀, hrc⟩⟩ := hagg sf vf ha
      refine ex_step (x_set_pf ho1 h6b (ev_var hpar1)) ?_
      have h7a : rdB (wrB m6 o bk (encP (some pb))) pb sf = some (.u64 a) :=
        (rdB_wrB_ne_fld _ _ _ (Ne.symm hbs) _).trans ((r6 pb sf hs).trans hra)
      have h7c : rdB (wrB m6 o bk (encP (some pb))) o vf = some (.u64 c₀) :=
        (rdB_wrB_ne_fld _ _ _ (Ne.symm hbv) _).trans ((r6 o vf hv).trans hrc)
      refine ex_step (x_set_pf hpar1 h7a (ev_bin_ok (by decide) (by decide) (ev_pf hpar1 h7a)
        (ev_pf ho1 h7c) rfl)) ?_
      refine ex_nil ⟨(e6.wOther hbk o _).wOther hs pb _,
        (w6.wrB ⟨Or.inl rfl, back_mem hb⟩ _).wrB ⟨Or.inr (Or.inl rfl), (agg_mem ha).1⟩ _,
        fun b' e => ?_, fun sf' vf' a' c' e ha' hc' => ?_⟩
      · cases e
        exact (rdB_wrB_ne_fld _ _ _ hbs _).trans (rdB_wrB_self h6b _)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
        rw [hra] at ha'; rw [hrc] at hc'
        cases ha'; cases hc'
        exact ⟨rdB_wrB_self h7a _, (rdB_wrB_ne_fld _ _ _ (Ne.symm hsv) _).trans h7c⟩

/-! ## Remove -/

/-- The frame `<remove>` starts in. -/
theorem remove_frame (m : Mem) (pb o : H) :
    buildFrame m L.removeFn [encP (some pb), encP (some o)] =
      .ok [(L.parVar, encP (some pb)), ("o", encP (some o)), ("_prev", .null), ("_next", .null)] := rfl

/-- The blocks a remove writes: `o`, the parent, `o`'s neighbours. -/
def remBlocks (s : LView) (pb o : H) (b : H) : Prop :=
  b = o ∨ b = pb ∨ (s.elem o).prev = some b ∨ (s.elem o).next = some b

/-- **The remove's list statements.** From a memory encoding `s` on `S`
(`o` and its neighbours in `S`), the statements of `listRemove` run to a
memory encoding `removeF s o` on `S`, writing only the list's fields of `o`,
the parent and `o`'s neighbours; what follows runs from there. -/
theorem remove_base {p : Program} {c : Stmt → Store → Except Err (Store × Outcome)}
    (hd : L.Distinct) {m : Mem} {pb o : H} {s : LView} {S : H → Prop}
    (he : L.Enc m pb s S) (ho : S o)
    (hp : ∀ q, (s.elem o).prev = some q → S q) (hn : ∀ q, (s.elem o).next = some q → S q)
    {as : List Stmt} {P : Mem → Prop}
    (k : ∀ m6 : Mem, L.Enc m6 pb (vlens.removeF s o) S →
      Writes (Fp.fields (remBlocks s pb o) (· ∈ L.allFields)) m m6 →
      (∀ q f, f ∉ L.listFields → rdB m6 q f = rdB m q f) →
      ∃ m' loc', execAt p c (Stmt.block as)
        (m6.toStore [(L.parVar, encP (some pb)), ("o", encP (some o)),
          ("_prev", encP (s.elem o).prev), ("_next", encP (s.elem o).next)])
          = .ok (m'.toStore loc', .normal) ∧ P m') :
    ∃ m' loc', execAt p c (Stmt.block (L.removeBody ++ as))
      (m.toStore [(L.parVar, encP (some pb)), ("o", encP (some o)), ("_prev", .null), ("_next", .null)])
        = .ok (m'.toStore loc', .normal) ∧ P m' := by
  obtain ⟨ho1', ho2', ho3'⟩ := he.2 o ho
  have hpar0 : Env.get? [(L.parVar, encP (some pb)), ("o", encP (some o)), ("_prev", Value.null),
      ("_next", Value.null)] "o" = some (encP (some o)) := by simp [Env.get?, hd.po]
  have hprev0 : Env.get? [(L.parVar, encP (some pb)), ("o", encP (some o)), ("_prev", Value.null),
      ("_next", Value.null)] "_prev" = some .null := by simp [Env.get?, hd.pprev]
  have hset1 : Env.set [(L.parVar, encP (some pb)), ("o", encP (some o)), ("_prev", Value.null),
      ("_next", Value.null)] "_prev" (encP (s.elem o).prev) =
      [(L.parVar, encP (some pb)), ("o", encP (some o)), ("_prev", encP (s.elem o).prev),
        ("_next", Value.null)] := by simp [Env.set, hd.pprev]
  have ho1 : Env.get? [(L.parVar, encP (some pb)), ("o", encP (some o)), ("_prev", encP (s.elem o).prev),
      ("_next", Value.null)] "o" = some (encP (some o)) := by simp [Env.get?, hd.po]
  have hnext1 : Env.get? [(L.parVar, encP (some pb)), ("o", encP (some o)), ("_prev", encP (s.elem o).prev),
      ("_next", Value.null)] "_next" = some .null := by simp [Env.get?, hd.pnext]
  have hset2 : Env.set [(L.parVar, encP (some pb)), ("o", encP (some o)), ("_prev", encP (s.elem o).prev),
      ("_next", Value.null)] "_next" (encP (s.elem o).next) =
      [(L.parVar, encP (some pb)), ("o", encP (some o)), ("_prev", encP (s.elem o).prev),
        ("_next", encP (s.elem o).next)] := by simp [Env.set, hd.pnext]
  have hpar2 : Env.get? [(L.parVar, encP (some pb)), ("o", encP (some o)), ("_prev", encP (s.elem o).prev),
      ("_next", encP (s.elem o).next)] L.parVar = some (encP (some pb)) := by simp [Env.get?]
  have ho2 : Env.get? [(L.parVar, encP (some pb)), ("o", encP (some o)), ("_prev", encP (s.elem o).prev),
      ("_next", encP (s.elem o).next)] "o" = some (encP (some o)) := by simp [Env.get?, hd.po]
  have hprev2 : Env.get? [(L.parVar, encP (some pb)), ("o", encP (some o)), ("_prev", encP (s.elem o).prev),
      ("_next", encP (s.elem o).next)] "_prev" = some (encP (s.elem o).prev) := by
    simp [Env.get?, hd.pprev]
  have hnext2 : Env.get? [(L.parVar, encP (some pb)), ("o", encP (some o)), ("_prev", encP (s.elem o).prev),
      ("_next", encP (s.elem o).next)] "_next" = some (encP (s.elem o).next) := by
    simp [Env.get?, hd.pnext]
  unfold removeBody
  simp only [List.cons_append, List.nil_append]
  -- _prev = o->prev; _next = o->next;
  refine ex_step (x_set_var hprev0 (ev_pf hpar0 ho2')) ?_
  rw [hset1]
  refine ex_step (x_set_var hnext1 (ev_pf ho1 ho1')) ?_
  rw [hset2]
  -- the predecessor's next, or the head
  have step3 : ∀ {as' : List Stmt} {Q : Mem → Prop},
      (∀ m3 : Mem, L.Enc m3 pb (match (s.elem o).prev with
          | some q => vlens.wNext s q (s.elem o).next
          | none => vlens.wHead s (s.elem o).next) S →
        Writes (Fp.fields (remBlocks s pb o) (· ∈ L.allFields)) m m3 →
        (∀ q f, f ∉ L.listFields → rdB m3 q f = rdB m q f) →
        ∃ m' loc', execAt p c (Stmt.block as') (m3.toStore [(L.parVar, encP (some pb)), ("o", encP (some o)),
          ("_prev", encP (s.elem o).prev), ("_next", encP (s.elem o).next)])
            = .ok (m'.toStore loc', .normal) ∧ Q m') →
      ∃ m' loc', execAt p c (Stmt.block (ifte (ne (rd (.var "_prev")) L.nullE)
          [set (pf "_prev" L.next) (rd (.var "_next"))] [set L.hd (rd (.var "_next"))] :: as'))
        (m.toStore [(L.parVar, encP (some pb)), ("o", encP (some o)),
          ("_prev", encP (s.elem o).prev), ("_next", encP (s.elem o).next)])
          = .ok (m'.toStore loc', .normal) ∧ Q m' := by
    intro as' Q kk
    cases hpv : (s.elem o).prev with
    | none =>
      rw [hpv] at hprev2 hpar2 ho2 hnext2 kk
      refine ex_if_false (by simp only [ne, rd, nullE]; rw [ev_ne_null hprev2]; rfl) ?_
      simp only [List.cons_append, List.nil_append]
      refine ex_step (x_set_pf hpar2 he.1.1 (ev_var hnext2)) ?_
      refine kk _ (by simpa [hpv] using he.wHead hd (s.elem o).next)
        ((Writes.refl (Fp.fields (remBlocks s pb o) (· ∈ L.allFields)) m).wrB
          ⟨Or.inr (Or.inl rfl), mem_allFields_of_list head_mem⟩ _)
        (fun q f hf => rdB_wrB_notin hf head_mem _ _ _)
    | some q =>
      have hq := hp q hpv
      rw [hpv] at hprev2 hpar2 ho2 hnext2 kk
      refine ex_if_true (by simp only [ne, rd, nullE]; rw [ev_ne_null hprev2]; rfl) ?_
      simp only [List.cons_append, List.nil_append]
      refine ex_step (x_set_pf hprev2 (he.2 q hq).1 (ev_var hnext2)) ?_
      refine kk _ (by simpa [hpv] using he.wNext hd hq (s.elem o).next)
        ((Writes.refl (Fp.fields (remBlocks s pb o) (· ∈ L.allFields)) m).wrB
          ⟨Or.inr (Or.inr (Or.inl hpv)), mem_allFields_of_list next_mem⟩ _)
        (fun q f hf => rdB_wrB_notin hf next_mem _ _ _)
  refine step3 (fun m3 e3 w3 r3 => ?_)
  -- the successor's prev, or the tail
  have step4 : ∀ {as' : List Stmt} {Q : Mem → Prop},
      (∀ m4 : Mem, L.Enc m4 pb (match (s.elem o).next with
          | some q => vlens.wPrev (match (s.elem o).prev with
              | some q => vlens.wNext s q (s.elem o).next
              | none => vlens.wHead s (s.elem o).next) q (s.elem o).prev
          | none => vlens.wTail (match (s.elem o).prev with
              | some q => vlens.wNext s q (s.elem o).next
              | none => vlens.wHead s (s.elem o).next) (s.elem o).prev) S →
        Writes (Fp.fields (remBlocks s pb o) (· ∈ L.allFields)) m m4 →
        (∀ q f, f ∉ L.listFields → rdB m4 q f = rdB m q f) →
        ∃ m' loc', execAt p c (Stmt.block as') (m4.toStore [(L.parVar, encP (some pb)), ("o", encP (some o)),
          ("_prev", encP (s.elem o).prev), ("_next", encP (s.elem o).next)])
            = .ok (m'.toStore loc', .normal) ∧ Q m') →
      ∃ m' loc', execAt p c (Stmt.block (ifte (ne (rd (.var "_next")) L.nullE)
          [set (pf "_next" L.prev) (rd (.var "_prev"))] [set L.tl (rd (.var "_prev"))] :: as'))
        (m3.toStore [(L.parVar, encP (some pb)), ("o", encP (some o)),
          ("_prev", encP (s.elem o).prev), ("_next", encP (s.elem o).next)])
          = .ok (m'.toStore loc', .normal) ∧ Q m' := by
    intro as' Q kk
    generalize hs3 : (match (s.elem o).prev with
      | some q => vlens.wNext s q (s.elem o).next
      | none => vlens.wHead s (s.elem o).next) = s3 at e3 kk
    cases hnv : (s.elem o).next with
    | none =>
      rw [hnv] at hprev2 hpar2 ho2 hnext2 kk
      refine ex_if_false (by simp only [ne, rd, nullE]; rw [ev_ne_null hnext2]; rfl) ?_
      simp only [List.cons_append, List.nil_append]
      refine ex_step (x_set_pf hpar2 e3.1.2.1 (ev_var hprev2)) ?_
      exact kk _ (e3.wTail hd (s.elem o).prev)
        (w3.wrB ⟨Or.inr (Or.inl rfl), mem_allFields_of_list tail_mem⟩ _)
        (fun q f hf => (rdB_wrB_notin hf tail_mem _ _ _).trans (r3 q f hf))
    | some q =>
      have hq := hn q hnv
      rw [hnv] at hprev2 hpar2 ho2 hnext2 kk
      refine ex_if_true (by simp only [ne, rd, nullE]; rw [ev_ne_null hnext2]; rfl) ?_
      simp only [List.cons_append, List.nil_append]
      refine ex_step (x_set_pf hnext2 (e3.2 q hq).2.1 (ev_var hprev2)) ?_
      exact kk _ (e3.wPrev hd hq (s.elem o).prev)
        (w3.wrB ⟨Or.inr (Or.inr (Or.inr hnv)), mem_allFields_of_list prev_mem⟩ _)
        (fun q f hf => (rdB_wrB_notin hf prev_mem _ _ _).trans (r3 q f hf))
  refine step4 (fun m4 e4 w4 r4 => ?_)
  -- o->next = NULL; o->prev = NULL; o->inl = false;
  have e5 : L.Enc (wrB m4 o L.next .null) pb _ S := e4.wNext hd ho none
  refine ex_step (x_set_pf ho2 (e4.2 o ho).1 (ev_null _)) ?_
  have e6 : L.Enc (wrB (wrB m4 o L.next .null) o L.prev .null) pb _ S := e5.wPrev hd ho none
  refine ex_step (x_set_pf ho2 (e5.2 o ho).2.1 (ev_null _)) ?_
  have e7 := e6.wIn hd ho false
  refine ex_step (x_set_pf ho2 (e6.2 o ho).2.2 (ev_lit_bool false)) ?_
  -- cnt = cnt - 1;
  refine ex_step (x_set_pf hpar2 e7.1.2.2
    (ev_bin_ok (by decide) (by decide) (ev_pf hpar2 e7.1.2.2) (ev_lit_u32 1) rfl)) ?_
  refine k _ (e7.wN hd _) ?_ ?_
  · exact (((w4.wrB ⟨Or.inl rfl, mem_allFields_of_list next_mem⟩ _).wrB
      ⟨Or.inl rfl, mem_allFields_of_list prev_mem⟩ _).wrB ⟨Or.inl rfl, mem_allFields_of_list inl_mem⟩ _).wrB
      ⟨Or.inr (Or.inl rfl), mem_allFields_of_list n_mem⟩ _
  · intro q f hf
    rw [rdB_wrB_notin hf n_mem, rdB_wrB_notin hf inl_mem, rdB_wrB_notin hf prev_mem,
      rdB_wrB_notin hf next_mem, r4 q f hf]

/-- **`<remove>(par, o)`.** From a memory encoding `s` on `S`, with `o` and
its neighbours in `S` (and, for a layout with them, the parent's sum and
`o`'s value as words, and `o`'s back pointer field): the call returns,
leaving a memory that encodes `removeF s o` on `S`; it writes only the
layout's fields of `o`, the parent and `o`'s neighbours; the parent's sum
loses `o`'s value; `o`'s back pointer is `NULL`. -/
theorem remove_callAt {p : Program} (hd : L.Distinct) (hlk : lookupFun p L.removeName = .ok L.removeFn)
    {m : Mem} {pb o : H} {s : LView} {S : H → Prop} (he : L.Enc m pb s S) (ho : S o)
    (hp : ∀ q, (s.elem o).prev = some q → S q) (hn : ∀ q, (s.elem o).next = some q → S q)
    (hback : ∀ b, L.back = some b → (rdB m o b).isSome)
    (hagg : ∀ sf vf, L.agg = some (sf, vf) →
      (∃ a, rdB m pb sf = some (.u64 a)) ∧ ∃ c, rdB m o vf = some (.u64 c))
    (d : Nat) :
    ∃ m', callAt p d m L.removeName [encP (some pb), encP (some o)] = .ok (m', none) ∧
      L.Enc m' pb (vlens.removeF s o) S ∧
      Writes (Fp.fields (remBlocks s pb o) (· ∈ L.allFields)) m m' ∧
      (∀ b, L.back = some b → rdB m' o b = some .null) ∧
      (∀ sf vf a c, L.agg = some (sf, vf) → rdB m pb sf = some (.u64 a) → rdB m o vf = some (.u64 c) →
        rdB m' pb sf = some (.u64 (a - c)) ∧ rdB m' o vf = some (.u64 c)) := by
  refine callAt_of_exec (fd := L.removeFn) hlk (remove_frame m pb o) (fun c => ?_) d
  show ∃ m' loc', execAt p c (Stmt.block (L.removeBody ++ L.removeExtra)) _ = _ ∧ _
  refine remove_base hd he ho hp hn (fun m6 e6 w6 r6 => ?_)
  have hpar1 : Env.get? [(L.parVar, encP (some pb)), ("o", encP (some o)),
      ("_prev", encP (s.elem o).prev), ("_next", encP (s.elem o).next)]
      L.parVar = some (encP (some pb)) := by simp [Env.get?]
  have ho1 : Env.get? [(L.parVar, encP (some pb)), ("o", encP (some o)),
      ("_prev", encP (s.elem o).prev), ("_next", encP (s.elem o).next)]
      "o" = some (encP (some o)) := by simp [Env.get?, hd.po]
  cases hb : L.back with
  | none =>
    cases ha : L.agg with
    | none =>
      simp only [removeExtra, hb, ha, List.append_nil]
      exact ex_nil ⟨e6, w6, (fun _ e => by cases e), (fun _ _ _ _ e => by cases e)⟩
    | some sv =>
      obtain ⟨sf, vf⟩ := sv
      simp only [removeExtra, hb, ha, List.append_nil]
      obtain ⟨hs, hv, hsv, -⟩ := hd.ag sf vf ha
      obtain ⟨⟨a, hra⟩, ⟨c₀, hrc⟩⟩ := hagg sf vf ha
      have h6a : rdB m6 pb sf = some (.u64 a) := (r6 pb sf hs).trans hra
      have h6c : rdB m6 o vf = some (.u64 c₀) := (r6 o vf hv).trans hrc
      refine ex_step (x_set_pf hpar1 h6a (ev_bin_ok (by decide) (by decide) (ev_pf hpar1 h6a)
        (ev_pf ho1 h6c) rfl)) ?_
      refine ex_nil ⟨e6.wOther hs pb _, w6.wrB ⟨Or.inr (Or.inl rfl), (agg_mem ha).1⟩ _,
        (fun _ e => by cases e), fun sf' vf' a' c' e ha' hc' => ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
      rw [hra] at ha'; rw [hrc] at hc'
      cases ha'; cases hc'
      exact ⟨rdB_wrB_self h6a _, (rdB_wrB_ne_fld _ _ _ (Ne.symm hsv) _).trans h6c⟩
  | some bk =>
    have hbk := hd.bk bk hb
    obtain ⟨w0, hw0⟩ := Option.isSome_iff_exists.mp (hback bk hb)
    have h6b : rdB m6 o bk = some w0 := (r6 o bk hbk).trans hw0
    cases ha : L.agg with
    | none =>
      simp only [removeExtra, hb, ha, List.nil_append]
      refine ex_step (x_set_pf ho1 h6b (ev_null _)) ?_
      exact ex_nil ⟨e6.wOther hbk o _, w6.wrB ⟨Or.inl rfl, back_mem hb⟩ _,
        (fun b' e => by cases e; exact rdB_wrB_self h6b _), (fun _ _ _ _ e => by cases e)⟩
    | some sv =>
      obtain ⟨sf, vf⟩ := sv
      simp only [removeExtra, hb, ha, List.singleton_append]
      obtain ⟨hs, hv, hsv, hbsv⟩ := hd.ag sf vf ha
      obtain ⟨hbs, hbv⟩ := hbsv bk hb
      obtain ⟨⟨a, hra⟩, ⟨c₀, hrc⟩⟩ := hagg sf vf ha
      have h6a : rdB m6 pb sf = some (.u64 a) := (r6 pb sf hs).trans hra
      have h6c : rdB m6 o vf = some (.u64 c₀) := (r6 o vf hv).trans hrc
      refine ex_step (x_set_pf hpar1 h6a (ev_bin_ok (by decide) (by decide) (ev_pf hpar1 h6a)
        (ev_pf ho1 h6c) rfl)) ?_
      have h7b : rdB (wrB m6 pb sf (.u64 (a - c₀))) o bk = some w0 :=
        (rdB_wrB_ne_fld _ _ _ hbs _).trans h6b
      refine ex_step (x_set_pf ho1 h7b (ev_null _)) ?_
      refine ex_nil ⟨(e6.wOther hs pb _).wOther hbk o _,
        (w6.wrB ⟨Or.inr (Or.inl rfl), (agg_mem ha).1⟩ _).wrB ⟨Or.inl rfl, back_mem hb⟩ _,
        fun b' e => ?_, fun sf' vf' a' c' e ha' hc' => ?_⟩
      · cases e; exact rdB_wrB_self h7b _
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
        rw [hra] at ha'; rw [hrc] at hc'
        cases ha'; cases hc'
        exact ⟨(rdB_wrB_ne_fld _ _ _ (Ne.symm hbs) _).trans (rdB_wrB_self h6a _),
          (rdB_wrB_ne_fld _ _ _ (Ne.symm hbv) _).trans ((rdB_wrB_ne_fld _ _ _ (Ne.symm hsv) _).trans h6c)⟩

/-! ## Setting an element's value -/

/-- **`<setVal>(o, x)`** (a layout with a back pointer `b` and a sum
`sf` of the values `vf`). If `o` is listed (`o->inl`), its parent `l` (its
back pointer) has its sum changed by the difference; `o`'s value becomes
`x`. Nothing else is written. -/
theorem setVal_callAt {p : Program} (hd : L.Distinct) {b sf vf : Ident}
    (hb : L.back = some b) (ha : L.agg = some (sf, vf))
    (hlk : lookupFun p L.setValName = .ok (L.setValFn b sf vf))
    {m : Mem} {o : H} {i : Bool} {c₀ : UInt64} (x : UInt64)
    (hi : rdB m o L.inl = some (.bool i)) (hc : rdB m o vf = some (.u64 c₀))
    (hl : i = true → ∃ l a, rdB m o b = some (encP (some l)) ∧ rdB m l sf = some (.u64 a))
    (d : Nat) :
    ∃ m', callAt p d m L.setValName [encP (some o), .u64 x] = .ok (m', none) ∧
      rdB m' o vf = some (.u64 x) ∧
      (∀ l a, i = true → rdB m o b = some (encP (some l)) → rdB m l sf = some (.u64 a) →
        rdB m' l sf = some (.u64 (a - c₀ + x))) ∧
      Writes (Fp.fields (fun q => q = o ∨ (i = true ∧ rdB m o b = some (encP (some q))))
        (fun f => f = sf ∨ f = vf)) m m' := by
  obtain ⟨hs, hv, hsv, hbsv⟩ := hd.ag sf vf ha
  obtain ⟨hbs, hbv⟩ := hbsv b hb
  have hinl : L.inl ∈ L.listFields := inl_mem
  have hvi : vf ≠ L.inl := fun e => hv (e ▸ hinl)
  have hsi : sf ≠ L.inl := fun e => hs (e ▸ hinl)
  refine callAt_of_exec (fd := L.setValFn b sf vf) hlk rfl (fun c => ?_) d
  have ho0 : Env.get? [("o", encP (some o)), ("v", Value.u64 x), ("_l", Value.null)] "o" =
    some (encP (some o)) := rfl
  have hx0 : Env.get? [("o", encP (some o)), ("v", Value.u64 x), ("_l", Value.null)] "v" =
    some (.u64 x) := rfl
  show ∃ m' loc', execAt p c (Stmt.block [Stmt.when (rd (pf "o" L.inl)) (Stmt.block [
      set (.var "_l") (rd (pf "o" b)),
      set (pf "_l" sf) (.bin .add (.bin .sub (rd (pf "_l" sf)) (rd (pf "o" vf))) (rd (.var "v")))]),
      set (pf "o" vf) (rd (.var "v"))]) _ = _ ∧ _
  cases i with
  | false =>
    refine ex_when_false (ev_pf ho0 hi) ?_
    refine ex_step (x_set_pf ho0 hc (ev_var hx0)) ?_
    refine ex_nil ⟨rdB_wrB_self hc _, (fun _ _ e => by cases e), ?_⟩
    exact (Writes.refl (Fp.fields (fun q => q = o ∨ (false = true ∧ rdB m o b = some (encP (some q))))
      (fun f => f = sf ∨ f = vf)) m).wrB ⟨Or.inl rfl, Or.inr rfl⟩ _
  | true =>
    obtain ⟨l, a, hbl, hla⟩ := hl rfl
    refine ex_when_true (ev_pf ho0 hi) ?_
    simp only [List.cons_append, List.nil_append]
    refine ex_step (x_set_var (x := "_l") rfl (ev_pf ho0 hbl)) ?_
    have hl1 : Env.get? (Env.set [("o", encP (some o)), ("v", Value.u64 x), ("_l", Value.null)] "_l"
        (encP (some l))) "_l" = some (encP (some l)) := rfl
    have ho1 : Env.get? (Env.set [("o", encP (some o)), ("v", Value.u64 x), ("_l", Value.null)] "_l"
        (encP (some l))) "o" = some (encP (some o)) := rfl
    have hx1 : Env.get? (Env.set [("o", encP (some o)), ("v", Value.u64 x), ("_l", Value.null)] "_l"
        (encP (some l))) "v" = some (.u64 x) := rfl
    refine ex_step (x_set_pf hl1 hla (ev_bin_ok (by decide) (by decide)
      (ev_bin_ok (by decide) (by decide) (ev_pf hl1 hla) (ev_pf ho1 hc) rfl) (ev_var hx1) rfl)) ?_
    have hc1 : rdB (wrB m l sf (.u64 (a - c₀ + x))) o vf = some (.u64 c₀) :=
      (rdB_wrB_ne_fld _ _ _ (Ne.symm hsv) _).trans hc
    refine ex_step (x_set_pf ho1 hc1 (ev_var hx1)) ?_
    refine ex_nil ⟨rdB_wrB_self hc1 _, fun l' a' _ hbl' hla' => ?_, ?_⟩
    · rw [hbl] at hbl'
      cases encP_inj (Option.some.inj hbl')
      rw [hla] at hla'; cases hla'
      exact (rdB_wrB_ne_fld _ _ _ hsv _).trans (rdB_wrB_self hla _)
    · exact ((Writes.refl (Fp.fields (fun q => q = o ∨ (True ∧ rdB m o b = some (encP (some q))))
        (fun f => f = sf ∨ f = vf)) m).wrB ⟨Or.inr ⟨trivial, hbl⟩, Or.inl rfl⟩ _).wrB ⟨Or.inl rfl, Or.inr rfl⟩ _

/-! ## The list a memory holds -/

/-- What `Rep` reads: the list's six fields of the parent and of the rows on
the list. -/
def repFp (L : Layout) (pb : H) (qs : List H) : Fp :=
  Fp.fields (fun b => b = pb ∨ b ∈ qs) (· ∈ L.listFields)

/-- **`Rep` reads only its footprint**, so `Lens.frame_disjoint` carries it
over any operation whose writes are disjoint from it. -/
theorem rep_reads (pb : H) (qs : List H) : Reads (L.repFp pb qs) (fun m => L.Rep m pb qs) := by
  intro m m' hf _ ⟨s, hc, he⟩
  have hpb : ∀ f, f ∈ L.listFields → rdB m' pb f = rdB m pb f := fun f hf' => hf pb f ⟨Or.inl rfl, hf'⟩
  have hq : ∀ q ∈ qs, ∀ f, f ∈ L.listFields → rdB m' q f = rdB m q f :=
    fun q hq f hf' => hf q f ⟨Or.inr hq, hf'⟩
  obtain ⟨h1, h2, h3⟩ := he.1
  refine ⟨s, hc, ⟨?_, ?_, ?_⟩, fun q hq' => ?_⟩
  · rw [hpb _ head_mem]; exact h1
  · rw [hpb _ tail_mem]; exact h2
  · rw [hpb _ n_mem]; exact h3
  · obtain ⟨k1, k2, k3⟩ := he.2 q hq'
    refine ⟨?_, ?_, ?_⟩
    · rw [hq q hq' _ next_mem]; exact k1
    · rw [hq q hq' _ prev_mem]; exact k2
    · rw [hq q hq' _ inl_mem]; exact k3

variable {m : Mem} {pb : H} {qs : List H}

/-- The parent's `head` is the list's first element. -/
theorem Rep.head (h : L.Rep m pb qs) : rdB m pb L.head = some (encP qs.head?) := by
  obtain ⟨s, hc, he⟩ := h; rw [he.1.1]; exact congrArg (some ∘ encP) hc.head

/-- The parent's `tail` is the list's last element. -/
theorem Rep.tail (h : L.Rep m pb qs) : rdB m pb L.tail = some (encP qs.getLast?) := by
  obtain ⟨s, hc, he⟩ := h; rw [he.1.2.1]; exact congrArg (some ∘ encP) hc.tail

/-- The parent's count is the list's length (mod `2^32`). -/
theorem Rep.count (h : L.Rep m pb qs) : rdB m pb L.n = some (.u32 (UInt32.ofNat qs.length)) := by
  obtain ⟨s, hc, he⟩ := h; rw [he.1.2.2]; exact congrArg (some ∘ Value.u32) hc.count

/-- **Walk order**: a listed row's `next` is the element after it. -/
theorem Rep.next (h : L.Rep m pb qs) {q : H} (hq : q ∈ qs) :
    rdB m q L.next = some (encP (nextAfter qs q)) := by
  obtain ⟨s, hc, he⟩ := h; rw [(he.2 q hq).1]; exact congrArg (some ∘ encP) (hc.next_eq q hq)

/-- A listed row's flag is set. -/
theorem Rep.inl (h : L.Rep m pb qs) {q : H} (hq : q ∈ qs) : rdB m q L.inl = some (.bool true) := by
  obtain ⟨s, hc, he⟩ := h; rw [(he.2 q hq).2.2]; exact congrArg (some ∘ Value.bool) (hc.flag q hq)

/-- The list has no repeats. -/
theorem Rep.nodup (h : L.Rep m pb qs) : qs.Nodup := by
  obtain ⟨s, hc, -⟩ := h; exact hc.nodup

/-- In a fresh memory, the parent and the listed rows are below the counter
(what `Lens.frame_disjoint` asks of a reader). -/
theorem Rep.lt (h : L.Rep m pb qs) (hfr : m.Fresh) : pb < m.next ∧ ∀ q ∈ qs, q < m.next := by
  obtain ⟨s, -, he⟩ := h
  have hb : ∀ q f v, rdB m q f = some v → (m.hp.get? q).isSome := fun q f v hv => by
    unfold rdB at hv; cases e : m.hp.get? q <;> simp_all
  exact ⟨hfr.lt (hb _ _ _ he.1.1), fun q hq => hfr.lt (hb _ _ _ (he.2 q hq).1)⟩

/-- **Insert at the tail.** A memory holding `qs` at `pb`, a row `o` not on
it whose link fields hold some links: `<insert>(par, o)` returns, and the
memory holds `qs ++ [o]`; only the layout's fields of `o`, the parent and
the old tail are written. With a back pointer, `o` points at the parent;
with a sum, the parent's sum gains `o`'s value. -/
theorem rep_insert {p : Program} (hd : L.Distinct) (hlk : lookupFun p L.insertName = .ok L.insertFn)
    {o : H} (h : L.Rep m pb qs) (hno : o ∉ qs) (hk : ∃ k, L.EncE m o k)
    (hback : ∀ b, L.back = some b → (rdB m o b).isSome)
    (hagg : ∀ sf vf, L.agg = some (sf, vf) →
      (∃ a, rdB m pb sf = some (.u64 a)) ∧ ∃ c, rdB m o vf = some (.u64 c))
    (d : Nat) :
    ∃ m', callAt p d m L.insertName [encP (some pb), encP (some o)] = .ok (m', none) ∧
      L.Rep m' pb (qs ++ [o]) ∧
      Writes (Fp.fields (fun b => b = o ∨ b = pb ∨ qs.getLast? = some b) (· ∈ L.allFields)) m m' ∧
      (∀ b, L.back = some b → rdB m' o b = some (encP (some pb))) ∧
      (∀ sf vf a c, L.agg = some (sf, vf) → rdB m pb sf = some (.u64 a) → rdB m o vf = some (.u64 c) →
        rdB m' pb sf = some (.u64 (a + c)) ∧ rdB m' o vf = some (.u64 c)) := by
  obtain ⟨s, hc, he⟩ := h
  obtain ⟨k, hk⟩ := hk
  let s1 : LView := { s with elem := upd s.elem o k }
  have hc1 : vlens.Chain s1 qs := vlens.chain_congr hc (fun q hq => by
    show upd s.elem o k q = s.elem q
    exact upd_ne _ (fun e => hno (by rw [← e]; exact hq)) _) rfl
  have he1 : L.Enc m pb s1 (· ∈ qs ++ [o]) := by
    refine ⟨he.1, fun q hq => ?_⟩
    by_cases e : q = o
    · subst e; show L.EncE m q (upd s.elem q k q); rw [upd_same]; exact hk
    · show L.EncE m q (upd s.elem o k q)
      rw [upd_ne _ e]
      exact he.2 q (by simpa [e] using hq)
  obtain ⟨m', hcall, he', hw, hb', ha'⟩ := insert_callAt hd hlk he1 (by simp)
    (fun t ht => by
      have : qs.getLast? = some t := by rw [← hc.tail]; exact ht
      exact List.mem_append_left _ (List.mem_of_getLast? this)) hback hagg d
  have hle : Fp.Le (Fp.fields (fun b => b = o ∨ b = pb ∨ s1.par.tail = some b) (· ∈ L.allFields))
      (Fp.fields (fun b => b = o ∨ b = pb ∨ qs.getLast? = some b) (· ∈ L.allFields)) := by
    refine ⟨fun b f hbf => ⟨?_, hbf.2⟩, fun _ h => h⟩
    rcases hbf.1 with hb | hb | hb
    · exact Or.inl hb
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr (by rw [← hc.tail]; exact hb))
  exact ⟨m', hcall, ⟨_, vlens.chain_insertTailF hc1 hno, he'⟩, Writes.mono hle hw, hb', ha'⟩

/-- **Remove.** A memory holding `qs` at `pb`, `o` on it: `<remove>(par, o)`
returns, and the memory holds `qs.erase o`; `o`'s links are cleared and its
flag false; only the layout's fields of the parent and of rows on the list
are written. With a back pointer, `o`'s is `NULL`; with a sum, the parent's
sum loses `o`'s value. -/
theorem rep_remove {p : Program} (hd : L.Distinct) (hlk : lookupFun p L.removeName = .ok L.removeFn)
    {o : H} (h : L.Rep m pb qs) (hin : o ∈ qs)
    (hback : ∀ b, L.back = some b → (rdB m o b).isSome)
    (hagg : ∀ sf vf, L.agg = some (sf, vf) →
      (∃ a, rdB m pb sf = some (.u64 a)) ∧ ∃ c, rdB m o vf = some (.u64 c))
    (d : Nat) :
    ∃ m', callAt p d m L.removeName [encP (some pb), encP (some o)] = .ok (m', none) ∧
      L.Rep m' pb (qs.erase o) ∧
      L.EncE m' o ⟨none, none, false⟩ ∧
      Writes (Fp.fields (fun b => b = pb ∨ b ∈ qs) (· ∈ L.allFields)) m m' ∧
      (∀ b, L.back = some b → rdB m' o b = some .null) ∧
      (∀ sf vf a c, L.agg = some (sf, vf) → rdB m pb sf = some (.u64 a) → rdB m o vf = some (.u64 c) →
        rdB m' pb sf = some (.u64 (a - c)) ∧ rdB m' o vf = some (.u64 c)) := by
  obtain ⟨s, hc, he⟩ := h
  have hnb := fun q (e : (s.elem o).prev = some q ∨ (s.elem o).next = some q) =>
    hc.neighbours_mem (L := vlens) hin e
  obtain ⟨m', hcall, he', hw, hb', ha'⟩ := remove_callAt hd hlk he hin
    (fun q e => hnb q (Or.inl e)) (fun q e => hnb q (Or.inr e)) hback hagg d
  have hle : Fp.Le (Fp.fields (remBlocks s pb o) (· ∈ L.allFields))
      (Fp.fields (fun b => b = pb ∨ b ∈ qs) (· ∈ L.allFields)) := by
    refine ⟨fun b f hbf => ⟨?_, hbf.2⟩, fun _ h => h⟩
    rcases hbf.1 with hb | hb | hb | hb
    · exact Or.inr (by rw [hb]; exact hin)
    · exact Or.inl hb
    · exact Or.inr (hnb b (Or.inl hb))
    · exact Or.inr (hnb b (Or.inr hb))
  refine ⟨m', hcall, ⟨_, vlens.chain_removeF hc hin, he'.mono fun q hq => List.mem_of_mem_erase hq⟩,
    ?_, Writes.mono hle hw, hb', ha'⟩
  have := he'.2 o hin
  have hk : (vlens.removeF s o).elem o = ⟨none, none, false⟩ := by
    apply Link.ext
    · show (vlens.elem (vlens.removeF s o) o).next = none; rw [ListLens.removeF_next]; simp
    · show (vlens.elem (vlens.removeF s o) o).prev = none; rw [ListLens.removeF_prev]; simp
    · show (vlens.elem (vlens.removeF s o) o).inl = false; rw [ListLens.removeF_inl]; simp
  rw [hk] at this; exact this

end Layout

end Amcc.Containers.IList

