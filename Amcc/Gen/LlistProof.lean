import Amcc.Gen.Llist
import Amcc.Gen.LlistModel
import Amcc.Gen.Calls
import Amcc.Logic.Path
import Amcc.Logic.Ex

/-!
# `Llist`: the generated functions meet the model, for every field

The generated `Llist` functions (`Amcc/Gen/Llist.lean`), run by AMCC's
evaluator, compute the model's statement lists (`Amcc/Gen/LlistModel.lean`)
on memory, for every `FieldCtx`: the proofs need its six field names
distinct (`Valid`), which holds for every field (`valid`). Ported from `Containers/IList/Proof.lean` (the same algorithm,
proved there for one layout with the parent a heap block); what changed in
the port is that a row and the owner are **object paths**, so the owner may
be the root global, a row, or an element of an inline array inside either.

* `Enc c m o s S`: memory `m` encodes the view `s` on the rows `S`, owner at
  path `o` (the owner's `head`/`tail`/`n`, each row's `next`/`prev`/`in`).
  `SepOn o S`: the owner and the rows are pairwise the same object or do not
  overlap — what a field write needs to be invisible elsewhere.
* `Rep c m o qs`: memory `m` holds the list `qs` at owner `o`.
* the call specifications `insert_spec`, `remove_spec`, and the readers'
  (`first_spec`, `last_spec`, `next_spec`, `prev_spec`, `inQ_spec`, `n_spec`,
  `emptyQ_spec`, `removeFirst_spec`); each update also states its footprint
  (`PWrites`), and `rep_reads` what `Rep` reads, for the frame law.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Amcc.Gen.Llist

open CSubset Amcc.Logic Amcc.Containers Amcc.Gen

/-! ## Encoding -/

/-- A row as a C pointer: `NULL`, or a pointer to its object. -/
def encP : Option Path → Value
  | none => .null
  | some q => .ptr q

@[simp] theorem encP_none : encP none = .null := rfl
@[simp] theorem encP_some (q : Path) : encP (some q) = .ptr q := rfl

theorem encP_inj {x y : Option Path} (h : encP x = encP y) : x = y := by
  cases x <;> cases y <;> simp_all [encP]

/-- The state the lens works on: every row's links and the owner's head. -/
structure LView where
  elem : Path → Link Path
  par  : Head Path

/-- The lens on `LView` (lawful by construction). -/
def vlens : ListLens Path LView where
  elem s p := s.elem p
  setElem s p k := { s with elem := upd s.elem p k }
  par s := s.par
  setPar s k := { s with par := k }
  elem_setElem s p k q := by by_cases h : q = p <;> simp [upd, h]
  par_setElem _ _ _ := rfl
  elem_setPar _ _ _ := rfl
  par_setPar _ _ := rfl

variable (c : FieldCtx)

/-- The six field names: three on the row, three on the owner. -/
def names : List Ident := [nextF c, prevF c, inF c, c.pfN "head", c.pfN "tail", c.pfN "n"]

/-- **A usable field**: its six names are distinct. Decidable. -/
def Valid : Prop := (names c).Nodup

instance : Decidable (Valid c) := by unfold Valid; exact inferInstance

/-- Row `q`'s link fields hold `k`. -/
def EncE (m : Mem) (q : Path) (k : Link Path) : Prop :=
  rdP m q (nextF c) = some (encP k.next) ∧ rdP m q (prevF c) = some (encP k.prev) ∧
    rdP m q (inF c) = some (.bool k.inl)

/-- The owner's head fields hold `h`. -/
def EncH (m : Mem) (o : Path) (h : Head Path) : Prop :=
  rdP m o (c.pfN "head") = some (encP h.head) ∧ rdP m o (c.pfN "tail") = some (encP h.tail) ∧
    rdP m o (c.pfN "n") = some (.u32 h.n)

/-- **Memory `m` encodes view `s` on rows `S`**, owner at path `o`. -/
def Enc (m : Mem) (o : Path) (s : LView) (S : Path → Prop) : Prop :=
  EncH c m o s.par ∧ ∀ q, S q → EncE c m q (s.elem q)

/-- The owner and the rows `S`, pairwise the same object or disjoint. -/
def SepOn (o : Path) (S : Path → Prop) : Prop :=
  ∀ x y, (x = o ∨ S x) → (y = o ∨ S y) → Sep x y

/-- **Memory `m` holds the list `qs` at owner `o`.** -/
def Rep (m : Mem) (o : Path) (qs : List Path) : Prop :=
  ∃ s : LView, vlens.Chain s qs ∧ Enc c m o s (· ∈ qs) ∧ SepOn o (· ∈ qs)

/-- The distinctness facts the proofs use, from `Valid`. -/
structure Distinct : Prop where
  np : nextF c ≠ prevF c
  ni : nextF c ≠ inF c
  nh : nextF c ≠ c.pfN "head"
  nt : nextF c ≠ c.pfN "tail"
  nn : nextF c ≠ c.pfN "n"
  pi : prevF c ≠ inF c
  ph : prevF c ≠ c.pfN "head"
  pt : prevF c ≠ c.pfN "tail"
  pn : prevF c ≠ c.pfN "n"
  ih : inF c ≠ c.pfN "head"
  it : inF c ≠ c.pfN "tail"
  inn : inF c ≠ c.pfN "n"
  ht : c.pfN "head" ≠ c.pfN "tail"
  hn : c.pfN "head" ≠ c.pfN "n"
  tn : c.pfN "tail" ≠ c.pfN "n"

variable {c}

theorem Valid.distinct (hv : Valid c) : Distinct c := by
  unfold Valid names at hv
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hv
  exact { np := by grind, ni := by grind, nh := by grind, nt := by grind, nn := by grind,
          pi := by grind, ph := by grind, pt := by grind, pn := by grind, ih := by grind,
          it := by grind, inn := by grind, ht := by grind, hn := by grind, tn := by grind }

/-- Two names with different endings differ, whatever comes before. -/
theorem sfx_ne {a b u v : String} (h : ¬ u.toList <:+ v.toList) (h' : ¬ v.toList <:+ u.toList) :
    a ++ u ≠ b ++ v := by
  intro he
  have he := congrArg String.toList he
  simp only [String.toList_append] at he
  have hu : u.toList <:+ b.toList ++ v.toList := he ▸ List.suffix_append _ _
  have hv : v.toList <:+ b.toList ++ v.toList := List.suffix_append _ _
  rcases Nat.le_total u.toList.length v.toList.length with hl | hl
  · exact h (List.suffix_of_suffix_length_le hu hv hl)
  · exact h' (List.suffix_of_suffix_length_le hv hu hl)

theorem name_eq (a x : String) : s!"{a}_{x}" = a ++ ("_" ++ x) := by
  rw [String.append_assoc]; rfl

/-- **Every field is usable**: the endings `_next`, `_prev`, `_in`, `_head`,
`_tail`, `_n` never end one another, so the six names are distinct whatever
the owner and field are called. -/
theorem valid (c : FieldCtx) : Valid c := by
  unfold Valid names nextF prevF inF FieldCtx.xfN FieldCtx.pfN
  simp only [name_eq, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
  and_intros <;> first | exact List.nodup_nil | exact not_false | (refine sfx_ne ?_ ?_ <;> decide)

/-! ## One assignment, one lens write -/

variable {m : Mem} {o : Path} {s : LView} {S : Path → Prop}

theorem SepOn.mono (h : SepOn o S) {S' : Path → Prop} (hs : ∀ q, S' q → S q) : SepOn o S' :=
  fun x y hx hy => h x y (hx.imp_right (hs x)) (hy.imp_right (hs y))

theorem Enc.mono (he : Enc c m o s S) {S' : Path → Prop} (h : ∀ q, S' q → S q) : Enc c m o s S' :=
  ⟨he.1, fun q hq => he.2 q (h q hq)⟩

theorem Enc.isSome_next (he : Enc c m o s S) {b : Path} (hb : S b) : (rdP m b (nextF c)).isSome := by
  rw [(he.2 b hb).1]; rfl
theorem Enc.isSome_prev (he : Enc c m o s S) {b : Path} (hb : S b) : (rdP m b (prevF c)).isSome := by
  rw [(he.2 b hb).2.1]; rfl
theorem Enc.isSome_inl (he : Enc c m o s S) {b : Path} (hb : S b) : (rdP m b (inF c)).isSome := by
  rw [(he.2 b hb).2.2]; rfl

/-- A row write, seen by the owner and every row: one generic lemma for the
three row fields (`f`, a row field, differs from the owner's three). -/
theorem Enc.wRow (hsep : SepOn o S) (he : Enc c m o s S) {b : Path} (hb : S b) {f : Ident}
    (hfo : f ≠ c.pfN "head" ∧ f ≠ c.pfN "tail" ∧ f ≠ c.pfN "n") (w : Value) (k : Link Path)
    (hk : ∀ q, S q → q ≠ b → EncE c (wrP m b f w) q (s.elem q))
    (hkb : EncE c (wrP m b f w) b k) :
    Enc c (wrP m b f w) o (vlens.setElem s b k) S := by
  refine ⟨?_, fun q hq => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := he.1
    have hs := hsep b o (Or.inr hb) (Or.inl rfl)
    refine ⟨?_, ?_, ?_⟩ <;> simp only [vlens, rdP_wrP hs, Ne.symm hfo.1, Ne.symm hfo.2.1,
      Ne.symm hfo.2.2, false_and, and_false, if_false] <;> assumption
  · simp only [vlens, upd]
    by_cases e : q = b
    · subst e; simpa using hkb
    · simp only [e, if_false]; exact hk q hq e

/-- Writing row `b`'s field `f` leaves another row `q`'s fields alone. -/
theorem EncE.wOther (hsep : SepOn o S) {b q : Path} (hb : S b) (hq : S q) (hne : q ≠ b)
    {k : Link Path} (h : EncE c m q k) (f : Ident) (w : Value) : EncE c (wrP m b f w) q k := by
  have hs := hsep b q (Or.inr hb) (Or.inr hq)
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> simp only [rdP_wrP hs, Ne.symm hne, false_and, if_false] <;> assumption

/-- `b->next = x` is `wNext`. -/
theorem Enc.wNext (hd : Distinct c) (hsep : SepOn o S) (he : Enc c m o s S) {b : Path} (hb : S b)
    (x : Option Path) : Enc c (wrP m b (nextF c) (encP x)) o (vlens.wNext s b x) S := by
  have hsb := he.isSome_next hb
  refine he.wRow hsep hb ⟨hd.nh, hd.nt, hd.nn⟩ _ _
    (fun q hq e => (he.2 q hq).wOther hsep hb hq e _ _) ?_
  obtain ⟨h1, h2, h3⟩ := he.2 b hb
  refine ⟨?_, ?_, ?_⟩ <;> simp only [vlens, rdP_wrP (Sep.refl b), hsb, hd.np.symm, hd.ni.symm,
    and_self, true_and, and_false, if_true, if_false] <;> assumption

/-- `b->prev = x` is `wPrev`. -/
theorem Enc.wPrev (hd : Distinct c) (hsep : SepOn o S) (he : Enc c m o s S) {b : Path} (hb : S b)
    (x : Option Path) : Enc c (wrP m b (prevF c) (encP x)) o (vlens.wPrev s b x) S := by
  have hsb := he.isSome_prev hb
  refine he.wRow hsep hb ⟨hd.ph, hd.pt, hd.pn⟩ _ _
    (fun q hq e => (he.2 q hq).wOther hsep hb hq e _ _) ?_
  obtain ⟨h1, h2, h3⟩ := he.2 b hb
  refine ⟨?_, ?_, ?_⟩ <;> simp only [vlens, rdP_wrP (Sep.refl b), hsb, hd.np, hd.pi.symm,
    and_self, true_and, and_false, if_true, if_false] <;> assumption

/-- `b->in = y` is `wIn`. -/
theorem Enc.wIn (hd : Distinct c) (hsep : SepOn o S) (he : Enc c m o s S) {b : Path} (hb : S b)
    (y : Bool) : Enc c (wrP m b (inF c) (.bool y)) o (vlens.wIn s b y) S := by
  have hsb := he.isSome_inl hb
  refine he.wRow hsep hb ⟨hd.ih, hd.it, hd.inn⟩ _ _
    (fun q hq e => (he.2 q hq).wOther hsep hb hq e _ _) ?_
  obtain ⟨h1, h2, h3⟩ := he.2 b hb
  refine ⟨?_, ?_, ?_⟩ <;> simp only [vlens, rdP_wrP (Sep.refl b), hsb, hd.ni, hd.pi,
    and_self, true_and, and_false, if_true, if_false] <;> assumption

/-- An owner write: the owner's other two fields and every row's fields are
unchanged. -/
theorem Enc.wOwn (hsep : SepOn o S) (he : Enc c m o s S) {f : Ident}
    (hfr : f ≠ nextF c ∧ f ≠ prevF c ∧ f ≠ inF c) (w : Value) (h : Head Path)
    (hh : EncH c (wrP m o f w) o h) : Enc c (wrP m o f w) o (vlens.setPar s h) S := by
  refine ⟨hh, fun q hq => ?_⟩
  have hs := hsep o q (Or.inl rfl) (Or.inr hq)
  obtain ⟨k1, k2, k3⟩ := he.2 q hq
  refine ⟨?_, ?_, ?_⟩ <;> simp only [vlens, rdP_wrP hs, Ne.symm hfr.1, Ne.symm hfr.2.1,
    Ne.symm hfr.2.2, false_and, and_false, if_false] <;> assumption

/-- `parent->head = x` is `wHead`. -/
theorem Enc.wHead (hd : Distinct c) (hsep : SepOn o S) (he : Enc c m o s S) (x : Option Path) :
    Enc c (wrP m o (c.pfN "head") (encP x)) o (vlens.wHead s x) S := by
  obtain ⟨h1, h2, h3⟩ := he.1
  have hs : (rdP m o (c.pfN "head")).isSome := by rw [h1]; rfl
  refine he.wOwn hsep ⟨hd.nh.symm, hd.ph.symm, hd.ih.symm⟩ _ _ ?_
  refine ⟨?_, ?_, ?_⟩ <;> simp only [vlens, rdP_wrP (Sep.refl o), hs, hd.ht.symm, hd.hn.symm,
    and_self, true_and, false_and, and_false, if_true, if_false] <;> assumption

/-- `parent->tail = x` is `wTail`. -/
theorem Enc.wTail (hd : Distinct c) (hsep : SepOn o S) (he : Enc c m o s S) (x : Option Path) :
    Enc c (wrP m o (c.pfN "tail") (encP x)) o (vlens.wTail s x) S := by
  obtain ⟨h1, h2, h3⟩ := he.1
  have hs : (rdP m o (c.pfN "tail")).isSome := by rw [h2]; rfl
  refine he.wOwn hsep ⟨hd.nt.symm, hd.pt.symm, hd.it.symm⟩ _ _ ?_
  refine ⟨?_, ?_, ?_⟩ <;> simp only [vlens, rdP_wrP (Sep.refl o), hs, hd.ht, hd.tn.symm,
    and_self, true_and, false_and, and_false, if_true, if_false] <;> assumption

/-- `parent->n = k` is `wN`. -/
theorem Enc.wN (hd : Distinct c) (hsep : SepOn o S) (he : Enc c m o s S) (k : UInt32) :
    Enc c (wrP m o (c.pfN "n") (.u32 k)) o (vlens.wN s k) S := by
  obtain ⟨h1, h2, h3⟩ := he.1
  have hs : (rdP m o (c.pfN "n")).isSome := by rw [h3]; rfl
  refine he.wOwn hsep ⟨hd.nn.symm, hd.pn.symm, hd.inn.symm⟩ _ _ ?_
  refine ⟨?_, ?_, ?_⟩ <;> simp only [vlens, rdP_wrP (Sep.refl o), hs, hd.hn, hd.tn,
    and_self, true_and, false_and, and_false, if_true, if_false] <;> assumption

/-! ## Footprints -/

/-- The owner's three names and a row's three. -/
def ownerNames (c : FieldCtx) : List Ident := [c.pfN "head", c.pfN "tail", c.pfN "n"]
def rowNames (c : FieldCtx) : List Ident := [nextF c, prevF c, inF c]

/-- **What a list operation writes, or what the list reads**: the owner's three
fields, and the three link fields of the rows `rows`. -/
def fp (c : FieldCtx) (o : Path) (rows : Path → Prop) : Path → Prop := fun w =>
  (∃ f, f ∈ ownerNames c ∧ w = fldPath o f) ∨ (∃ x f, rows x ∧ f ∈ rowNames c ∧ w = fldPath x f)

theorem fp_own {o : Path} {rows : Path → Prop} {f : Ident} (hf : f ∈ ownerNames c) :
    fp c o rows (fldPath o f) := Or.inl ⟨f, hf, rfl⟩
theorem fp_row {o : Path} {rows : Path → Prop} {x : Path} (hx : rows x) {f : Ident} (hf : f ∈ rowNames c) :
    fp c o rows (fldPath x f) := Or.inr ⟨x, f, hx, hf, rfl⟩

theorem fp_mono {o : Path} {rows rows' : Path → Prop} (h : ∀ x, rows x → rows' x) :
    ∀ w, fp c o rows w → fp c o rows' w := by
  rintro w (h1 | ⟨x, f, hx, hf, rfl⟩)
  · exact Or.inl h1
  · exact Or.inr ⟨x, f, h x hx, hf, rfl⟩

/-! ## Insert -/

/-- **`Insert`'s frame**: `parent` names the owner — the root global under
the root, the argument otherwise — `row` the row, `_old` is `NULL`. -/
theorem insert_frame {m : Mem} {o q : Path} (hown : OwnerAt c o)
    (hg : ∀ g, c.glob = some g → ∃ v, Env.get? m.glb g = some v) :
    ∃ loc, buildFrame m (insertDef c) (argsV c o ++ [.ptr q]) = .ok loc ∧
      loc.get? "parent" = some (.ptr o) ∧ loc.get? "row" = some (.ptr q) ∧
      loc.get? "_old" = some .null := by
  unfold OwnerAt at hown
  unfold argsV
  cases hc : c.glob with
  | none =>
    refine ⟨[("parent", .ptr o), ("row", .ptr q), ("_old", .null)], ?_, rfl, rfl, rfl⟩
    simp [buildFrame, bindParams, insertDef, insertBody, FieldCtx.fnP, FieldCtx.params, FieldCtx.parentL,
      hc, stmtMentions, lvalMentions, exprMentions, blk, when, ifte, set, lv, rv, fx, rf, FieldCtx.rpf,
      FieldCtx.pf, Stmt.block, Stmt.when, ptrL, FieldCtx.enul, nul, evalExpr, List.foldlM, ptrT,
      bind, Except.bind, pure, Except.pure]
  | some g =>
    rw [hc] at hown
    subst hown
    obtain ⟨v, hv⟩ := hg g hc
    refine ⟨[("row", .ptr q), ("parent", .ptr ⟨.glob g, []⟩), ("_old", .null)], ?_, rfl, rfl, rfl⟩
    simp [buildFrame, bindParams, insertDef, insertBody, FieldCtx.fnP, FieldCtx.params, FieldCtx.parentL,
      hc, stmtMentions, lvalMentions, exprMentions, blk, when, ifte, set, lv, rv, fx, rf, FieldCtx.rpf,
      FieldCtx.pf, Stmt.block, Stmt.when, ptrL, FieldCtx.enul, nul, List.foldlM, ptrT,
      bind, Except.bind, pure, Except.pure, evalExpr, resolve, Mem.toStore, hv]

/-- The DSL's shorthands, unfolded to the C subset's syntax (`Stmt.block`
kept, so the block rules match). -/
macro "dsl_simp" : tactic => `(tactic| simp only [set, lv, rv, fx, rf, FieldCtx.rpf, FieldCtx.pf, notNull,
  isNull, nul, FieldCtx.enul, ifte, when, blk, bl, add, sub, u32l, call, callTo, ret, lnot, eq, ne])

/-- **`Insert`'s statements.** From a memory encoding `s` on `S` (the row `q`
and the old tail in `S`), with `parent` and `row` in the frame, the seven
statements run to a memory encoding `insertTailF s q`, writing only the
owner's three fields and the links of `q` and of the old tail. -/
theorem insert_stmts {p : Program} {cc : Stmt → Store → Except Err (Store × Outcome)}
    (hd : Distinct c) (hsep : SepOn o S) (he : Enc c m o s S) {q : Path} (hq : S q)
    (ht : ∀ t, s.par.tail = some t → S t) {loc : Env}
    (hpar : loc.get? "parent" = some (.ptr o)) (hrow : loc.get? "row" = some (.ptr q))
    {v0 : Value} (hold : loc.get? "_old" = some v0) :
    ∃ m' loc', execAt p cc (Stmt.block (insertBody c)) (m.toStore loc) = .ok (m'.toStore loc', .normal) ∧
      Enc c m' o (vlens.insertTailF s q) S ∧ PWrites (fp c o (fun x => x = q ∨ s.par.tail = some x)) m m' := by
  have hpar1 : (loc.set "_old" (encP s.par.tail)).get? "parent" = some (.ptr o) := by
    rw [Env.get?_set_ne _ (by decide)]; exact hpar
  have hrow1 : (loc.set "_old" (encP s.par.tail)).get? "row" = some (.ptr q) := by
    rw [Env.get?_set_ne _ (by decide)]; exact hrow
  have hold1 : (loc.set "_old" (encP s.par.tail)).get? "_old" = some (encP s.par.tail) := by
    rw [Env.get?_set_self, hold]; rfl
  unfold insertBody; dsl_simp
  -- _old = parent->tail;
  refine ex_step (x_set_var hold (ev_pq hpar he.1.2.1)) ?_
  -- row->next = NULL; row->prev = _old; row->in = true;
  have e1 : Enc c (wrP m q (nextF c) .null) o (vlens.wNext s q none) S := he.wNext hd hsep hq none
  refine ex_step (x_set_pq hrow1 (he.2 q hq).1 (ev_null _)) ?_
  have e2 := e1.wPrev hd hsep hq s.par.tail
  refine ex_step (x_set_pq hrow1 (e1.2 q hq).2.1 (ev_var hold1)) ?_
  have e3 := e2.wIn hd hsep hq true
  refine ex_step (x_set_pq hrow1 (e2.2 q hq).2.2 (ev_lit_bool true)) ?_
  have hW : ∀ f, f ∈ rowNames c → fp c o (fun x => x = q ∨ s.par.tail = some x) (fldPath q f) :=
    fun f hf => fp_row (Or.inl rfl) hf
  have w3 := (((PWrites.refl (fp c o (fun x => x = q ∨ s.par.tail = some x)) m).wrP
    (hW (nextF c) (by simp [rowNames])) .null).wrP (hW (prevF c) (by simp [rowNames]))
    (encP s.par.tail)).wrP (hW (inF c) (by simp [rowNames])) (.bool true)
  generalize hm3 : wrP (wrP (wrP m q (nextF c) .null) q (prevF c) (encP s.par.tail)) q (inF c)
    (.bool true) = m3 at e3 w3 ⊢
  have hO : ∀ f, f ∈ ownerNames c → fp c o (fun x => x = q ∨ s.par.tail = some x) (fldPath o f) :=
    fun f hf => fp_own hf
  -- if (_old != NULL) { _old->next = row; } else { parent->head = row; }
  cases ht' : s.par.tail with
  | none =>
    rw [ht'] at hold1 hpar1 hrow1 e3 w3 hO
    refine ex_if_false (by rw [ev_ne_null hold1]; rfl) ?_
    simp only [List.cons_append, List.nil_append]
    have e4 := e3.wHead hd hsep (some q)
    refine ex_step (x_set_pq hpar1 e3.1.1 (ev_var hrow1)) ?_
    have e5 := e4.wTail hd hsep (some q)
    refine ex_step (x_set_pq hpar1 e4.1.2.1 (ev_var hrow1)) ?_
    have e6 := e5.wN hd hsep ((vlens.par (vlens.wTail (vlens.wHead (vlens.wIn (vlens.wPrev
      (vlens.wNext s q none) q none) q true) (some q)) (some q))).n + 1)
    refine ex_step (x_set_pq hpar1 e5.1.2.2
      (ev_bin_ok (by decide) (by decide) (ev_pq hpar1 e5.1.2.2) (ev_lit_u32 _) rfl)) ?_
    refine ex_nil ⟨?_, ?_⟩
    · have : vlens.insertTailF s q = vlens.wN (vlens.wTail (vlens.wHead (vlens.wIn (vlens.wPrev
          (vlens.wNext s q none) q none) q true) (some q)) (some q))
          ((vlens.par (vlens.wTail (vlens.wHead (vlens.wIn (vlens.wPrev
            (vlens.wNext s q none) q none) q true) (some q)) (some q))).n + 1) := by
        simp only [ListLens.insertTailF, vlens, ht']
      rw [this]; exact e6
    · exact ((w3.wrP (hO (c.pfN "head") (by simp [ownerNames])) _).wrP
        (hO (c.pfN "tail") (by simp [ownerNames])) _).wrP (hO (c.pfN "n") (by simp [ownerNames])) _
  | some t =>
    have htS := ht t ht'
    rw [ht'] at hold1 hpar1 hrow1 e3 w3 hO
    refine ex_if_true (by rw [ev_ne_null hold1]; rfl) ?_
    simp only [List.cons_append, List.nil_append]
    have e4 := e3.wNext hd hsep htS (some q)
    refine ex_step (x_set_pq hold1 (e3.2 t htS).1 (ev_var hrow1)) ?_
    have e5 := e4.wTail hd hsep (some q)
    refine ex_step (x_set_pq hpar1 e4.1.2.1 (ev_var hrow1)) ?_
    have e6 := e5.wN hd hsep ((vlens.par (vlens.wTail (vlens.wNext (vlens.wIn (vlens.wPrev
      (vlens.wNext s q none) q (some t)) q true) t (some q)) (some q))).n + 1)
    refine ex_step (x_set_pq hpar1 e5.1.2.2
      (ev_bin_ok (by decide) (by decide) (ev_pq hpar1 e5.1.2.2) (ev_lit_u32 _) rfl)) ?_
    refine ex_nil ⟨?_, ?_⟩
    · have : vlens.insertTailF s q = vlens.wN (vlens.wTail (vlens.wNext (vlens.wIn (vlens.wPrev
          (vlens.wNext s q none) q (some t)) q true) t (some q)) (some q))
          ((vlens.par (vlens.wTail (vlens.wNext (vlens.wIn (vlens.wPrev
            (vlens.wNext s q none) q (some t)) q true) t (some q)) (some q))).n + 1) := by
        simp only [ListLens.insertTailF, vlens, ht']
      rw [this]; exact e6
    · exact ((w3.wrP (fp_row (f := nextF c) (Or.inr rfl) (by simp [rowNames])) _).wrP
        (hO (c.pfN "tail") (by simp [ownerNames])) _).wrP (hO (c.pfN "n") (by simp [ownerNames])) _

/-- The owner a field reads exists: under the root, the global is there. -/
theorem Enc.glob (he : Enc c m o s S) (hown : OwnerAt c o) :
    ∀ g, c.glob = some g → ∃ v, Env.get? m.glb g = some v := by
  intro g hg
  unfold OwnerAt at hown
  rw [hg] at hown
  subst hown
  exact glob_of_rdP he.1.1

theorem insertDef_body : (insertDef c).body = Stmt.when (lnot (rf "row" (inF c))) (Stmt.block (insertBody c)) := rfl

/-- **`Insert`, the call specification.** A memory encoding `s` on `S`, the
owner at `o`, the row `q` and the old tail in `S`, `q` not in the list (its
flag clear): the call returns, the memory encodes `insertTailF s q` — `q`
appended at the tail — and only the owner's three fields and the links of
`q` and of the old tail were written. -/
theorem insert_spec {p : Program} (hd : Distinct c) (hlk : lookupFun p (c.fn "Insert") = .ok (insertDef c))
    (hown : OwnerAt c o) (hsep : SepOn o S) (he : Enc c m o s S) {q : Path} (hq : S q)
    (hfl : (s.elem q).inl = false) (ht : ∀ t, s.par.tail = some t → S t) (d : Nat) :
    ∃ m', callAt p d m (c.fn "Insert") (argsV c o ++ [.ptr q]) = .ok (m', none) ∧
      Enc c m' o (vlens.insertTailF s q) S ∧
      PWrites (fp c o (fun x => x = q ∨ s.par.tail = some x)) m m' := by
  obtain ⟨loc, hfr, hpar, hrow, hold⟩ := insert_frame (q := q) hown (he.glob hown)
  refine callAt_of_exec hlk hfr (fun cc => ?_) d
  rw [insertDef_body]
  have hin : evalExpr (m.toStore loc) (lnot (rf "row" (inF c))) = .ok (.bool true) := by
    simp only [lnot, rf, fx]
    rw [ev_un (ev_pq hrow (he.2 q hq).2.2), hfl]; rfl
  rw [x_when_true hin]
  exact insert_stmts hd hsep he hq ht hpar hrow hold

/-- **`Insert` on a row already in**: nothing changes (`amc`'s guard). -/
theorem insert_in_spec {p : Program} (hlk : lookupFun p (c.fn "Insert") = .ok (insertDef c))
    (hown : OwnerAt c o) (he : Enc c m o s S) {q : Path} (hq : S q) (hfl : (s.elem q).inl = true)
    (d : Nat) : callAt p d m (c.fn "Insert") (argsV c o ++ [.ptr q]) = .ok (m, none) := by
  obtain ⟨loc, hfr, hpar, hrow, hold⟩ := insert_frame (q := q) hown (he.glob hown)
  obtain ⟨m', hc, rfl⟩ := callAt_of_exec (P := fun m' => m' = m) hlk hfr (fun cc => ⟨m, loc, by
    rw [insertDef_body]
    have hin : evalExpr (m.toStore loc) (lnot (rf "row" (inF c))) = .ok (.bool false) := by
      simp only [lnot, rf, fx]
      rw [ev_un (ev_pq hrow (he.2 q hq).2.2), hfl]; rfl
    rw [x_when_false hin], rfl⟩) d
  exact hc

/-! ## Remove -/

/-- The view after the predecessor's update. -/
def afterPrev (s : LView) (q : Path) : LView :=
  match (s.elem q).prev with
  | some x => vlens.wNext s x (s.elem q).next
  | none => vlens.wHead s (s.elem q).next

/-- The view after the successor's update too. -/
def afterNext (s : LView) (q : Path) : LView :=
  match (s.elem q).next with
  | some x => vlens.wPrev (afterPrev s q) x (s.elem q).prev
  | none => vlens.wTail (afterPrev s q) (s.elem q).prev

/-- The rows `Remove` writes: the row and its two neighbours. -/
def remRows (s : LView) (q : Path) : Path → Prop := fun x =>
  x = q ∨ (s.elem q).prev = some x ∨ (s.elem q).next = some x

/-- **`Remove`'s statements.** From a memory encoding `s` on `S`, the row `q`
and its neighbours in `S`: the eight statements run to a memory encoding
`removeF s q`, writing only the owner's three fields and the links of `q` and
of its neighbours. -/
theorem remove_stmts {p : Program} {cc : Stmt → Store → Except Err (Store × Outcome)}
    (hd : Distinct c) (hsep : SepOn o S) (he : Enc c m o s S) {q : Path} (hq : S q)
    (hp : ∀ x, (s.elem q).prev = some x → S x) (hn : ∀ x, (s.elem q).next = some x → S x) {loc : Env}
    (hpar : loc.get? "parent" = some (.ptr o)) (hrow : loc.get? "row" = some (.ptr q))
    {v1 v2 : Value} (hprev : loc.get? "_prev" = some v1) (hnext : loc.get? "_next" = some v2) :
    ∃ m' loc', execAt p cc (Stmt.block (removeBody c)) (m.toStore loc) = .ok (m'.toStore loc', .normal) ∧
      Enc c m' o (vlens.removeF s q) S ∧ PWrites (fp c o (remRows s q)) m m' := by
  obtain ⟨hq1, hq2, hq3⟩ := he.2 q hq
  let loc1 := loc.set "_prev" (encP (s.elem q).prev)
  let loc2 := loc1.set "_next" (encP (s.elem q).next)
  have hrow1 : loc1.get? "row" = some (.ptr q) := by
    simp only [loc1]; rw [Env.get?_set_ne _ (by decide)]; exact hrow
  have hnext1 : loc1.get? "_next" = some v2 := by
    simp only [loc1]; rw [Env.get?_set_ne _ (by decide)]; exact hnext
  have hpar2 : loc2.get? "parent" = some (.ptr o) := by
    simp only [loc2, loc1]; rw [Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide)]; exact hpar
  have hrow2 : loc2.get? "row" = some (.ptr q) := by
    simp only [loc2]; rw [Env.get?_set_ne _ (by decide)]; exact hrow1
  have hprev2 : loc2.get? "_prev" = some (encP (s.elem q).prev) := by
    simp only [loc2, loc1]; rw [Env.get?_set_ne _ (by decide), Env.get?_set_self, hprev]; rfl
  have hnext2 : loc2.get? "_next" = some (encP (s.elem q).next) := by
    simp only [loc2]; rw [Env.get?_set_self, hnext1]; rfl
  have hR : ∀ f, f ∈ rowNames c → fp c o (remRows s q) (fldPath q f) := fun f hf => fp_row (Or.inl rfl) hf
  have hO : ∀ f, f ∈ ownerNames c → fp c o (remRows s q) (fldPath o f) := fun f hf => fp_own hf
  unfold removeBody; dsl_simp
  -- _prev = row->prev; _next = row->next;
  refine ex_step (x_set_var hprev (ev_pq hrow hq2)) ?_
  refine ex_step (x_set_var hnext1 (ev_pq hrow1 hq1)) ?_
  show ∃ m' loc', execAt p cc _ (m.toStore loc2) = _ ∧ _
  -- the predecessor's next, or the head
  have step3 : ∃ m3, Enc c m3 o (afterPrev s q) S ∧ PWrites (fp c o (remRows s q)) m m3 ∧
      execAt p cc (Stmt.cond (.bin .ne (.rd (.var "_prev")) (.null (.strct c.elem)))
        (Stmt.block [.assign (fx "_prev" (nextF c)) (.rd (.var "_next"))])
        (Stmt.block [.assign (fx "parent" (c.pfN "head")) (.rd (.var "_next"))])) (m.toStore loc2)
        = .ok (m3.toStore loc2, .normal) := by
    unfold afterPrev
    cases hpv : (s.elem q).prev with
    | none =>
      rw [hpv] at hprev2
      refine ⟨_, he.wHead hd hsep (s.elem q).next,
        (PWrites.refl _ m).wrP (hO (c.pfN "head") (by simp [ownerNames])) _, ?_⟩
      rw [x_cond_false (by rw [ev_ne_null hprev2]; rfl)]
      exact x_set_pq hpar2 he.1.1 (ev_var hnext2)
    | some x =>
      have hx := hp x hpv
      rw [hpv] at hprev2
      refine ⟨_, he.wNext hd hsep hx (s.elem q).next,
        (PWrites.refl _ m).wrP (fp_row (f := nextF c) (Or.inr (Or.inl hpv)) (by simp [rowNames])) _, ?_⟩
      rw [x_cond_true (by rw [ev_ne_null hprev2]; rfl)]
      exact x_set_pq hprev2 (he.2 x hx).1 (ev_var hnext2)
  obtain ⟨m3, e3, w3, x3⟩ := step3
  refine ex_step x3 ?_
  -- the successor's prev, or the tail
  have step4 : ∃ m4, Enc c m4 o (afterNext s q) S ∧ PWrites (fp c o (remRows s q)) m m4 ∧
      execAt p cc (Stmt.cond (.bin .ne (.rd (.var "_next")) (.null (.strct c.elem)))
        (Stmt.block [.assign (fx "_next" (prevF c)) (.rd (.var "_prev"))])
        (Stmt.block [.assign (fx "parent" (c.pfN "tail")) (.rd (.var "_prev"))])) (m3.toStore loc2)
        = .ok (m4.toStore loc2, .normal) := by
    unfold afterNext
    cases hnx : (s.elem q).next with
    | none =>
      rw [hnx] at hnext2
      refine ⟨_, e3.wTail hd hsep (s.elem q).prev,
        w3.wrP (hO (c.pfN "tail") (by simp [ownerNames])) _, ?_⟩
      rw [x_cond_false (by rw [ev_ne_null hnext2]; rfl)]
      exact x_set_pq hpar2 e3.1.2.1 (ev_var hprev2)
    | some x =>
      have hx := hn x hnx
      rw [hnx] at hnext2
      refine ⟨_, e3.wPrev hd hsep hx (s.elem q).prev,
        w3.wrP (fp_row (f := prevF c) (Or.inr (Or.inr hnx)) (by simp [rowNames])) _, ?_⟩
      rw [x_cond_true (by rw [ev_ne_null hnext2]; rfl)]
      exact x_set_pq hnext2 (e3.2 x hx).2.1 (ev_var hprev2)
  obtain ⟨m4, e4, w4, x4⟩ := step4
  refine ex_step x4 ?_
  -- row->next = NULL; row->prev = NULL; row->in = false; parent->n = parent->n - 1;
  have e5 : Enc c (wrP m4 q (nextF c) .null) o (vlens.wNext (afterNext s q) q none) S :=
    e4.wNext hd hsep hq none
  refine ex_step (x_set_pq hrow2 (e4.2 q hq).1 (ev_null _)) ?_
  have e6 : Enc c (wrP (wrP m4 q (nextF c) .null) q (prevF c) .null) o
      (vlens.wPrev (vlens.wNext (afterNext s q) q none) q none) S := e5.wPrev hd hsep hq none
  refine ex_step (x_set_pq hrow2 (e5.2 q hq).2.1 (ev_null _)) ?_
  have e7 := e6.wIn hd hsep hq false
  refine ex_step (x_set_pq hrow2 (e6.2 q hq).2.2 (ev_lit_bool false)) ?_
  have e8 := e7.wN hd hsep ((vlens.par (vlens.wIn (vlens.wPrev (vlens.wNext (afterNext s q) q none) q none)
    q false)).n - 1)
  refine ex_step (x_set_pq hpar2 e7.1.2.2
    (ev_bin_ok (by decide) (by decide) (ev_pq hpar2 e7.1.2.2) (ev_lit_u32 _) rfl)) ?_
  refine ex_nil ⟨?_, ?_⟩
  · have : vlens.removeF s q = vlens.wN (vlens.wIn (vlens.wPrev (vlens.wNext (afterNext s q) q none) q none)
        q false) ((vlens.par (vlens.wIn (vlens.wPrev (vlens.wNext (afterNext s q) q none) q none)
          q false)).n - 1) := by
      have hv : vlens.elem s q = s.elem q := rfl
      simp only [ListLens.removeF, afterNext, afterPrev, hv]
      cases (s.elem q).prev <;> cases (s.elem q).next <;> rfl
    rw [this]; exact e8
  · exact (((w4.wrP (hR (nextF c) (by simp [rowNames])) _).wrP (hR (prevF c) (by simp [rowNames])) _).wrP
      (hR (inF c) (by simp [rowNames])) _).wrP (hO (c.pfN "n") (by simp [ownerNames])) _

theorem removeDef_body : (removeDef c).body = Stmt.when (rf "row" (inF c)) (Stmt.block (removeBody c)) := rfl

/-- `Remove`'s frame. -/
theorem remove_frame {m : Mem} {o q : Path} (hown : OwnerAt c o)
    (hg : ∀ g, c.glob = some g → ∃ v, Env.get? m.glb g = some v) :
    ∃ loc, buildFrame m (removeDef c) (argsV c o ++ [.ptr q]) = .ok loc ∧
      loc.get? "parent" = some (.ptr o) ∧ loc.get? "row" = some (.ptr q) ∧
      loc.get? "_prev" = some .null ∧ loc.get? "_next" = some .null := by
  refine ⟨_, frame_fnP hown hg (by rfl) (by simp [ptrL, nul]) (by rfl), ?_, ?_, ?_, ?_⟩ <;> frame_get hown

/-- **`Remove`, the call specification.** A memory encoding `s` on `S`, the row
`q` in the list (its flag set) with its neighbours in `S`: the call returns,
the memory encodes `removeF s q` — `q` unlinked, its links `NULL` and its flag
clear — and only the owner's three fields and the links of `q` and of its
neighbours were written. -/
theorem remove_spec {p : Program} (hd : Distinct c) (hlk : lookupFun p (c.fn "Remove") = .ok (removeDef c))
    (hown : OwnerAt c o) (hsep : SepOn o S) (he : Enc c m o s S) {q : Path} (hq : S q)
    (hfl : (s.elem q).inl = true)
    (hp : ∀ x, (s.elem q).prev = some x → S x) (hn : ∀ x, (s.elem q).next = some x → S x) (d : Nat) :
    ∃ m', callAt p d m (c.fn "Remove") (argsV c o ++ [.ptr q]) = .ok (m', none) ∧
      Enc c m' o (vlens.removeF s q) S ∧ PWrites (fp c o (remRows s q)) m m' := by
  obtain ⟨loc, hfr, hpar, hrow, hprev, hnext⟩ := remove_frame (q := q) hown (he.glob hown)
  refine callAt_of_exec hlk hfr (fun cc => ?_) d
  rw [removeDef_body]
  have hin : evalExpr (m.toStore loc) (rf "row" (inF c)) = .ok (.bool true) := by
    simp only [rf, fx]; rw [ev_pq hrow (he.2 q hq).2.2, hfl]
  rw [x_when_true hin]
  exact remove_stmts hd hsep he hq hp hn hpar hrow hprev hnext

/-- **`Remove` on a row not in the list**: nothing changes (`amc`'s guard). -/
theorem remove_out_spec {p : Program} (hlk : lookupFun p (c.fn "Remove") = .ok (removeDef c))
    (hown : OwnerAt c o) (he : Enc c m o s S) {q : Path} (hq : S q) (hfl : (s.elem q).inl = false)
    (d : Nat) : callAt p d m (c.fn "Remove") (argsV c o ++ [.ptr q]) = .ok (m, none) := by
  obtain ⟨loc, hfr, hpar, hrow, hprev, hnext⟩ := remove_frame (q := q) hown (he.glob hown)
  obtain ⟨m', hc, rfl⟩ := callAt_of_exec (P := fun m' => m' = m) hlk hfr (fun cc => ⟨m, loc, by
    rw [removeDef_body]
    have hin : evalExpr (m.toStore loc) (rf "row" (inF c)) = .ok (.bool false) := by
      simp only [rf, fx]; rw [ev_pq hrow (he.2 q hq).2.2, hfl]
    rw [x_when_false hin], rfl⟩) d
  exact hc

/-! ## The readers -/

/-- `First` returns the head. -/
theorem first_spec {p : Program} (hlk : lookupFun p (c.fn "First") = .ok (firstDef c))
    (hown : OwnerAt c o) (he : Enc c m o s S) (d : Nat) :
    callAt p d m (c.fn "First") (argsV c o) = .ok (m, some (encP s.par.head)) := by
  obtain ⟨loc, hfr, hpar⟩ := reader_frame (op := "First") (r := some c.eT)
    (body := [ret (c.rpf "head")]) hown (he.glob hown) rfl
  exact callAt_ret_read hlk hfr rfl (ev_pq hpar he.1.1) d

/-- `Last` returns the tail. -/
theorem last_spec {p : Program} (hlk : lookupFun p (c.fn "Last") = .ok (lastDef c))
    (hown : OwnerAt c o) (he : Enc c m o s S) (d : Nat) :
    callAt p d m (c.fn "Last") (argsV c o) = .ok (m, some (encP s.par.tail)) := by
  obtain ⟨loc, hfr, hpar⟩ := reader_frame (op := "Last") (r := some c.eT)
    (body := [ret (c.rpf "tail")]) hown (he.glob hown) rfl
  exact callAt_ret_read hlk hfr rfl (ev_pq hpar he.1.2.1) d

/-- `qLast` returns the tail. -/
theorem qLast_spec {p : Program} (hlk : lookupFun p (c.fn "qLast") = .ok (qLastDef c))
    (hown : OwnerAt c o) (he : Enc c m o s S) (d : Nat) :
    callAt p d m (c.fn "qLast") (argsV c o) = .ok (m, some (encP s.par.tail)) := by
  obtain ⟨loc, hfr, hpar⟩ := reader_frame (op := "qLast") (r := some c.eT)
    (body := [ret (c.rpf "tail")]) hown (he.glob hown) rfl
  exact callAt_ret_read hlk hfr rfl (ev_pq hpar he.1.2.1) d

/-- `N` returns the count. -/
theorem n_spec {p : Program} (hlk : lookupFun p (c.fn "N") = .ok (nDef c))
    (hown : OwnerAt c o) (he : Enc c m o s S) (d : Nat) :
    callAt p d m (c.fn "N") (argsV c o) = .ok (m, some (.u32 s.par.n)) := by
  obtain ⟨loc, hfr, hpar⟩ := reader_frame (op := "N") (r := some (.scalar .u32))
    (body := [ret (c.rpf "n")]) hown (he.glob hown) rfl
  exact callAt_ret_read hlk hfr rfl (ev_pq hpar he.1.2.2) d

/-- `EmptyQ` says whether the head is `NULL`. -/
theorem emptyQ_spec {p : Program} (hlk : lookupFun p (c.fn "EmptyQ") = .ok (emptyQDef c))
    (hown : OwnerAt c o) (he : Enc c m o s S) (d : Nat) :
    callAt p d m (c.fn "EmptyQ") (argsV c o) = .ok (m, some (.bool s.par.head.isNone)) := by
  obtain ⟨loc, hfr, hpar⟩ := reader_frame (op := "EmptyQ") (r := some (.scalar .bool))
    (body := [ret (eq (c.rpf "head") c.enul)]) hown (he.glob hown) rfl
  refine callAt_ret_read hlk hfr rfl ?_ d
  simp only [eq, FieldCtx.rpf, FieldCtx.pf, FieldCtx.enul, nul, fx]
  have h1 := he.1.1
  cases hh : s.par.head with
  | none => rw [hh] at h1; exact ev_bin_ok (by decide) (by decide) (ev_pq hpar h1) (ev_null _) rfl
  | some x => rw [hh] at h1; exact ev_bin_ok (by decide) (by decide) (ev_pq hpar h1) (ev_null _) rfl

/-- `Next` returns the row's next link. -/
theorem next_spec {p : Program} (hlk : lookupFun p (c.fn "Next") = .ok (nextDef c))
    {q : Path} {k : Link Path} (hk : EncE c m q k) (d : Nat) :
    callAt p d m (c.fn "Next") [.ptr q] = .ok (m, some (encP k.next)) :=
  callAt_ret_read hlk row_frame rfl (ev_pq (by rfl) hk.1) d

/-- `Prev` returns the row's previous link. -/
theorem prev_spec {p : Program} (hlk : lookupFun p (c.fn "Prev") = .ok (prevDef c))
    {q : Path} {k : Link Path} (hk : EncE c m q k) (d : Nat) :
    callAt p d m (c.fn "Prev") [.ptr q] = .ok (m, some (encP k.prev)) :=
  callAt_ret_read hlk row_frame rfl (ev_pq (by rfl) hk.2.1) d

/-- `InLlistQ` returns the row's flag. -/
theorem inQ_spec {p : Program} (hlk : lookupFun p (c.fn "InLlistQ") = .ok (inQDef c))
    {q : Path} {k : Link Path} (hk : EncE c m q k) (d : Nat) :
    callAt p d m (c.fn "InLlistQ") [.ptr q] = .ok (m, some (.bool k.inl)) :=
  callAt_ret_read hlk row_frame rfl (ev_pq (by rfl) hk.2.2) d

/-! ## The list: what a client cites -/

section rep

variable {qs : List Path}

theorem vlens_elem (s : LView) (q : Path) : vlens.elem s q = s.elem q := rfl
theorem vlens_par (s : LView) : vlens.par s = s.par := rfl

/-- **Insert, on the list.** A memory holding `qs` at `o`, a row `q` not on it
whose links are readable and whose flag is clear, all of them pairwise
separate: the call appends `q` — the memory holds `qs ++ [q]` — writing only
the owner's three fields and the links of `q` and of the old last row. -/
theorem rep_insert {p : Program} (hv : Valid c) (hlk : lookupFun p (c.fn "Insert") = .ok (insertDef c))
    (hown : OwnerAt c o) (hr : Rep c m o qs) {q : Path} (hq : q ∉ qs) {k : Link Path}
    (hk : EncE c m q k) (hkf : k.inl = false) (hsep : SepOn o (· ∈ q :: qs)) (d : Nat) :
    ∃ m', callAt p d m (c.fn "Insert") (argsV c o ++ [.ptr q]) = .ok (m', none) ∧
      Rep c m' o (qs ++ [q]) ∧ PWrites (fp c o (fun x => x = q ∨ qs.getLast? = some x)) m m' := by
  obtain ⟨s, hc, he, -⟩ := hr
  have hel : ∀ x ∈ qs, vlens.elem (vlens.setElem s q k) x = vlens.elem s x := fun x hx =>
    (vlens.elem_setElem s q k x).trans (if_neg (fun (e : x = q) => hq (e ▸ hx)))
  have hkq : vlens.elem (vlens.setElem s q k) q = k := by rw [vlens.elem_setElem]; simp
  have hc' : vlens.Chain (vlens.setElem s q k) qs := vlens.chain_congr hc hel rfl
  have he' : Enc c m o (vlens.setElem s q k) (· ∈ q :: qs) := by
    refine ⟨he.1, fun x hx => ?_⟩
    by_cases e : x = q
    · subst e; rw [← vlens_elem, hkq]; exact hk
    · have hx' : x ∈ qs := by simpa [e] using hx
      rw [← vlens_elem, hel x hx']; exact he.2 x hx'
  have htail : (vlens.setElem s q k).par.tail = qs.getLast? := hc.tail
  obtain ⟨m', hcall, he2, hw⟩ := insert_spec (q := q) hv.distinct hlk hown hsep he' (by simp)
    (by rw [← vlens_elem, hkq]; exact hkf)
    (fun t ht => by rw [htail] at ht; exact List.mem_cons_of_mem _ (List.mem_of_getLast? ht)) d
  refine ⟨m', hcall, ⟨_, vlens.chain_insertTailF hc' hq, he2.mono (fun x hx => by
      rcases List.mem_append.mp hx with h | h
      · exact List.mem_cons_of_mem _ h
      · simp at h; subst h; simp),
    hsep.mono (fun x hx => by
      rcases List.mem_append.mp hx with h | h
      · exact List.mem_cons_of_mem _ h
      · simp at h; subst h; simp)⟩, ?_⟩
  rw [htail] at hw; exact hw

/-- **Remove, on the list.** A memory holding `qs` at `o`, `q` on it: the call
unlinks `q` — the memory holds `qs.erase q`, and `q`'s links are `NULL` and its
flag clear — writing only the owner's three fields and the links of `q` and of
the rows before and after it. -/
theorem rep_remove {p : Program} (hv : Valid c) (hlk : lookupFun p (c.fn "Remove") = .ok (removeDef c))
    (hown : OwnerAt c o) (hr : Rep c m o qs) {q : Path} (hq : q ∈ qs) (d : Nat) :
    ∃ m', callAt p d m (c.fn "Remove") (argsV c o ++ [.ptr q]) = .ok (m', none) ∧
      Rep c m' o (qs.erase q) ∧ EncE c m' q ⟨none, none, false⟩ ∧
      PWrites (fp c o (fun x => x = q ∨ prevB none qs q = some x ∨ nextAfter qs q = some x)) m m' := by
  obtain ⟨s, hc, he, hsep⟩ := hr
  have hnb : ∀ x, ((vlens.elem s q).prev = some x ∨ (vlens.elem s q).next = some x) → x ∈ qs :=
    fun x => hc.neighbours_mem hq
  obtain ⟨m', hcall, he2, hw⟩ := remove_spec hv.distinct hlk hown hsep he hq (hc.flag q hq)
    (fun x hx => hnb x (Or.inl hx)) (fun x hx => hnb x (Or.inr hx)) d
  have hrows : ∀ x, remRows s q x ↔ (x = q ∨ prevB none qs q = some x ∨ nextAfter qs q = some x) := by
    intro x
    simp only [remRows]
    rw [← vlens_elem, hc.prev_eq q hq, hc.next_eq q hq]
  refine ⟨m', hcall, ⟨_, erase_eq qs q ▸ vlens.chain_removeF hc hq, he2.mono (fun x hx => List.mem_of_mem_erase hx),
    hsep.mono (fun x hx => List.mem_of_mem_erase hx)⟩, ?_, ?_⟩
  · have := he2.2 q hq
    have e1 := vlens.removeF_next s q q
    have e2 := vlens.removeF_prev s q q
    have e3 := vlens.removeF_inl s q q
    simp only [if_true, vlens_elem] at e1 e2 e3
    obtain ⟨k1, k2, k3⟩ := this
    refine ⟨?_, ?_, ?_⟩
    · rw [k1]; simp [e1]
    · rw [k2]; simp [e2]
    · rw [k3]; simp [e3]
  · exact hw.mono (fp_mono (fun x hx => (hrows x).mp hx))

theorem rep_first {p : Program} (hlk : lookupFun p (c.fn "First") = .ok (firstDef c))
    (hown : OwnerAt c o) (hr : Rep c m o qs) (d : Nat) :
    callAt p d m (c.fn "First") (argsV c o) = .ok (m, some (encP qs.head?)) := by
  obtain ⟨s, hc, he, -⟩ := hr
  rw [first_spec hlk hown he d, ← vlens_par, hc.head]

theorem rep_last {p : Program} (hlk : lookupFun p (c.fn "Last") = .ok (lastDef c))
    (hown : OwnerAt c o) (hr : Rep c m o qs) (d : Nat) :
    callAt p d m (c.fn "Last") (argsV c o) = .ok (m, some (encP qs.getLast?)) := by
  obtain ⟨s, hc, he, -⟩ := hr
  rw [last_spec hlk hown he d, ← vlens_par, hc.tail]

theorem rep_qLast {p : Program} (hlk : lookupFun p (c.fn "qLast") = .ok (qLastDef c))
    (hown : OwnerAt c o) (hr : Rep c m o qs) (d : Nat) :
    callAt p d m (c.fn "qLast") (argsV c o) = .ok (m, some (encP qs.getLast?)) := by
  obtain ⟨s, hc, he, -⟩ := hr
  rw [qLast_spec hlk hown he d, ← vlens_par, hc.tail]

theorem rep_n {p : Program} (hlk : lookupFun p (c.fn "N") = .ok (nDef c))
    (hown : OwnerAt c o) (hr : Rep c m o qs) (d : Nat) :
    callAt p d m (c.fn "N") (argsV c o) = .ok (m, some (.u32 (UInt32.ofNat qs.length))) := by
  obtain ⟨s, hc, he, -⟩ := hr
  rw [n_spec hlk hown he d, ← vlens_par, hc.count]

theorem rep_emptyQ {p : Program} (hlk : lookupFun p (c.fn "EmptyQ") = .ok (emptyQDef c))
    (hown : OwnerAt c o) (hr : Rep c m o qs) (d : Nat) :
    callAt p d m (c.fn "EmptyQ") (argsV c o) = .ok (m, some (.bool qs.isEmpty)) := by
  obtain ⟨s, hc, he, -⟩ := hr
  rw [emptyQ_spec hlk hown he d, ← vlens_par, hc.head]
  cases qs <;> rfl

theorem rep_next {p : Program} (hlk : lookupFun p (c.fn "Next") = .ok (nextDef c))
    (hr : Rep c m o qs) {q : Path} (hq : q ∈ qs) (d : Nat) :
    callAt p d m (c.fn "Next") [.ptr q] = .ok (m, some (encP (nextAfter qs q))) := by
  obtain ⟨s, hc, he, -⟩ := hr
  rw [next_spec hlk (he.2 q hq) d, ← vlens_elem, hc.next_eq q hq]

theorem rep_prev {p : Program} (hlk : lookupFun p (c.fn "Prev") = .ok (prevDef c))
    (hr : Rep c m o qs) {q : Path} (hq : q ∈ qs) (d : Nat) :
    callAt p d m (c.fn "Prev") [.ptr q] = .ok (m, some (encP (prevB none qs q))) := by
  obtain ⟨s, hc, he, -⟩ := hr
  rw [prev_spec hlk (he.2 q hq) d, ← vlens_elem, hc.prev_eq q hq]

theorem rep_inQ {p : Program} (hlk : lookupFun p (c.fn "InLlistQ") = .ok (inQDef c))
    (hr : Rep c m o qs) {q : Path} (hq : q ∈ qs) (d : Nat) :
    callAt p d m (c.fn "InLlistQ") [.ptr q] = .ok (m, some (.bool true)) := by
  obtain ⟨s, hc, he, -⟩ := hr
  rw [inQ_spec hlk (he.2 q hq) d, ← vlens_elem, hc.flag q hq]

/-- **What the list reads**: the owner's three fields and the three link
fields of its rows. Any operation writing none of them keeps it (`pframe`). -/
theorem rep_reads (o : Path) (qs : List Path) : PReads (fp c o (· ∈ qs)) (fun m => Rep c m o qs) := by
  intro m m' hag ⟨s, hc, he, hsep⟩
  have hO : ∀ f, f ∈ ownerNames c → rdP m' o f = rdP m o f := fun f hf => hag _ (fp_own hf)
  have hR : ∀ x, x ∈ qs → ∀ f, f ∈ rowNames c → rdP m' x f = rdP m x f :=
    fun x hx f hf => hag _ (fp_row hx hf)
  refine ⟨s, hc, ⟨?_, fun x hx => ?_⟩, hsep⟩
  · obtain ⟨h1, h2, h3⟩ := he.1
    exact ⟨(hO _ (by simp [ownerNames])).trans h1, (hO _ (by simp [ownerNames])).trans h2,
      (hO _ (by simp [ownerNames])).trans h3⟩
  · obtain ⟨k1, k2, k3⟩ := he.2 x hx
    exact ⟨(hR x hx _ (by simp [rowNames])).trans k1, (hR x hx _ (by simp [rowNames])).trans k2,
      (hR x hx _ (by simp [rowNames])).trans k3⟩

theorem removeFirstDef_body : (removeFirstDef c).body =
    Stmt.block [set (lv "_row") (c.rpf "head"),
      when (notNull "_row" c.elem) [call (c.fn "Remove") (c.args ++ [rv "_row"])], ret (rv "_row")] := rfl

/-- **`RemoveFirst`, on the list.** The call returns the first row (`NULL` on
an empty list) and the memory holds the rest; it writes only list fields of
the owner and of rows on the list. -/
theorem rep_removeFirst {p : Program} (hv : Valid c)
    (hlkR : lookupFun p (c.fn "Remove") = .ok (removeDef c))
    (hlk : lookupFun p (c.fn "RemoveFirst") = .ok (removeFirstDef c))
    (hown : OwnerAt c o) (hr : Rep c m o qs) (d : Nat) :
    ∃ m', callAt p (d + 1) m (c.fn "RemoveFirst") (argsV c o) = .ok (m', some (encP qs.head?)) ∧
      Rep c m' o qs.tail ∧ PWrites (fp c o (· ∈ qs)) m m' ∧
      ∀ q, qs.head? = some q → EncE c m' q ⟨none, none, false⟩ := by
  have hr0 := hr
  obtain ⟨s, hc, he, hsep⟩ := hr0
  have hfr := frame_fnP (ps := []) (vs := []) (ls := [ptrL "_row" c.elem]) (op := "RemoveFirst")
    (r := some c.eT) (body := [set (lv "_row") (c.rpf "head"),
      when (notNull "_row" c.elem) [call (c.fn "Remove") (c.args ++ [rv "_row"])], ret (rv "_row")])
    hown (he.glob hown) rfl (by simp [ptrL, nul]) rfl
  rw [List.append_nil] at hfr
  generalize hloc : frameOf c o [] [] [ptrL "_row" c.elem] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have hrow : loc.get? "_row" = some .null := by rw [← hloc]; frame_get hown
  have hh : rdP m o (c.pfN "head") = some (encP qs.head?) := by rw [he.1.1, ← vlens_par, hc.head]
  let loc1 := loc.set "_row" (encP qs.head?)
  have hpar1 : loc1.get? "parent" = some (.ptr o) := by
    simp only [loc1]; rw [Env.get?_set_ne _ (by decide)]; exact hpar
  have hrow1 : loc1.get? "_row" = some (encP qs.head?) := by
    simp only [loc1]; rw [Env.get?_set_self, hrow]; rfl
  have h1 : execAt p (execStmt p d) (set (lv "_row") (c.rpf "head")) (m.toStore loc) =
      .ok (m.toStore loc1, .normal) := x_set_var hrow (ev_pq hpar hh)
  cases hq : qs with
  | nil =>
    rw [hq] at hrow1
    refine ⟨m, ?_, by rw [hq] at hr; exact hr, PWrites.refl _ m, fun q h => by simp at h⟩
    refine callAt_ret (σ := m.toStore loc1) hlk hfr ?_
    show execAt p (execStmt p d) (removeFirstDef c).body (m.toStore loc) = _
    rw [removeFirstDef_body, x_block_cons h1]
    simp only [when]
    rw [x_block_cons (x_when_false (e := notNull "_row" c.elem)
      (by simp only [notNull, rv, nul, ne]; rw [ev_ne_null hrow1]; rfl))]
    exact x_ret_some (ev_var hrow1)
  | cons q rest =>
    rw [hq] at hrow1 hr
    obtain ⟨m', hcall, hr', hek, hw⟩ := rep_remove hv hlkR hown hr (List.mem_cons_self) d
    refine ⟨m', ?_, by simpa using hr', hw.mono (fp_mono (fun x hx => ?_)), fun x hx => ?_⟩
    · refine callAt_ret (σ := m'.toStore loc1) hlk hfr ?_
      show execAt p (execStmt p d) (removeFirstDef c).body (m.toStore loc) = _
      rw [removeFirstDef_body, x_block_cons h1]
      simp only [when, blk, call]
      rw [x_block_cons ((x_when_true (e := notNull "_row" c.elem)
        (a := Stmt.block [Stmt.call none (c.fn "Remove") (c.args ++ [rv "_row"])])
        (by simp only [notNull, rv, nul, ne]; rw [ev_ne_null hrow1]; rfl)).trans
        (x_call_none (args_eval hown hpar1 hrow1) hcall))]
      exact x_ret_some (ev_var hrow1)
    · rcases hx with rfl | hx | hx
      · exact List.mem_cons_self
      · simp [prevB] at hx
      · exact nextAfter_mem hx
    · simp only [List.head?_cons, Option.some.injEq] at hx
      subst hx; exact hek

/-- A row that is not one of the rows written keeps its link fields over
writes to the owner and those rows (the owner's fields have other names, so
the row may even be the owner). -/
theorem EncE.of_pw (hd : Distinct c) {rows : Path → Prop} {m m' : Mem} {q : Path} {k : Link Path}
    (hw : PWrites (fp c o rows) m m') (hso : Sep o q) (hsep : ∀ x, rows x → Sep x q ∧ x ≠ q)
    (h : EncE c m q k) : EncE c m' q k := by
  have keep : ∀ f ∈ rowNames c, ∀ v, rdP m q f = some v → rdP m' q f = some v := fun f hf v hv => by
    have hd' : ∀ w, fp c o rows w → w.overlaps (fldPath q f) = false := by
      rintro w (⟨g, hg, rfl⟩ | ⟨x, g, hx, -, rfl⟩)
      · by_cases e : o = q
        · subst e
          refine fldPath_ne_disjoint (fun e' => ?_)
          simp only [ownerNames, rowNames, List.mem_cons, List.not_mem_nil, or_false] at hg hf
          rcases hf with rfl | rfl | rfl <;> rcases hg with rfl | rfl | rfl <;>
            first | exact hd.nh e'.symm | exact hd.nt e'.symm | exact hd.nn e'.symm
                  | exact hd.ph e'.symm | exact hd.pt e'.symm | exact hd.pn e'.symm
                  | exact hd.ih e'.symm | exact hd.it e'.symm | exact hd.inn e'.symm
        · exact fldPath_disjoint (hso.resolve_left e)
      · obtain ⟨hs, hne⟩ := hsep x hx
        exact fldPath_disjoint (hs.resolve_left hne)
    simp only [rdP] at hv ⊢
    rw [hw.2 _ hd' (by rw [hv]; rfl), hv]
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨keep _ (by simp [rowNames]) _ h1, keep _ (by simp [rowNames]) _ h2, keep _ (by simp [rowNames]) _ h3⟩

/-- The owner's arguments (`parent`, unless the owner is the root). -/
theorem args_own {m : Mem} {loc : Env} (hpar : c.glob = none → loc.get? "parent" = some (.ptr o)) :
    c.args.mapM (evalExpr (m.toStore loc)) = .ok (argsV c o) := by
  unfold FieldCtx.args argsV
  cases hc : c.glob with
  | none => exact mapM_evalExpr_cons (ev_var (hpar hc)) rfl
  | some _ => rfl

theorem removeAllDef_body : (removeAllDef c).body = Stmt.block
    [set (lv "_k") (c.rpf "n"), .forN "_i" (.var "_k") (blk [call (c.fn "RemoveFirst") c.args])] := rfl

/-- **`RemoveAll`, on the list.** Every row leaves the list: the list is
empty, and each row that was in reads as not in. -/
theorem rep_removeAll {p : Program} (hv : Valid c)
    (hlkR : lookupFun p (c.fn "Remove") = .ok (removeDef c))
    (hlkF : lookupFun p (c.fn "RemoveFirst") = .ok (removeFirstDef c))
    (hlk : lookupFun p (c.fn "RemoveAll") = .ok (removeAllDef c))
    (hown : OwnerAt c o) (hr : Rep c m o qs) (hlen : qs.length < 2 ^ 32) (d : Nat) :
    ∃ m', callAt p (d + 2) m (c.fn "RemoveAll") (argsV c o) = .ok (m', none) ∧
      Rep c m' o [] ∧ (∀ q ∈ qs, EncE c m' q ⟨none, none, false⟩) ∧
      PWrites (fp c o (· ∈ qs)) m m' := by
  have hr0 := hr
  obtain ⟨s, hc, he, hsep⟩ := hr0
  have hfr := frame_fnPV (c := c) (m := m) hown (he.glob hown) (op := "RemoveAll") (ps := [])
    (r := none) (ls := [u32L "_k", u32L "_i"])
    (body := [set (lv "_k") (c.rpf "n"), .forN "_i" (.var "_k") (blk [call (c.fn "RemoveFirst") c.args])])
    rfl (by
      intro ld hld
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := []) rfl
  rw [List.append_nil] at hfr
  generalize hloc : frameOfV c o [] [] [u32L "_k", u32L "_i"] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have hk : (loc.get? "_k").isSome := by rw [← hloc]; frame_get hown
  have hn : rdP m o (c.pfN "n") = some (.u32 (UInt32.ofNat qs.length)) := by
    rw [he.1.2.2, ← vlens_par, hc.count]
  let n := qs.length
  have hnk : (UInt32.ofNat n).toNat = n := by
    rw [UInt32.toNat_ofNat_of_lt' (by rw [show UInt32.size = 2 ^ 32 from rfl]; omega)]
  -- after `i` rounds: the list is `qs.drop i`, the first `i` rows are out
  let I : Nat → CSubset.Store → Prop := fun i σ => ∃ mi l, σ = mi.toStore l ∧
    l.get? "parent" = some (.ptr o) ∧ Rep c mi o (qs.drop i) ∧
    (∀ q ∈ qs.take i, EncE c mi q ⟨none, none, false⟩) ∧ PWrites (fp c o (· ∈ qs)) m mi
  have hnd := hc.nodup
  have hdis : ∀ i, ∀ q ∈ qs.take i, ∀ x ∈ qs.drop i, x ≠ q := fun i q hq x hx e => by
    have h := List.take_append_drop i qs ▸ hnd
    exact (List.nodup_append.mp h).2.2 q hq x hx e.symm
  have hk1 : (loc.set "_k" (.u32 (UInt32.ofNat n))).get? "_k" = some (.u32 (UInt32.ofNat n)) := by
    obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hk
    rw [Env.get?_set_self, hv0]; rfl
  have hpk : (loc.set "_k" (.u32 (UInt32.ofNat n))).get? "parent" = some (.ptr o) := by
    rw [Env.get?_set_ne _ (by decide)]; exact hpar
  obtain ⟨m', hcall, hP⟩ := Amcc.Exec.callAt_none (P := fun m' => Rep c m' o [] ∧
      (∀ q ∈ qs, EncE c m' q ⟨none, none, false⟩) ∧ PWrites (fp c o (· ∈ qs)) m m')
    (d := d + 2) hlk hfr removeAllDef_body (by
      refine Amcc.Exec.s_var hk (ev_pq hpar hn) ?_
      refine Amcc.Exec.ex_forN_inv (evalIndex_var hk1) I (fun i σ hi hI => ?_) ?_ (fun σ' hI => ?_)
      · obtain ⟨mi, l, rfl, hpl, hri, hout, hwi⟩ := hI
        have hpl' : (l.set "_i" (.u32 (UInt32.ofNat i))).get? "parent" = some (.ptr o) := by
          rw [Env.get?_set_ne _ (by decide)]; exact hpl
        obtain ⟨m1, hc1, hr1, hw1, hek1⟩ := rep_removeFirst hv hlkR hlkF hown hri d
        refine Amcc.Exec.ex_cons (x_call_none (args_own (fun _ => hpl')) hc1) ?_
        refine Amcc.Exec.ex_nil ⟨rfl, m1, _, rfl, hpl', by rw [← List.tail_drop]; exact hr1, ?_,
          hwi.trans (hw1.mono (fp_mono (fun x hx => List.mem_of_mem_drop hx)))⟩
        intro q hq
        rw [List.take_add_one, List.mem_append] at hq
        rcases hq with hq | hq
        · have hqm : q ∈ qs := List.mem_of_mem_take hq
          exact EncE.of_pw hv.distinct hw1 (hsep o q (Or.inl rfl) (Or.inr hqm))
            (fun x hx => ⟨hsep x q (Or.inr (List.mem_of_mem_drop hx)) (Or.inr hqm), hdis i q hq x hx⟩)
            (hout q hq)
        · exact hek1 q (by rw [List.head?_drop]; simpa using hq)
      · exact ⟨m, _, rfl, hpk, by simpa using hr, by simp, PWrites.refl _ m⟩
      · obtain ⟨mi, l, rfl, -, hri, hout, hwi⟩ := hI
        refine Amcc.Exec.ex_nil ⟨rfl, ?_, fun q hq => hout q ?_, hwi⟩
        · rw [hnk, List.drop_length] at hri; exact hri
        · rw [hnk, List.take_length]; exact hq)
  exact ⟨m', hcall, hP⟩

end rep

end Amcc.Gen.Llist
