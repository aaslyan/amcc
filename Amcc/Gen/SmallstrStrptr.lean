import Amcc.Gen.SmallstrProof
import Amcc.CSubset.Span

/-!
# `Smallstr` (`rpascal`): the string's bytes through spans

Card `smallstr-strptr`. `Getary` returns the row's string as a span;
`SetStrptr(s)` and `AddStrptr(s)` copy a span's bytes in, clipped at `N`,
by a bounded loop over `spanAt` that writes through the row's array.

A span `.span P off len` over a `u8` array holding `src` reads
`spanBytes src off len` (`SpanRep`).

* `getary_spec`, `getary_value`: `Getary` returns `.span (row->f) 0 |v|`,
  whose length is `|v|` and whose bytes are `v`.
* `setStrptr_spec`: the row holds `s.take N`, for any source, the row's own
  field included.
* `addStrptr_spec`: the row holds `(v ++ s).take N`, for a source that is
  not the row's own field, or lies within the value or past it.
* Both write only the row's `f` and `n_f` (`Foot`).

Requirement properties, in `Nat`: `setStrptr_value`, `addStrptr_value`
(prefixes and lengths), `setStrptr_src`, `addStrptr_src` (the source reads
the same bytes after the call), and the aliasing cases `setStrptr_self`,
`addStrptr_self`, `setStrptr_getary`, `addStrptr_keeps_prefix`.
-/

namespace Amcc.Gen.Smallstr

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Templates.Smallstr (Str absRpascal RpascalInv names getaryDef setStrptrDef addStrptrDef)

/-! ## The model -/

/-- The bytes a span `off, len` over `src` reads. -/
def spanBytes (src : Str) (off len : Nat) : Str := (src.drop off).take len

/-- **The span `.span P off len` reads `s` in `m`**: the array at `P` holds
`src`, the span is inside it, its length is a `u32`, and its bytes are `s`. -/
def SpanRep (m : Mem) (P : Path) (off len : Nat) (s : Str) : Prop :=
  ∃ src : Str, readMem m P = some (.arr (src.map .u8)) ∧ off + len ≤ src.length ∧
    len < 2 ^ 32 ∧ spanBytes src off len = s

/-- `SetStrptr(s)` on the value. -/
def setM (N : Nat) (s : Str) : Str := s.take N

/-- `AddStrptr(s)` on the value. -/
def addStrM (N : Nat) (v s : Str) : Str := (v ++ s).take N

variable {owner fld : Ident} {N : Nat} {p : Program}

/-! ## Helpers -/

theorem map_u8_inj : ∀ {xs ys : Str}, xs.map Value.u8 = ys.map Value.u8 → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.cons.injEq, Value.u8.injEq] at h
    rw [h.1, map_u8_inj h.2]

theorem getElem?_map_u8' {bs : Str} {k : Nat} (h : k < bs.length) :
    (bs.map Value.u8)[k]? = some (.u8 (bs.getD k 0)) := by
  simp [List.getElem?_eq_getElem h, List.getD_eq_getElem?_getD]

theorem readMem_append (m : Mem) (P : Path) (rest : List PathStep) :
    readMem m ⟨P.root, P.steps ++ rest⟩ = (readMem m P).bind (fun v => v.getPath rest) := by
  simp only [readMem, Store.readPath]
  cases (m.toStore []).rootVal P.root with
  | none => rfl
  | some v => simp only; rw [getPath_append]

theorem getPath_u8 {b : UInt8} : ∀ {rest : List PathStep} {w : Value},
    (Value.u8 b).getPath rest = some w → rest = [] ∧ w = .u8 b
  | [], w, h => by simp only [Value.getPath, Option.some.injEq] at h; exact ⟨rfl, h.symm⟩
  | s :: _, _, h => by cases s <;> simp [Value.getPath, Value.getStep] at h

theorem getPath_arrU8 {xs : Str} : ∀ {rest : List PathStep} {w : Value},
    (Value.arr (xs.map .u8)).getPath rest = some w →
      rest = [] ∨ ∃ j b, rest = [.idx j] ∧ w = .u8 b
  | [], _, _ => Or.inl rfl
  | s :: rest, w, h => by
    cases s with
    | fld f => simp [Value.getPath, Value.getStep] at h
    | idx j =>
      simp only [Value.getPath, Value.getStep, List.getElem?_map] at h
      cases hx : xs[j]? with
      | none => rw [hx] at h; cases h
      | some b =>
        rw [hx] at h
        obtain ⟨rfl, rfl⟩ := getPath_u8 h
        exact Or.inr ⟨j, b, rfl, rfl⟩

theorem prefix_of_overlaps {P Q : Path} (h : P.overlaps Q = true) :
    P.root = Q.root ∧ ((∃ r, Q.steps = P.steps ++ r) ∨ ∃ r, P.steps = Q.steps ++ r) := by
  simp only [Path.overlaps, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
    List.isPrefixOf_iff_prefix] at h
  obtain ⟨hr, h | h⟩ := h
  · obtain ⟨r, hr'⟩ := h; exact ⟨hr, Or.inl ⟨r, hr'.symm⟩⟩
  · obtain ⟨r, hr'⟩ := h; exact ⟨hr, Or.inr ⟨r, hr'.symm⟩⟩

theorem path_eta (P : Path) : (⟨P.root, P.steps⟩ : Path) = P := rfl

theorem path_ext {P Q : Path} (hr : P.root = Q.root) (hs : P.steps = Q.steps) : P = Q := by
  cases P; cases Q; simp only at hr hs; rw [hr, hs]

/-- **A source array beside the row's string is the string's array or apart
from it**, and apart from the count byte: a `u8` array path overlaps another
`u8` array only by being it, and never a `u8` scalar. -/
theorem src_cases {m : Mem} {o : Path} {P : Path} {src bs : Str} {k : UInt8}
    (hP : readMem m P = some (.arr (src.map .u8)))
    (hA : rdP m o fld = some (.arr (bs.map .u8))) (hc : rdP m o (cntF fld) = some (.u8 k)) :
    P = fldPath o fld ∨
      ((fldPath o fld).overlaps P = false ∧ (fldPath o (cntF fld)).overlaps P = false) := by
  unfold rdP at hA hc
  by_cases e : P = fldPath o fld
  · exact Or.inl e
  refine Or.inr ⟨?_, ?_⟩
  · cases ho : (fldPath o fld).overlaps P with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨hr, ⟨r, hs⟩ | ⟨r, hs⟩⟩ := prefix_of_overlaps ho
      · -- `P` extends the field's path
        have hPe : P = ⟨(fldPath o fld).root, (fldPath o fld).steps ++ r⟩ := path_ext hr.symm hs
        have h1 := readMem_append m (fldPath o fld) r
        rw [← hPe, hP, hA] at h1
        simp only [Option.bind_some] at h1
        rcases getPath_arrU8 h1.symm with rfl | ⟨j, b, -, hw⟩
        · exact e (hPe.trans (by simp))
        · cases hw
      · -- the field's path extends `P`
        have hFe : fldPath o fld = ⟨P.root, P.steps ++ r⟩ := path_ext hr hs
        have h1 := readMem_append m P r
        rw [← hFe, hP, hA] at h1
        simp only [Option.bind_some] at h1
        rcases getPath_arrU8 h1.symm with rfl | ⟨j, b, -, hw⟩
        · exact e (by rw [hFe]; simp)
        · cases hw
  · cases ho : (fldPath o (cntF fld)).overlaps P with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨hr, ⟨r, hs⟩ | ⟨r, hs⟩⟩ := prefix_of_overlaps ho
      · have hPe : P = ⟨(fldPath o (cntF fld)).root, (fldPath o (cntF fld)).steps ++ r⟩ :=
          path_ext hr.symm hs
        have h1 := readMem_append m (fldPath o (cntF fld)) r
        rw [← hPe, hP, hc] at h1
        simp only [Option.bind_some] at h1
        obtain ⟨-, hw⟩ := getPath_u8 h1.symm
        cases hw
      · have hFe : fldPath o (cntF fld) = ⟨P.root, P.steps ++ r⟩ := path_ext hr hs
        have h1 := readMem_append m P r
        rw [← hFe, hP, hc] at h1
        simp only [Option.bind_some] at h1
        rcases getPath_arrU8 h1.symm with rfl | ⟨j, b, hj, -⟩
        · cases h1
        · subst hj
          simp only [fldPath] at hs
          have := congrArg List.getLast? hs
          simp at this

/-- `cpy bs sb j i`: `bs` with its bytes `j … j + i - 1` replaced by the
first `i` of `sb`. What the copy loops leave after `i` rounds. -/
def cpy (bs sb : Str) (j i : Nat) : Str := bs.take j ++ sb.take i ++ bs.drop (j + i)

theorem cpy_zero (bs sb : Str) (j : Nat) : cpy bs sb j 0 = bs := by
  simp [cpy]

theorem cpy_length {bs sb : Str} {j i : Nat} (h1 : j + i ≤ bs.length) (h2 : i ≤ sb.length) :
    (cpy bs sb j i).length = bs.length := by
  simp only [cpy, List.length_append, List.length_take, List.length_drop]; omega

theorem cpy_succ {bs sb : Str} {j i : Nat} (h1 : j + i < bs.length) (h2 : i < sb.length) :
    (cpy bs sb j i).set (j + i) (sb.getD i 0) = cpy bs sb j (i + 1) := by
  unfold cpy
  have hA : (bs.take j).length = j := by simp; omega
  have hB : (sb.take i).length = i := by simp; omega
  obtain ⟨c, C, hC⟩ : ∃ c C, bs.drop (j + i) = c :: C := by
    cases h : bs.drop (j + i) with
    | nil => have := congrArg List.length h; simp at this; omega
    | cons c C => exact ⟨c, C, rfl⟩
  have hC' : bs.drop (j + (i + 1)) = C := by
    rw [show j + (i + 1) = (j + i) + 1 by omega, ← List.drop_drop, hC]; rfl
  rw [hC, hC', List.take_add_one, List.append_assoc, List.append_assoc,
    List.set_append_right _ _ (by omega), hA, List.set_append_right _ _ (by omega), hB]
  simp only [show j + i - j - i = 0 by omega, List.set_cons_zero]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
  simp only [Option.toList_some, List.append_assoc, List.singleton_append]

theorem cpy_get_lt {bs sb : Str} {j i q : Nat} (hq : q < j) (hj : j ≤ bs.length) :
    (cpy bs sb j i)[q]? = bs[q]? := by
  unfold cpy
  rw [List.append_assoc, List.getElem?_append_left (by simp; omega), List.getElem?_take]
  simp [hq]

theorem cpy_get_ge {bs sb : Str} {j i q : Nat} (hq : j + i ≤ q) (h1 : j + i ≤ bs.length)
    (h2 : i ≤ sb.length) : (cpy bs sb j i)[q]? = bs[q]? := by
  unfold cpy
  have hl : (bs.take j ++ sb.take i).length = j + i := by simp; omega
  rw [List.getElem?_append_right (by omega), hl, List.getElem?_drop]
  congr 1; omega

theorem cpy_take {bs sb : Str} {j i : Nat} (h1 : j + i ≤ bs.length) (h2 : i ≤ sb.length) :
    (cpy bs sb j i).take (j + i) = bs.take j ++ sb.take i := by
  unfold cpy
  have hl : (bs.take j ++ sb.take i).length = j + i := by simp; omega
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

/-- Reading a span: in bounds, byte `i` of what it reads. -/
theorem spanRep_spanAt {m : Mem} {P : Path} {off len : Nat} {s : Str}
    (hS : SpanRep m P off len s) (loc : Env) {i : UInt32} (hi : i.toNat < len) :
    spanAtV (m.toStore loc) (.span P off len) (.u32 i) = .ok (.u8 (s.getD i.toNat 0)) := by
  obtain ⟨src, hP, hb, -, rfl⟩ := hS
  refine spanAtV_ok (by rw [readMem_toStore]; exact hP) hi ?_
  rw [getElem?_map_u8' (by omega)]
  simp only [spanBytes, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
  rw [if_pos hi]

theorem spanBytes_length {src : Str} {off len : Nat} (h : off + len ≤ src.length) :
    (spanBytes src off len).length = len := by
  simp [spanBytes]; omega

theorem spanBytes_getD {src : Str} {off len i : Nat} (hi : i < len) :
    (spanBytes src off len).getD i 0 = src.getD (off + i) 0 := by
  simp only [spanBytes, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
  rw [if_pos hi]

theorem rep_bound {m : Mem} {o : Path} {v : Str} (hR : Rep fld N m o v) : v.length < 256 := by
  obtain ⟨bs, k, -, -, hI, rfl⟩ := hR
  rw [absRpascal_length hI]; exact k.toNat_lt

theorem rep_spanRep {m : Mem} {o : Path} {v : Str} (hR : Rep fld N m o v) {a b : Nat}
    (hab : a + b ≤ v.length) : SpanRep m (fldPath o fld) a b ((v.drop a).take b) := by
  have hb : b < 2 ^ 32 := by have := rep_bound hR; omega
  obtain ⟨bs, k, hA, -, hI, rfl⟩ := hR
  rw [absRpascal_length hI] at hab
  refine ⟨bs, hA, by rw [hI.size]; have := hI.count; omega, hb, ?_⟩
  simp only [spanBytes, absRpascal, List.drop_take]
  rw [List.take_take, Nat.min_eq_left (by omega)]

theorem resolve_rowFld {σ : Store} {x f : Ident} {q : Path} {v : Value}
    (hx : σ.getLocal x = some (.ptr q)) (h : σ.readPath (fldPath q f) = some v) :
    resolve σ (.fld (.deref x) f) = .ok (.glb (fldPath q f)) := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (Store.rootVal_isSome_of_readPath h)
  have hw' : σ.rootVal q.root = some w := hw
  simp only [resolve, hx, hw', bind, Except.bind]
  simp only [fldPath] at h
  simp only [h]
  rfl

theorem ev_cond {σ : Store} {c a b : Expr} {β : Bool} (hc : evalExpr σ c = .ok (.bool β)) :
    evalExpr σ (.cond c a b) = if β then evalExpr σ a else evalExpr σ b := by
  cases β <;> simp [evalExpr, hc, bind, Except.bind]


/-- What the source span reads in round `i` of a copy into `bs` from `j`:
byte `q` of the source as it was, when the source is apart from the row's
string, or is it at a byte the copy has not written. -/
theorem src_read {m mi : Mem} {o P : Path} {bs src sb : Str} {k : UInt8} {j i q : Nat}
    (hP : readMem m P = some (.arr (src.map .u8)))
    (hA : rdP m o fld = some (.arr (bs.map .u8))) (hc : rdP m o (cntF fld) = some (.u8 k))
    (hW : PWrites (· = fldPath o fld) m mi)
    (hAi : rdP mi o fld = some (.arr ((cpy bs sb j i).map .u8)))
    (hq : P = fldPath o fld → q < j ∨ j + i ≤ q) (h1 : j + i ≤ bs.length)
    (h2 : i ≤ sb.length) :
    ∃ X : Str, readMem mi P = some (.arr (X.map .u8)) ∧ X[q]? = src[q]? := by
  rcases src_cases hP hA hc with rfl | ⟨hd, -⟩
  · have hsrc : src = bs := by
      unfold rdP at hA
      rw [hP] at hA
      exact map_u8_inj (by injection hA with h; injection h)
    subst hsrc
    refine ⟨_, hAi, ?_⟩
    rcases hq rfl with hq | hq
    · exact cpy_get_lt hq (by omega)
    · exact cpy_get_ge hq h1 h2
  · exact ⟨src, by rw [hW.2 P (fun w hw => hw ▸ hd) (by rw [hP]; rfl)]; exact hP, rfl⟩

/-- Round `i` reads byte `i` of the span: `sb[i]`. -/
theorem src_spanAt {m mi : Mem} {o P : Path} {bs src : Str} {k : UInt8} {j i off len : Nat}
    (hP : readMem m P = some (.arr (src.map .u8))) (hb : off + len ≤ src.length)
    (hA : rdP m o fld = some (.arr (bs.map .u8))) (hc : rdP m o (cntF fld) = some (.u8 k))
    (hW : PWrites (· = fldPath o fld) m mi)
    (hAi : rdP mi o fld = some (.arr ((cpy bs (spanBytes src off len) j i).map .u8)))
    (hq : P = fldPath o fld → off + i < j ∨ j + i ≤ off + i) (h1 : j + i ≤ bs.length)
    (hi : i < len) (hl : len < 2 ^ 32) (loc : Env) :
    spanAtV (mi.toStore loc) (.span P off len) (.u32 (UInt32.ofNat i))
      = .ok (.u8 ((spanBytes src off len).getD i 0)) := by
  have hi32 : (UInt32.ofNat i).toNat = i :=
    UInt32.toNat_ofNat_of_lt' (show i < 4294967296 by omega)
  obtain ⟨X, hX, hXq⟩ := src_read (q := off + i) hP hA hc hW hAi hq h1
    (by rw [spanBytes_length hb]; omega)
  refine spanAtV_ok (by rw [readMem_toStore]; exact hX) (by rw [hi32]; exact hi) ?_
  rw [hi32, spanBytes_getD hi, List.getElem?_map, hXq, List.getElem?_eq_getElem (by omega)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show off + i < src.length by omega)]

theorem take_min_eq {s : Str} {len N : Nat} (h : s.length = len) :
    s.take (min len N) = s.take N := by
  rcases Nat.le_total len N with hl | hl
  · rw [Nat.min_eq_left hl, List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
  · rw [Nat.min_eq_right hl]

/-- `SetStrptr`'s frame. -/
def frS (o : Path) (sv n i : Value) : Env := [("row", .ptr o), ("s", sv), ("_n", n), ("_i", i)]

theorem frS_set_n (o : Path) (sv n i n' : Value) : (frS o sv n i).set "_n" n' = frS o sv n' i := rfl
theorem frS_set_i (o : Path) (sv n i i' : Value) : (frS o sv n i).set "_i" i' = frS o sv n i' := rfl

/-- **`SetStrptr` runs**: the array holds the copy, the count is `min len N`. -/
theorem setStrptr_core
    (hlk : lookupFun p (names owner fld).setStrptr
      = .ok (setStrptrDef (names owner fld) owner fld N))
    (hN : N < 256) {m : Mem} {o : Path} {bs : Str} {k : UInt8}
    (hA : rdP m o fld = some (.arr (bs.map .u8))) (hc : rdP m o (cntF fld) = some (.u8 k))
    (hI : RpascalInv N bs k.toNat) {P : Path} {off len : Nat} {src : Str}
    (hP : readMem m P = some (.arr (src.map .u8))) (hb : off + len ≤ src.length)
    (hl : len < 2 ^ 32) (d : Nat) :
    ∃ m', callAt p d m (names owner fld).setStrptr [.ptr o, .span P off len] = .ok (m', none) ∧
      Rep fld N m' o (setM N (spanBytes src off len)) ∧ PWrites (Foot o fld) m m' ∧
      rdP m' o fld = some (.arr ((cpy bs (spanBytes src off len) 0 (min len N)).map .u8)) := by
  have hsb := spanBytes_length hb
  generalize hsbd : spanBytes src off len = sb at hsb
  have hbl := hI.size
  have hN32 : (UInt32.ofNat N).toNat = N :=
    UInt32.toNat_ofNat_of_lt' (show N < 4294967296 by omega)
  have hl32 : (UInt32.ofNat len).toNat = len := UInt32.toNat_ofNat_of_lt' hl
  have hn32 : (UInt32.ofNat (min len N)).toNat = min len N :=
    UInt32.toNat_ofNat_of_lt' (show min len N < 4294967296 by omega)
  have hfr : buildFrame m (setStrptrDef (names owner fld) owner fld N) [.ptr o, .span P off len]
      = .ok (frS o (.span P off len) (.u32 0) (.u32 0)) := rfl
  let I : Nat → CSubset.Store → Prop := fun i σ => ∃ mi iv,
    σ = mi.toStore (frS o (.span P off len) (.u32 (UInt32.ofNat (min len N))) iv) ∧
    rdP mi o fld = some (.arr ((cpy bs sb 0 i).map .u8)) ∧ PWrites (· = fldPath o fld) m mi
  obtain ⟨m', hcall, hPm⟩ := callAt_none (P := fun m' => Rep fld N m' o (setM N sb) ∧
      PWrites (Foot o fld) m m' ∧
      rdP m' o fld = some (.arr ((cpy bs sb 0 (min len N)).map .u8))) hlk hfr rfl (by
    simp only [Templates.Smallstr.tmpN, Templates.Smallstr.tmpI,
      Templates.Smallstr.rdv, Templates.Smallstr.parS, Templates.Smallstr.rowFld]
    -- `_n = (s).n;`
    refine Amcc.Exec.s_var rfl ((evalExpr_spanLen_ok (ev_var rfl)).trans (spanLenV_span _ _ _)) ?_
    rw [frS_set_n]
    -- `_n = ((_n < N) ? _n : N);`
    have hlt : evalExpr (m.toStore (frS o (.span P off len) (.u32 (UInt32.ofNat len)) (.u32 0)))
        (.bin .lt (.rd (.var "_n")) (.lit (.u32 (UInt32.ofNat N))))
        = .ok (.bool (decide (len < N))) := by
      refine (ev_bin_ok (by decide) (by decide) (ev_var rfl) rfl rfl).trans ?_
      simp [UInt32.lt_iff_toNat_lt, hl32, hN32]
    refine Amcc.Exec.s_var rfl (w := .u32 (UInt32.ofNat (min len N))) ?_ ?_
    · rw [ev_cond hlt]
      by_cases h : len < N
      · simp only [h, decide_true, if_true]
        rw [Nat.min_eq_left (by omega)]; rfl
      · simp only [h, decide_false]
        rw [Nat.min_eq_right (by omega)]; rfl
    rw [frS_set_n]
    refine Amcc.Exec.ex_forN_inv (evalIndex_var rfl) I (fun i σ hi hIi => ?_)
      ⟨m, .u32 0, rfl, by rw [cpy_zero]; exact hA, PWrites.refl _ m⟩ (fun σ' hIn => ?_)
    · obtain ⟨mi, iv, rfl, hAi, hWi⟩ := hIi
      rw [hn32] at hi
      have hi32 : (UInt32.ofNat i).toNat = i :=
        UInt32.toNat_ofNat_of_lt' (show i < 4294967296 by omega)
      have hlen : (UInt32.ofNat i).toNat < ((cpy bs sb 0 i).map Value.u8).length := by
        rw [List.length_map, cpy_length (by omega) (by omega), hbl, hi32]; omega
      have he : evalExpr (mi.toStore (frS o (.span P off len) (.u32 (UInt32.ofNat (min len N)))
          (.u32 (UInt32.ofNat i)))) (.spanAt (.rd (.var "s")) (.rd (.var "_i")))
          = .ok (.u8 (sb.getD i 0)) := by
        rw [evalExpr_spanAt_ok (ev_var rfl) (ev_var rfl), ← hsbd]
        subst hsbd
        exact src_spanAt hP hb hA hc hWi hAi (fun _ => Or.inr (by omega)) (by omega)
          (by omega) hl _
      refine Amcc.Exec.ex_cons (x_set_fidx (x := "row") (i := "_i") rfl hAi rfl hlen he) ?_
      refine Amcc.Exec.ex_nil ⟨rfl, _, .u32 (UInt32.ofNat i), rfl, ?_, hWi.wrP rfl _⟩
      have hs := cpy_succ (bs := bs) (sb := sb) (j := 0) (i := i) (by omega) (by omega)
      simp only [Nat.zero_add] at hs
      rw [rdP_wrP_self (by rw [hAi]; rfl), hi32, ← List.map_set, hs]
    · obtain ⟨mN, iv, rfl, hAN, hWN⟩ := hIn
      rw [hn32] at hAN
      have hcN : rdP mN o (cntF fld) = some (.u8 k) := by
        rw [← hc]
        exact hWN.2 _ (fun w hw => hw ▸ fldPath_ne_disjoint (cnt_ne fld).symm)
          (by unfold rdP at hc; rw [hc]; rfl)
      refine Amcc.Exec.ex_cons (x_set_pq (x := "row") (f := cntF fld) rfl hcN
        (w := .u8 (UInt32.ofNat (min len N)).toUInt8) ((ev_cast (ev_var rfl)).trans rfl)) ?_
      refine Amcc.Exec.ex_nil ⟨rfl, ?_, ?_, ?_⟩
      · have hcnt : ((UInt32.ofNat (min len N)).toUInt8).toNat = min len N := by
          simp; omega
        refine ⟨cpy bs sb 0 (min len N), (UInt32.ofNat (min len N)).toUInt8, ?_,
          rdP_wrP_self (by rw [hcN]; rfl) _, ⟨?_, ?_⟩, ?_⟩
        · show rdP (wrP mN o (cntF fld) _) o fld = _
          rw [rdP_wrP_fld _ _ (cnt_ne fld).symm]; exact hAN
        · rw [cpy_length (by omega) (by omega), hbl]
        · rw [hcnt]; omega
        · have ht := cpy_take (bs := bs) (sb := sb) (j := 0) (i := min len N) (by omega)
            (by omega)
          simp only [Nat.zero_add, List.take_zero, List.nil_append] at ht
          rw [hcnt, absRpascal, ht, setM]
          exact take_min_eq hsb
      · exact (PWrites.mono (W' := Foot o fld) (fun w hw => Or.inl hw) hWN).wrP
          (q := o) (f := cntF fld) (Or.inr rfl) _
      · show rdP (wrP mN o (cntF fld) _) o fld = _
        rw [rdP_wrP_fld _ _ (cnt_ne fld).symm]; exact hAN)
  subst hsbd
  exact ⟨m', hcall, hPm⟩


/-- `AddStrptr`'s frame. -/
def frA (o : Path) (sv kk n i j : Value) : Env :=
  [("row", .ptr o), ("s", sv), ("_k", kk), ("_n", n), ("_i", i), ("_j", j)]

theorem frA_set_k (o : Path) (sv kk n i j k' : Value) :
    (frA o sv kk n i j).set "_k" k' = frA o sv k' n i j := rfl
theorem frA_set_n (o : Path) (sv kk n i j n' : Value) :
    (frA o sv kk n i j).set "_n" n' = frA o sv kk n' i j := rfl
theorem frA_set_i (o : Path) (sv kk n i j i' : Value) :
    (frA o sv kk n i j).set "_i" i' = frA o sv kk n i' j := rfl
theorem frA_set_j (o : Path) (sv kk n i j j' : Value) :
    (frA o sv kk n i j).set "_j" j' = frA o sv kk n i j' := rfl

/-- **`AddStrptr` runs**: the array holds the copy from the count, the count
is `k + min len (N - k)`. -/
theorem addStrptr_core
    (hlk : lookupFun p (names owner fld).addStrptr
      = .ok (addStrptrDef (names owner fld) owner fld N))
    (hN : N < 256) {m : Mem} {o : Path} {bs : Str} {k : UInt8}
    (hA : rdP m o fld = some (.arr (bs.map .u8))) (hc : rdP m o (cntF fld) = some (.u8 k))
    (hI : RpascalInv N bs k.toNat) {P : Path} {off len : Nat} {src : Str}
    (hP : readMem m P = some (.arr (src.map .u8))) (hb : off + len ≤ src.length)
    (hl : len < 2 ^ 32) (hal : P = fldPath o fld → off + len ≤ k.toNat ∨ k.toNat ≤ off)
    (d : Nat) :
    ∃ m', callAt p d m (names owner fld).addStrptr [.ptr o, .span P off len] = .ok (m', none) ∧
      Rep fld N m' o (addStrM N (absRpascal bs k.toNat) (spanBytes src off len)) ∧
      PWrites (Foot o fld) m m' ∧
      rdP m' o fld = some (.arr ((cpy bs (spanBytes src off len) k.toNat
        (min len (N - k.toNat))).map .u8)) := by
  have hsb := spanBytes_length hb
  generalize hsbd : spanBytes src off len = sb at hsb
  have hbl := hI.size
  have hkN := hI.count
  generalize hn' : min len (N - k.toNat) = n'
  have hn'le : n' ≤ N - k.toNat := by rw [← hn']; exact Nat.min_le_right _ _
  have hn'len : n' ≤ len := by rw [← hn']; exact Nat.min_le_left _ _
  have hN32 : (UInt32.ofNat N).toNat = N :=
    UInt32.toNat_ofNat_of_lt' (show N < 4294967296 by omega)
  have hl32 : (UInt32.ofNat len).toNat = len := UInt32.toNat_ofNat_of_lt' hl
  have hn32 : (UInt32.ofNat n').toNat = n' :=
    UInt32.toNat_ofNat_of_lt' (show n' < 4294967296 by omega)
  have hk32 : k.toUInt32.toNat = k.toNat := by simp
  have hr32 : (UInt32.ofNat N - k.toUInt32).toNat = N - k.toNat := by
    rw [UInt32.toNat_sub_of_le]
    · simp; omega
    · rw [UInt32.le_iff_toNat_le]; simp; omega
  have hfr : buildFrame m (addStrptrDef (names owner fld) owner fld N) [.ptr o, .span P off len]
      = .ok (frA o (.span P off len) (.u32 0) (.u32 0) (.u32 0) (.u32 0)) := rfl
  let sv : Value := .span P off len
  let I : Nat → CSubset.Store → Prop := fun i σ => ∃ mi iv jv,
    σ = mi.toStore (frA o sv (.u32 k.toUInt32) (.u32 (UInt32.ofNat n')) iv jv) ∧
    rdP mi o fld = some (.arr ((cpy bs sb k.toNat i).map .u8)) ∧
    PWrites (· = fldPath o fld) m mi
  obtain ⟨m', hcall, hPm⟩ := callAt_none (P := fun m' =>
      Rep fld N m' o (addStrM N (absRpascal bs k.toNat) sb) ∧ PWrites (Foot o fld) m m' ∧
      rdP m' o fld = some (.arr ((cpy bs sb k.toNat n').map .u8))) hlk hfr rfl (by
    simp only [Templates.Smallstr.tmpN, Templates.Smallstr.tmpI, Templates.Smallstr.tmpK,
      Templates.Smallstr.tmpJ, Templates.Smallstr.rdv, Templates.Smallstr.parS,
      Templates.Smallstr.rowFld]
    -- `_k = (uint32_t)row->n_f;`
    refine Amcc.Exec.s_var rfl (w := .u32 k.toUInt32)
      ((ev_cast (ev_pq (x := "row") rfl hc)).trans rfl) ?_
    rw [frA_set_k]
    -- `_n = (s).n;`
    refine Amcc.Exec.s_var rfl ((evalExpr_spanLen_ok (ev_var rfl)).trans (spanLenV_span _ _ _)) ?_
    rw [frA_set_n]
    -- `_n = ((_n < (N - _k)) ? _n : (N - _k));`
    have hsub : evalExpr (m.toStore (frA o sv (.u32 k.toUInt32) (.u32 (UInt32.ofNat len))
        (.u32 0) (.u32 0))) (.bin .sub (.lit (.u32 (UInt32.ofNat N))) (.rd (.var "_k")))
        = .ok (.u32 (UInt32.ofNat N - k.toUInt32)) :=
      ev_bin_ok (by decide) (by decide) rfl (ev_var rfl) rfl
    have hlt : evalExpr (m.toStore (frA o sv (.u32 k.toUInt32) (.u32 (UInt32.ofNat len))
        (.u32 0) (.u32 0)))
        (.bin .lt (.rd (.var "_n")) (.bin .sub (.lit (.u32 (UInt32.ofNat N))) (.rd (.var "_k"))))
        = .ok (.bool (decide (len < N - k.toNat))) := by
      refine (ev_bin_ok (by decide) (by decide) (ev_var rfl) hsub rfl).trans ?_
      simp [UInt32.lt_iff_toNat_lt, hl32, hr32]
    refine Amcc.Exec.s_var rfl (w := .u32 (UInt32.ofNat n')) ?_ ?_
    · rw [ev_cond hlt]
      by_cases h : len < N - k.toNat
      · simp only [h, decide_true, if_true]
        rw [← hn', Nat.min_eq_left (by omega)]; rfl
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [hsub, ← hn', Nat.min_eq_right (by omega)]
        congr 2
        apply UInt32.toNat_inj.mp
        rw [hr32, UInt32.toNat_ofNat_of_lt' (show N - k.toNat < 4294967296 by omega)]
    rw [frA_set_n]
    refine Amcc.Exec.ex_forN_inv (evalIndex_var rfl) I (fun i σ hi hIi => ?_)
      ⟨m, .u32 0, .u32 0, rfl, by rw [cpy_zero]; exact hA, PWrites.refl _ m⟩
      (fun σ' hIn => ?_)
    · obtain ⟨mi, iv, jv, rfl, hAi, hWi⟩ := hIi
      rw [hn32] at hi
      have hi32 : (UInt32.ofNat i).toNat = i :=
        UInt32.toNat_ofNat_of_lt' (show i < 4294967296 by omega)
      have hj32 : (k.toUInt32 + UInt32.ofNat i).toNat = k.toNat + i := by
        rw [UInt32.toNat_add, hk32, hi32]; exact Nat.mod_eq_of_lt (by omega)
      -- `_j = (_k + _i);`
      refine Amcc.Exec.s_var rfl (w := .u32 (k.toUInt32 + UInt32.ofNat i))
        (ev_bin_ok (by decide) (by decide) (ev_var rfl) (ev_var rfl) rfl) ?_
      -- `row->f[_j] = (s).p[_i];`
      have hlen : (k.toUInt32 + UInt32.ofNat i).toNat
          < ((cpy bs sb k.toNat i).map Value.u8).length := by
        rw [List.length_map, cpy_length (by omega) (by omega), hbl, hj32]; omega
      have he : evalExpr (mi.toStore (frA o sv (.u32 k.toUInt32) (.u32 (UInt32.ofNat n'))
          (.u32 (UInt32.ofNat i)) (.u32 (k.toUInt32 + UInt32.ofNat i))))
          (.spanAt (.rd (.var "s")) (.rd (.var "_i"))) = .ok (.u8 (sb.getD i 0)) := by
        rw [evalExpr_spanAt_ok (ev_var rfl) (ev_var rfl), ← hsbd]
        subst hsbd
        exact src_spanAt hP hb hA hc hWi hAi
          (fun e => (hal e).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
          (by omega) (by omega) hl _
      refine Amcc.Exec.ex_cons (x_set_fidx (x := "row") (i := "_j") rfl hAi rfl hlen he) ?_
      refine Amcc.Exec.ex_nil ⟨rfl, _, .u32 (UInt32.ofNat i), .u32 (k.toUInt32 + UInt32.ofNat i),
        rfl, ?_, hWi.wrP rfl _⟩
      rw [rdP_wrP_self (by rw [hAi]; rfl), hj32, ← List.map_set,
        cpy_succ (by omega) (by omega)]
    · obtain ⟨mN, iv, jv, rfl, hAN, hWN⟩ := hIn
      rw [hn32] at hAN
      have hcN : rdP mN o (cntF fld) = some (.u8 k) := by
        rw [← hc]
        exact hWN.2 _ (fun w hw => hw ▸ fldPath_ne_disjoint (cnt_ne fld).symm)
          (by unfold rdP at hc; rw [hc]; rfl)
      refine Amcc.Exec.ex_cons (x_set_pq (x := "row") (f := cntF fld) rfl hcN
        (w := .u8 (k.toUInt32 + UInt32.ofNat n').toUInt8)
        ((ev_cast (ev_bin_ok (by decide) (by decide) (ev_var rfl) (ev_var rfl) rfl)).trans rfl)) ?_
      refine Amcc.Exec.ex_nil ⟨rfl, ?_, ?_, ?_⟩
      · have hs32 : (k.toUInt32 + UInt32.ofNat n').toNat = k.toNat + n' := by
          rw [UInt32.toNat_add, hk32, hn32]; exact Nat.mod_eq_of_lt (by omega)
        have hcnt : ((k.toUInt32 + UInt32.ofNat n').toUInt8).toNat = k.toNat + n' := by
          rw [UInt32.toNat_toUInt8, hs32]; exact Nat.mod_eq_of_lt (by omega)
        refine ⟨cpy bs sb k.toNat n', (k.toUInt32 + UInt32.ofNat n').toUInt8, ?_,
          rdP_wrP_self (by rw [hcN]; rfl) _, ⟨?_, ?_⟩, ?_⟩
        · show rdP (wrP mN o (cntF fld) _) o fld = _
          rw [rdP_wrP_fld _ _ (cnt_ne fld).symm]; exact hAN
        · rw [cpy_length (by omega) (by omega), hbl]
        · rw [hcnt]; omega
        · have hkl : (bs.take k.toNat).length = k.toNat := by simp; omega
          have h1 := cpy_take (bs := bs) (sb := sb) (j := k.toNat) (i := n') (by omega)
            (by omega)
          have h2 : (bs.take k.toNat ++ sb).take N = bs.take k.toNat ++ sb.take n' := by
            rw [List.take_append, hkl,
              List.take_of_length_le (show (bs.take k.toNat).length ≤ N by omega), ← hn',
              take_min_eq hsb]
          rw [hcnt, absRpascal, h1, addStrM, absRpascal, h2]
      · exact (PWrites.mono (W' := Foot o fld) (fun w hw => Or.inl hw) hWN).wrP
          (q := o) (f := cntF fld) (Or.inr rfl) _
      · show rdP (wrP mN o (cntF fld) _) o fld = _
        rw [rdP_wrP_fld _ _ (cnt_ne fld).symm]; exact hAN)
  subst hsbd hn'
  exact ⟨m', hcall, hPm⟩


theorem spanBytes_congr {X Y : Str} {off len : Nat}
    (h : ∀ q, off ≤ q → q < off + len → X[q]? = Y[q]?) :
    spanBytes X off len = spanBytes Y off len := by
  apply List.ext_getElem?
  intro t
  simp only [spanBytes, List.getElem?_take, List.getElem?_drop]
  by_cases ht : t < len
  · rw [if_pos ht, if_pos ht, h (off + t) (by omega) (by omega)]
  · rw [if_neg ht, if_neg ht]

/-! ## Statements -/

/-- **`Getary()`**: the span of the field from 0 of the string's length;
memory unchanged. -/
theorem getary_spec
    (hlk : lookupFun p (names owner fld).getary = .ok (getaryDef (names owner fld) owner fld))
    {m : Mem} {o : Path} {v : Str} (hR : Rep fld N m o v) (d : Nat) :
    callAt p d m (names owner fld).getary [.ptr o]
      = .ok (m, some (.span (fldPath o fld) 0 v.length)) := by
  obtain ⟨bs, k, hA, hc, hI, rfl⟩ := hR
  have hfr : buildFrame m (getaryDef (names owner fld) owner fld) [.ptr o]
      = .ok [("row", .ptr o)] := rfl
  have hx : (m.toStore [("row", .ptr o)]).getLocal "row" = some (.ptr o) := rfl
  have hP : (m.toStore [("row", .ptr o)]).readPath (fldPath o fld)
      = some (.arr (bs.map .u8)) := by rw [readMem_toStore]; exact hA
  refine callAt_ret_read hlk hfr rfl ?_ d
  show evalExpr _ (.spanOf (.fld (.deref "row") fld) (.lit (.u32 0))
    (.cast .u32 (.rd (.fld (.deref "row") (cntF fld))))) = _
  rw [evalExpr_spanOf_ok (resolve_rowFld hx hP) rfl (ev_cast (ev_pq (x := "row") rfl hc)),
    absRpascal_length hI]
  have := spanOfLoc_ok (o := 0) (n := k.toUInt32) hP
    (by rw [List.length_map, hI.size]; have := hI.count; simp; omega)
  simpa using this

/-- The span `Getary` returns reads the string. -/
theorem getary_rep {m : Mem} {o : Path} {v : Str} (hR : Rep fld N m o v) :
    SpanRep m (fldPath o fld) 0 v.length v := by
  have h := rep_spanRep hR (a := 0) (b := v.length) (by omega)
  simpa using h

/-- **`Getary` returns exactly the value**: a span of length `|v|` whose byte
`i` is `v[i]`. -/
theorem getary_value
    (hlk : lookupFun p (names owner fld).getary = .ok (getaryDef (names owner fld) owner fld))
    {m : Mem} {o : Path} {v : Str} (hR : Rep fld N m o v) (loc : Env) (d : Nat) :
    ∃ sp, callAt p d m (names owner fld).getary [.ptr o] = .ok (m, some sp) ∧
      spanLenV sp = .ok (.u32 (UInt32.ofNat v.length)) ∧
      ∀ i : UInt32, i.toNat < v.length →
        spanAtV (m.toStore loc) sp (.u32 i) = .ok (.u8 (v.getD i.toNat 0)) :=
  ⟨_, getary_spec hlk hR d, rfl, fun _ hi => spanRep_spanAt (getary_rep hR) loc hi⟩

/-- **`SetStrptr(s)`**: the row holds `s.take N`; only the row's array and
count byte are written. Any source, the row's own field included. -/
theorem setStrptr_spec
    (hlk : lookupFun p (names owner fld).setStrptr
      = .ok (setStrptrDef (names owner fld) owner fld N))
    (hN : N < 256) {m : Mem} {o : Path} {v : Str} (hR : Rep fld N m o v)
    {P : Path} {off len : Nat} {s : Str} (hS : SpanRep m P off len s) (d : Nat) :
    ∃ m', callAt p d m (names owner fld).setStrptr [.ptr o, .span P off len] = .ok (m', none) ∧
      Rep fld N m' o (setM N s) ∧ PWrites (Foot o fld) m m' := by
  obtain ⟨bs, k, hA, hc, hI, rfl⟩ := hR
  obtain ⟨src, hP, hb, hl, rfl⟩ := hS
  obtain ⟨m', h1, h2, h3, -⟩ := setStrptr_core hlk hN hA hc hI hP hb hl d
  exact ⟨m', h1, h2, h3⟩

/-- **`AddStrptr(s)`**: the row holds `(v ++ s).take N`; only the row's array
and count byte are written. A source in the row's own field lies within the
value or past it. -/
theorem addStrptr_spec
    (hlk : lookupFun p (names owner fld).addStrptr
      = .ok (addStrptrDef (names owner fld) owner fld N))
    (hN : N < 256) {m : Mem} {o : Path} {v : Str} (hR : Rep fld N m o v)
    {P : Path} {off len : Nat} {s : Str} (hS : SpanRep m P off len s)
    (hal : P = fldPath o fld → off + len ≤ v.length ∨ v.length ≤ off) (d : Nat) :
    ∃ m', callAt p d m (names owner fld).addStrptr [.ptr o, .span P off len] = .ok (m', none) ∧
      Rep fld N m' o (addStrM N v s) ∧ PWrites (Foot o fld) m m' := by
  obtain ⟨bs, k, hA, hc, hI, rfl⟩ := hR
  obtain ⟨src, hP, hb, hl, rfl⟩ := hS
  rw [absRpascal_length hI] at hal
  obtain ⟨m', h1, h2, h3, -⟩ := addStrptr_core hlk hN hA hc hI hP hb hl hal d
  exact ⟨m', h1, h2, h3⟩

/-! ## Requirement properties (arithmetic in `Nat`) -/

/-- **After `SetStrptr(s)` the value is `s`, clipped to `N`**: a prefix of `s`
of length `min |s| N`. -/
theorem setStrptr_value
    (hlk : lookupFun p (names owner fld).setStrptr
      = .ok (setStrptrDef (names owner fld) owner fld N))
    (hN : N < 256) {m : Mem} {o : Path} {v : Str} (hR : Rep fld N m o v)
    {P : Path} {off len : Nat} {s : Str} (hS : SpanRep m P off len s) (d : Nat) :
    ∃ m' v', callAt p d m (names owner fld).setStrptr [.ptr o, .span P off len]
        = .ok (m', none) ∧
      Rep fld N m' o v' ∧ v' <+: s ∧ v'.length = min s.length N := by
  obtain ⟨m', h1, h2, -⟩ := setStrptr_spec hlk hN hR hS d
  refine ⟨m', _, h1, h2, List.take_prefix _ _, ?_⟩
  simp only [setM, List.length_take]; omega

/-- **After `AddStrptr(s)` the value is `v ++ s`, clipped to `N`**: it extends
`v`, is a prefix of `v ++ s`, and its length is `min (|v| + |s|) N`. -/
theorem addStrptr_value
    (hlk : lookupFun p (names owner fld).addStrptr
      = .ok (addStrptrDef (names owner fld) owner fld N))
    (hN : N < 256) {m : Mem} {o : Path} {v : Str} (hR : Rep fld N m o v)
    {P : Path} {off len : Nat} {s : Str} (hS : SpanRep m P off len s)
    (hal : P = fldPath o fld → off + len ≤ v.length ∨ v.length ≤ off) (d : Nat) :
    ∃ m' v', callAt p d m (names owner fld).addStrptr [.ptr o, .span P off len]
        = .ok (m', none) ∧
      Rep fld N m' o v' ∧ v <+: v' ∧ v' <+: v ++ s ∧
      v'.length = min (v.length + s.length) N := by
  have hv := hR.length_le
  obtain ⟨m', h1, h2, -⟩ := addStrptr_spec hlk hN hR hS hal d
  refine ⟨m', _, h1, h2, ?_, List.take_prefix _ _, ?_⟩
  · simp only [addStrM, List.take_append, List.take_of_length_le hv]
    exact List.prefix_append _ _
  · simp only [addStrM, List.length_take, List.length_append]; omega

/-- **`SetStrptr` leaves a source outside the row's field as it was**: the
span reads the same bytes after the call. -/
theorem setStrptr_src
    (hlk : lookupFun p (names owner fld).setStrptr
      = .ok (setStrptrDef (names owner fld) owner fld N))
    (hN : N < 256) {m : Mem} {o : Path} {v : Str} (hR : Rep fld N m o v)
    {P : Path} {off len : Nat} {s : Str} (hS : SpanRep m P off len s)
    (hne : P ≠ fldPath o fld) (d : Nat) :
    ∃ m', callAt p d m (names owner fld).setStrptr [.ptr o, .span P off len] = .ok (m', none) ∧
      SpanRep m' P off len s := by
  obtain ⟨bs, k, hA, hc, hI, rfl⟩ := hR
  obtain ⟨src, hP, hb, hl, rfl⟩ := hS
  obtain ⟨m', h1, -, hW, -⟩ := setStrptr_core hlk hN hA hc hI hP hb hl d
  rcases src_cases hP hA hc with e | ⟨hd1, hd2⟩
  · exact absurd e hne
  · refine ⟨m', h1, src, ?_, hb, hl, rfl⟩
    rw [hW.2 P (fun w hw => hw.elim (fun e => e ▸ hd1) (fun e => e ▸ hd2)) (by rw [hP]; rfl)]
    exact hP

/-- **`AddStrptr` leaves its source as it was**, the row's own value
included: the span reads the same bytes after the call. -/
theorem addStrptr_src
    (hlk : lookupFun p (names owner fld).addStrptr
      = .ok (addStrptrDef (names owner fld) owner fld N))
    (hN : N < 256) {m : Mem} {o : Path} {v : Str} (hR : Rep fld N m o v)
    {P : Path} {off len : Nat} {s : Str} (hS : SpanRep m P off len s)
    (hsrc : P = fldPath o fld → off + len ≤ v.length) (d : Nat) :
    ∃ m', callAt p d m (names owner fld).addStrptr [.ptr o, .span P off len] = .ok (m', none) ∧
      SpanRep m' P off len s := by
  obtain ⟨bs, k, hA, hc, hI, rfl⟩ := hR
  obtain ⟨src, hP, hb, hl, rfl⟩ := hS
  rw [absRpascal_length hI] at hsrc
  obtain ⟨m', h1, -, hW, hA'⟩ :=
    addStrptr_core hlk hN hA hc hI hP hb hl (fun e => Or.inl (hsrc e)) d
  refine ⟨m', h1, ?_⟩
  rcases src_cases hP hA hc with rfl | ⟨hd1, hd2⟩
  · have hsrc' : src = bs := by
      unfold rdP at hA
      rw [hP] at hA
      exact map_u8_inj (by injection hA with h; injection h)
    subst hsrc'
    have hk := hsrc rfl
    refine ⟨_, hA', ?_, hl, ?_⟩
    · rw [cpy_length (by have := hI.size; have := hI.count; omega)
        (by rw [spanBytes_length hb]; omega)]
      exact hb
    · exact spanBytes_congr (fun q _ hq => cpy_get_lt (by omega)
        (by have := hI.size; have := hI.count; omega))
  · refine ⟨src, ?_, hb, hl, rfl⟩
    rw [hW.2 P (fun w hw => hw.elim (fun e => e ▸ hd1) (fun e => e ▸ hd2)) (by rw [hP]; rfl)]
    exact hP

/-- **`AddStrptr` never alters the bytes before the count.** -/
theorem addStrptr_keeps_prefix
    (hlk : lookupFun p (names owner fld).addStrptr
      = .ok (addStrptrDef (names owner fld) owner fld N))
    (hN : N < 256) {m : Mem} {o : Path} {v : Str} (hR : Rep fld N m o v)
    {P : Path} {off len : Nat} {s : Str} (hS : SpanRep m P off len s)
    (hal : P = fldPath o fld → off + len ≤ v.length ∨ v.length ≤ off) (d : Nat) :
    ∃ m', callAt p d m (names owner fld).addStrptr [.ptr o, .span P off len] = .ok (m', none) ∧
      ∀ i < v.length, readMem m' (Inlary.elemP o fld i) = readMem m (Inlary.elemP o fld i) := by
  obtain ⟨bs, k, hA, hc, hI, rfl⟩ := hR
  obtain ⟨src, hP, hb, hl, rfl⟩ := hS
  rw [absRpascal_length hI] at hal ⊢
  obtain ⟨m', h1, -, -, hA'⟩ := addStrptr_core hlk hN hA hc hI hP hb hl hal d
  refine ⟨m', h1, fun i hi => ?_⟩
  rw [readMem_elemP, readMem_elemP, hA', hA]
  simp only [Option.bind_some, Value.getStep, List.getElem?_map]
  rw [cpy_get_lt hi (by have := hI.size; have := hI.count; omega)]

/-! ## Aliasing: the source is the row's own string -/

/-- **`SetStrptr` from a part of its own string**: the value becomes that
part. -/
theorem setStrptr_self
    (hlk : lookupFun p (names owner fld).setStrptr
      = .ok (setStrptrDef (names owner fld) owner fld N))
    (hN : N < 256) {m : Mem} {o : Path} {v : Str} (hR : Rep fld N m o v)
    {a b : Nat} (hab : a + b ≤ v.length) (d : Nat) :
    ∃ m', callAt p d m (names owner fld).setStrptr [.ptr o, .span (fldPath o fld) a b]
        = .ok (m', none) ∧
      Rep fld N m' o ((v.drop a).take b) ∧ PWrites (Foot o fld) m m' := by
  have hv := hR.length_le
  obtain ⟨m', h1, h2, h3⟩ := setStrptr_spec hlk hN hR (rep_spanRep hR hab) d
  refine ⟨m', h1, ?_, h3⟩
  rwa [setM, List.take_of_length_le (by simp; omega)] at h2

/-- **`SetStrptr(Getary())` changes nothing in the value.** -/
theorem setStrptr_getary
    (hlk : lookupFun p (names owner fld).setStrptr
      = .ok (setStrptrDef (names owner fld) owner fld N))
    (hN : N < 256) {m : Mem} {o : Path} {v : Str} (hR : Rep fld N m o v) (d : Nat) :
    ∃ m', callAt p d m (names owner fld).setStrptr [.ptr o, .span (fldPath o fld) 0 v.length]
        = .ok (m', none) ∧ Rep fld N m' o v := by
  obtain ⟨m', h1, h2, -⟩ := setStrptr_self hlk hN hR (a := 0) (b := v.length) (by omega) d
  refine ⟨m', h1, ?_⟩
  simpa using h2

/-- **`AddStrptr` from a part of its own string**: the part is appended,
clipped at `N`, and the part reads the same bytes after the call. -/
theorem addStrptr_self
    (hlk : lookupFun p (names owner fld).addStrptr
      = .ok (addStrptrDef (names owner fld) owner fld N))
    (hN : N < 256) {m : Mem} {o : Path} {v : Str} (hR : Rep fld N m o v)
    {a b : Nat} (hab : a + b ≤ v.length) (d : Nat) :
    ∃ m', callAt p d m (names owner fld).addStrptr [.ptr o, .span (fldPath o fld) a b]
        = .ok (m', none) ∧
      Rep fld N m' o ((v ++ (v.drop a).take b).take N) ∧
      SpanRep m' (fldPath o fld) a b ((v.drop a).take b) ∧ PWrites (Foot o fld) m m' := by
  obtain ⟨m1, c1, r1, w1⟩ := addStrptr_spec hlk hN hR (rep_spanRep hR hab)
    (fun _ => Or.inl hab) d
  obtain ⟨m2, c2, s2⟩ := addStrptr_src hlk hN hR (rep_spanRep hR hab) (fun _ => hab) d
  rw [c1] at c2
  cases c2
  exact ⟨m1, c1, r1, s2, w1⟩

end Amcc.Gen.Smallstr
