import Amcc.Gen.SmallstrStrptr
import Amcc.Templates.Varlen

/-!
# `Varlen`: the five calls on a row's tail

Card `varlen`. A `Varlen` field `f` of capacity `K` on struct `C` is the
array `uint8_t f[K]` and the count `uint32_t n_f`, both on the row
(`Templates/Varlen.lean`). `Rep f K m o v` says the row at `o` holds the
tail `v`: the array is `K` bytes, the count is `|v| ≤ K`, and the first
`|v|` bytes are `v`.

* `init_spec`, `init_rep`, `init_writes`: `Init` sets the count to 0; the row
  holds `[]`; only the count is written.
* `n_spec`: `N` returns `|v|`. `addr_spec`: `Addr` returns element 0's path.
* `getary_spec`, `getary_rep`: `Getary` returns a span reading `v`.
* `readStrptr_spec`: `ReadStrptrMaybe(s)` returns `|s| ≤ K`, and the row
  holds `readM K v s` (`s` when it fits, else `v`), for any source, the
  row's own field included; only the row's `f` and `n_f` are written.

Laws `n_init`, `readStrptr_getary`, `rep_length_le`; requirement properties
`readStrptr_ok`, `readStrptr_long`, `readStrptr_src`, `readStrptr_self`.
The copy loop is `Smallstr.setStrptr_core`'s, by `ex_forN_inv` with the
invariant "the array is `cpy bs sb 0 i`", over a `u32` count.
-/

namespace Amcc.Gen.Varlen

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Templates.Varlen (names initDef sizeDef addrDef getaryDef readStrptrDef)
open Amcc.Gen.Smallstr (cntF cnt_ne Foot SpanRep spanBytes cpy cpy_zero cpy_length cpy_succ
  cpy_get_lt cpy_get_ge cpy_take spanRep_spanAt spanBytes_length spanBytes_getD resolve_rowFld
  ev_cond map_u8_inj readMem_append getPath_arrU8 prefix_of_overlaps path_ext x_set_fidx
  frS frS_set_n frS_set_i spanBytes_congr)

/-- A tail's bytes. -/
abbrev Str := List UInt8

/-! ## The model and the representation -/

/-- `ReadStrptrMaybe(s)` on the value: `s` when it fits, else unchanged. -/
def readM (K : Nat) (v s : Str) : Str := if s.length ≤ K then s else v

theorem names_count (owner fld : Ident) : (names owner fld).count = cntF fld := rfl

/-- **The row at `o` holds the tail `v`** in its field `fld` of capacity `K`. -/
def Rep (fld : Ident) (K : Nat) (m : Mem) (o : Path) (v : Str) : Prop :=
  ∃ (bs : Str) (k : UInt32), rdP m o fld = some (.arr (bs.map .u8)) ∧
    rdP m o (cntF fld) = some (.u32 k) ∧ bs.length = K ∧ k.toNat ≤ K ∧ bs.take k.toNat = v

variable {owner fld : Ident} {K : Nat} {p : Program}

theorem take_length_eq {bs : Str} {k K : Nat} (hl : bs.length = K) (hk : k ≤ K) :
    (bs.take k).length = k := by
  simp only [List.length_take]; omega

/-- **The tail is within the capacity.** -/
theorem rep_length_le {m : Mem} {o : Path} {v : Str} (hR : Rep fld K m o v) : v.length ≤ K := by
  obtain ⟨bs, k, -, -, hl, hk, rfl⟩ := hR
  rw [take_length_eq hl hk]; exact hk

theorem rep_bound {m : Mem} {o : Path} {v : Str} (hR : Rep fld K m o v) : v.length < 2 ^ 32 := by
  obtain ⟨bs, k, -, -, hl, hk, rfl⟩ := hR
  rw [take_length_eq hl hk]; exact k.toNat_lt

/-- A sub-span of the tail reads that part of it. -/
theorem rep_spanRep {m : Mem} {o : Path} {v : Str} (hR : Rep fld K m o v) {a b : Nat}
    (hab : a + b ≤ v.length) : SpanRep m (fldPath o fld) a b ((v.drop a).take b) := by
  have hb : b < 2 ^ 32 := by have := rep_bound hR; omega
  obtain ⟨bs, k, hA, -, hl, hk, rfl⟩ := hR
  rw [take_length_eq hl hk] at hab
  refine ⟨bs, hA, by omega, hb, ?_⟩
  simp only [spanBytes, List.drop_take]
  rw [List.take_take, Nat.min_eq_left (by omega)]

/-! ## `Init`, `N`, `Addr`, `Getary` -/

/-- **`Init()`**: the count is 0. -/
theorem init_spec (hlk : lookupFun p (names owner fld).init = .ok (initDef (names owner fld) owner))
    {m : Mem} {o : Path} {w0 : Value} (hc : rdP m o (cntF fld) = some w0) (d : Nat) :
    callAt p d m (names owner fld).init [.ptr o] = .ok (wrP m o (cntF fld) (.u32 0), none) := by
  have hfr : buildFrame m (initDef (names owner fld) owner) [.ptr o] = .ok [("row", .ptr o)] := rfl
  have hx : ∀ cc,
      execAt p cc (initDef (names owner fld) owner).body (m.toStore [("row", .ptr o)]) =
      .ok ((wrP m o (cntF fld) (.u32 0)).toStore [("row", .ptr o)], .normal) := fun cc =>
    x_set_pq (x := "row") rfl hc rfl
  simp only [callAt, hlk, hfr, execStmt_of_forall hx d, bind, Except.bind]
  rfl

/-- After `Init`, the row holds `[]`: any `K` bytes with a count of 0. -/
theorem init_rep {m : Mem} {o : Path} {bs : Str} (hA : rdP m o fld = some (.arr (bs.map .u8)))
    (hlen : bs.length = K) {w0 : Value} (hc : rdP m o (cntF fld) = some w0) :
    Rep fld K (wrP m o (cntF fld) (.u32 0)) o [] := by
  have hc' : rdP (wrP m o (cntF fld) (.u32 0)) o (cntF fld) = some (.u32 0) :=
    rdP_wrP_self (by rw [hc]; rfl) _
  refine ⟨bs, 0, ?_, hc', hlen, by simp, by simp⟩
  rw [rdP_wrP_fld _ _ (cnt_ne fld).symm]; exact hA

/-- `Init`'s footprint: the count. -/
theorem init_writes (m : Mem) (o : Path) (w : Value) :
    PWrites (Foot o fld) m (wrP m o (cntF fld) w) :=
  (PWrites.refl (Foot o fld) m).wrP (q := o) (f := cntF fld) (Or.inr rfl) w

/-- **`N()`**: the length of the tail; memory unchanged. -/
theorem n_spec (hlk : lookupFun p (names owner fld).size = .ok (sizeDef (names owner fld) owner))
    {m : Mem} {o : Path} {v : Str} (hR : Rep fld K m o v) (d : Nat) :
    callAt p d m (names owner fld).size [.ptr o] = .ok (m, some (.u32 (UInt32.ofNat v.length))) := by
  obtain ⟨bs, k, -, hc, hl, hk, rfl⟩ := hR
  rw [take_length_eq hl hk, UInt32.ofNat_toNat]
  exact callAt_ret_read hlk rfl rfl (ev_pq (x := "row") rfl hc) d

/-- **`Addr()`**: the path of element 0 of the tail; memory unchanged. -/
theorem addr_spec (hlk : lookupFun p (names owner fld).addr = .ok (addrDef (names owner fld) owner fld))
    {m : Mem} {o : Path} {v : Str} (hR : Rep fld K m o v) (hK : 0 < K) (d : Nat) :
    callAt p d m (names owner fld).addr [.ptr o] = .ok (m, some (.ptr (Inlary.elemP o fld 0))) := by
  obtain ⟨bs, k, hA, -, hl, -, -⟩ := hR
  have hx : (m.toStore [("row", .ptr o)]).getLocal "row" = some (.ptr o) := rfl
  have hP : (m.toStore [("row", .ptr o)]).readPath (fldPath o fld)
      = some (.arr (bs.map .u8)) := readPath_of_readMem hA
  refine callAt_ret_read hlk rfl rfl ?_ d
  have hr := resolve_rowFld hx hP
  have h0 : 0 < (bs.map Value.u8).length := by rw [List.length_map]; omega
  have hi : resolve (m.toStore [("row", .ptr o)]) (.idx (.fld (.deref "row") fld) (.lit 0))
      = .ok (.glb (Inlary.elemP o fld 0)) := by
    rw [resolve.eq_def]
    simp only [evalIndex, bind, Except.bind, hr, hP, h0, if_true]
    simp [fldPath, Inlary.elemP]
  show evalExpr (m.toStore [("row", .ptr o)]) (.addr (.idx (.fld (.deref "row") fld) (.lit 0))) = _
  simp only [evalExpr, hi, bind, Except.bind]

/-- **`Getary()`**: the span of the field from 0 of the tail's length;
memory unchanged. -/
theorem getary_spec
    (hlk : lookupFun p (names owner fld).getary = .ok (getaryDef (names owner fld) owner fld))
    {m : Mem} {o : Path} {v : Str} (hR : Rep fld K m o v) (d : Nat) :
    callAt p d m (names owner fld).getary [.ptr o]
      = .ok (m, some (.span (fldPath o fld) 0 v.length)) := by
  obtain ⟨bs, k, hA, hc, hl, hk, rfl⟩ := hR
  have hx : (m.toStore [("row", .ptr o)]).getLocal "row" = some (.ptr o) := rfl
  have hP : (m.toStore [("row", .ptr o)]).readPath (fldPath o fld)
      = some (.arr (bs.map .u8)) := readPath_of_readMem hA
  rw [take_length_eq hl hk]
  refine callAt_ret_read hlk rfl rfl ?_ d
  show evalExpr (m.toStore [("row", .ptr o)]) (.spanOf (.fld (.deref "row") fld) (.lit (.u32 0))
    (.rd (.fld (.deref "row") (cntF fld)))) = _
  rw [evalExpr_spanOf_ok (resolve_rowFld hx hP) rfl (ev_pq (x := "row") rfl hc)]
  have := spanOfLoc_ok (o := 0) (n := k) hP (by rw [List.length_map]; simp; omega)
  simpa using this

/-- The span `Getary` returns reads the tail. -/
theorem getary_rep {m : Mem} {o : Path} {v : Str} (hR : Rep fld K m o v) :
    SpanRep m (fldPath o fld) 0 v.length v := by
  have h := rep_spanRep hR (a := 0) (b := v.length) (by omega)
  simpa using h

/-! ## `ReadStrptrMaybe` -/

theorem getPath_u32 {b : UInt32} : ∀ {rest : List PathStep} {w : Value},
    (Value.u32 b).getPath rest = some w → rest = [] ∧ w = .u32 b
  | [], w, h => by simp only [Value.getPath, Option.some.injEq] at h; exact ⟨rfl, h.symm⟩
  | s :: _, _, h => by cases s <;> simp [Value.getPath, Value.getStep] at h

/-- **A source array beside the row's tail is the tail's array or apart from
it**, and apart from the count. -/
theorem src_cases {m : Mem} {o : Path} {P : Path} {src bs : Str} {k : UInt32}
    (hP : readMem m P = some (.arr (src.map .u8)))
    (hA : rdP m o fld = some (.arr (bs.map .u8))) (hc : rdP m o (cntF fld) = some (.u32 k)) :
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
      · have hPe : P = ⟨(fldPath o fld).root, (fldPath o fld).steps ++ r⟩ := path_ext hr.symm hs
        have h1 := readMem_append m (fldPath o fld) r
        rw [← hPe, hP, hA] at h1
        simp only [Option.bind_some] at h1
        rcases getPath_arrU8 h1.symm with rfl | ⟨j, b, -, hw⟩
        · exact e (hPe.trans (by simp))
        · cases hw
      · have hFe : fldPath o fld = ⟨P.root, P.steps ++ r⟩ := path_ext hr hs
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
        obtain ⟨-, hw⟩ := getPath_u32 h1.symm
        cases hw
      · have hFe : fldPath o (cntF fld) = ⟨P.root, P.steps ++ r⟩ := path_ext hr hs
        have h1 := readMem_append m P r
        rw [← hFe, hP, hc] at h1
        simp only [Option.bind_some] at h1
        rcases getPath_arrU8 h1.symm with rfl | ⟨j, b, -, hw⟩
        · cases h1
        · cases hw

/-- What the source span reads in round `i` of the copy into `bs`. -/
theorem src_read {m mi : Mem} {o P : Path} {bs src sb : Str} {k : UInt32} {i q : Nat}
    (hP : readMem m P = some (.arr (src.map .u8)))
    (hA : rdP m o fld = some (.arr (bs.map .u8))) (hc : rdP m o (cntF fld) = some (.u32 k))
    (hW : PWrites (· = fldPath o fld) m mi)
    (hAi : rdP mi o fld = some (.arr ((cpy bs sb 0 i).map .u8)))
    (hq : P = fldPath o fld → i ≤ q) (h1 : i ≤ bs.length) (h2 : i ≤ sb.length) :
    ∃ X : Str, readMem mi P = some (.arr (X.map .u8)) ∧ X[q]? = src[q]? := by
  rcases src_cases hP hA hc with rfl | ⟨hd, -⟩
  · have hsrc : src = bs := by
      unfold rdP at hA
      rw [hP] at hA
      exact map_u8_inj (by injection hA with h; injection h)
    subst hsrc
    exact ⟨_, hAi, cpy_get_ge (by have := hq rfl; omega) (by omega) h2⟩
  · exact ⟨src, by rw [hW.2 P (fun w hw => hw ▸ hd) (by rw [hP]; rfl)]; exact hP, rfl⟩

/-- Round `i` reads byte `i` of the span. -/
theorem src_spanAt {m mi : Mem} {o P : Path} {bs src : Str} {k : UInt32} {i off len : Nat}
    (hP : readMem m P = some (.arr (src.map .u8))) (hb : off + len ≤ src.length)
    (hA : rdP m o fld = some (.arr (bs.map .u8))) (hc : rdP m o (cntF fld) = some (.u32 k))
    (hW : PWrites (· = fldPath o fld) m mi)
    (hAi : rdP mi o fld = some (.arr ((cpy bs (spanBytes src off len) 0 i).map .u8)))
    (h1 : i ≤ bs.length) (hi : i < len) (hl : len < 2 ^ 32) (loc : Env) :
    spanAtV (mi.toStore loc) (.span P off len) (.u32 (UInt32.ofNat i))
      = .ok (.u8 ((spanBytes src off len).getD i 0)) := by
  have hi32 : (UInt32.ofNat i).toNat = i :=
    UInt32.toNat_ofNat_of_lt' (show i < 4294967296 by omega)
  obtain ⟨X, hX, hXq⟩ := src_read (q := off + i) hP hA hc hW hAi (fun _ => by omega) h1
    (by rw [spanBytes_length hb]; omega)
  refine spanAtV_ok (readPath_of_readMem hX) (by rw [hi32]; exact hi) ?_
  rw [hi32, spanBytes_getD hi, List.getElem?_map, hXq, List.getElem?_eq_getElem (by omega)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show off + i < src.length by omega)]

/-- **`ReadStrptrMaybe` runs**: past the capacity it returns `false` having
written nothing; within it the array holds the copy, the count is `len`, and
it returns `true`. -/
theorem readStrptr_core
    (hlk : lookupFun p (names owner fld).readStrptr
      = .ok (readStrptrDef (names owner fld) owner fld K))
    (hK : K < 2 ^ 32) {m : Mem} {o : Path} {bs : Str} {k : UInt32}
    (hA : rdP m o fld = some (.arr (bs.map .u8))) (hc : rdP m o (cntF fld) = some (.u32 k))
    (hl0 : bs.length = K) {P : Path} {off len : Nat} {src : Str}
    (hP : readMem m P = some (.arr (src.map .u8))) (hb : off + len ≤ src.length)
    (hl : len < 2 ^ 32) (d : Nat) :
    ∃ m', callAt p d m (names owner fld).readStrptr [.ptr o, .span P off len]
        = .ok (m', some (.bool (decide (len ≤ K)))) ∧
      (len ≤ K → rdP m' o fld = some (.arr ((cpy bs (spanBytes src off len) 0 len).map .u8)) ∧
        rdP m' o (cntF fld) = some (.u32 (UInt32.ofNat len)) ∧ PWrites (Foot o fld) m m') ∧
      (K < len → m' = m) := by
  have hsb := spanBytes_length hb
  generalize hsbd : spanBytes src off len = sb at hsb
  have hK32 : (UInt32.ofNat K).toNat = K := UInt32.toNat_ofNat_of_lt' hK
  have hl32 : (UInt32.ofNat len).toNat = len := UInt32.toNat_ofNat_of_lt' hl
  have hfr : buildFrame m (readStrptrDef (names owner fld) owner fld K) [.ptr o, .span P off len]
      = .ok (frS o (.span P off len) (.u32 0) (.u32 0)) := rfl
  let I : Nat → CSubset.Store → Prop := fun i σ => ∃ mi iv,
    σ = mi.toStore (frS o (.span P off len) (.u32 (UInt32.ofNat len)) iv) ∧
    rdP mi o fld = some (.arr ((cpy bs sb 0 i).map .u8)) ∧ PWrites (· = fldPath o fld) m mi
  obtain ⟨m', v, hcall, hv, hPm⟩ := callAt_some (P := fun m' v => v = .bool (decide (len ≤ K)) ∧
      ((len ≤ K → rdP m' o fld = some (.arr ((cpy bs sb 0 len).map .u8)) ∧
        rdP m' o (cntF fld) = some (.u32 (UInt32.ofNat len)) ∧ PWrites (Foot o fld) m m') ∧
      (K < len → m' = m))) hlk hfr rfl (by
    simp only [Templates.Varlen.tmpN, Templates.Varlen.tmpI,
      Templates.Varlen.rdv, Templates.Varlen.parS, Templates.Varlen.rowFld]
    -- `_n = (s).n;`
    refine Amcc.Exec.s_var rfl ((evalExpr_spanLen_ok (ev_var rfl)).trans (spanLenV_span _ _ _)) ?_
    rw [frS_set_n]
    -- `if ((K < _n)) { return false; }`
    have hlt : evalExpr (m.toStore (frS o (.span P off len) (.u32 (UInt32.ofNat len)) (.u32 0)))
        (.bin .lt (.lit (.u32 (UInt32.ofNat K))) (.rd (.var "_n")))
        = .ok (.bool (decide (K < len))) := by
      refine (ev_bin_ok (by decide) (by decide) rfl (ev_var rfl) rfl).trans ?_
      simp [UInt32.lt_iff_toNat_lt, hl32, hK32]
    refine Amcc.Exec.ex_cond hlt ?_
    by_cases hKl : K < len
    · simp only [hKl, decide_true, if_true]
      refine Amcc.Exec.ex_ret (x_ret_some rfl) ⟨_, rfl, ?_, fun h => absurd h (by omega),
        fun _ => ?_⟩
      · simp only [decide_eq_false (show ¬ len ≤ K by omega)]
      · exact Mem.toStore_toMem _ _
    simp only [hKl, decide_false]
    refine Amcc.Exec.ex_skip ?_
    refine Amcc.Exec.ex_forN_inv (evalIndex_var rfl) I (fun i σ hi hIi => ?_)
      ⟨m, .u32 0, rfl, by rw [cpy_zero]; exact hA, PWrites.refl _ m⟩ (fun σ' hIn => ?_)
    · obtain ⟨mi, iv, rfl, hAi, hWi⟩ := hIi
      rw [hl32] at hi
      have hi32 : (UInt32.ofNat i).toNat = i :=
        UInt32.toNat_ofNat_of_lt' (show i < 4294967296 by omega)
      have hlen : (UInt32.ofNat i).toNat < ((cpy bs sb 0 i).map Value.u8).length := by
        rw [List.length_map, cpy_length (by omega) (by omega), hl0, hi32]; omega
      have he : evalExpr (mi.toStore (frS o (.span P off len) (.u32 (UInt32.ofNat len))
          (.u32 (UInt32.ofNat i)))) (.spanAt (.rd (.var "s")) (.rd (.var "_i")))
          = .ok (.u8 (sb.getD i 0)) := by
        rw [evalExpr_spanAt_ok (ev_var rfl) (ev_var rfl), ← hsbd]
        subst hsbd
        exact src_spanAt hP hb hA hc hWi hAi (by omega) hi hl _
      refine Amcc.Exec.ex_cons (x_set_fidx (x := "row") (i := "_i") rfl hAi rfl hlen he) ?_
      refine Amcc.Exec.ex_nil ⟨rfl, _, .u32 (UInt32.ofNat i), rfl, ?_, hWi.wrP rfl _⟩
      have hs := cpy_succ (bs := bs) (sb := sb) (j := 0) (i := i) (by omega) (by omega)
      simp only [Nat.zero_add] at hs
      rw [rdP_wrP_self (by rw [hAi]; rfl), hi32, ← List.map_set, hs]
    · obtain ⟨mN, iv, rfl, hAN, hWN⟩ := hIn
      rw [hl32] at hAN
      have hcN : rdP mN o (cntF fld) = some (.u32 k) := by
        rw [← hc]
        exact hWN.2 _ (fun w hw => hw ▸ fldPath_ne_disjoint (cnt_ne fld).symm)
          (by unfold rdP at hc; rw [hc]; rfl)
      refine Amcc.Exec.ex_cons (x_set_pq (x := "row") (f := cntF fld) rfl hcN
        (w := .u32 (UInt32.ofNat len)) (ev_var rfl)) ?_
      refine Amcc.Exec.ex_ret (x_ret_some rfl) ⟨_, rfl, ?_, fun _ => ⟨?_, ?_, ?_⟩,
        fun h => h.elim⟩
      · simp only [decide_eq_true (show len ≤ K by omega)]
      · show rdP (wrP mN o (cntF fld) _) o fld = _
        rw [rdP_wrP_fld _ _ (cnt_ne fld).symm]; exact hAN
      · exact rdP_wrP_self (by rw [hcN]; rfl) _
      · exact (PWrites.mono (W' := Foot o fld) (fun w hw => Or.inl hw) hWN).wrP
          (q := o) (f := cntF fld) (Or.inr rfl) _)
  subst hsbd hv
  exact ⟨m', hcall, hPm⟩

/-- **`ReadStrptrMaybe(s)`**: returns whether `s` fits, and the row holds
`readM K v s`; only the row's array and count are written. Any source, the
row's own field included. -/
theorem readStrptr_spec
    (hlk : lookupFun p (names owner fld).readStrptr
      = .ok (readStrptrDef (names owner fld) owner fld K))
    (hK : K < 2 ^ 32) {m : Mem} {o : Path} {v : Str} (hR : Rep fld K m o v)
    {P : Path} {off len : Nat} {s : Str} (hS : SpanRep m P off len s) (d : Nat) :
    ∃ m', callAt p d m (names owner fld).readStrptr [.ptr o, .span P off len]
        = .ok (m', some (.bool (decide (s.length ≤ K)))) ∧
      Rep fld K m' o (readM K v s) ∧ PWrites (Foot o fld) m m' := by
  obtain ⟨bs, k, hA, hc, hl0, hk, rfl⟩ := hR
  obtain ⟨src, hP, hb, hl, rfl⟩ := hS
  obtain ⟨m', h1, h2, h3⟩ := readStrptr_core hlk hK hA hc hl0 hP hb hl d
  rw [spanBytes_length hb]
  refine ⟨m', h1, ?_⟩
  by_cases hlK : len ≤ K
  · obtain ⟨hA', hc', hW⟩ := h2 hlK
    refine ⟨⟨cpy bs (spanBytes src off len) 0 len, UInt32.ofNat len, hA', hc', ?_, ?_, ?_⟩, hW⟩
    · rw [cpy_length (bs := bs) (sb := spanBytes src off len) (j := 0) (i := len) (by omega)
        (Nat.le_of_eq (spanBytes_length hb).symm), hl0]
    · rw [UInt32.toNat_ofNat_of_lt' hl]; exact hlK
    · have ht := cpy_take (bs := bs) (sb := spanBytes src off len) (j := 0) (i := len)
        (by omega) (Nat.le_of_eq (spanBytes_length hb).symm)
      simp only [Nat.zero_add, List.take_zero, List.nil_append] at ht
      rw [UInt32.toNat_ofNat_of_lt' hl, ht, readM, spanBytes_length hb, if_pos hlK,
        List.take_of_length_le (Nat.le_of_eq (spanBytes_length hb))]
  · rw [h3 (by omega)]
    refine ⟨⟨bs, k, hA, hc, hl0, hk, ?_⟩, PWrites.refl _ m⟩
    rw [readM, spanBytes_length hb, if_neg hlK]

/-! ## Laws -/

/-- `N` after `Init` is 0. -/
theorem n_init (hlk : lookupFun p (names owner fld).size = .ok (sizeDef (names owner fld) owner))
    {m : Mem} {o : Path} {w0 : Value} (hc : rdP m o (cntF fld) = some w0) (d : Nat) :
    callAt p d (wrP m o (cntF fld) (.u32 0)) (names owner fld).size [.ptr o] =
      .ok (wrP m o (cntF fld) (.u32 0), some (.u32 0)) :=
  callAt_ret_read hlk rfl rfl (ev_pq (x := "row") rfl
    (rdP_wrP_self (by show (rdP m o (cntF fld)).isSome = true; rw [hc]; rfl) _)) d

/-- **After a successful `ReadStrptrMaybe(s)`, `Getary` reads `s`.** -/
theorem readStrptr_getary
    (hlkR : lookupFun p (names owner fld).readStrptr
      = .ok (readStrptrDef (names owner fld) owner fld K))
    (hlkG : lookupFun p (names owner fld).getary = .ok (getaryDef (names owner fld) owner fld))
    (hK : K < 2 ^ 32) {m : Mem} {o : Path} {v : Str} (hR : Rep fld K m o v)
    {P : Path} {off len : Nat} {s : Str} (hS : SpanRep m P off len s) (hs : s.length ≤ K)
    (d : Nat) :
    ∃ m', callAt p d m (names owner fld).readStrptr [.ptr o, .span P off len]
        = .ok (m', some (.bool true)) ∧
      callAt p d m' (names owner fld).getary [.ptr o]
        = .ok (m', some (.span (fldPath o fld) 0 s.length)) ∧
      SpanRep m' (fldPath o fld) 0 s.length s := by
  obtain ⟨m', h1, h2, -⟩ := readStrptr_spec hlkR hK hR hS d
  rw [readM, if_pos hs] at h2
  refine ⟨m', by rw [h1, decide_eq_true hs], getary_spec hlkG h2 d, getary_rep h2⟩

/-! ## Requirement properties (arithmetic in `Nat`) -/

/-- **A string within the capacity is read**: `true`, and the tail is `s`. -/
theorem readStrptr_ok
    (hlk : lookupFun p (names owner fld).readStrptr
      = .ok (readStrptrDef (names owner fld) owner fld K))
    (hK : K < 2 ^ 32) {m : Mem} {o : Path} {v : Str} (hR : Rep fld K m o v)
    {P : Path} {off len : Nat} {s : Str} (hS : SpanRep m P off len s) (hs : s.length ≤ K)
    (d : Nat) :
    ∃ m', callAt p d m (names owner fld).readStrptr [.ptr o, .span P off len]
        = .ok (m', some (.bool true)) ∧ Rep fld K m' o s ∧ PWrites (Foot o fld) m m' := by
  obtain ⟨m', h1, h2, h3⟩ := readStrptr_spec hlk hK hR hS d
  rw [readM, if_pos hs] at h2
  exact ⟨m', by rw [h1, decide_eq_true hs], h2, h3⟩

/-- **A string past the capacity is refused**: `false`, memory unchanged. -/
theorem readStrptr_long
    (hlk : lookupFun p (names owner fld).readStrptr
      = .ok (readStrptrDef (names owner fld) owner fld K))
    (hK : K < 2 ^ 32) {m : Mem} {o : Path} {v : Str} (hR : Rep fld K m o v)
    {P : Path} {off len : Nat} {s : Str} (hS : SpanRep m P off len s) (hs : K < s.length)
    (d : Nat) :
    callAt p d m (names owner fld).readStrptr [.ptr o, .span P off len]
      = .ok (m, some (.bool false)) := by
  obtain ⟨bs, k, hA, hc, hl0, -, -⟩ := hR
  obtain ⟨src, hP, hb, hl, rfl⟩ := hS
  rw [spanBytes_length hb] at hs
  obtain ⟨m', h1, -, h3⟩ := readStrptr_core hlk hK hA hc hl0 hP hb hl d
  rw [h3 hs, decide_eq_false (by omega)] at h1
  exact h1

/-- **`ReadStrptrMaybe` leaves a source outside the row's tail as it was.** -/
theorem readStrptr_src
    (hlk : lookupFun p (names owner fld).readStrptr
      = .ok (readStrptrDef (names owner fld) owner fld K))
    (hK : K < 2 ^ 32) {m : Mem} {o : Path} {v : Str} (hR : Rep fld K m o v)
    {P : Path} {off len : Nat} {s : Str} (hS : SpanRep m P off len s)
    (hne : P ≠ fldPath o fld) (d : Nat) :
    ∃ m', callAt p d m (names owner fld).readStrptr [.ptr o, .span P off len]
        = .ok (m', some (.bool (decide (s.length ≤ K)))) ∧ SpanRep m' P off len s := by
  obtain ⟨bs, k, hA, hc, hl0, hk, rfl⟩ := hR
  obtain ⟨src, hP, hb, hl, rfl⟩ := hS
  obtain ⟨m', h1, -, hW⟩ := readStrptr_spec hlk hK ⟨bs, k, hA, hc, hl0, hk, rfl⟩
    ⟨src, hP, hb, hl, rfl⟩ d
  rcases src_cases hP hA hc with e | ⟨hd1, hd2⟩
  · exact absurd e hne
  · refine ⟨m', h1, src, ?_, hb, hl, rfl⟩
    rw [hW.2 P (fun w hw => hw.elim (fun e => e ▸ hd1) (fun e => e ▸ hd2)) (by rw [hP]; rfl)]
    exact hP

/-- **`ReadStrptrMaybe` from a part of its own tail**: the tail becomes that
part (aliasing: the forward copy reads each byte before writing it). -/
theorem readStrptr_self
    (hlk : lookupFun p (names owner fld).readStrptr
      = .ok (readStrptrDef (names owner fld) owner fld K))
    (hK : K < 2 ^ 32) {m : Mem} {o : Path} {v : Str} (hR : Rep fld K m o v)
    {a b : Nat} (hab : a + b ≤ v.length) (d : Nat) :
    ∃ m', callAt p d m (names owner fld).readStrptr [.ptr o, .span (fldPath o fld) a b]
        = .ok (m', some (.bool true)) ∧
      Rep fld K m' o ((v.drop a).take b) ∧ PWrites (Foot o fld) m m' := by
  have hv := rep_length_le hR
  exact readStrptr_ok hlk hK hR (rep_spanRep hR hab) (by simp; omega) d

end Amcc.Gen.Varlen
