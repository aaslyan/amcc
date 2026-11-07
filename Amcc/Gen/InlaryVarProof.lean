import Amcc.Gen.InlaryVar
import Amcc.Gen.InlaryProof
import Amcc.Gen.LaryAlloc

/-!
# `Inlary`: `Max`, and the counted form, on memory (card `inlary-rest`)

A counted `Inlary` (`Amcc/Gen/InlaryVar.lean`) keeps its room `E f[max]`
inline in the owner, as the fixed form, and `<f>_n` on the owner. **The view
is the count `n`**: the live elements are `elemP o f i` for `i < n`, each an
ordinary object (whose own indexes have their own `Rep`s), so an operation
inside an element leaves the array's `Rep` as it was.

* `RepN c bound m o n`: `<f>_n` reads `n`, `n ≤ max`, `max < 2^31`.
* `ArrOk c bound m o`: every element `elemP o f i`, `i < max`, can be read —
  what taking an element's address needs; kept apart from `RepN`, which
  reads one field.
* `max_spec` (both forms), `nV_spec`, `emptyQ_spec`, `findV_spec`,
  `rowidGet_spec`, `allocMem_spec`, `allocMaybe_spec`, `alloc_spec`,
  `removeLast_spec`, `removeLast_empty`, `removeLast_after`,
  `removeAll_spec`, `removeAll_after`; `qFind_spec` is the fixed form's.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.Inlary

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen

variable {c : FieldCtx} {structs : List StructDef} {bound : Nat}

/-! ## `Max` -/

/-- **`Max()`**: the room; memory unchanged. -/
theorem max_spec {p : Program} (hlk : lookupFun p (c.fn "Max") = .ok (maxDef c bound)) (m : Mem) (d : Nat) :
    callAt p d m (c.fn "Max") [] = .ok (m, some (.u32 bound.toUInt32)) :=
  callAt_ret_read hlk rfl rfl rfl d

/-! ## The count -/

variable (c bound) in
/-- **The counted inline array at owner `o` holds `n` elements.** -/
structure RepN (m : Mem) (o : Path) (n : Nat) : Prop where
  cnt : rdP m o (nF c) = some (.u32 (UInt32.ofNat n))
  cnt_le : n ≤ bound
  room : bound < 2 ^ 31

variable (c bound) in
/-- Every element of the room can be read. -/
def ArrOk (m : Mem) (o : Path) : Prop := ∀ i < bound, (readMem m (elemP o c.fld i)).isSome

theorem nF_ne_fld (c : FieldCtx) : nF c ≠ c.fld := by
  intro e
  have := congrArg String.length e
  simp only [nF, FieldCtx.pfN, String.length_append] at this
  have h2 : (toString c.fld) = c.fld := rfl
  rw [h2] at this
  have h3 : (toString "_").length = 1 := rfl
  omega

/-- The count and an element do not overlap. -/
theorem nF_elem_disj (o : Path) (i : Nat) (s : List PathStep) :
    (fldPath o (nF c)).overlaps (pathApp (elemP o c.fld i) s) = false := by
  have e1 : fldPath o (nF c) = pathApp o ([] ++ [.fld (nF c)]) := by simp [pathApp, fldPath]
  have e2 : pathApp (elemP o c.fld i) s = pathApp o ([] ++ (.fld c.fld :: .idx i :: s)) := by
    simp [pathApp, elemP]
  rw [e1, e2]
  refine overlaps_pathApp ⟨fun ⟨u, hu⟩ => ?_, fun ⟨u, hu⟩ => ?_⟩
  · simp at hu; exact nF_ne_fld c hu.1
  · simp at hu

theorem RepN.glob {m : Mem} {o : Path} {n : Nat} (hown : OwnerAt c o) (hr : RepN c bound m o n) :
    ∀ g, c.glob = some g → ∃ v, Env.get? m.glb g = some v := by
  intro g hg
  have h := hown
  unfold OwnerAt at h; rw [hg] at h; subst h
  exact glob_of_rdP hr.cnt

theorem RepN.n32 {m : Mem} {o : Path} {n : Nat} (hr : RepN c bound m o n) : (UInt32.ofNat n).toNat = n :=
  Tary.u32_toNat (by have := hr.cnt_le; have := hr.room; omega)

/-- **What `RepN` reads**: the count only. -/
theorem repN_reads {m m' : Mem} {o : Path} {n : Nat} (hr : RepN c bound m o n)
    (h : readMem m' (fldPath o (nF c)) = readMem m (fldPath o (nF c))) : RepN c bound m' o n :=
  ⟨by simp only [rdP] at hr ⊢; rw [h]; exact hr.cnt, hr.cnt_le, hr.room⟩

/-- Writing the count. -/
theorem RepN.wrN {m : Mem} {o : Path} {n : Nat} (hr : RepN c bound m o n) {k : Nat} (hk : k ≤ bound) :
    RepN c bound (wrP m o (nF c) (.u32 (UInt32.ofNat k))) o k :=
  ⟨rdP_wrP_self (by rw [hr.cnt]; rfl) _, hk, hr.room⟩

/-- A write of the count keeps every element readable. -/
theorem ArrOk.wrN {m : Mem} {o : Path} (ha : ArrOk c bound m o) (w : Value) :
    ArrOk c bound (wrP m o (nF c) w) o := by
  intro i hi
  have e : elemP o c.fld i = pathApp (elemP o c.fld i) [] := by simp [pathApp]
  rw [e, readMem_wrP_of (nF_elem_disj o i []), ← e]
  exact ha i hi

/-- A readable element is inside the array: `rdP m o f` is an array longer than its index. -/
theorem arr_of_elem {m : Mem} {o : Path} {f : Ident} {k : Nat} (h : (readMem m (elemP o f k)).isSome) :
    ∃ vs, rdP m o f = some (.arr vs) ∧ k < vs.length := by
  have hro : o.root.isRo = false := by simpa [elemP] using readMem_isSome_not_isRo (p := elemP o f k) h
  simp only [readMem, elemP, rdP, fldPath, hro, Bool.false_eq_true, ↓reduceIte, Store.readPath] at h ⊢
  cases hv : (m.toStore []).rootVal o.root with
  | none => simp [hv] at h
  | some v =>
    simp only [hv] at h ⊢
    rw [show o.steps ++ [PathStep.fld f, PathStep.idx k] = (o.steps ++ [.fld f]) ++ [.idx k] by simp,
      getPath_append] at h
    cases hw : v.getPath (o.steps ++ [.fld f]) with
    | none => simp [hw] at h
    | some w =>
      simp only [hw, Option.bind_some] at h
      cases w with
      | arr vs =>
        refine ⟨vs, rfl, ?_⟩
        simp only [Value.getPath, Value.getStep] at h
        cases hk : vs[k]? with
        | none => simp [hk] at h
        | some _ => exact (List.getElem?_eq_some_iff.mp hk).1
      | _ => simp [Value.getPath, Value.getStep] at h

/-- The address of element `k`, from a readable element. -/
theorem ev_addr {m : Mem} {loc : Env} {o : Path} {x : Ident} {k : UInt32} (ha : ArrOk c bound m o)
    (hpar : loc.get? "parent" = some (.ptr o)) (hx : loc.get? x = some (.u32 k)) (hk : k.toNat < bound) :
    evalExpr (m.toStore loc) (.addr (.idx (fx "parent" c.fld) (.var x))) = .ok (.ptr (elemP o c.fld k.toNat)) := by
  obtain ⟨vs, hA, hl⟩ := arr_of_elem (ha _ hk)
  exact ev_addr_elem hpar hA hx hl

/-! ## `N`, `EmptyQ`, `Find` -/

/-- **`N()`**: the count; memory unchanged. -/
theorem nV_spec {p : Program} (hlk : lookupFun p (c.fn "N") = .ok (nVDef c))
    {m : Mem} {o : Path} {n : Nat} (hown : OwnerAt c o) (hr : RepN c bound m o n) (d : Nat) :
    callAt p d m (c.fn "N") (argsV c o) = .ok (m, some (.u32 (UInt32.ofNat n))) := by
  obtain ⟨loc, hfr, hpar⟩ := reader_frame (c := c) hown (hr.glob hown) (op := "N") (r := some (.scalar .u32))
    (body := [ret (c.rpf "n")]) rfl
  exact callAt_ret_read hlk hfr rfl (ev_pq hpar hr.cnt) d

/-- **`EmptyQ()`**: whether the count is zero; memory unchanged. -/
theorem emptyQ_spec {p : Program} (hlk : lookupFun p (c.fn "EmptyQ") = .ok (emptyQDef c))
    {m : Mem} {o : Path} {n : Nat} (hown : OwnerAt c o) (hr : RepN c bound m o n) (d : Nat) :
    callAt p d m (c.fn "EmptyQ") (argsV c o) = .ok (m, some (.bool (decide (n = 0)))) := by
  obtain ⟨loc, hfr, hpar⟩ := reader_frame (c := c) hown (hr.glob hown) (op := "EmptyQ")
    (r := some (.scalar .bool)) (body := [ret (eq (c.rpf "n") (u32l 0))]) rfl
  refine callAt_ret_read hlk hfr rfl ((ev_bin_ok (by decide) (by decide) (ev_pq hpar hr.cnt) rfl rfl).trans ?_) d
  have h32 := hr.n32
  congr 2
  by_cases h : n = 0
  · simp [h]
  · simp only [h, decide_false]
    apply beq_eq_false_iff_ne.mpr
    intro e
    have := congrArg UInt32.toNat e
    rw [h32] at this
    exact h (by simpa using this)

/-- **`Find(i)`**: element `i` while `i < n`, else `NULL`; memory unchanged. -/
theorem findV_spec {p : Program} (hlk : lookupFun p (c.fn "Find") = .ok (findVDef c))
    {m : Mem} {o : Path} {n : Nat} (hown : OwnerAt c o) (hr : RepN c bound m o n) (ha : ArrOk c bound m o)
    (i : UInt64) (d : Nat) :
    callAt p d m (c.fn "Find") (argsV c o ++ [.u64 i]) =
      .ok (m, some (if i.toNat < n then .ptr (elemP o c.fld i.toNat) else .null)) := by
  have hfr := frame_fnPV (ps := [("i", .scalar .u64)]) (vs := [.u64 i]) (ls := [u32L "_i"]) (op := "Find")
    (r := some c.eT)
    (body := [ when (le (.cast .u64 (c.rpf "n")) (rv "i")) [ret c.enul]
             , set (lv "_i") (.cast .u32 (rv "i"))
             , ret (.addr (.idx (arr c) (.var "_i"))) ])
    hown (hr.glob hown) rfl (by simp [u32L, LocalDef.zeroed, ConstInit]) rfl
  generalize hloc : frameOfV c o [("i", .scalar .u64)] [.u64 i] [u32L "_i"] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have hi : loc.get? "i" = some (.u64 i) := by rw [← hloc]; frame_get hown
  have h_i : loc.get? "_i" = some (.u32 (0 : Nat).toUInt32) := by rw [← hloc]; frame_get hown
  have h32 := hr.n32
  have hcn : evalExpr (m.toStore loc) (.cast .u64 (c.rpf "n")) = .ok (.u64 (UInt64.ofNat n)) := by
    have := ev_pq (f := nF c) hpar hr.cnt
    simp only [evalExpr, FieldCtx.rpf, FieldCtx.pf, fx, nF] at this ⊢
    rw [this]
    simp only [bind, Except.bind, evalCast]
    congr 2
    apply UInt64.toNat_inj.mp
    rw [UInt32.toNat_toUInt64, h32, UInt64.toNat_ofNat']
    exact (Nat.mod_eq_of_lt (by have := hr.cnt_le; have := hr.room; omega)).symm
  have hle : evalExpr (m.toStore loc) (le (.cast .u64 (c.rpf "n")) (rv "i")) = .ok (.bool (decide (n ≤ i.toNat))) := by
    refine (ev_bin_ok (by decide) (by decide) hcn (ev_var hi) rfl).trans ?_
    have : (UInt64.ofNat n).toNat = n := by
      rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by have := hr.cnt_le; have := hr.room; omega)
    simp [UInt64.le_iff_toNat_le, this]
  refine callAt_val hlk hfr rfl ?_
  by_cases hlt : i.toNat < n
  · simp only [hlt, if_true]
    refine ex_when hle ?_
    simp only [show decide (n ≤ i.toNat) = false by simp; omega, if_false, Bool.false_eq_true,
      List.nil_append]
    have hk : (i.toUInt32).toNat = i.toNat := by
      rw [UInt64.toNat_toUInt32]; exact Nat.mod_eq_of_lt (by have := hr.cnt_le; have := hr.room; omega)
    have hc : evalExpr (m.toStore loc) (.cast .u32 (rv "i")) = .ok (.u32 i.toUInt32) := by
      simp only [evalExpr, rv, resolve, Store.getLocal, Mem.toStore, hi, readLoc, bind, Except.bind, evalCast]
    refine ex_cons (x_set_var (p := p) h_i hc) ?_
    have hx : (loc.set "_i" (.u32 i.toUInt32)).get? "_i" = some (.u32 i.toUInt32) := by
      rw [Env.get?_set_self, h_i]; rfl
    have hpar' : (loc.set "_i" (.u32 i.toUInt32)).get? "parent" = some (.ptr o) := by
      rw [Env.get?_set_ne _ (by decide)]; exact hpar
    refine ex_ret (x_ret_some (ev_addr ha hpar' hx (by have := hr.cnt_le; omega))) ⟨rfl, ?_⟩
    simp only [outV, hk]
  · simp only [hlt, if_false]
    refine ex_when hle ?_
    simp only [show decide (n ≤ i.toNat) = true by simp; omega, if_true, List.cons_append, List.nil_append]
    exact ex_ret (x_ret_some rfl) ⟨rfl, rfl⟩

/-! ## `rowid_Get` -/

theorem elemP_beq {o : Path} {f : Ident} {i k : Nat} : (elemP o f i == elemP o f k) = decide (i = k) := by
  by_cases h : i = k
  · subst h; simp
  · simp only [h, decide_false]
    apply beq_eq_false_iff_ne.mpr
    intro e
    simp [elemP] at e
    exact h e

/-- **`rowid_Get(row)`**, `row` element `k` of the room: `k`; memory unchanged. -/
theorem rowidGet_spec {p : Program} (hlk : lookupFun p (c.fn "rowid_Get") = .ok (rowidGetDef c bound))
    {m : Mem} {o : Path} {n : Nat} (hown : OwnerAt c o) (hr : RepN c bound m o n) (ha : ArrOk c bound m o)
    {k : Nat} (hk : k < bound) (d : Nat) :
    callAt p d m (c.fn "rowid_Get") (argsV c o ++ [.ptr (elemP o c.fld k)]) =
      .ok (m, some (.u32 (UInt32.ofNat k))) := by
  have hfr := frame_fnPV (ps := [("row", c.eT)]) (vs := [.ptr (elemP o c.fld k)]) (ls := [u32L "_i", u32L "_r"])
    (op := "rowid_Get") (r := some (.scalar .u32))
    (body := [ .forN "_i" (.lit bound)
                (blk [when (eq (.addr (.idx (arr c) (.var "_i"))) (rv "row")) [set (lv "_r") (rv "_i")]])
             , ret (rv "_r") ])
    hown (hr.glob hown) rfl (by simp [u32L, LocalDef.zeroed, ConstInit]) rfl
  generalize hloc : frameOfV c o [("row", c.eT)] [.ptr (elemP o c.fld k)] [u32L "_i", u32L "_r"] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have hrow : loc.get? "row" = some (.ptr (elemP o c.fld k)) := by rw [← hloc]; frame_get hown
  have h_r : loc.get? "_r" = some (.u32 (0 : Nat).toUInt32) := by rw [← hloc]; frame_get hown
  have hb := hr.room
  refine callAt_val hlk hfr rfl ?_
  let I (t : Nat) (σ : CSubset.Store) : Prop :=
    ∃ li, σ = m.toStore li ∧ li.get? "_r" = some (.u32 (UInt32.ofNat (if k < t then k else 0))) ∧
      li.get? "parent" = some (.ptr o) ∧ li.get? "row" = some (.ptr (elemP o c.fld k)) ∧ (li.get? "_i").isSome
  have h_i : (loc.get? "_i").isSome := by rw [← hloc]; frame_get hown
  refine ex_forN_inv (n := bound) rfl I ?_ ?_ ?_
  · rintro t σ ht ⟨li, rfl, hri, hpi, hrw, hii⟩
    rw [toStore_setLocal]
    have hx : (li.set "_i" (.u32 (UInt32.ofNat t))).get? "_i" = some (.u32 (UInt32.ofNat t)) :=
      Lary.get_set_self' hii
    have hpi' : (li.set "_i" (.u32 (UInt32.ofNat t))).get? "parent" = some (.ptr o) := by
      rw [Env.get?_set_ne _ (by decide)]; exact hpi
    have hrw' : (li.set "_i" (.u32 (UInt32.ofNat t))).get? "row" = some (.ptr (elemP o c.fld k)) := by
      rw [Env.get?_set_ne _ (by decide)]; exact hrw
    have hri' : (li.set "_i" (.u32 (UInt32.ofNat t))).get? "_r" = some (.u32 (UInt32.ofNat (if k < t then k else 0))) := by
      rw [Env.get?_set_ne _ (by decide)]; exact hri
    have ht32 : (UInt32.ofNat t).toNat = t := Tary.u32_toNat (by omega)
    have hcmp := ev_bin_ok (o := .eq) (by decide) (by decide)
      (ev_addr (x := "_i") ha hpi' hx (by rw [ht32]; exact ht)) (ev_var hrw') (bin_eq_ptr_ptr _ _)
    rw [ht32, elemP_beq] at hcmp
    refine ex_when hcmp ?_
    by_cases e : t = k
    · subst e
      simp only [decide_true, if_true, List.append_nil]
      refine ex_cons (x_set_var (p := p) hri' (ev_var hx)) (ex_nil ⟨rfl, _, rfl, ?_, ?_, ?_, ?_⟩)
      · rw [Lary.get_set_self' (by rw [hri']; rfl), if_pos (by omega)]
      · rw [Env.get?_set_ne _ (by decide)]; exact hpi'
      · rw [Env.get?_set_ne _ (by decide)]; exact hrw'
      · rw [Env.get?_set_ne _ (by decide), hx]; rfl
    · simp only [e, decide_false, Bool.false_eq_true, if_false, List.append_nil]
      refine ex_nil ⟨rfl, _, rfl, ?_, hpi', hrw', by rw [hx]; rfl⟩
      rw [hri']
      congr 3
      by_cases h : k < t
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]
  · refine ⟨loc, rfl, ?_, hpar, hrow, h_i⟩
    rw [h_r, if_neg (by omega)]
  · rintro σ' ⟨li, rfl, hri, -, -, -⟩
    rw [toStore_setLocal]
    have hri' : (li.set "_i" (.u32 (UInt32.ofNat bound))).get? "_r" = some (.u32 (UInt32.ofNat k)) := by
      rw [Env.get?_set_ne _ (by decide), hri, if_pos hk]
    exact ex_ret (x_ret_some (ev_var hri')) ⟨rfl, rfl⟩

/-! ## `AllocMem` -/

/-- **`AllocMem()`**: when full, `NULL` and nothing changed; else element
`n`, counted, and only the count written. The element is not cleared. -/
theorem allocMem_spec {p : Program} (hlk : lookupFun p (c.fn "AllocMem") = .ok (allocMemDef c bound))
    {m : Mem} {o : Path} {n : Nat} (hown : OwnerAt c o) (hr : RepN c bound m o n) (ha : ArrOk c bound m o)
    (d : Nat) :
    (n = bound ∧ callAt p d m (c.fn "AllocMem") (argsV c o) = .ok (m, some .null)) ∨
    (n < bound ∧ ∃ m', callAt p d m (c.fn "AllocMem") (argsV c o) = .ok (m', some (.ptr (elemP o c.fld n))) ∧
      RepN c bound m' o (n + 1) ∧ ArrOk c bound m' o ∧ PWrites (· = fldPath o (nF c)) m m') := by
  have hfr := frame_fnPV (ps := []) (vs := []) (ls := [u32L "_i"]) (op := "AllocMem") (r := some c.eT)
    (body := [ set (lv "_i") (c.rpf "n")
             , when (le (u32l bound) (rv "_i")) [ret c.enul]
             , set (c.pf "n") (add (rv "_i") (u32l 1))
             , ret (.addr (.idx (arr c) (.var "_i"))) ])
    hown (hr.glob hown) rfl (by simp [u32L, LocalDef.zeroed, ConstInit]) rfl
  rw [List.append_nil] at hfr
  generalize hloc : frameOfV c o [] [] [u32L "_i"] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have h_i : (loc.get? "_i").isSome := by rw [← hloc]; frame_get hown
  have h32 := hr.n32
  have hb := hr.room
  have hle := hr.cnt_le
  generalize hl1 : loc.set "_i" (.u32 (UInt32.ofNat n)) = l1
  have hx : l1.get? "_i" = some (.u32 (UInt32.ofNat n)) := by rw [← hl1]; exact Lary.get_set_self' h_i
  have hpar1 : l1.get? "parent" = some (.ptr o) := by rw [← hl1, Env.get?_set_ne _ (by decide)]; exact hpar
  have hcmp : evalExpr (m.toStore l1) (le (u32l bound) (rv "_i")) = .ok (.bool (decide (bound ≤ n))) := by
    refine (ev_bin_ok (by decide) (by decide) rfl (ev_var hx) rfl).trans ?_
    simp [UInt32.le_iff_toNat_le, h32, Tary.u32_toNat (show bound < 2 ^ 32 by omega)]
  by_cases hfull : n = bound
  · refine Or.inl ⟨hfull, callAt_val hlk hfr rfl ?_⟩
    refine s_var h_i (ev_pq hpar hr.cnt) ?_
    rw [hl1]
    refine ex_when hcmp ?_
    simp only [show decide (bound ≤ n) = true by simp; omega, if_true, List.cons_append, List.nil_append]
    exact ex_ret (x_ret_some rfl) ⟨rfl, rfl⟩
  · refine Or.inr ⟨by omega, ?_⟩
    obtain ⟨m', v, hc, rfl, hR⟩ := callAt_some (P := fun m' v => v = .ptr (elemP o c.fld n) ∧
        (RepN c bound m' o (n + 1) ∧ ArrOk c bound m' o ∧ PWrites (· = fldPath o (nF c)) m m')) hlk hfr rfl (by
      refine s_var h_i (ev_pq hpar hr.cnt) ?_
      rw [hl1]
      refine ex_when hcmp ?_
      simp only [show decide (bound ≤ n) = false by simp; omega, Bool.false_eq_true, if_false, List.nil_append]
      have hadd : evalExpr (m.toStore l1) (add (rv "_i") (u32l 1)) = .ok (.u32 (UInt32.ofNat (n + 1))) := by
        refine (ev_bin_ok (by decide) (by decide) (ev_var hx) rfl rfl).trans ?_
        rw [show Nat.toUInt32 1 = UInt32.ofNat 1 from rfl, Lary.u32_add (by omega)]
      refine ex_cons (x_set_pq hpar1 hr.cnt hadd) ?_
      have ha' := ha.wrN (o := o) (.u32 (UInt32.ofNat (n + 1)))
      refine ex_ret (x_ret_some (ev_addr ha' hpar1 hx (by rw [h32]; omega))) ⟨_, rfl, ?_, ?_⟩
      · rw [h32]
      · simp only [Mem.toStore_toMem]
        exact ⟨hr.wrN (by omega), ha', (PWrites.refl (· = fldPath o (nF c)) m).wrP (q := o) (f := nF c) rfl _⟩)
    exact ⟨m', hc, hR⟩

/-! ## `RemoveLast`, `RemoveAll` -/

theorem ev_n_pos {m : Mem} {loc : Env} {o : Path} {n : Nat}
    (hr : RepN c bound m o n) (hpar : loc.get? "parent" = some (.ptr o)) :
    evalExpr (m.toStore loc) (lt (u32l 0) (c.rpf "n")) = .ok (.bool (decide (0 < n))) := by
  refine (ev_bin_ok (by decide) (by decide) rfl (ev_pq hpar hr.cnt) rfl).trans ?_
  have := hr.n32
  congr 2
  exact decide_eq_decide.mpr (by rw [UInt32.lt_iff_toNat_lt, this]; simp)

theorem ev_n_sub {m : Mem} {loc : Env} {o : Path} {n : Nat}
    (hr : RepN c bound m o n) (hpar : loc.get? "parent" = some (.ptr o)) (h : 0 < n) :
    evalExpr (m.toStore loc) (sub (c.rpf "n") (u32l 1)) = .ok (.u32 (UInt32.ofNat (n - 1))) := by
  refine (ev_bin_ok (by decide) (by decide) (ev_pq hpar hr.cnt) rfl rfl).trans ?_
  rw [show Nat.toUInt32 1 = UInt32.ofNat 1 from rfl,
    Lary.u32_sub h (by have := hr.cnt_le; have := hr.room; omega)]

/-- **`RemoveLast()`**, for an element type with no xrefs: the count drops by
one (stays `0` when empty); only the count is written. -/
theorem removeLast_spec {p : Program} (hlk : lookupFun p (c.fn "RemoveLast") = .ok (removeLastDef c none))
    {m : Mem} {o : Path} {n : Nat} (hown : OwnerAt c o) (hr : RepN c bound m o n) (d : Nat) :
    ∃ m', callAt p d m (c.fn "RemoveLast") (argsV c o) = .ok (m', none) ∧
      RepN c bound m' o (n - 1) ∧ PWrites (· = fldPath o (nF c)) m m' := by
  obtain ⟨loc, hfr, hpar⟩ := reader_frame (c := c) hown (hr.glob hown) (op := "RemoveLast") (r := none)
    (body := [when (lt (u32l 0) (c.rpf "n")) [set (c.pf "n") (sub (c.rpf "n") (u32l 1))]]) rfl
  change buildFrame m (removeLastDef c none) (argsV c o) = .ok loc at hfr
  refine callAt_none (P := fun m' => RepN c bound m' o (n - 1) ∧ PWrites (· = fldPath o (nF c)) m m')
    hlk hfr rfl ?_
  refine ex_when (ev_n_pos hr hpar) ?_
  by_cases h : 0 < n
  · simp only [h, decide_true, if_true, List.cons_append, List.nil_append]
    refine ex_cons (x_set_pq hpar hr.cnt (ev_n_sub hr hpar h)) (ex_nil ⟨rfl, ?_, ?_⟩)
    · simpa using hr.wrN (k := n - 1) (by have := hr.cnt_le; omega)
    · rw [Mem.toStore_toMem]; exact (PWrites.refl (· = fldPath o (nF c)) m).wrP (q := o) (f := nF c) rfl _
  · have he : n = 0 := by omega
    subst he
    simp only [Nat.lt_irrefl, decide_false, Bool.false_eq_true, if_false, List.nil_append]
    exact ex_nil ⟨rfl, by simpa using hr, PWrites.refl _ m⟩

/-- **`RemoveLast()` when empty** (an element type with xrefs): nothing. -/
theorem removeLast_empty {p : Program} {u : Ident}
    (hlk : lookupFun p (c.fn "RemoveLast") = .ok (removeLastDef c (some u)))
    {m : Mem} {o : Path} (hown : OwnerAt c o) (hr : RepN c bound m o 0) (d : Nat) :
    callAt p d m (c.fn "RemoveLast") (argsV c o) = .ok (m, none) := by
  have hfr := frame_fnPV (ps := []) (vs := []) (ls := [ptrL "_r" c.elem]) (op := "RemoveLast") (r := none)
    (body := [ when (lt (u32l 0) (c.rpf "n"))
      [ callTo "_r" (c.fn "qFind") (c.args ++ [sub (c.rpf "n") (u32l 1)]), call u [rv "_r"]
      , set (c.pf "n") (sub (c.rpf "n") (u32l 1)) ] ])
    hown (hr.glob hown) rfl (by simp [ptrL, nul, ConstInit]) rfl
  rw [List.append_nil] at hfr
  generalize hloc : frameOfV c o [] [] [ptrL "_r" c.elem] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  obtain ⟨m', hc, rfl⟩ := callAt_none (P := fun m' => m' = m) hlk hfr rfl (by
    refine ex_when (ev_n_pos hr hpar) ?_
    simp only [Nat.lt_irrefl, decide_false, Bool.false_eq_true, if_false, List.nil_append]
    exact ex_nil ⟨rfl, rfl⟩)
  exact hc

/-- **`RemoveLast()`**, for an element type with xrefs, `n > 0`: from
whatever its `Unxref` call on element `n - 1` leaves — `m1`, where the count
is still `n` (what `xref`'s theorem provides) — the count drops by one; then
only the count is written. -/
theorem removeLast_after {p : Program} {u : Ident}
    (hlk : lookupFun p (c.fn "RemoveLast") = .ok (removeLastDef c (some u)))
    (hlkQ : lookupFun p (c.fn "qFind") = .ok (qFindDef c))
    {m m1 : Mem} {o : Path} {n : Nat} (hown : OwnerAt c o)
    (hr : RepN c bound m o n) (ha : ArrOk c bound m o) (hne : 0 < n) {d : Nat}
    (hu : callAt p d m u [.ptr (elemP o c.fld (n - 1))] = .ok (m1, none))
    (hr1 : RepN c bound m1 o n) :
    ∃ m', callAt p (d + 1) m (c.fn "RemoveLast") (argsV c o) = .ok (m', none) ∧
      RepN c bound m' o (n - 1) ∧ PWrites (· = fldPath o (nF c)) m1 m' := by
  have hfr := frame_fnPV (ps := []) (vs := []) (ls := [ptrL "_r" c.elem]) (op := "RemoveLast") (r := none)
    (body := [ when (lt (u32l 0) (c.rpf "n"))
      [ callTo "_r" (c.fn "qFind") (c.args ++ [sub (c.rpf "n") (u32l 1)]), call u [rv "_r"]
      , set (c.pf "n") (sub (c.rpf "n") (u32l 1)) ] ])
    hown (hr.glob hown) rfl (by simp [ptrL, nul, ConstInit]) rfl
  rw [List.append_nil] at hfr
  generalize hloc : frameOfV c o [] [] [ptrL "_r" c.elem] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have h_r : (loc.get? "_r").isSome := by rw [← hloc]; frame_get hown
  refine callAt_none (P := fun m' => RepN c bound m' o (n - 1) ∧ PWrites (· = fldPath o (nF c)) m1 m')
    hlk hfr rfl ?_
  refine ex_when (ev_n_pos hr hpar) ?_
  simp only [hne, decide_true, if_true, List.cons_append, List.nil_append]
  have hsub := ev_n_sub hr hpar hne
  have hlt : n - 1 < bound := by have := hr.cnt_le; omega
  obtain ⟨vs, hA, hvl⟩ := arr_of_elem (ha _ hlt)
  have hq := qFind_spec hlkQ hown hA (UInt32.ofNat (n - 1)) (by
    rw [Tary.u32_toNat (by have := hr.room; omega)]; exact hvl) d
  rw [Tary.u32_toNat (by have := hr.room; omega)] at hq
  refine ex_call_to h_r (Tary.args_eval_e (c := c) hpar hsub) hq ?_
  refine ex_call (args1 (ev_var (Lary.get_set_self' h_r))) hu ?_
  have hpar' : (loc.set "_r" (.ptr (elemP o c.fld (n - 1)))).get? "parent" = some (.ptr o) := by
    rw [Env.get?_set_ne _ (by decide)]; exact hpar
  have hsub1 := ev_n_sub hr1 hpar' hne
  refine ex_cons (x_set_pq hpar' hr1.cnt hsub1) (ex_nil ⟨rfl, ?_, ?_⟩)
  · simpa using hr1.wrN (k := n - 1) (by omega)
  · rw [Mem.toStore_toMem]; exact (PWrites.refl (· = fldPath o (nF c)) m1).wrP (q := o) (f := nF c) rfl _

/-- **`RemoveAll()`**, for an element type with no xrefs: the count `0`;
only the count is written. -/
theorem removeAll_spec {p : Program} (hlk : lookupFun p (c.fn "RemoveAll") = .ok (removeAllDef c none))
    {m : Mem} {o : Path} {n : Nat} (hown : OwnerAt c o) (hr : RepN c bound m o n) (d : Nat) :
    ∃ m', callAt p d m (c.fn "RemoveAll") (argsV c o) = .ok (m', none) ∧
      RepN c bound m' o 0 ∧ PWrites (· = fldPath o (nF c)) m m' := by
  obtain ⟨loc, hfr, hpar⟩ := reader_frame (c := c) hown (hr.glob hown) (op := "RemoveAll") (r := none)
    (body := [set (c.pf "n") (u32l 0)]) rfl
  change buildFrame m (removeAllDef c none) (argsV c o) = .ok loc at hfr
  refine callAt_none (P := fun m' => RepN c bound m' o 0 ∧ PWrites (· = fldPath o (nF c)) m m')
    hlk hfr rfl ?_
  refine ex_cons (x_set_pq hpar hr.cnt (ev_lit_u32 _)) (ex_nil ⟨rfl, ?_, ?_⟩)
  · simpa using hr.wrN (k := 0) (Nat.zero_le _)
  · rw [Mem.toStore_toMem]; exact (PWrites.refl (· = fldPath o (nF c)) m).wrP (q := o) (f := nF c) rfl _

/-- **`RemoveAll()`**, for an element type with xrefs: given that `Unxref` on
the last element of any non-empty array leaves the count as it was (what
`xref`'s theorem provides) and the room readable, the count goes to `0`. -/
theorem removeAll_after {p : Program} {u : Ident}
    (hlk : lookupFun p (c.fn "RemoveAll") = .ok (removeAllDef c (some u)))
    (hlkR : lookupFun p (c.fn "RemoveLast") = .ok (removeLastDef c (some u)))
    (hlkQ : lookupFun p (c.fn "qFind") = .ok (qFindDef c))
    {m : Mem} {o : Path} {n : Nat} (hown : OwnerAt c o) (hr : RepN c bound m o n) (ha : ArrOk c bound m o)
    {d : Nat}
    (hU : ∀ (m : Mem) (n : Nat), RepN c bound m o n → ArrOk c bound m o → 0 < n →
      ∃ m1, callAt p d m u [.ptr (elemP o c.fld (n - 1))] = .ok (m1, none) ∧
        RepN c bound m1 o n ∧ ArrOk c bound m1 o) :
    ∃ m', callAt p (d + 2) m (c.fn "RemoveAll") (argsV c o) = .ok (m', none) ∧
      RepN c bound m' o 0 ∧ ArrOk c bound m' o := by
  have hfr := frame_fnPV (ps := []) (vs := []) (ls := [u32L "_i", u32L "_k"]) (op := "RemoveAll") (r := none)
    (body := [ set (lv "_k") (c.rpf "n"), .forN "_i" (.var "_k") (blk [call (c.fn "RemoveLast") c.args]) ])
    hown (hr.glob hown) (by simp [blk, Stmt.block, stmtMentions, exprMentions, lvalMentions, FieldCtx.rpf,
      FieldCtx.pf, fx, set, lv]) (by simp [u32L, LocalDef.zeroed, ConstInit]) rfl
  rw [List.append_nil] at hfr
  generalize hloc : frameOfV c o [] [] [u32L "_i", u32L "_k"] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have h_k : (loc.get? "_k").isSome := by rw [← hloc]; frame_get hown
  refine callAt_none (P := fun m' => RepN c bound m' o 0 ∧ ArrOk c bound m' o) hlk hfr rfl ?_
  refine s_var h_k (ev_pq hpar hr.cnt) ?_
  have hk : (loc.set "_k" (.u32 (UInt32.ofNat n))).get? "_k" = some (.u32 (UInt32.ofNat n)) :=
    Lary.get_set_self' h_k
  let I (t : Nat) (σ : CSubset.Store) : Prop :=
    ∃ mi li ni, σ = mi.toStore li ∧ RepN c bound mi o ni ∧ ArrOk c bound mi o ∧ ni + t = n ∧
      li.get? "parent" = some (.ptr o)
  refine ex_forN_inv (n := n) (by simp [evalIndex, Store.getLocal, Mem.toStore, hk, hr.n32]) I ?_ ?_ ?_
  · rintro t σ ht ⟨mi, li, ni, rfl, hri, hai, hlen, hpi⟩
    rw [toStore_setLocal]
    have hpos : 0 < ni := by omega
    obtain ⟨m1, hu, hr1, ha1⟩ := hU mi ni hri hai hpos
    obtain ⟨m2, hc, hr2, hw2⟩ := removeLast_after hlkR hlkQ hown hri hai hpos hu hr1
    have hpi' : (li.set "_i" (.u32 (UInt32.ofNat t))).get? "parent" = some (.ptr o) := by
      rw [Env.get?_set_ne _ (by decide)]; exact hpi
    have hargs : c.args.mapM (evalExpr (mi.toStore (li.set "_i" (.u32 (UInt32.ofNat t))))) = .ok (argsV c o) := by
      unfold FieldCtx.args argsV
      cases c.glob with
      | none => exact mapM_evalExpr_cons (ev_var hpi') rfl
      | some _ => rfl
    refine ex_call hargs hc (ex_nil ⟨rfl, m2, _, ni - 1, rfl, hr2, ?_, by omega, hpi'⟩)
    intro i hi
    have e : elemP o c.fld i = pathApp (elemP o c.fld i) [] := by simp [pathApp]
    have hd : (fldPath o (nF c)).overlaps (elemP o c.fld i) = false := by
      have := nF_elem_disj (c := c) o i []; rwa [← e] at this
    rw [hw2.2 _ (fun w hw => by subst hw; exact hd) (ha1 i hi)]
    exact ha1 i hi
  · exact ⟨m, _, n, rfl, hr, ha, by omega, by rw [Env.get?_set_ne _ (by decide)]; exact hpar⟩
  · rintro σ' ⟨mi, li, ni, rfl, hri, hai, hlen, -⟩
    rw [toStore_setLocal]
    have he : ni = 0 := by omega
    subst he
    exact ex_nil ⟨rfl, hri, hai⟩

/-! ## `AllocMaybe`, `Alloc` -/

variable (c structs bound) in
/-- What `AllocMaybe` returns, at `m'`: `NULL` when full, nothing changed; or
element `n`, counted and cleared, with the count and that element's leaves
written. -/
def AllocMaybePost (m : Mem) (o : Path) (n : Nat) (m' : Mem) (v : Value) : Prop :=
  (n = bound ∧ v = .null ∧ m' = m) ∨
  (n < bound ∧ v = .ptr (elemP o c.fld n) ∧ RepN c bound m' o (n + 1) ∧ ArrOk c bound m' o ∧
    Tary.leaves c structs m' (elemP o c.fld n) = Tary.zrow c structs ∧
    PWrites (fun w => w = fldPath o (nF c) ∨ ∃ x ∈ Tpool.Zw structs c.elem, w = pathApp (elemP o c.fld n) x.1) m m')

/-- **`AllocMaybe()`** (`AllocMaybePost`): `AllocMem`, the new element
cleared. When there is room, element `n`'s leaves must be readable (as every
element's are in a memory built by the program). -/
theorem allocMaybe_spec {p : Program} (hlk : lookupFun p (c.fn "AllocMaybe") = .ok (allocMaybeDef c structs))
    (hlkM : lookupFun p (c.fn "AllocMem") = .ok (allocMemDef c bound))
    (hz : Tpool.ZOk c structs p) {m : Mem} {o : Path} {n : Nat}
    (hown : OwnerAt c o) (hr : RepN c bound m o n) (ha : ArrOk c bound m o)
    (hl : n < bound → ∀ w ∈ Tpool.Zw structs c.elem, (readMem m (pathApp (elemP o c.fld n) w.1)).isSome)
    (d : Nat) :
    ∃ m' v, callAt p (d + 1) m (c.fn "AllocMaybe") (argsV c o) = .ok (m', some v) ∧
      AllocMaybePost c structs bound m o n m' v := by
  obtain ⟨loc, hfr, hr0, hp⟩ := Lary.frame_r (c := c) hown (hr.glob hown) (op := "AllocMaybe") (r := some c.eT)
    (body := [ callTo "_r" (c.fn "AllocMem") c.args
             , when (notNull "_r" c.elem) (zeroAt structs (.deref "_r") (.strct c.elem)), ret (rv "_r") ])
  change buildFrame m (allocMaybeDef c structs) (argsV c o) = .ok loc at hfr
  refine callAt_some (P := AllocMaybePost c structs bound m o n) hlk hfr rfl ?_
  rcases allocMem_spec hlkM hown hr ha d with ⟨hfull, hc⟩ | ⟨hlt, m1, hc, hR1, hA1, hW1⟩
  · refine ex_call_to (by rw [hr0]; rfl) (Tpool.alloc_args hown hp) hc ?_
    have hr1 : (loc.set "_r" .null).get? "_r" = some .null := by rw [Env.get?_set_self, hr0]; rfl
    refine ex_when (ev_bin_ok (o := .ne) (by decide) (by decide) (ev_var hr1) rfl rfl) ?_
    simp only [Bool.false_eq_true, if_false, List.nil_append]
    exact ex_ret (x_ret_some (ev_var hr1)) ⟨_, rfl, Or.inl ⟨hfull, rfl, by simp⟩⟩
  · refine ex_call_to (by rw [hr0]; rfl) (Tpool.alloc_args hown hp) hc ?_
    have hr1 : (loc.set "_r" (.ptr (elemP o c.fld n))).get? "_r" = some (.ptr (elemP o c.fld n)) := by
      rw [Env.get?_set_self, hr0]; rfl
    refine ex_when (ev_bin_ok (o := .ne) (by decide) (by decide) (ev_var hr1) rfl rfl) ?_
    simp only [if_true]
    have hl1 : ∀ w ∈ Tpool.Zw structs c.elem, (readMem m1 (pathApp (elemP o c.fld n) w.1)).isSome := by
      intro w hw
      rw [hW1.2 _ (fun x hx => by subst hx; exact nF_elem_disj o n w.1) (hl hlt w hw)]
      exact hl hlt w hw
    rw [Tary.zeroAt_eq]
    refine Tary.ex_writesL (D := elemP o c.fld n)
      (fun M fs h => by rw [← lvChain_eq]; exact resolve_chain hr1 fs h)
      _ m1 hz.1 hl1 (fun w hw σ => zw_eval structs _ _ w hw σ)
      (fun m2 hv hpw _ _ => ?_)
    refine ex_ret (x_ret_some (ev_var hr1)) ⟨_, rfl, Or.inr ⟨hlt, rfl, ?_, ?_, ?_, ?_⟩⟩
    · simp only [Mem.toStore_toMem]
      refine repN_reads hR1 (hpw.2 _ (fun r ⟨x, hx, e⟩ => ?_) (by have := hR1.cnt; simp only [rdP] at this; rw [this]; rfl))
      subst e; rw [overlaps_symm]; exact nF_elem_disj o n x.1
    · simp only [Mem.toStore_toMem]
      intro i hi
      by_cases hin : i = n
      · subst hin
        by_cases hZ : Tpool.Zw structs c.elem = []
        · have e : elemP o c.fld i = pathApp (elemP o c.fld i) [] := by simp [pathApp]
          rw [hpw.2 _ (fun r ⟨x, hx, _⟩ => by rw [hZ] at hx; cases hx) (hA1 i hi)]
          exact hA1 i hi
        · obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hZ
          have h1 : (readMem m2 (pathApp (elemP o c.fld i) w.1)).isSome := by rw [hv w hw]; rfl
          exact readMem_prefix (r := (elemP o c.fld i).root) (s := (elemP o c.fld i).steps) (t := w.1) h1
      · have e : elemP o c.fld i = pathApp (elemP o c.fld i) [] := by simp [pathApp]
        rw [hpw.2 _ (fun r ⟨x, hx, er⟩ => by
          subst er; rw [e]; exact elem_disj (Ne.symm hin) x.1 []) (hA1 i hi)]
        exact hA1 i hi
    · simp only [Mem.toStore_toMem, Tary.leaves, Tary.zrow]
      exact List.map_congr_left (fun w hw => hv w hw)
    · simp only [Mem.toStore_toMem]
      exact (hW1.mono (fun w h => Or.inl h)).trans (hpw.mono (fun w ⟨x, hx, e⟩ => Or.inr ⟨x, hx, e⟩))

/-- **`Alloc()`** (`AllocMaybePost` without its `NULL`): it traps exactly
when the array is full; otherwise the new, cleared element. -/
theorem alloc_spec {p : Program} (hlk : lookupFun p (c.fn "Alloc") = .ok (Tpool.allocDef c))
    (hlkA : lookupFun p (c.fn "AllocMaybe") = .ok (allocMaybeDef c structs))
    (hlkM : lookupFun p (c.fn "AllocMem") = .ok (allocMemDef c bound))
    (hz : Tpool.ZOk c structs p) {m : Mem} {o : Path} {n : Nat}
    (hown : OwnerAt c o) (hr : RepN c bound m o n) (ha : ArrOk c bound m o)
    (hl : n < bound → ∀ w ∈ Tpool.Zw structs c.elem, (readMem m (pathApp (elemP o c.fld n) w.1)).isSome)
    (d : Nat) :
    (n = bound ∧ callAt p (d + 2) m (c.fn "Alloc") (argsV c o) = .error (.trap trapNoMem)) ∨
    ∃ m' q, callAt p (d + 2) m (c.fn "Alloc") (argsV c o) = .ok (m', some (.ptr q)) ∧
      AllocMaybePost c structs bound m o n m' (.ptr q) := by
  obtain ⟨m', v, hc, hpost⟩ := allocMaybe_spec hlkA hlkM hz hown hr ha hl d
  rcases hpost with ⟨hfull, rfl, -⟩ | ⟨hlt, rfl, h⟩
  · exact Or.inl ⟨hfull, Tpool.alloc_trap hlk hown (hr.glob hown) hc⟩
  · exact Or.inr ⟨m', _, Lary.alloc_ok hlk hown (hr.glob hown) hc, Or.inr ⟨hlt, rfl, h⟩⟩

end Amcc.Gen.Inlary
