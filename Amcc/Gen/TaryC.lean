import Amcc.Gen.TpoolProof
import Amcc.Gen.ThashGrow

/-!
# `Tary`: the array on memory, and the functions that do not grow it

A `Tary` field (`Amcc/Gen/Seq.lean`) keeps on its owner `<f>_elems` (a heap
block holding an array of elements, or `NULL` before the first growth),
`<f>_n` (used) and `<f>_max` (allocated). This module states what the array
holds and proves the functions that do not allocate; `Amcc/Gen/TaryGrow.lean`
proves `AbsReserve`, `Reserve` and `Alloc`.

**The view is the list of rows**, a row being what it holds: the values at
its leaf paths, the ones clearing writes (`Tpool.Zw`), in order (`leaves`).
A row of a `Tary` may hold anything a struct can — scalars, pointers, the
links of other indexes, inline arrays — and a client reads it through the
pointer `Find` returns; its leaves are what such reads see. Stating the row
by its leaves rather than as one `Value` is what lets growth, which copies
an element leaf by leaf (`copyAt`), be proved without a theory of value
shapes: a copy reproduces every leaf.

* `RepB c structs m o B mx es`: the owner's `n` is `|es|`, `max` is `mx`,
  `elems` is `NULL` with `mx = 0` (`B = none`) or block `b` (`B = some b`)
  holding `mx` elements whose leaves can all be read; row `i < |es|` is
  `es[i]`. `mx ≤ 2^30`, so the doubling never overflows a `u32` nor passes
  the heap's bound.
* `n_spec`, `find_spec`, `qFind_spec`, `removeAll_spec`.
* `copyAt_chain`: what `copyAt` is — one assignment per leaf, source leaf to
  destination leaf.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.Tary

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen

variable (c : FieldCtx) (structs : List StructDef)

/-- The owner's fields. -/
def eF : Ident := c.pfN "elems"
def nF : Ident := c.pfN "n"
def mF : Ident := c.pfN "max"

/-- Two owner fields of one field with different suffixes are different. -/
theorem pfN_ne {c : FieldCtx} {x y : String} (h : x ≠ y) : c.pfN x ≠ c.pfN y := by
  intro e
  apply h
  have := congrArg String.toList e
  simp only [FieldCtx.pfN, String.toList_append, List.append_assoc] at this
  exact String.ext (List.append_cancel_left (List.append_cancel_left this))

theorem nF_ne_mF : nF c ≠ mF c := pfN_ne (by decide)
theorem nF_ne_eF : nF c ≠ eF c := pfN_ne (by decide)
theorem mF_ne_eF : mF c ≠ eF c := pfN_ne (by decide)

/-- Element `i` of the array in block `b`. -/
def elemP (b i : Nat) : Path := ⟨.blk b, [.idx i]⟩

/-- A row: the values at the element's leaf paths, in order. -/
abbrev Row := List (Option Value)

/-- The row at `q`. -/
def leaves (m : Mem) (q : Path) : Row := (Tpool.Zw structs c.elem).map (fun w => readMem m (pathApp q w.1))

/-- A cleared row: every leaf at its zero (`Alloc` appends one). -/
def zrow : Row := (Tpool.Zw structs c.elem).map (fun w => some w.2.2)

/-- Block `b` holds (at least) `mx` elements, every leaf of each readable. -/
def Arr (m : Mem) (b mx : Nat) : Prop :=
  ∀ i < mx, (readMem m (elemP b i)).isSome ∧
    ∀ w ∈ Tpool.Zw structs c.elem, (readMem m (pathApp (elemP b i) w.1)).isSome

/-- The owner's `elems`, by the block. -/
def blkV : Option Nat → Value
  | none => .null
  | some b => .ptr ⟨.blk b, []⟩

/-- **The array at owner `o`**: block `B`, `mx` allocated, rows `es`. -/
structure RepB (m : Mem) (o : Path) (B : Option Nat) (mx : Nat) (es : List Row) : Prop where
  n : rdP m o (nF c) = some (.u32 (UInt32.ofNat es.length))
  max : rdP m o (mF c) = some (.u32 (UInt32.ofNat mx))
  elems : rdP m o (eF c) = some (blkV B)
  le : es.length ≤ mx
  bound : mx ≤ 2 ^ 30
  none : B = none → mx = 0
  arr : ∀ b, B = some b → Arr c structs m b mx ∧ o.root ≠ .blk b
  rows : ∀ b, B = some b → ∀ i (h : i < es.length), leaves c structs m (elemP b i) = es[i]

/-- The array at owner `o` holds the rows `es`. -/
def Rep (m : Mem) (o : Path) (es : List Row) : Prop := ∃ B mx, RepB c structs m o B mx es

/-- What `Find(i)` returns for `i` in range: element `i` of the block. -/
def atV : Option Nat → Nat → Value
  | none, _ => .null
  | some b, i => .ptr (elemP b i)

variable {c structs}

theorem RepB.some_of_lt {m : Mem} {o : Path} {B : Option Nat} {mx : Nat} {es : List Row}
    (hr : RepB c structs m o B mx es) {i : Nat} (hi : i < es.length) : ∃ b, B = some b := by
  cases hB : B with
  | none => have := hr.none hB; have := hr.le; omega
  | some b => exact ⟨b, rfl⟩

/-- **Row `i` is what `atV B i` points at.** -/
theorem RepB.atV_row {m : Mem} {o : Path} {B : Option Nat} {mx : Nat} {es : List Row}
    (hr : RepB c structs m o B mx es) {i : Nat} (hi : i < es.length) :
    ∃ q, atV B i = .ptr q ∧ leaves c structs m q = es[i] := by
  obtain ⟨b, rfl⟩ := hr.some_of_lt hi
  exact ⟨elemP b i, rfl, hr.rows b rfl i hi⟩

theorem RepB.glob {m : Mem} {o : Path} {B : Option Nat} {mx : Nat} {es : List Row} (hown : OwnerAt c o)
    (hr : RepB c structs m o B mx es) : ∀ g, c.glob = some g → ∃ v, Env.get? m.glb g = some v := by
  intro g hg
  have h := hown
  unfold OwnerAt at h; rw [hg] at h; subst h
  exact glob_of_rdP hr.n

/-! ## `N` -/

theorem n_spec {p : Program} (hlk : lookupFun p (c.fn "N") = .ok (nDef c))
    {m : Mem} {o : Path} {B : Option Nat} {mx : Nat} {es : List Row} (hown : OwnerAt c o)
    (hr : RepB c structs m o B mx es) (d : Nat) :
    callAt p d m (c.fn "N") (argsV c o) = .ok (m, some (.u32 (UInt32.ofNat es.length))) := by
  obtain ⟨loc, hfr, hpar⟩ := reader_frame (c := c) hown (hr.glob hown) (op := "N") (r := some (.scalar .u32))
    (body := [ret (c.rpf "n")]) rfl
  exact callAt_ret_read hlk hfr rfl (ev_pq hpar hr.n) d

/-! ## `Find`, `qFind` -/

/-- `*a`, for a local holding block `b`, when something in the block can be read. -/
theorem resolve_deref_blk {m : Mem} {loc : Env} {a : Ident} {b : Nat} {s : List PathStep}
    (ha : loc.get? a = some (.ptr ⟨.blk b, []⟩)) (h : (readMem m ⟨.blk b, s⟩).isSome) :
    resolve (m.toStore loc) (.deref a) = .ok (.glb ⟨.blk b, []⟩) := by
  have h0 : (readMem m ⟨.blk b, []⟩).isSome := readMem_prefix (s := []) (by simpa using h)
  rw [readMem_blk_root] at h0
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h0
  simp only [resolve, Store.getLocal, Mem.toStore, ha, Store.rootVal, hv]

/-- `(*a)[x]`: element `k` of block `b`, when it can be read. -/
theorem resolve_at {m : Mem} {loc : Env} {a x : Ident} {b : Nat} {k : UInt32}
    (ha : loc.get? a = some (.ptr ⟨.blk b, []⟩)) (hx : loc.get? x = some (.u32 k))
    (h : (readMem m (elemP b k.toNat)).isSome) :
    resolve (m.toStore loc) (at_ a x) = .ok (.glb (elemP b k.toNat)) := by
  have hd := resolve_deref_blk ha h
  have hs := resolve_step (s := .idx k.toNat) hd (by simpa [elemP] using h)
  simp only [stepLV] at hs
  have e : resolve (m.toStore loc) (at_ a x) = resolve (m.toStore loc) (.idx (.deref a) (.lit k.toNat)) := by
    simp only [at_, resolve, evalIndex, Store.getLocal, Mem.toStore, hx, bind, Except.bind]
  rw [e, hs]; rfl

/-- A chain of steps below `(*a)[x]`. -/
theorem resolve_at_chain {m : Mem} {loc : Env} {a x : Ident} {b : Nat} {k : UInt32} (fs : List PathStep)
    (ha : loc.get? a = some (.ptr ⟨.blk b, []⟩)) (hx : loc.get? x = some (.u32 k))
    (h : (readMem m (pathApp (elemP b k.toNat) fs)).isSome) :
    resolve (m.toStore loc) (chainFrom (at_ a x) fs) = .ok (.glb (pathApp (elemP b k.toNat) fs)) :=
  resolve_chainFrom fs _ _ (resolve_at ha hx (by
    have : pathApp (elemP b k.toNat) fs = ⟨.blk b, [.idx k.toNat] ++ fs⟩ := rfl
    rw [this] at h; exact readMem_prefix h)) h

/-- The address of element `k` of the array a local points at. -/
theorem ev_addr_at {m : Mem} {loc : Env} {a x : Ident} {b : Nat} {k : UInt32}
    (ha : loc.get? a = some (.ptr ⟨.blk b, []⟩)) (hx : loc.get? x = some (.u32 k))
    (h : (readMem m (elemP b k.toNat)).isSome) :
    evalExpr (m.toStore loc) (.addr (at_ a x)) = .ok (.ptr (elemP b k.toNat)) := by
  simp only [evalExpr, resolve_at ha hx h, bind, Except.bind]

/-- `_a = parent->elems` when the block is `b`. -/
theorem rd_elems {m : Mem} {o : Path} {B : Option Nat} {mx : Nat} {es : List Row}
    (hr : RepB c structs m o B mx es) {b : Nat} (hB : B = some b) :
    rdP m o (eF c) = some (.ptr ⟨.blk b, []⟩) := by
  rw [hr.elems, hB]; rfl

theorem RepB.elem_rd {m : Mem} {o : Path} {B : Option Nat} {mx : Nat} {es : List Row}
    (hr : RepB c structs m o B mx es) {b : Nat} (hB : B = some b) {i : Nat} (hi : i < mx) :
    (readMem m (elemP b i)).isSome :=
  ((hr.arr b hB).1 i hi).1

/-- **`Find(i)`**: element `i` (whose row is `es[i]`, `RepB.atV_row`) when
`i < |es|`, else `NULL`; memory unchanged. -/
theorem find_spec {p : Program} (hlk : lookupFun p (c.fn "Find") = .ok (findDef c))
    {m : Mem} {o : Path} {B : Option Nat} {mx : Nat} {es : List Row} (hown : OwnerAt c o)
    (hr : RepB c structs m o B mx es) (i : UInt32) (d : Nat) :
    callAt p d m (c.fn "Find") (argsV c o ++ [.u32 i]) =
      .ok (m, some (if i.toNat < es.length then atV B i.toNat else .null)) := by
  have hfr := frame_fnPV (ps := [("i", .scalar .u32)]) (vs := [.u32 i]) (ls := [u32L "_i", arrL c "_a"])
    (op := "Find") (r := some c.eT)
    (body := [ when (le (c.rpf "n") (rv "i")) [ret c.enul]
             , set (lv "_i") (rv "i"), set (lv "_a") (c.rpf "elems"), ret (.addr (at_ "_a" "_i")) ])
    hown (hr.glob hown) rfl (by simp [u32L, arrL, LocalDef.zeroed, ConstInit]) rfl
  generalize hloc : frameOfV c o [("i", .scalar .u32)] [.u32 i] [u32L "_i", arrL c "_a"] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; simp only [arrL]; frame_get hown
  have hi : loc.get? "i" = some (.u32 i) := by rw [← hloc]; simp only [arrL]; frame_get hown
  have h_i : (loc.get? "_i").isSome := by rw [← hloc]; simp only [arrL]; frame_get hown
  have h_a : (loc.get? "_a").isSome := by rw [← hloc]; simp only [arrL]; frame_get hown
  have hlen : (UInt32.ofNat es.length).toNat = es.length := by
    rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by have := hr.le; have := hr.bound; omega)
  have hle : evalExpr (m.toStore loc) (le (c.rpf "n") (rv "i")) = .ok (.bool (decide (es.length ≤ i.toNat))) := by
    refine (ev_bin_ok (by decide) (by decide) (ev_pq hpar hr.n) (ev_var hi) rfl).trans ?_
    simp [UInt32.le_iff_toNat_le, hlen]
  refine callAt_val hlk hfr rfl ?_
  by_cases hlt : i.toNat < es.length
  · simp only [hlt, if_true]
    obtain ⟨b, hB⟩ := hr.some_of_lt hlt
    refine ex_when hle ?_
    simp only [show decide (es.length ≤ i.toNat) = false by simp; omega, if_false, Bool.false_eq_true,
      List.nil_append]
    refine s_var h_i (ev_var hi) ?_
    have h_a' : ((loc.set "_i" (.u32 i)).get? "_a").isSome := by rw [Env.get?_set_ne _ (by decide)]; exact h_a
    have hpar' : (loc.set "_i" (.u32 i)).get? "parent" = some (.ptr o) := by
      rw [Env.get?_set_ne _ (by decide)]; exact hpar
    refine s_var h_a' (ev_pq hpar' (rd_elems hr hB)) ?_
    have ha : ((loc.set "_i" (.u32 i)).set "_a" (.ptr ⟨.blk b, []⟩)).get? "_a" = some (.ptr ⟨.blk b, []⟩) := by
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h_a'; rw [Env.get?_set_self, hw]; rfl
    have hx : ((loc.set "_i" (.u32 i)).set "_a" (.ptr ⟨.blk b, []⟩)).get? "_i" = some (.u32 i) := by
      rw [Env.get?_set_ne _ (by decide)]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h_i; rw [Env.get?_set_self, hw]; rfl
    refine ex_ret (x_ret_some (ev_addr_at ha hx (hr.elem_rd hB (by have := hr.le; omega)))) ⟨rfl, ?_⟩
    simp only [outV, hB, atV]
  · simp only [hlt, if_false]
    refine ex_when hle ?_
    simp only [show decide (es.length ≤ i.toNat) = true by simp; omega, if_true, List.cons_append,
      List.nil_append]
    exact ex_ret (x_ret_some rfl) ⟨rfl, rfl⟩

/-- **`qFind(i)`**, `i < |es|`: element `i`; memory unchanged. -/
theorem qFind_spec {p : Program} (hlk : lookupFun p (c.fn "qFind") = .ok (qFindDef c))
    {m : Mem} {o : Path} {B : Option Nat} {mx : Nat} {es : List Row} (hown : OwnerAt c o)
    (hr : RepB c structs m o B mx es) (i : UInt32) (hi : i.toNat < es.length) (d : Nat) :
    callAt p d m (c.fn "qFind") (argsV c o ++ [.u32 i]) = .ok (m, some (atV B i.toNat)) := by
  have hfr := frame_fnPV (ps := [("i", .scalar .u32)]) (vs := [.u32 i]) (ls := [u32L "_i", arrL c "_a"])
    (op := "qFind") (r := some c.eT)
    (body := [set (lv "_i") (rv "i"), set (lv "_a") (c.rpf "elems"), ret (.addr (at_ "_a" "_i"))])
    hown (hr.glob hown) rfl (by simp [u32L, arrL, LocalDef.zeroed, ConstInit]) rfl
  generalize hloc : frameOfV c o [("i", .scalar .u32)] [.u32 i] [u32L "_i", arrL c "_a"] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; simp only [arrL]; frame_get hown
  have hiv : loc.get? "i" = some (.u32 i) := by rw [← hloc]; simp only [arrL]; frame_get hown
  have h_i : (loc.get? "_i").isSome := by rw [← hloc]; simp only [arrL]; frame_get hown
  have h_a : (loc.get? "_a").isSome := by rw [← hloc]; simp only [arrL]; frame_get hown
  obtain ⟨b, hB⟩ := hr.some_of_lt hi
  refine callAt_val hlk hfr rfl ?_
  refine s_var h_i (ev_var hiv) ?_
  have h_a' : ((loc.set "_i" (.u32 i)).get? "_a").isSome := by rw [Env.get?_set_ne _ (by decide)]; exact h_a
  have hpar' : (loc.set "_i" (.u32 i)).get? "parent" = some (.ptr o) := by
    rw [Env.get?_set_ne _ (by decide)]; exact hpar
  refine s_var h_a' (ev_pq hpar' (rd_elems hr hB)) ?_
  have ha : ((loc.set "_i" (.u32 i)).set "_a" (.ptr ⟨.blk b, []⟩)).get? "_a" = some (.ptr ⟨.blk b, []⟩) := by
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h_a'; rw [Env.get?_set_self, hw]; rfl
  have hx : ((loc.set "_i" (.u32 i)).set "_a" (.ptr ⟨.blk b, []⟩)).get? "_i" = some (.u32 i) := by
    rw [Env.get?_set_ne _ (by decide)]
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h_i; rw [Env.get?_set_self, hw]; rfl
  refine ex_ret (x_ret_some (ev_addr_at ha hx (hr.elem_rd hB (by have := hr.le; omega)))) ⟨rfl, ?_⟩
  simp only [outV, hB, atV]

/-! ## `RemoveAll` -/

/-- **`RemoveAll()`**: the array is empty; only `n` is written (the block
and `max` stay, so the next `Alloc`s reuse it). -/
theorem removeAll_spec {p : Program} (hlk : lookupFun p (c.fn "RemoveAll") = .ok (removeAllDef c))
    {m : Mem} {o : Path} {B : Option Nat} {mx : Nat} {es : List Row} (hown : OwnerAt c o)
    (hr : RepB c structs m o B mx es) (d : Nat) :
    callAt p d m (c.fn "RemoveAll") (argsV c o) = .ok (wrP m o (nF c) (.u32 (UInt32.ofNat 0)), none) ∧
      RepB c structs (wrP m o (nF c) (.u32 (UInt32.ofNat 0))) o B mx [] ∧
      PWrites (· = fldPath o (nF c)) m (wrP m o (nF c) (.u32 (UInt32.ofNat 0))) := by
  obtain ⟨loc, hfr, hpar⟩ := reader_frame (c := c) hown (hr.glob hown) (op := "RemoveAll") (r := none)
    (body := [set (c.pf "n") (u32l 0)]) rfl
  change buildFrame m (removeAllDef c) (argsV c o) = .ok loc at hfr
  have hx : ∀ cc, execAt p cc (removeAllDef c).body (m.toStore loc) =
      .ok ((wrP m o (nF c) (.u32 (UInt32.ofNat 0))).toStore loc, .normal) := fun cc =>
    x_set_pq hpar hr.n rfl
  have hw : PWrites (· = fldPath o (nF c)) m (wrP m o (nF c) (.u32 (UInt32.ofNat 0))) :=
    (PWrites.refl (· = fldPath o (nF c)) m).wrP (q := o) (f := nF c) rfl _
  have hkeep : ∀ r, r.overlaps (fldPath o (nF c)) = false → (readMem m r).isSome →
      readMem (wrP m o (nF c) (.u32 (UInt32.ofNat 0))) r = readMem m r := fun r hr' hs =>
    hw.2 r (fun w e => by subst e; rw [overlaps_symm]; exact hr') hs
  have hne : ∀ f, f ≠ nF c → rdP (wrP m o (nF c) (.u32 (UInt32.ofNat 0))) o f = rdP m o f :=
    fun f hf => rdP_wrP_fld m o hf _
  refine ⟨?_, ⟨rdP_wrP_self (by rw [hr.n]; rfl) _, ?_, ?_, by simp, hr.bound, hr.none, fun b hb => ?_,
    fun b _ i hi => by simp at hi⟩, hw⟩
  · simp only [callAt, hlk, hfr, execStmt_of_forall hx d, bind, Except.bind]; rfl
  · rw [hne _ (Ne.symm (nF_ne_mF c))]; exact hr.max
  · rw [hne _ (Ne.symm (nF_ne_eF c))]; exact hr.elems
  · obtain ⟨hrd, hroot⟩ := hr.arr b hb
    have hov : ∀ s, (⟨.blk b, s⟩ : Path).overlaps (fldPath o (nF c)) = false := fun s =>
      overlaps_of_root_ne (by simpa [fldPath] using Ne.symm hroot)
    refine ⟨fun i hi => ⟨?_, fun w hw' => ?_⟩, hroot⟩
    · have h1 := (hrd i hi).1
      rw [hkeep (elemP b i) (hov _) h1]; exact h1
    · have e : pathApp (elemP b i) w.1 = ⟨.blk b, [.idx i] ++ w.1⟩ := rfl
      have h1 := (hrd i hi).2 w hw'
      rw [e] at h1 ⊢
      rw [hkeep _ (hov _) h1]; exact h1

/-! ## Copying an element -/

theorem chainFrom_snoc (l : LVal) (fs : List PathStep) (s : PathStep) :
    chainFrom l (fs ++ [s]) = stepLV (chainFrom l fs) s := by
  simp [chainFrom, List.foldl_append]

/-- **What `copyAtF` is**: one assignment per leaf, from the source's leaf to
the destination's. -/
theorem copyAtF_chain (dst src : LVal) :
    ∀ n t (fs : List PathStep), copyAtF structs n (chainFrom dst fs) (chainFrom src fs) t =
      (zw structs n t).map (fun w => set (chainFrom dst (fs ++ w.1)) (.rd (chainFrom src (fs ++ w.1))))
  | 0, _, _ => by simp [copyAtF, zw]
  | _ + 1, .scalar t, fs => by simp [copyAtF, zw]
  | _ + 1, .ptr (.strct e), fs => by simp [copyAtF, zw]
  | _ + 1, .ptr (.scalar _), fs => by simp [copyAtF, zw]
  | _ + 1, .ptr (.ptr _), fs => by simp [copyAtF, zw]
  | _ + 1, .ptr (.arr _ _), fs => by simp [copyAtF, zw]
  | _ + 1, .ptr .span, fs => by simp [copyAtF, zw]
  | _ + 1, .span, fs => by simp [copyAtF, zw]
  | n + 1, .strct s, fs => by
    simp only [copyAtF, zw]
    cases structs.find? (fun d => d.name == s) with
    | none => rfl
    | some d =>
      simp only
      rw [List.map_flatMap]
      congr 1
      funext ft
      obtain ⟨f, t⟩ := ft
      simp only
      rw [show LVal.fld (chainFrom dst fs) f = chainFrom dst (fs ++ [.fld f]) from (chainFrom_snoc dst fs (.fld f)).symm,
        show LVal.fld (chainFrom src fs) f = chainFrom src (fs ++ [.fld f]) from (chainFrom_snoc src fs (.fld f)).symm,
        copyAtF_chain dst src n t (fs ++ [PathStep.fld f]), List.map_map]
      congr 1
      funext w
      simp [List.append_assoc]
  | n + 1, .arr t k, fs => by
    simp only [copyAtF, zw]
    rw [List.map_flatMap]
    congr 1
    funext i
    rw [show LVal.idx (chainFrom dst fs) (.lit i) = chainFrom dst (fs ++ [.idx i]) from (chainFrom_snoc dst fs (.idx i)).symm,
      show LVal.idx (chainFrom src fs) (.lit i) = chainFrom src (fs ++ [.idx i]) from (chainFrom_snoc src fs (.idx i)).symm,
      copyAtF_chain dst src n t (fs ++ [PathStep.idx i]), List.map_map]
    congr 1
    funext w
    simp [List.append_assoc]

/-- `copyAt` an element: one assignment per leaf of the element's type. -/
theorem copyAt_eq (dst src : LVal) :
    copyAt structs dst src (.strct c.elem) =
      (Tpool.Zw structs c.elem).map (fun w => set (chainFrom dst w.1) (.rd (chainFrom src w.1))) := by
  have := copyAtF_chain (structs := structs) dst src (2 * structs.length + 2) (.strct c.elem) []
  simpa [chainFrom] using this

end Amcc.Gen.Tary
