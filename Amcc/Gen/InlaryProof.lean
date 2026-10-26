import Amcc.Gen.Seq
import Amcc.Gen.Calls
import Amcc.Gen.ZeroProof
import Amcc.Gen.XrefProof

/-!
# `Inlary` of a ctype: the elements, and the frame law between them

An `Inlary` field of a ctype with `min = max = N` (`Amcc/Gen/Seq.lean`) is an
array of `N` elements inline in its owner; element `i` is the object at
`elemP o f i`, the owner's path with `.f[i]` appended. `N` returns `N`;
`Find(i)` returns element `i` for `i < N` and `NULL` otherwise; `qFind(i)`
returns element `i` (and is out of range, an error, past the bound).

**The elements are disjoint**, and that is the fact a client uses: an
element is an ordinary owner, so each index inside it (a list, a tree, a
hash whose owner ctype is the element's) has its call specifications at
owner `elemP o f i` with no change; and an operation on an index inside
element `i` keeps every index inside element `j ≠ i`. `elem_disj` is the
path fact (no path below one element overlaps a path below another);
`frame_elems` the frame law, proved once over any index's `Xref.IxSpec`
from its footprint by name; `insert_keeps`, `remove_keeps` the two
operations an `IxSpec` describes. A schema that uses an `Inlary` of 2 for
two symmetric halves relies on this: an insert into one half's tree leaves
the other half's tree as it was.
-/

namespace Amcc.Gen.Inlary

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen

/-! ## The elements -/

/-- Element `i` of the inline array `f` on the object at `o`. -/
def elemP (o : Path) (f : Ident) (i : Nat) : Path := ⟨o.root, o.steps ++ [.fld f, .idx i]⟩

theorem elem_app (o : Path) (f : Ident) (i : Nat) (s : List PathStep) :
    pathApp (elemP o f i) s = pathApp o ([.fld f] ++ (.idx i :: s)) := by
  simp [pathApp, elemP]

/-- **No path below element `i` overlaps a path below element `j ≠ i`.** -/
theorem elem_disj {o : Path} {f : Ident} {i j : Nat} (hij : i ≠ j) (s t : List PathStep) :
    (pathApp (elemP o f i) s).overlaps (pathApp (elemP o f j) t) = false := by
  rw [elem_app, elem_app]
  refine overlaps_pathApp ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨u, hu⟩ := h; simp at hu; exact hij hu.1
  · obtain ⟨u, hu⟩ := h; simp at hu; exact hij hu.1.symm

/-- A field of element `i` and a field of element `j ≠ i` do not overlap. -/
theorem elem_fld_disj {o : Path} {f g h : Ident} {i j : Nat} (hij : i ≠ j) :
    (fldPath (elemP o f i) g).overlaps (fldPath (elemP o f j) h) = false :=
  elem_disj hij [.fld g] [.fld h]

/-! ## `N`, `Find`, `qFind` -/

variable {c : FieldCtx} {bound : Nat}

/-- **`N()`**: the bound. -/
theorem n_spec {p : Program} (hlk : lookupFun p (c.fn "N") = .ok (nDef c bound)) (m : Mem) (d : Nat) :
    callAt p d m (c.fn "N") [] = .ok (m, some (.u32 bound.toUInt32)) :=
  callAt_ret_read hlk rfl rfl rfl d

theorem glob_of {m : Mem} {o : Path} {w : Value} (hown : OwnerAt c o) (hw : rdP m o c.fld = some w) :
    ∀ g, c.glob = some g → ∃ v, Env.get? m.glb g = some v := by
  intro g hg
  have h := hown
  unfold OwnerAt at h; rw [hg] at h; subst h
  exact glob_of_rdP hw

/-- The address of element `k` of the array on `parent`. -/
theorem ev_addr_elem {m : Mem} {loc : Env} {o : Path} {f x : Ident} {vs : List Value} {k : UInt32}
    (hpar : loc.get? "parent" = some (.ptr o)) (hA : rdP m o f = some (.arr vs))
    (hx : loc.get? x = some (.u32 k)) (hk : k.toNat < vs.length) :
    evalExpr (m.toStore loc) (.addr (.idx (fx "parent" f) (.var x))) = .ok (.ptr (elemP o f k.toNat)) := by
  have hr : (m.toStore loc).readPath (fldPath o f) = some (.arr vs) := by rw [readMem_toStore]; exact hA
  have hroot : ∃ v, (m.toStore loc).rootVal o.root = some v := by
    simp only [Store.readPath, fldPath] at hr
    cases h : (m.toStore loc).rootVal o.root with
    | none => simp [h] at hr
    | some v => exact ⟨v, rfl⟩
  obtain ⟨v, hv⟩ := hroot
  simp only [fldPath] at hr
  simp only [evalExpr, resolve, evalIndex, fx, Store.getLocal, Mem.toStore, hx, hpar, bind, Except.bind]
  simp only [Mem.toStore] at hv hr
  simp only [hv, hr, hk, if_true, elemP, List.append_assoc, List.cons_append, List.nil_append]

/-- **`Find(i)`**: element `i` when `i < N`, else `NULL`; memory unchanged. -/
theorem find_spec {p : Program} (hlk : lookupFun p (c.fn "Find") = .ok (findDef c bound)) (hb : bound < 2 ^ 32)
    {m : Mem} {o : Path} (hown : OwnerAt c o) {vs : List Value} (hA : rdP m o c.fld = some (.arr vs))
    (hlen : vs.length = bound) (i : UInt64) (d : Nat) :
    callAt p d m (c.fn "Find") (argsV c o ++ [.u64 i]) =
      .ok (m, some (if i.toNat < bound then .ptr (elemP o c.fld i.toNat) else .null)) := by
  have hfr := frame_fnPV (ps := [("i", .scalar .u64)]) (vs := [.u64 i]) (ls := [u32L "_i"]) (op := "Find")
    (r := some c.eT)
    (body := [ when (le (u64l bound) (rv "i")) [ret c.enul]
             , set (lv "_i") (.cast .u32 (rv "i"))
             , ret (.addr (.idx (arr c) (.var "_i"))) ])
    hown (glob_of hown hA) rfl (by simp [u32L, LocalDef.zeroed, ConstInit]) rfl
  generalize hloc : frameOfV c o [("i", .scalar .u64)] [.u64 i] [u32L "_i"] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have hi : loc.get? "i" = some (.u64 i) := by rw [← hloc]; frame_get hown
  have h_i : loc.get? "_i" = some (.u32 (0 : Nat).toUInt32) := by rw [← hloc]; frame_get hown
  have hbt : bound.toUInt64.toNat = bound := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hle : evalExpr (m.toStore loc) (le (u64l bound) (rv "i")) = .ok (.bool (decide (bound ≤ i.toNat))) := by
    refine (ev_bin_ok (by decide) (by decide) rfl (ev_var hi) rfl).trans ?_
    simp [UInt64.le_iff_toNat_le, hbt]
  refine callAt_val hlk hfr rfl ?_
  by_cases hlt : i.toNat < bound
  · simp only [hlt, if_true]
    refine ex_when hle ?_
    simp only [show decide (bound ≤ i.toNat) = false by simp; omega, if_false, Bool.false_eq_true,
      List.nil_append]
    have hk : (i.toUInt32).toNat = i.toNat := by
      rw [UInt64.toNat_toUInt32]; exact Nat.mod_eq_of_lt (by omega)
    have hc : evalExpr (m.toStore loc) (.cast .u32 (rv "i")) = .ok (.u32 i.toUInt32) := by
      simp only [evalExpr, rv, resolve, Store.getLocal, Mem.toStore, hi, readLoc, bind, Except.bind, evalCast]
    refine ex_cons (x_set_var (p := p) h_i hc) ?_
    have hx : (loc.set "_i" (.u32 i.toUInt32)).get? "_i" = some (.u32 i.toUInt32) := by
      rw [Env.get?_set_self, h_i]; rfl
    have hpar' : (loc.set "_i" (.u32 i.toUInt32)).get? "parent" = some (.ptr o) := by
      rw [Env.get?_set_ne _ (by decide)]; exact hpar
    refine ex_ret (x_ret_some (ev_addr_elem hpar' hA hx (by omega))) ⟨rfl, ?_⟩
    simp only [outV, hk]
  · simp only [hlt, if_false]
    refine ex_when hle ?_
    simp only [show decide (bound ≤ i.toNat) = true by simp; omega, if_true, List.cons_append, List.nil_append]
    exact ex_ret (x_ret_some rfl) ⟨rfl, rfl⟩

/-- **`qFind(i)`**, `i < N`: element `i`; memory unchanged. -/
theorem qFind_spec {p : Program} (hlk : lookupFun p (c.fn "qFind") = .ok (qFindDef c))
    {m : Mem} {o : Path} (hown : OwnerAt c o) {vs : List Value} (hA : rdP m o c.fld = some (.arr vs))
    (i : UInt32) (hi : i.toNat < vs.length) (d : Nat) :
    callAt p d m (c.fn "qFind") (argsV c o ++ [.u32 i]) = .ok (m, some (.ptr (elemP o c.fld i.toNat))) := by
  have hfr := frame_fnPV (ps := [("i", .scalar .u32)]) (vs := [.u32 i]) (ls := [u32L "_i"]) (op := "qFind")
    (r := some c.eT)
    (body := [set (lv "_i") (rv "i"), ret (.addr (.idx (arr c) (.var "_i")))])
    hown (glob_of hown hA) rfl (by simp [u32L, LocalDef.zeroed, ConstInit]) rfl
  generalize hloc : frameOfV c o [("i", .scalar .u32)] [.u32 i] [u32L "_i"] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have hiv : loc.get? "i" = some (.u32 i) := by rw [← hloc]; frame_get hown
  have h_i : loc.get? "_i" = some (.u32 (0 : Nat).toUInt32) := by rw [← hloc]; frame_get hown
  refine callAt_val hlk hfr rfl ?_
  refine ex_cons (x_set_var (p := p) h_i (ev_var hiv)) ?_
  have hx : (loc.set "_i" (.u32 i)).get? "_i" = some (.u32 i) := by rw [Env.get?_set_self, h_i]; rfl
  have hpar' : (loc.set "_i" (.u32 i)).get? "parent" = some (.ptr o) := by
    rw [Env.get?_set_ne _ (by decide)]; exact hpar
  exact ex_ret (x_ret_some (ev_addr_elem hpar' hA hx hi)) ⟨rfl, rfl⟩

/-! ## The frame law between elements -/

section frame

open Xref

variable {p : Program} {ci : FieldCtx} (S : IxSpec p ci)

/-- A readable field is not in a block of pointers, or of records of other
names, as paths. -/
theorem fld_blk_disj {m : Mem} {F : List Ident} {w ww : Path} (hs : (readMem m w).isSome)
    (hw : ∃ x f, w = fldPath x f ∧ f ∉ F)
    (hb : ∃ b vs, ww = ⟨.blk b, []⟩ ∧ readMem m ww = some (.arr vs) ∧ ∀ y ∈ vs, ElemV F y) :
    w.overlaps ww = false := by
  obtain ⟨x, f, rfl, hf⟩ := hw
  obtain ⟨b, vs, rfl, hb, hp⟩ := hb
  exact overlaps_of_root_ne (by simpa [fldPath] using fld_not_elemarr hb hp hs hf)

/-- **The frame law between elements.** A change of memory that writes only
what an operation of the index at element `i` writes — its names on the
owner there, its names on the rows `Ri`, and its blocks — keeps the same
index's representation at element `j ≠ i`, when the rows written at `i` are
not element `j`'s rows, no row is inside either element, the two own
different blocks, and what is written can be read (as every operation's
footprint can). -/
theorem frame_elems {O : Path} {f : Ident} {i j : Nat} (hij : i ≠ j) {m m' : Mem} {vj : S.V}
    {Ri : Path → Prop}
    (hw : PWrites (fun w => NameFp (· = elemP O f i) S.on w ∨ NameFp Ri S.wn w ∨ S.aux m (elemP O f i) w) m m')
    (hrep : S.Rep m (elemP O f j) vj)
    (hwR : ∀ w, NameFp (· = elemP O f i) S.on w ∨ NameFp Ri S.wn w → (readMem m w).isSome)
    (hAi : ∀ w, S.aux m (elemP O f i) w →
      ∃ b vs, w = ⟨.blk b, []⟩ ∧ readMem m w = some (.arr vs) ∧ ∀ x ∈ vs, ElemV S.auxF x)
    (hrows : ∀ x y, Ri x → S.rows vj y → x.overlaps y = false)
    (hRo : ∀ x, Ri x → x.overlaps (elemP O f j) = false)
    (hro : ∀ y, S.rows vj y → (elemP O f i).overlaps y = false)
    (haux : ∀ w, S.aux m (elemP O f i) w → S.aux m (elemP O f j) w → False) :
    S.Rep m' (elemP O f j) vj := by
  have hAj := S.auxPtr hrep
  have hrd : ∀ r, NameFp (· = elemP O f j) S.on r ∨ NameFp (S.rows vj) S.rn r ∨ S.aux m (elemP O f j) r →
      (readMem m r).isSome := by
    rintro r (hr | hr | hr)
    · exact S.repReadable hrep r (Or.inl hr)
    · exact S.repReadable hrep r (Or.inr hr)
    · obtain ⟨b, vs, -, hb, -⟩ := hAj r hr; rw [hb]; rfl
  refine S.repReads hrep (fun r hr => hw.2 r (fun w hww => ?_) (hrd r hr))
  rcases hww with ⟨x, g, rfl, hg, rfl⟩ | ⟨x, g, hx, hg, rfl⟩ | hww <;>
    rcases hr with ⟨y, h, rfl, hh, rfl⟩ | ⟨y, h, hy, hh, rfl⟩ | hr
  · exact elem_fld_disj hij
  · exact fldPath_disjoint (hro y hy)
  · exact fld_blk_disj (hwR _ (Or.inl ⟨_, g, rfl, hg, rfl⟩)) ⟨_, _, rfl, S.auxOwn g (Or.inl hg)⟩ (hAj r hr)
  · exact fldPath_disjoint (hRo x hx)
  · exact fldPath_disjoint (hrows x y hx hy)
  · exact fld_blk_disj (hwR _ (Or.inr ⟨x, g, hx, hg, rfl⟩)) ⟨_, _, rfl, S.auxOwn g (Or.inr (Or.inr hg))⟩ (hAj r hr)
  · rw [overlaps_symm]
    exact fld_blk_disj (hrd _ (Or.inl ⟨_, h, rfl, hh, rfl⟩)) ⟨_, _, rfl, S.auxOwn h (Or.inl hh)⟩ (hAi w hww)
  · rw [overlaps_symm]
    exact fld_blk_disj (hrd _ (Or.inr (Or.inl ⟨y, h, hy, hh, rfl⟩))) ⟨_, _, rfl, S.auxOwn h (Or.inr (Or.inl hh))⟩
      (hAi w hww)
  · obtain ⟨b, -, rfl, -⟩ := hAi w hww
    obtain ⟨b', -, rfl, -⟩ := hAj r hr
    by_cases e : b = b'
    · subst e; exact absurd (haux _ hww hr) id
    · exact overlaps_of_root_ne (by simp [e])

/-- What the index reads at element `i`, readable. -/
theorem own_readable {m : Mem} {o : Path} {v : S.V} (hrep : S.Rep m o v) :
    ∀ w, NameFp (· = o) S.on w → (readMem m w).isSome :=
  fun w hw => S.repReadable hrep w (Or.inl hw)

/-- **An insert at element `i` keeps the index at element `j ≠ i`**: the row
goes into element `i`'s index (`IxSpec.insert`), and element `j`'s holds the
same view in the memory after, when the rows of the two are apart and none
is inside the array, and the two elements own different blocks. -/
theorem insert_keeps {O : Path} {f : Ident} {i j : Nat} (hij : i ≠ j) {m : Mem} {vi vj : S.V} {q : Path}
    (d : Nat) (hfresh : m.Fresh) (hown : OwnerAt ci (elemP O f i))
    (hrepi : S.Rep m (elemP O f i) vi) (hrdy : S.Ready m (elemP O f i) vi q) (hfit : S.Fit m (elemP O f i) vi q)
    (hok : S.Ok (elemP O f i) vi q) (hrepj : S.Rep m (elemP O f j) vj)
    (hrows : ∀ x y, (x = q ∨ S.rows vi x) → S.rows vj y → x.overlaps y = false)
    (hRo : ∀ x, (x = q ∨ S.rows vi x) → x.overlaps (elemP O f j) = false)
    (hro : ∀ y, S.rows vj y → (elemP O f i).overlaps y = false)
    (haux : ∀ w, S.aux m (elemP O f i) w → S.aux m (elemP O f j) w → False) :
    (∃ m', callAt p (d + S.kIns) m (ci.fn S.insOp) (argsV ci (elemP O f i) ++ [.ptr q]) = .ok (m', S.insRet) ∧
      S.Rep m' (elemP O f i) (S.ins vi q) ∧ S.Rep m' (elemP O f j) vj) ∨
    ∃ k, callAt p (d + S.kIns) m (ci.fn S.insOp) (argsV ci (elemP O f i) ++ [.ptr q]) = .error (.trap k) := by
  rcases S.insert d hfresh hown hrepi hrdy hfit hok with ⟨m', hc, hr', -, hw, -⟩ | ht
  · refine Or.inl ⟨m', hc, hr', frame_elems S hij hw hrepj (fun w hw' => ?_) (S.auxPtr hrepi) hrows hRo hro haux⟩
    rcases hw' with hw' | ⟨x, g, hx, hg, rfl⟩
    · exact own_readable S hrepi w hw'
    · rcases hx with rfl | hx
      · exact S.readyReadable hrdy _ ⟨x, g, rfl, S.wnR g hg, rfl⟩
      · exact S.repReadable hrepi _ (Or.inr ⟨x, g, hx, S.wnR g hg, rfl⟩)
  · exact Or.inr ht

/-- **A remove at element `i` keeps the index at element `j ≠ i`.** -/
theorem remove_keeps {O : Path} {f : Ident} {i j : Nat} (hij : i ≠ j) {m : Mem} {vi vj : S.V} {q : Path}
    (d : Nat) (hown : OwnerAt ci (elemP O f i)) (hrepi : S.Rep m (elemP O f i) vi) (hq : S.mem vi q)
    (hrepj : S.Rep m (elemP O f j) vj)
    (hrows : ∀ x y, S.rows vi x → S.rows vj y → x.overlaps y = false)
    (hRo : ∀ x, S.rows vi x → x.overlaps (elemP O f j) = false)
    (hro : ∀ y, S.rows vj y → (elemP O f i).overlaps y = false)
    (haux : ∀ w, S.aux m (elemP O f i) w → S.aux m (elemP O f j) w → False) :
    ∃ m', callAt p (d + S.kRem) m (ci.fn "Remove") (argsV ci (elemP O f i) ++ [.ptr q]) = .ok (m', none) ∧
      S.Rep m' (elemP O f i) (S.del vi q) ∧ S.Rep m' (elemP O f j) vj := by
  obtain ⟨m', hc, hr', -, -, hw, -⟩ := S.remove d hown hrepi hq
  refine ⟨m', hc, hr', frame_elems S hij hw hrepj (fun w hw' => ?_) (S.auxPtr hrepi) hrows hRo hro haux⟩
  rcases hw' with hw' | ⟨x, g, hx, hg, rfl⟩
  · exact own_readable S hrepi w hw'
  · exact S.repReadable hrepi _ (Or.inr ⟨x, g, hx, S.wnR g hg, rfl⟩)

end frame

end Amcc.Gen.Inlary
