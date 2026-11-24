import Amcc.Gen.Ufind
import Amcc.Gen.LlistProof

/-!
# `Ufind`: call specifications and frame law (card `ufind`)

Proved once for any `FieldCtx` `c` whose six fields (`up`, `rank`, `sz`, `in`, `n`, `nclass`)
are distinct (`Valid c`):

* `Rep c m o v`: memory `m` holds a disjoint-set forest representing partition `v` at owner `o`,
  with strictly increasing `rank` along `up` pointers, `rank < 32`, and `2 ^ rank r ≤ sz r = C.length`
  at every class root `r`.
* `rootOf c m x`: the unique root reached from `x` (`walkUp (upOf c m) 32 x`).
* `root_iff`: under `Rep c m o v`, `rootOf c m a = rootOf c m b ↔ InSameClass v a b`.
* `rep_reads`: frame law over `fp c o (· ∈ members v)`.
* `n_spec`, `nclass_spec`: `N` returns `(members v).length`, `NClass` returns `v.length`.
* `insert_spec`: fresh ready row `q` becomes singleton class `[q] :: v`.
* `root_spec`: returns `rootOf c m q`, memory unchanged.
* `find_spec`: returns `rootOf c m q`, keeps `Rep c m' o v` and `rootOf c m' x = rootOf c m x`
  for every member `x`, writing only `fldPath y (upF c)` for members `y` in `q`'s class.
* `union_merged`, `union_same`: union by rank, returning `true` on `mergePart v A B` or `false`
  with `v` unchanged when already in one class.
* `sameQ_spec`: returns `decide (InSameClass v a b)`, keeping `Rep` and all `rootOf`.
* `classN_spec`: returns `C.length` for `q`'s class `C`, keeping `Rep` and all `rootOf`.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.Ufind

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen Amcc.Containers

/-! ## Field names, validity, footprint, and representation -/

def ownerNames (c : FieldCtx) : List Ident := [c.pfN "n", c.pfN "nclass"]
def rowNames (c : FieldCtx) : List Ident := [upF c, rankF c, szF c, inF c]
def names (c : FieldCtx) : List Ident := rowNames c ++ ownerNames c

/-- Six field names distinct. Decidable per field. -/
def Valid (c : FieldCtx) : Prop := (names c).Nodup

instance (c : FieldCtx) : Decidable (Valid c) := by unfold Valid; infer_instance

/-- Pointer encoding matching `Llist.encP`. -/
def encP : Option Path → Value
  | none => .null
  | some q => .ptr q

/-- Footprint of a `Ufind` structure at owner `o` over rows `S`. -/
def fp (c : FieldCtx) (o : Path) (S : Path → Prop) (w : Path) : Prop :=
  (∃ f, f ∈ ownerNames c ∧ w = fldPath o f) ∨
  (∃ x f, S x ∧ f ∈ rowNames c ∧ w = fldPath x f)

/-- Owner and member rows pairwise equal or disjoint. -/
def SepOn (o : Path) (S : Path → Prop) : Prop :=
  ∀ a b, (a = o ∨ S a) → (b = o ∨ S b) → Sep a b

/-- Abstract forest fields on rows. -/
structure FState where
  up   : Path → Option Path
  rank : Path → Nat
  sz   : Path → Nat

/-- Fuel-bounded walk following `up` pointers to a root (`up x = none`). -/
def walkUp (up : Path → Option Path) : Nat → Path → Path
  | 0, x => x
  | k + 1, x => match up x with | none => x | some p => walkUp up k p

/-- Read `x`'s `up` pointer from memory. -/
def upOf (c : FieldCtx) (m : Mem) (x : Path) : Option Path :=
  match rdP m x (upF c) with
  | some (.ptr p) => some p
  | _ => none

/-- The class representative reached from `x` in memory `m`. -/
def rootOf (c : FieldCtx) (m : Mem) (x : Path) : Path :=
  walkUp (upOf c m) 32 x

/-- Pure forest well-formedness over partition `v`. -/
structure ForestOk (st : FState) (v : List (List Path)) : Prop where
  part      : PartOk v
  nBound    : (members v).length < 2 ^ 32
  rankBound : ∀ x ∈ members v, st.rank x < 32
  rankLt    : ∀ x ∈ members v, ∀ p, st.up x = some p →
                p ∈ members v ∧ InSameClass v x p ∧ st.rank x < st.rank p
  classRoot : ∀ C ∈ v, ∃ r ∈ C, st.up r = none ∧
                (∀ x ∈ C, st.up x = none → x = r) ∧
                st.sz r = C.length ∧ 2 ^ st.rank r ≤ st.sz r
  szBound   : ∀ x ∈ members v, st.sz x < 2 ^ 32

/-- Memory `m` encodes forest `st` on owner `o` and rows `S`. -/
structure Enc (c : FieldCtx) (m : Mem) (o : Path) (st : FState) (n nc : Nat) (S : Path → Prop) : Prop where
  nRd   : rdP m o (c.pfN "n") = some (.u32 (UInt32.ofNat n))
  ncRd  : rdP m o (c.pfN "nclass") = some (.u32 (UInt32.ofNat nc))
  rowRd : ∀ x, S x →
            rdP m x (upF c) = some (encP (st.up x)) ∧
            rdP m x (rankF c) = some (.u8 (UInt8.ofNat (st.rank x))) ∧
            rdP m x (szF c) = some (.u32 (UInt32.ofNat (st.sz x))) ∧
            rdP m x (inF c) = some (.bool true)

/-- **Representation invariant**: memory `m` at owner `o` holds a valid disjoint-set forest
representing partition `v`. -/
def Rep (c : FieldCtx) (m : Mem) (o : Path) (v : List (List Path)) : Prop :=
  ∃ st : FState, ForestOk st v ∧
    Enc c m o st (members v).length v.length (· ∈ members v) ∧
    SepOn o (· ∈ members v)

/-! ## Pure forest and arithmetic helpers -/

private theorem nat_lt_two_pow : ∀ n : Nat, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by
    have ih := nat_lt_two_pow n
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega

private theorem pow2_lt_32 {k : Nat} (h : 2 ^ k < 2 ^ 32) : k < 32 :=
  match Nat.lt_or_ge k 32 with
  | Or.inl hlt => hlt
  | Or.inr hge => absurd h (Nat.not_lt.mpr (Nat.pow_le_pow_right (by decide) hge))

private theorem class_len_le_members {v : List (List Path)} {C : List Path} (hC : C ∈ v) :
    C.length ≤ (members v).length := by
  induction v with
  | nil => cases hC
  | cons D rest ih =>
    simp only [members, List.flatten_cons, List.length_append]
    rcases List.mem_cons.mp hC with rfl | hm
    · omega
    · have := ih hm; simp only [members] at this; omega

private theorem v_len_le_members {v : List (List Path)} (hp : PartOk v) :
    v.length ≤ (members v).length := by
  induction v with
  | nil => simp [members]
  | cons C rest ih =>
    have hne : C ≠ [] := hp.1 C List.mem_cons_self
    have hpos : 1 ≤ C.length := by cases C with | nil => exact absurd rfl hne | cons _ _ => simp
    have hnd := List.nodup_append.mp (by simpa [List.flatten_cons] using hp.2)
    have hpt : PartOk rest := ⟨fun D hD => hp.1 D (List.mem_cons_of_mem _ hD), hnd.2.1⟩
    have := ih hpt
    simp only [members, List.flatten_cons, List.length_append, List.length_cons] at this ⊢
    omega

private theorem forest_walk_aux {st : FState} {v : List (List Path)} (hf : ForestOk st v)
    {C : List Path} (hCv : C ∈ v) {r : Path} (hrC : r ∈ C)
    (hupR : st.up r = none) (huniq : ∀ y ∈ C, st.up y = none → y = r) :
    ∀ (k : Nat) (x : Path), x ∈ C → 32 - st.rank x ≤ k →
      st.rank x ≤ st.rank r ∧ walkUp st.up k x = r := by
  intro k
  induction k with
  | zero =>
    intro x hxC hle
    have hxm : x ∈ members v := List.mem_flatten.mpr ⟨C, hCv, hxC⟩
    have hrb := hf.rankBound x hxm
    omega
  | succ k' ih =>
    intro x hxC hle
    have hxm : x ∈ members v := List.mem_flatten.mpr ⟨C, hCv, hxC⟩
    cases hux : st.up x with
    | none =>
      have hxr : x = r := huniq x hxC hux
      subst hxr
      exact ⟨Nat.le_refl _, by simp [walkUp, hupR]⟩
    | some p =>
      obtain ⟨hpm, hsame, hlt⟩ := hf.rankLt x hxm p hux
      obtain ⟨D, hDv, hxD, hpD⟩ := hsame
      have hDC := partOk_class_unique hf.part hDv hCv hxD hxC
      subst hDC
      have hrb := hf.rankBound p hpm
      obtain ⟨hle_p, hw_p⟩ := ih p hpD (by omega)
      exact ⟨by omega, by simp [walkUp, hux, hw_p]⟩

private theorem forest_walk {st : FState} {v : List (List Path)} (hf : ForestOk st v)
    {C : List Path} (hCv : C ∈ v) {r : Path} (hrC : r ∈ C)
    (hupR : st.up r = none) (huniq : ∀ y ∈ C, st.up y = none → y = r)
    {x : Path} (hxC : x ∈ C) :
    st.rank x ≤ st.rank r ∧ walkUp st.up 32 x = r :=
  forest_walk_aux hf hCv hrC hupR huniq 32 x hxC (by omega)

private theorem forest_rank_lt_n {st : FState} {v : List (List Path)} (hf : ForestOk st v)
    {x : Path} (hx : x ∈ members v) : st.rank x < (members v).length := by
  obtain ⟨C, hCv, hxC⟩ := List.mem_flatten.mp hx
  obtain ⟨r, hrC, hupR, huniq, hszR, hpowR⟩ := hf.classRoot C hCv
  have hle := (forest_walk hf hCv hrC hupR huniq hxC).1
  have hlt2 := nat_lt_two_pow (st.rank r)
  have hcl := class_len_le_members hCv
  omega

private theorem enc_upOf {c : FieldCtx} {m : Mem} {o : Path} {st : FState} {n nc : Nat}
    {S : Path → Prop} (he : Enc c m o st n nc S) {x : Path} (hx : S x) :
    upOf c m x = st.up x := by
  unfold upOf
  rw [(he.rowRd x hx).1]
  cases st.up x <;> rfl

private theorem walkUp_congr_forest {c : FieldCtx} {m : Mem} {o : Path} {st : FState}
    {v : List (List Path)} (hf : ForestOk st v)
    (he : Enc c m o st (members v).length v.length (· ∈ members v)) :
    ∀ (k : Nat) (x : Path), x ∈ members v → walkUp (upOf c m) k x = walkUp st.up k x
  | 0, _, _ => rfl
  | k + 1, x, hx => by
    simp only [walkUp, enc_upOf he hx]
    cases hux : st.up x with
    | none => rfl
    | some p => exact walkUp_congr_forest hf he k p (hf.rankLt x hx p hux).1

private theorem rootOf_eq_class_root {c : FieldCtx} {m : Mem} {o : Path} {st : FState}
    {v : List (List Path)} (hf : ForestOk st v)
    (he : Enc c m o st (members v).length v.length (· ∈ members v))
    {C : List Path} (hCv : C ∈ v) {r : Path} (hrC : r ∈ C)
    (hupR : st.up r = none) (huniq : ∀ y ∈ C, st.up y = none → y = r)
    {x : Path} (hxC : x ∈ C) :
    rootOf c m x = r := by
  unfold rootOf
  have hxm : x ∈ members v := List.mem_flatten.mpr ⟨C, hCv, hxC⟩
  rw [walkUp_congr_forest hf he 32 x hxm]
  exact (forest_walk hf hCv hrC hupR huniq hxC).2

/-- **`root_iff`**: under `Rep c m o v`, two members `a, b` have the same `rootOf` iff
they lie in the same equivalence class of `v`. -/
theorem root_iff {c : FieldCtx} {m : Mem} {o : Path} {v : List (List Path)}
    (hr : Rep c m o v) {a b : Path} (ha : a ∈ members v) (hb : b ∈ members v) :
    rootOf c m a = rootOf c m b ↔ InSameClass v a b := by
  obtain ⟨st, hf, he, -⟩ := hr
  obtain ⟨CA, hCA, haA⟩ := List.mem_flatten.mp ha
  obtain ⟨CB, hCB, hbB⟩ := List.mem_flatten.mp hb
  obtain ⟨rA, hrA, hupA, huniqA, -, -⟩ := hf.classRoot CA hCA
  obtain ⟨rB, hrB, hupB, huniqB, -, -⟩ := hf.classRoot CB hCB
  rw [rootOf_eq_class_root hf he hCA hrA hupA huniqA haA,
      rootOf_eq_class_root hf he hCB hrB hupB huniqB hbB]
  constructor
  · intro heq; subst heq
    have hCeq := partOk_class_unique hf.part hCA hCB hrA hrB
    subst hCeq
    exact ⟨CA, hCA, haA, hbB⟩
  · rintro ⟨C, hC, haC, hbC⟩
    have e1 := partOk_class_unique hf.part hCA hC haA haC; subst e1
    have e2 := partOk_class_unique hf.part hCB hC hbB hbC; subst e2
    exact huniqA rB hrB hupB |>.symm

/-- **`rep_reads`**: `Rep c m o v` depends only on the paths in `fp c o (· ∈ members v)`. -/
theorem rep_reads (c : FieldCtx) (o : Path) (v : List (List Path)) :
    PReads (fp c o (· ∈ members v)) (fun m => Rep c m o v) := by
  intro m₁ m₂ heq ⟨st, hf, he, hsep⟩
  have hown : ∀ f, f ∈ ownerNames c → rdP m₂ o f = rdP m₁ o f := fun f hf' =>
    heq (fldPath o f) (Or.inl ⟨f, hf', rfl⟩)
  have hrow : ∀ x ∈ members v, ∀ f, f ∈ rowNames c → rdP m₂ x f = rdP m₁ x f := fun x hx f hf' =>
    heq (fldPath x f) (Or.inr ⟨x, f, hx, hf', rfl⟩)
  refine ⟨st, hf, ⟨?_, ?_, fun x hx => ⟨?_, ?_, ?_, ?_⟩⟩, hsep⟩
  · rw [hown _ (by simp [ownerNames])]; exact he.nRd
  · rw [hown _ (by simp [ownerNames])]; exact he.ncRd
  · rw [hrow x hx _ (by simp [rowNames])]; exact (he.rowRd x hx).1
  · rw [hrow x hx _ (by simp [rowNames])]; exact (he.rowRd x hx).2.1
  · rw [hrow x hx _ (by simp [rowNames])]; exact (he.rowRd x hx).2.2.1
  · rw [hrow x hx _ (by simp [rowNames])]; exact (he.rowRd x hx).2.2.2

/-! ## Low-level memory / Valid / evaluation helpers -/

private theorem gss {e : Env} {x : Ident} {v : Value} (h : (e.get? x).isSome) :
    (e.set x v).get? x = some v := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  rw [Env.get?_set_self, hw]; rfl

private theorem valid_ne {c : FieldCtx} (hv : Valid c) :
    upF c ≠ rankF c ∧ upF c ≠ szF c ∧ upF c ≠ inF c ∧ upF c ≠ c.pfN "n" ∧ upF c ≠ c.pfN "nclass" ∧
    rankF c ≠ szF c ∧ rankF c ≠ inF c ∧ rankF c ≠ c.pfN "n" ∧ rankF c ≠ c.pfN "nclass" ∧
    szF c ≠ inF c ∧ szF c ≠ c.pfN "n" ∧ szF c ≠ c.pfN "nclass" ∧
    inF c ≠ c.pfN "n" ∧ inF c ≠ c.pfN "nclass" ∧
    c.pfN "n" ≠ c.pfN "nclass" := by
  unfold Valid names rowNames ownerNames at hv
  simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, not_or] at hv
  exact ⟨hv.1.1, hv.1.2.1, hv.1.2.2.1, hv.1.2.2.2.1, hv.1.2.2.2.2,
    hv.2.1.1, hv.2.1.2.1, hv.2.1.2.2.1, hv.2.1.2.2.2,
    hv.2.2.1.1, hv.2.2.1.2.1, hv.2.2.1.2.2,
    hv.2.2.2.1.1, hv.2.2.2.1.2, hv.2.2.2.2.1⟩

private theorem glob_of_enc {c : FieldCtx} {m : Mem} {o : Path} {st : FState} {n nc : Nat}
    {S : Path → Prop} (hown : OwnerAt c o) (he : Enc c m o st n nc S) :
    ∀ g, c.glob = some g → ∃ v, Env.get? m.glb g = some v := by
  intro g hg
  simp only [OwnerAt, hg] at hown
  subst hown
  exact glob_of_rdP he.nRd

private theorem c_args_one {c : FieldCtx} {m : Mem} {loc : Env} {o : Path} {x : Ident} {vx : Value}
    (hpar : c.glob = none → loc.get? "parent" = some (.ptr o)) (hx : loc.get? x = some vx) :
    (c.args ++ [rv x]).mapM (evalExpr (m.toStore loc)) = .ok (argsV c o ++ [vx]) := by
  unfold FieldCtx.args argsV
  cases hc : c.glob with
  | none =>
    simp only [List.cons_append, List.nil_append]
    exact mapM_evalExpr_cons (ev_var (hpar hc)) (mapM_evalExpr_cons (ev_var hx) rfl)
  | some _ =>
    simp only [List.nil_append]
    exact mapM_evalExpr_cons (ev_var hx) rfl

private def frameNoGlob (c : FieldCtx) (o : Path) (ps : List (Ident × ValTy)) (vs : List Value)
    (ls : List LocalDef) : Env :=
  match c.glob with
  | some _ => bp ps vs ++ nl ls
  | none => ("parent", .ptr o) :: (bp ps vs ++ nl ls)

private theorem frame_fnP_noglob {c : FieldCtx} {m : Mem} {o : Path}
    {op : String} {ps : List (Ident × ValTy)} {r : Option ValTy} {ls : List LocalDef} {body : List Stmt}
    (hnm : c.glob ≠ none → stmtMentions "parent" (blk body) = false)
    (hls : ∀ ld ∈ ls, ∃ t, ld.init = .null t)
    {vs : List Value} (hlen : ps.length = vs.length) :
    buildFrame m (c.fnP op ps r ls body) (argsV c o ++ vs) = .ok (frameNoGlob c o ps vs ls) := by
  unfold argsV frameNoGlob
  cases hc : c.glob with
  | none =>
    simp only [buildFrame, FieldCtx.fnP, FieldCtx.params, FieldCtx.parentL, hc, ite_self, List.nil_append, List.cons_append]
    rw [show bindParams (("parent", ptrT c.owner) :: ps) (.ptr o :: vs) = .ok (("parent", .ptr o) :: bp ps vs) by
      simp only [bindParams, bindParams_ok ps vs hlen, bind, Except.bind]]
    simp only [bind, Except.bind]
    refine (foldlM_nulls (fun acc ld ⟨t, ht⟩ => by simp [ht]) ls _ hls).trans ?_
    simp
  | some g =>
    have hff : stmtMentions "parent" (blk body) = false := hnm (by simp [hc])
    simp only [buildFrame, FieldCtx.fnP, FieldCtx.params, FieldCtx.parentL, hc, hff,
      Bool.false_eq_true, if_false, List.nil_append, bindParams_ok ps vs hlen, bind, Except.bind]
    refine (foldlM_nulls (fun acc ld ⟨t, ht⟩ => by simp [ht]) ls _ hls).trans ?_
    simp

private theorem ev_ne_null_encP {m : Mem} {loc : Env} {x : Ident} {v : Option Path}
    (hx : loc.get? x = some (encP v)) (t : Ty) :
    evalExpr (m.toStore loc) (.bin .ne (.rd (.var x)) (.null t)) = .ok (.bool v.isSome) := by
  refine ev_bin_ok (by decide) (by decide) (ev_var hx) (ev_null t) ?_
  cases v <;> rfl

private theorem ev_eq_ptr {m : Mem} {loc : Env} {x y : Ident} {a b : Path}
    (hx : loc.get? x = some (.ptr a)) (hy : loc.get? y = some (.ptr b)) :
    evalExpr (m.toStore loc) (eq (rv x) (rv y)) = .ok (.bool (decide (a = b))) := by
  refine ev_bin_ok (by decide) (by decide) (ev_var hx) (ev_var hy) ?_
  by_cases h : a = b <;> simp [evalBin, h]

private theorem u32_add_nat {a b : Nat} (h : a + b < 2 ^ 32) :
    UInt32.ofNat a + UInt32.ofNat b = UInt32.ofNat (a + b) := by
  have hs : UInt32.size = 2 ^ 32 := rfl
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
      UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]
  exact Nat.mod_eq_of_lt h

private theorem u32_sub1_nat {a : Nat} (hpos : 0 < a) (hlt : a < 2 ^ 32) :
    UInt32.ofNat a - (1 : Nat).toUInt32 = UInt32.ofNat (a - 1) := by
  have hs : UInt32.size = 2 ^ 32 := rfl
  have ha : (UInt32.ofNat a).toNat = a := UInt32.toNat_ofNat_of_lt' (by omega)
  have ha1 : (UInt32.ofNat (a - 1)).toNat = a - 1 := UInt32.toNat_ofNat_of_lt' (by omega)
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, ha]; exact hpos),
      ha, ha1, show (1 : Nat).toUInt32.toNat = 1 from rfl]

private theorem u8_add1_nat {a : Nat} (hlt : a + 1 < 256) :
    UInt8.ofNat a + (1 : Nat).toUInt8 = UInt8.ofNat (a + 1) := by
  have hs : UInt8.size = 256 := rfl
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_add, UInt8.toNat_ofNat_of_lt' (by omega),
      show (1 : Nat).toUInt8.toNat = 1 from rfl, UInt8.toNat_ofNat_of_lt' (by omega)]
  exact Nat.mod_eq_of_lt hlt

/-! ## `N` and `NClass` -/

/-- **`N`**: returns total member count `(members v).length`, memory unchanged. -/
theorem n_spec (c : FieldCtx) (p : Program)
    (hlk : lookupFun p (c.fn "N") = .ok (nDef c))
    {m : Mem} {o : Path} {v : List (List Path)}
    (hown : OwnerAt c o) (hr : Rep c m o v) (d : Nat) :
    callAt p d m (c.fn "N") (argsV c o) = .ok (m, some (.u32 (UInt32.ofNat (members v).length))) := by
  obtain ⟨st, _, he, -⟩ := hr
  obtain ⟨loc, hfr, hpar⟩ := reader_frame (op := "N") (r := some (.scalar .u32))
    (body := [ret (c.rpf "n")]) hown (glob_of_enc hown he) rfl
  exact callAt_ret_read hlk hfr rfl (ev_pq hpar he.nRd) d

/-- **`NClass`**: returns class count `v.length`, memory unchanged. -/
theorem nclass_spec (c : FieldCtx) (p : Program)
    (hlk : lookupFun p (c.fn "NClass") = .ok (nclassDef c))
    {m : Mem} {o : Path} {v : List (List Path)}
    (hown : OwnerAt c o) (hr : Rep c m o v) (d : Nat) :
    callAt p d m (c.fn "NClass") (argsV c o) = .ok (m, some (.u32 (UInt32.ofNat v.length))) := by
  obtain ⟨st, _, he, -⟩ := hr
  obtain ⟨loc, hfr, hpar⟩ := reader_frame (op := "NClass") (r := some (.scalar .u32))
    (body := [ret (c.rpf "nclass")]) hown (glob_of_enc hown he) rfl
  exact callAt_ret_read hlk hfr rfl (ev_pq hpar he.ncRd) d

/-! ## `Insert` -/

/-- **`Insert(row)`**: a fresh row `q ∉ members v` whose four fields exist with `in = false`
becomes singleton class `[q] :: v`, writing only `q`'s four row fields and `o`'s two counts. -/
theorem insert_spec (c : FieldCtx) (p : Program) (hv : Valid c)
    (hlk : lookupFun p (c.fn "Insert") = .ok (insertDef c))
    {m : Mem} {o q : Path} {v : List (List Path)}
    (hown : OwnerAt c o) (hr : Rep c m o v) (hq : q ∉ members v)
    (hsep : SepOn o (fun x => x = q ∨ x ∈ members v))
    (hup0 : (rdP m q (upF c)).isSome) (hrk0 : (rdP m q (rankF c)).isSome)
    (hsz0 : (rdP m q (szF c)).isSome) (hin0 : rdP m q (inF c) = some (.bool false))
    (hc : (members v).length + 1 < 2 ^ 32) (d : Nat) :
    ∃ m', callAt p d m (c.fn "Insert") (argsV c o ++ [.ptr q]) = .ok (m', none) ∧
      Rep c m' o ([q] :: v) ∧
      PWrites (fp c o (fun x => x = q)) m m' := by
  obtain ⟨st, hf, he, -⟩ := hr
  have ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := valid_ne hv
  have hfr := frame_fnP (c := c) (m := m) hown (glob_of_enc hown he) (op := "Insert")
    (ps := [("row", c.eT)]) (r := none) (ls := [])
    (body := [ when (lnot (rf "row" (inF c)))
      [ set (fx "row" (upF c)) c.enul
      , set (fx "row" (rankF c)) (u8l 0)
      , set (fx "row" (szF c)) (u32l 1)
      , set (fx "row" (inF c)) (bl true)
      , set (c.pf "n") (add (c.rpf "n") (u32l 1))
      , set (c.pf "nclass") (add (c.rpf "nclass") (u32l 1)) ] ])
    rfl (by simp) (vs := [.ptr q]) rfl
  generalize hloc : frameOf c o [("row", c.eT)] [.ptr q] [] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have hrow : loc.get? "row" = some (.ptr q) := by rw [← hloc]; frame_get hown
  obtain ⟨wup, hwup⟩ := Option.isSome_iff_exists.mp hup0
  obtain ⟨wrk, hwrk⟩ := Option.isSome_iff_exists.mp hrk0
  obtain ⟨wsz, hwsz⟩ := Option.isSome_iff_exists.mp hsz0
  let m1 := wrP m q (upF c) .null
  let m2 := wrP m1 q (rankF c) (.u8 0)
  let m3 := wrP m2 q (szF c) (.u32 1)
  let m4 := wrP m3 q (inF c) (.bool true)
  let m5 := wrP m4 o (c.pfN "n") (.u32 (UInt32.ofNat ((members v).length + 1)))
  let m6 := wrP m5 o (c.pfN "nclass") (.u32 (UInt32.ofNat (v.length + 1)))
  have hsep_qo : Sep q o := hsep q o (Or.inr (Or.inl rfl)) (Or.inl rfl)
  have hsep_oq : Sep o q := Sep.symm hsep_qo
  have hsep_qq : Sep q q := Sep.refl q
  have hsep_oo : Sep o o := Sep.refl o
  -- Readability through the 6 writes:
  have hrk1 : rdP m1 q (rankF c) = some wrk := by
    simp only [m1, rdP_wrP hsep_qq, h1.symm, false_and, and_false, ↓reduceIte]; exact hwrk
  have hsz2 : rdP m2 q (szF c) = some wsz := by
    simp only [m2, m1, rdP_wrP hsep_qq, h6.symm, h2.symm, false_and, and_false, ↓reduceIte]; exact hwsz
  have hin3 : rdP m3 q (inF c) = some (.bool false) := by
    simp only [m3, m2, m1, rdP_wrP hsep_qq, h10.symm, h7.symm, h3.symm, false_and, and_false, ↓reduceIte]; exact hin0
  have hn4 : rdP m4 o (c.pfN "n") = some (.u32 (UInt32.ofNat (members v).length)) := by
    simp only [m4, m3, m2, m1, rdP_wrP hsep_qo, h13.symm, h11.symm, h8.symm, h4.symm, false_and, and_false, ↓reduceIte]; exact he.nRd
  have hnc5 : rdP m5 o (c.pfN "nclass") = some (.u32 (UInt32.ofNat v.length)) := by
    simp only [m5, m4, m3, m2, m1, rdP_wrP hsep_oo, rdP_wrP hsep_qo,
      h15.symm, h14.symm, h12.symm, h9.symm, h5.symm, false_and, and_false, ↓reduceIte]; exact he.ncRd
  have hw6 : PWrites (fp c o (fun x => x = q)) m m6 := by
    refine ((((((PWrites.refl _ m).wrP (Or.inr ⟨q, upF c, rfl, by simp [rowNames], rfl⟩) .null)
      |>.wrP (Or.inr ⟨q, rankF c, rfl, by simp [rowNames], rfl⟩) (.u8 0))
      |>.wrP (Or.inr ⟨q, szF c, rfl, by simp [rowNames], rfl⟩) (.u32 1))
      |>.wrP (Or.inr ⟨q, inF c, rfl, by simp [rowNames], rfl⟩) (.bool true))
      |>.wrP (Or.inl ⟨c.pfN "n", by simp [ownerNames], rfl⟩) _)
      |>.wrP (Or.inl ⟨c.pfN "nclass", by simp [ownerNames], rfl⟩) _
  -- New forest state `st'` with `q` as singleton root:
  let st' : FState :=
    { up   := fun x => if x = q then none else st.up x
    , rank := fun x => if x = q then 0 else st.rank x
    , sz   := fun x => if x = q then 1 else st.sz x }
  have hmem_new : ∀ x, x ∈ members ([q] :: v) ↔ x = q ∨ x ∈ members v := fun x => by
    simp [members]
  have hf' : ForestOk st' ([q] :: v) := by
    refine ⟨partOk_insert hf.part hq, by simpa [members] using hc, fun x hx => ?_, fun x hx p hp => ?_, fun C hC => ?_, fun x hx => ?_⟩
    · rcases (hmem_new x).mp hx with rfl | hxm
      · simp [st']
      · have hne : x ≠ q := fun e => hq (e ▸ hxm)
        simp only [st', hne, ↓reduceIte]; exact hf.rankBound x hxm
    · rcases (hmem_new x).mp hx with rfl | hxm
      · simp [st'] at hp
      · have hne : x ≠ q := fun e => hq (e ▸ hxm)
        simp only [st', hne, ↓reduceIte] at hp ⊢
        obtain ⟨hpm, ⟨C, hCv, hxC, hpC⟩, hlt⟩ := hf.rankLt x hxm p hp
        have hpne : p ≠ q := fun e => hq (e ▸ hpm)
        simp only [hpne, ↓reduceIte]
        exact ⟨(hmem_new p).mpr (Or.inr hpm), ⟨C, List.mem_cons_of_mem _ hCv, hxC, hpC⟩, hlt⟩
    · rcases List.mem_cons.mp hC with rfl | hCv
      · exact ⟨q, List.mem_cons_self, by simp [st'], fun y hy _ => by simpa using hy, by simp [st'], by simp [st']⟩
      · obtain ⟨r, hrC, hupR, huniq, hszR, hpowR⟩ := hf.classRoot C hCv
        have hrne : r ≠ q := fun e => hq (e ▸ List.mem_flatten.mpr ⟨C, hCv, hrC⟩)
        refine ⟨r, hrC, by simp [st', hrne, hupR], fun y hyC huy => ?_, by simp [st', hrne, hszR], by simp [st', hrne, hpowR]⟩
        have hyne : y ≠ q := fun e => hq (e ▸ List.mem_flatten.mpr ⟨C, hCv, hyC⟩)
        simp only [st', hyne, ↓reduceIte] at huy
        exact huniq y hyC huy
    · rcases (hmem_new x).mp hx with rfl | hxm
      · simp [st']
      · have hne : x ≠ q := fun e => hq (e ▸ hxm)
        simp only [st', hne, ↓reduceIte]; exact hf.szBound x hxm
  have he' : Enc c m6 o st' (members ([q] :: v)).length ([q] :: v).length (· ∈ members ([q] :: v)) := by
    have hlen_m : (members ([q] :: v)).length = (members v).length + 1 := by simp [members]
    have hlen_v : ([q] :: v).length = v.length + 1 := by simp
    refine ⟨?_, ?_, fun x hx => ?_⟩
    · rw [hlen_m]
      simp only [m6, m5, rdP_wrP hsep_oo, h15, false_and, and_false, ↓reduceIte, true_and]
      simp [hn4]
    · rw [hlen_v]
      simp only [m6, rdP_wrP hsep_oo, true_and, ↓reduceIte, hnc5, Option.isSome_some]
    · rcases (hmem_new x).mp hx with rfl | hxm
      · simp only [st', ↓reduceIte]
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [m6, m5, m4, m3, m2, m1, rdP_wrP hsep_oq, rdP_wrP hsep_qq,
            h5, h4, h3, h2, h1, false_and, and_false, ↓reduceIte, true_and, hwup, Option.isSome_some, encP]
        · simp only [m6, m5, m4, m3, m2, rdP_wrP hsep_oq, rdP_wrP hsep_qq,
            h9, h8, h7, h6, false_and, and_false, ↓reduceIte, true_and, hrk1, Option.isSome_some]; rfl
        · simp only [m6, m5, m4, m3, rdP_wrP hsep_oq, rdP_wrP hsep_qq,
            h12, h11, h10, false_and, and_false, ↓reduceIte, true_and, hsz2, Option.isSome_some]; rfl
        · simp only [m6, m5, m4, rdP_wrP hsep_oq, rdP_wrP hsep_qq,
            h14, h13, false_and, and_false, ↓reduceIte, true_and, hin3, Option.isSome_some]
      · have hne : x ≠ q := fun e => hq (e ▸ hxm)
        have hdisj_x : ∀ f, f ∈ rowNames c → ∀ w, fp c o (fun y => y = q) w → w.overlaps (fldPath x f) = false := by
          intro f hf' w hw
          rcases hw with ⟨g, hg, rfl⟩ | ⟨y, g, hy, hg, rfl⟩
          · by_cases e : o = x
            · subst e
              simp only [ownerNames, List.mem_cons, List.not_mem_nil, or_false] at hg
              simp only [rowNames, List.mem_cons, List.not_mem_nil, or_false] at hf'
              rcases hg with rfl | rfl <;> rcases hf' with rfl | rfl | rfl | rfl <;>
                exact fldPath_ne_disjoint (by first | assumption | exact Ne.symm (by assumption))
            · exact fldPath_disjoint ((hsep o x (Or.inl rfl) (Or.inr (Or.inr hxm))).resolve_left e)
          · subst y
            exact fldPath_disjoint ((hsep q x (Or.inr (Or.inl rfl)) (Or.inr (Or.inr hxm))).resolve_left hne.symm)
        have hkeep : ∀ f, f ∈ rowNames c → (rdP m x f).isSome → rdP m6 x f = rdP m x f := fun f hf' hsm =>
          hw6.2 (fldPath x f) (hdisj_x f hf') hsm
        have hrx := he.rowRd x hxm
        simp only [st', hne, ↓reduceIte]
        exact ⟨by rw [hkeep _ (by simp [rowNames]) (by rw [hrx.1]; rfl), hrx.1],
               by rw [hkeep _ (by simp [rowNames]) (by rw [hrx.2.1]; rfl), hrx.2.1],
               by rw [hkeep _ (by simp [rowNames]) (by rw [hrx.2.2.1]; rfl), hrx.2.2.1],
               by rw [hkeep _ (by simp [rowNames]) (by rw [hrx.2.2.2]; rfl), hrx.2.2.2]⟩
  have hsep' : SepOn o (· ∈ members ([q] :: v)) := fun a b ha hb =>
    hsep a b (ha.imp_right (hmem_new a).mp) (hb.imp_right (hmem_new b).mp)
  have haddN : evalExpr (m4.toStore loc) (add (c.rpf "n") (u32l 1)) =
      .ok (.u32 (UInt32.ofNat ((members v).length + 1))) := by
    refine (ev_bin_ok (by decide) (by decide) (ev_pq hpar hn4) rfl rfl).trans ?_
    congr 2; exact u32_add_nat hc
  have hvl : v.length + 1 < 2 ^ 32 := by have := v_len_le_members hf.part; omega
  have haddNC : evalExpr (m5.toStore loc) (add (c.rpf "nclass") (u32l 1)) =
      .ok (.u32 (UInt32.ofNat (v.length + 1))) := by
    refine (ev_bin_ok (by decide) (by decide) (ev_pq hpar hnc5) rfl rfl).trans ?_
    congr 2; exact u32_add_nat hvl
  obtain ⟨m', hcall, rfl⟩ := callAt_none (P := fun m' => m' = m6) hlk hfr rfl (by
    refine ex_when (β := true) (by simp only [lnot, rf, fx]; rw [ev_lnot (ev_pq hrow hin0)]; rfl) ?_
    simp only [if_true, List.append_nil]
    refine ex_cons (x_set_pq hrow hwup (ev_null _)) ?_
    refine ex_cons (x_set_pq hrow hrk1 rfl) ?_
    refine ex_cons (x_set_pq hrow hsz2 rfl) ?_
    refine ex_cons (x_set_pq hrow hin3 rfl) ?_
    refine ex_cons (x_set_pq hpar hn4 haddN) ?_
    refine ex_cons (x_set_pq hpar hnc5 haddNC) ?_
    exact ex_nil ⟨rfl, rfl⟩)
  exact ⟨m6, hcall, ⟨st', hf', he', hsep'⟩, hw6⟩

/-! ## `Root` (read-only) -/

/-- **`Root(row)`**: returns `rootOf c m q` for any member `q ∈ members v`, memory unchanged. -/
theorem root_spec (c : FieldCtx) (p : Program)
    (hlk : lookupFun p (c.fn "Root") = .ok (rootDef c))
    {m : Mem} {o q : Path} {v : List (List Path)}
    (hown : OwnerAt c o) (hr : Rep c m o v) (hq : q ∈ members v) (d : Nat) :
    callAt p d m (c.fn "Root") (argsV c o ++ [.ptr q]) = .ok (m, some (.ptr (rootOf c m q))) := by
  obtain ⟨st, hf, he, -⟩ := hr
  obtain ⟨C, hCv, hqC⟩ := List.mem_flatten.mp hq
  obtain ⟨r, hrC, hupR, huniq, hszR, hpowR⟩ := hf.classRoot C hCv
  have hroot : rootOf c m q = r := rootOf_eq_class_root hf he hCv hrC hupR huniq hqC
  have hfr := frame_fnPV (c := c) (m := m) hown (glob_of_enc hown he) (op := "Root")
    (ps := [("row", c.eT)]) (r := some c.eT)
    (ls := [u32L "_k", u32L "_i", ptrL "_cur" c.elem, ptrL "_p" c.elem])
    (body := [ set (lv "_k") (c.rpf "n")
             , set (lv "_cur") (rv "row")
             , set (lv "_p") (rf "_cur" (upF c))
             , loopW "_i" (.var "_k") (notNull "_p" c.elem)
                 [ set (lv "_cur") (rv "_p")
                 , set (lv "_p") (rf "_cur" (upF c)) ]
             , ret (rv "_cur") ])
    rfl (by
      intro ld hld; simp only [List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl | rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := [.ptr q]) rfl
  generalize hloc : frameOfV c o [("row", c.eT)] [.ptr q]
    [u32L "_k", u32L "_i", ptrL "_cur" c.elem, ptrL "_p" c.elem] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have hrow : loc.get? "row" = some (.ptr q) := by rw [← hloc]; frame_get hown
  have hk0 : (loc.get? "_k").isSome := by rw [← hloc]; frame_get hown
  have hcur0 : (loc.get? "_cur").isSome := by rw [← hloc]; frame_get hown
  have hp0 : (loc.get? "_p").isSome := by rw [← hloc]; frame_get hown
  have hnk : (UInt32.ofNat (members v).length).toNat = (members v).length :=
    UInt32.toNat_ofNat_of_lt' hf.nBound
  let l1 := loc.set "_k" (.u32 (UInt32.ofNat (members v).length))
  let l2 := l1.set "_cur" (.ptr q)
  let l3 := l2.set "_p" (encP (st.up q))
  have h3k : l3.get? "_k" = some (.u32 (UInt32.ofNat (members v).length)) := by
    simp only [l3, l2, l1]; rw [Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide)]; exact gss hk0
  have h3cur : l3.get? "_cur" = some (.ptr q) := by
    simp only [l3, l2]; rw [Env.get?_set_ne _ (by decide)]; exact gss (get?_set_isSome hcur0)
  have h3p : l3.get? "_p" = some (encP (st.up q)) := gss (get?_set_isSome (get?_set_isSome hp0))
  let J : Nat → CSubset.Store → Prop := fun i σ => ∃ l cur, σ = m.toStore l ∧
    cur ∈ C ∧ i ≤ st.rank cur ∧
    l.get? "_cur" = some (.ptr cur) ∧ l.get? "_p" = some (encP (st.up cur))
  let E : CSubset.Store → Prop := fun σ => ∃ l, σ = m.toStore l ∧ l.get? "_cur" = some (.ptr r)
  rw [hroot]
  refine callAt_val hlk hfr rfl ?_
  refine s_var hk0 (ev_pq hpar he.nRd) ?_
  refine s_var (get?_set_isSome hcur0) (ev_var (by rw [Env.get?_set_ne _ (by decide)]; exact hrow)) ?_
  refine s_var (get?_set_isSome (get?_set_isSome hp0))
    (ev_pq (gss (get?_set_isSome hcur0)) (he.rowRd q hq).1) ?_
  change Ex p (cl p d) _ (m.toStore l3) _
  refine ex_forW_inv (evalIndex_var h3k) J E (fun i σ _ hJ => ?_) (fun σ hJ => ?_)
    ⟨l3, q, rfl, hqC, Nat.zero_le _, h3cur, h3p⟩ (fun σ' hE => ?_)
  · obtain ⟨l, cur, rfl, hcurC, hile, hlcur, hlp⟩ := hJ
    rw [toStore_setLocal]
    let li := l.set "_i" (.u32 (UInt32.ofNat i))
    have hlicur : li.get? "_cur" = some (.ptr cur) := by simp only [li]; rw [Env.get?_set_ne _ (by decide)]; exact hlcur
    have hlip : li.get? "_p" = some (encP (st.up cur)) := by simp only [li]; rw [Env.get?_set_ne _ (by decide)]; exact hlp
    have hcurm : cur ∈ members v := List.mem_flatten.mpr ⟨C, hCv, hcurC⟩
    cases huc : st.up cur with
    | none =>
      rw [huc] at hlip
      have hcr : cur = r := huniq cur hcurC huc
      subst hcr
      exact Or.inl ⟨ev_ne_null_encP hlip _, li, rfl, hlicur⟩
    | some nxt =>
      rw [huc] at hlip
      obtain ⟨hnxtm, ⟨D, hDv, hcurD, hnxtD⟩, hrk_lt⟩ := hf.rankLt cur hcurm nxt huc
      have hDC := partOk_class_unique hf.part hDv hCv hcurD hcurC
      subst hDC
      refine Or.inr ⟨ev_ne_null_encP hlip _, ?_⟩
      refine s_var (by rw [hlicur]; rfl) (ev_var hlip) ?_
      let l' := li.set "_cur" (.ptr nxt)
      have hl'cur : l'.get? "_cur" = some (.ptr nxt) := gss (by rw [hlicur]; rfl)
      have hl'p : (l'.get? "_p").isSome := by simp only [l']; rw [Env.get?_set_ne _ (by decide), hlip]; rfl
      refine s_var hl'p (ev_pq hl'cur (he.rowRd nxt hnxtm).1) ?_
      refine ex_nil ⟨rfl, _, nxt, rfl, hnxtD, by omega, ?_, gss hl'p⟩
      rw [Env.get?_set_ne _ (by decide)]; exact hl'cur
  · obtain ⟨l, cur, rfl, hcurC, hile, hlcur, _⟩ := hJ
    rw [hnk] at hile
    have hlt := forest_rank_lt_n hf (List.mem_flatten.mpr ⟨C, hCv, hcurC⟩)
    omega
  · obtain ⟨l, rfl, hlcur⟩ := hE
    exact ex_ret (x_ret_some (ev_var hlcur)) ⟨rfl, rfl⟩

/-! ## `Find` (single-pass path halving) -/

/-- One path-halving write `cur->up = g` preserves `ForestOk` on the same partition `v` and keeps
the unique root of every class unchanged. -/
private theorem forest_halve {st : FState} {v : List (List Path)} (hf : ForestOk st v)
    {cur p g : Path} (hcur : cur ∈ members v) (hup1 : st.up cur = some p) (hup2 : st.up p = some g) :
    let st' : FState := { st with up := fun x => if x = cur then some g else st.up x }
    ForestOk st' v ∧ (∀ C ∈ v, ∀ r ∈ C, st.up r = none → st'.up r = none) := by
  intro st'
  obtain ⟨hpm, hsame1, hlt1⟩ := hf.rankLt cur hcur p hup1
  obtain ⟨hgm, hsame2, hlt2⟩ := hf.rankLt p hpm g hup2
  refine ⟨⟨hf.part, hf.nBound, hf.rankBound, fun x hx y hy => ?_, fun C hCv => ?_, hf.szBound⟩,
    fun C _ r _ hupR => ?_⟩
  · by_cases hxcur : x = cur
    · subst hxcur
      simp only [st', ↓reduceIte, Option.some.injEq] at hy
      subst hy
      exact ⟨hgm, same_trans hf.part hsame1 hsame2, Nat.lt_trans hlt1 hlt2⟩
    · simp only [st', hxcur, ↓reduceIte] at hy
      exact hf.rankLt x hx y hy
  · obtain ⟨r, hrC, hupR, huniq, hszR, hpowR⟩ := hf.classRoot C hCv
    have hrne : r ≠ cur := fun e => by subst e; rw [hup1] at hupR; cases hupR
    refine ⟨r, hrC, by simp [st', hrne, hupR], fun y hyC huy => ?_, hszR, hpowR⟩
    by_cases hycur : y = cur
    · subst hycur; simp [st'] at huy
    · simp only [st', hycur, ↓reduceIte] at huy
      exact huniq y hyC huy
  · have hrne : r ≠ cur := fun e => by subst e; rw [hup1] at hupR; cases hupR
    simp [st', hrne, hupR]

/-- **`Find(row)`**: returns `rootOf c m q`, keeps `Rep c m' o v` and `rootOf c m' x = rootOf c m x`
for every member `x ∈ members v`, and writes only `fldPath y (upF c)` for members `y` in `q`'s class. -/
theorem find_spec (c : FieldCtx) (p : Program) (hv : Valid c)
    (hlk : lookupFun p (c.fn "Find") = .ok (findDef c))
    {m : Mem} {o q : Path} {v : List (List Path)}
    (hown : OwnerAt c o) (hr : Rep c m o v) (hq : q ∈ members v) (d : Nat) :
    ∃ m', callAt p d m (c.fn "Find") (argsV c o ++ [.ptr q]) = .ok (m', some (.ptr (rootOf c m q))) ∧
      Rep c m' o v ∧
      (∀ x ∈ members v, rootOf c m' x = rootOf c m x) ∧
      PWrites (fun w => ∃ y, InSameClass v q y ∧ w = fldPath y (upF c)) m m' := by
  obtain ⟨st0, hf0, he0, hsep⟩ := hr
  obtain ⟨h1, h2, h3, h4, h5, -, -, -, -, -, -, -, -, -, -⟩ := valid_ne hv
  obtain ⟨C, hCv, hqC⟩ := List.mem_flatten.mp hq
  obtain ⟨r, hrC, hupR, huniq, hszR, hpowR⟩ := hf0.classRoot C hCv
  have hroot0 : rootOf c m q = r := rootOf_eq_class_root hf0 he0 hCv hrC hupR huniq hqC
  have hfr := frame_fnPV (c := c) (m := m) hown (glob_of_enc hown he0) (op := "Find")
    (ps := [("row", c.eT)]) (r := some c.eT)
    (ls := [u32L "_k", u32L "_i", ptrL "_cur" c.elem, ptrL "_p" c.elem, ptrL "_g" c.elem])
    (body := [ set (lv "_k") (c.rpf "n")
             , set (lv "_cur") (rv "row")
             , set (lv "_p") (rf "_cur" (upF c))
             , loopW "_i" (.var "_k") (notNull "_p" c.elem)
                 [ set (lv "_g") (rf "_p" (upF c))
                 , ifte (notNull "_g" c.elem)
                     [ set (fx "_cur" (upF c)) (rv "_g")
                     , set (lv "_cur") (rv "_g") ]
                     [ set (lv "_cur") (rv "_p") ]
                 , set (lv "_p") (rf "_cur" (upF c)) ]
             , ret (rv "_cur") ])
    rfl (by
      intro ld hld; simp only [List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := [.ptr q]) rfl
  generalize hloc : frameOfV c o [("row", c.eT)] [.ptr q]
    [u32L "_k", u32L "_i", ptrL "_cur" c.elem, ptrL "_p" c.elem, ptrL "_g" c.elem] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have hrow : loc.get? "row" = some (.ptr q) := by rw [← hloc]; frame_get hown
  have hk0 : (loc.get? "_k").isSome := by rw [← hloc]; frame_get hown
  have hcur0 : (loc.get? "_cur").isSome := by rw [← hloc]; frame_get hown
  have hp0 : (loc.get? "_p").isSome := by rw [← hloc]; frame_get hown
  have hg0 : (loc.get? "_g").isSome := by rw [← hloc]; frame_get hown
  have hnk : (UInt32.ofNat (members v).length).toNat = (members v).length :=
    UInt32.toNat_ofNat_of_lt' hf0.nBound
  let W : Path → Prop := fun w => ∃ y, InSameClass v q y ∧ w = fldPath y (upF c)
  let l1 := loc.set "_k" (.u32 (UInt32.ofNat (members v).length))
  let l2 := l1.set "_cur" (.ptr q)
  let l3 := l2.set "_p" (encP (st0.up q))
  have h3k : l3.get? "_k" = some (.u32 (UInt32.ofNat (members v).length)) := by
    simp only [l3, l2, l1]; rw [Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide)]; exact gss hk0
  have h3cur : l3.get? "_cur" = some (.ptr q) := by
    simp only [l3, l2]; rw [Env.get?_set_ne _ (by decide)]; exact gss (get?_set_isSome hcur0)
  have h3p : l3.get? "_p" = some (encP (st0.up q)) := gss (get?_set_isSome (get?_set_isSome hp0))
  have h3g : (l3.get? "_g").isSome := get?_set_isSome (get?_set_isSome (get?_set_isSome hg0))
  let J : Nat → CSubset.Store → Prop := fun i σ => ∃ mi l st cur, σ = mi.toStore l ∧
    ForestOk st v ∧ Enc c mi o st (members v).length v.length (· ∈ members v) ∧
    (∀ x ∈ members v, rootOf c mi x = rootOf c m x) ∧
    PWrites W m mi ∧
    cur ∈ C ∧ i ≤ st.rank cur ∧
    l.get? "_cur" = some (.ptr cur) ∧ l.get? "_p" = some (encP (st.up cur)) ∧ (l.get? "_g").isSome
  let E : CSubset.Store → Prop := fun σ => ∃ mi l, σ = mi.toStore l ∧
    Rep c mi o v ∧ (∀ x ∈ members v, rootOf c mi x = rootOf c m x) ∧ PWrites W m mi ∧
    l.get? "_cur" = some (.ptr r)
  rw [hroot0]
  obtain ⟨m', _, hcall, rfl, hRep', hRoots', hW'⟩ :=
    callAt_some (P := fun m' val => val = .ptr r ∧ Rep c m' o v ∧
      (∀ x ∈ members v, rootOf c m' x = rootOf c m x) ∧ PWrites W m m') hlk hfr rfl (by
      refine s_var hk0 (ev_pq hpar he0.nRd) ?_
      refine s_var (get?_set_isSome hcur0) (ev_var (by rw [Env.get?_set_ne _ (by decide)]; exact hrow)) ?_
      refine s_var (get?_set_isSome (get?_set_isSome hp0))
        (ev_pq (gss (get?_set_isSome hcur0)) (he0.rowRd q hq).1) ?_
      change Ex p (cl p d) _ (m.toStore l3) _
      refine ex_forW_inv (evalIndex_var h3k) J E (fun i σ _ hJ => ?_) (fun σ hJ => ?_)
        ⟨m, l3, st0, q, rfl, hf0, he0, fun _ _ => rfl, PWrites.refl W m, hqC, Nat.zero_le _, h3cur, h3p, h3g⟩
        (fun σ' hE => ?_)
      · obtain ⟨mi, l, st, cur, rfl, hfi, hei, hrootsi, hwi, hcurC, hile, hlcur, hlp, hlg⟩ := hJ
        rw [toStore_setLocal]
        let li := l.set "_i" (.u32 (UInt32.ofNat i))
        have hlicur : li.get? "_cur" = some (.ptr cur) := by simp only [li]; rw [Env.get?_set_ne _ (by decide)]; exact hlcur
        have hlip : li.get? "_p" = some (encP (st.up cur)) := by simp only [li]; rw [Env.get?_set_ne _ (by decide)]; exact hlp
        have hlig : (li.get? "_g").isSome := by simp only [li]; rw [Env.get?_set_ne _ (by decide)]; exact hlg
        have hcurm : cur ∈ members v := List.mem_flatten.mpr ⟨C, hCv, hcurC⟩
        cases huc : st.up cur with
        | none =>
          rw [huc] at hlip
          have hcur_eq_r : cur = r := by
            have h1 := hrootsi cur hcurm
            have h2 : rootOf c mi cur = cur := by unfold rootOf; simp [walkUp, enc_upOf hei hcurm, huc]
            have h3 := rootOf_eq_class_root hf0 he0 hCv hrC hupR huniq hcurC
            rw [← h2, h1, h3]
          subst hcur_eq_r
          exact Or.inl ⟨ev_ne_null_encP hlip _, mi, li, rfl, ⟨st, hfi, hei, hsep⟩, hrootsi, hwi, hlicur⟩
        | some pr =>
          rw [huc] at hlip
          obtain ⟨hprm, ⟨D, hDv, hcurD, hprD⟩, hrk_lt⟩ := hfi.rankLt cur hcurm pr huc
          have hDC := partOk_class_unique hfi.part hDv hCv hcurD hcurC
          subst D
          refine Or.inr ⟨ev_ne_null_encP hlip _, ?_⟩
          refine s_var hlig (ev_pq hlip (hei.rowRd pr hprm).1) ?_
          let lg := li.set "_g" (encP (st.up pr))
          have hlg_cur : lg.get? "_cur" = some (.ptr cur) := by simp only [lg]; rw [Env.get?_set_ne _ (by decide)]; exact hlicur
          have hlg_p : lg.get? "_p" = some (.ptr pr) := by simp only [lg]; rw [Env.get?_set_ne _ (by decide)]; exact hlip
          have hlg_g : lg.get? "_g" = some (encP (st.up pr)) := gss hlig
          cases hup2 : st.up pr with
          | none =>
            have hlg_eq : (l.set "_i" (.u32 (UInt32.ofNat i))).set "_g" (encP none) = lg := by simp [lg, li, hup2]
            rw [hup2] at hlg_g
            refine ex_if (by rw [hlg_eq]; simpa [notNull, nul, ne, rv] using ev_ne_null_encP (m := mi) hlg_g (.strct c.elem)) ?_
            rw [hlg_eq]
            simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
            refine s_var (by rw [hlg_cur]; rfl) (ev_var hlg_p) ?_
            let l' := lg.set "_cur" (.ptr pr)
            have hl'cur : l'.get? "_cur" = some (.ptr pr) := gss (by rw [hlg_cur]; rfl)
            have hl'p : (l'.get? "_p").isSome := by simp only [l']; rw [Env.get?_set_ne _ (by decide), hlg_p]; rfl
            have hl'g : (l'.get? "_g").isSome := by simp only [l']; rw [Env.get?_set_ne _ (by decide), hlg_g]; rfl
            refine s_var hl'p (ev_pq hl'cur (hei.rowRd pr hprm).1) ?_
            refine ex_nil ⟨rfl, mi, _, st, pr, rfl, hfi, hei, hrootsi, hwi, hprD, by omega, ?_, gss hl'p, ?_⟩
            · rw [Env.get?_set_ne _ (by decide)]; exact hl'cur
            · rw [Env.get?_set_ne _ (by decide)]; exact hl'g
          | some gr =>
            have hlg_eq : (l.set "_i" (.u32 (UInt32.ofNat i))).set "_g" (encP (some gr)) = lg := by simp [lg, li, hup2]
            rw [hup2] at hlg_g
            obtain ⟨hgrm, ⟨E', hEv, hprE, hgrE⟩, hrk_lt2⟩ := hfi.rankLt pr hprm gr hup2
            have hEC := partOk_class_unique hfi.part hEv hCv hprE hprD
            subst E'
            obtain ⟨hfi', hroots_keep⟩ := forest_halve hfi hcurm huc hup2
            let st' : FState := { st with up := fun x => if x = cur then some gr else st.up x }
            let mi' := wrP mi cur (upF c) (.ptr gr)
            have hWstep : PWrites W mi mi' :=
              (PWrites.refl W mi).wrP ⟨cur, ⟨C, hCv, hqC, hcurC⟩, rfl⟩ (.ptr gr)
            have hsep_cc : Sep cur cur := Sep.refl cur
            have hsep_co : Sep cur o := hsep cur o (Or.inr hcurm) (Or.inl rfl)
            have hei' : Enc c mi' o st' (members v).length v.length (· ∈ members v) := by
              refine ⟨?_, ?_, fun x hx => ?_⟩
              · simp only [mi', rdP_wrP hsep_co, h4.symm, false_and, and_false, ↓reduceIte]; exact hei.nRd
              · simp only [mi', rdP_wrP hsep_co, h5.symm, false_and, and_false, ↓reduceIte]; exact hei.ncRd
              · have hsep_cx : Sep cur x := hsep cur x (Or.inr hcurm) (Or.inr hx)
                by_cases hxc : x = cur
                · subst hxc
                  have hrc := hei.rowRd x hx
                  simp only [mi', st', ↓reduceIte, rdP_wrP hsep_cc,
                    h1.symm, h2.symm, h3.symm, false_and, and_false, true_and, hrc.1, Option.isSome_some, encP]
                  exact ⟨hrc.2.1, hrc.2.2.1, hrc.2.2.2⟩
                · have hrx := hei.rowRd x hx
                  simp only [mi', st', hxc, ↓reduceIte, rdP_wrP hsep_cx, Ne.symm hxc, false_and]
                  exact hrx
            have hrootsi' : ∀ x ∈ members v, rootOf c mi' x = rootOf c m x := by
              intro x hxm
              rw [← hrootsi x hxm]
              obtain ⟨Cx, hCx, hxCx⟩ := List.mem_flatten.mp hxm
              obtain ⟨rx, hrxC, hupRx, huniqRx, -, -⟩ := hfi.classRoot Cx hCx
              have hupRx' : st'.up rx = none := hroots_keep Cx hCx rx hrxC hupRx
              have huniqRx' : ∀ y ∈ Cx, st'.up y = none → y = rx := fun y hy huy => by
                by_cases hyc : y = cur
                · subst hyc; simp [st'] at huy
                · simp only [st', hyc, ↓reduceIte] at huy
                  exact huniqRx y hy huy
              rw [rootOf_eq_class_root hfi' hei' hCx hrxC hupRx' huniqRx' hxCx,
                  rootOf_eq_class_root hfi hei hCx hrxC hupRx huniqRx hxCx]
            refine ex_if (by rw [hlg_eq]; simpa [notNull, nul, ne, rv] using ev_ne_null_encP (m := mi) hlg_g (.strct c.elem)) ?_
            rw [hlg_eq]
            simp only [↓reduceIte, List.cons_append, List.nil_append]
            refine ex_cons (x_set_pq hlg_cur (hei.rowRd cur hcurm).1 (ev_var hlg_g)) ?_
            refine s_var (by rw [hlg_cur]; rfl) (ev_var hlg_g) ?_
            let l' := lg.set "_cur" (.ptr gr)
            have hl'cur : l'.get? "_cur" = some (.ptr gr) := gss (by rw [hlg_cur]; rfl)
            have hl'p : (l'.get? "_p").isSome := by simp only [l']; rw [Env.get?_set_ne _ (by decide), hlg_p]; rfl
            have hl'g : (l'.get? "_g").isSome := by simp only [l']; rw [Env.get?_set_ne _ (by decide), hlg_g]; rfl
            refine s_var hl'p (ev_pq hl'cur (hei'.rowRd gr hgrm).1) ?_
            refine ex_nil ⟨rfl, mi', _, st', gr, rfl, hfi', hei', hrootsi', hwi.trans hWstep, hgrE, by simp [st']; omega, ?_, gss hl'p, ?_⟩
            · rw [Env.get?_set_ne _ (by decide)]; exact hl'cur
            · rw [Env.get?_set_ne _ (by decide)]; exact hl'g
      · obtain ⟨mi, l, st, cur, rfl, hfi, _, _, _, hcurC, hile, _, _, _⟩ := hJ
        rw [hnk] at hile
        have hlt := forest_rank_lt_n hfi (List.mem_flatten.mpr ⟨C, hCv, hcurC⟩)
        omega
      · obtain ⟨mi, l, rfl, hRep', hRoots', hW', hlcur⟩ := hE
        exact ex_ret (x_ret_some (ev_var hlcur)) ⟨.ptr r, rfl, rfl, hRep', hRoots', hW'⟩)
  exact ⟨m', hcall, hRep', hRoots', hW'⟩

/-! ## `Union` (by rank) -/

private theorem forest_union_link {st : FState} {v : List (List Path)} (hf : ForestOk st v)
    {A B : List Path} (hA : A ∈ v) (hB : B ∈ v) (hAB : A ≠ B)
    {rA rB : Path} (hrA : rA ∈ A) (hrB : rB ∈ B)
    (hupA : st.up rA = none) (hupB : st.up rB = none)
    (huniqA : ∀ x ∈ A, st.up x = none → x = rA) (huniqB : ∀ x ∈ B, st.up x = none → x = rB)
    (hszA : st.sz rA = A.length) (hszB : st.sz rB = B.length)
    (hpowA : 2 ^ st.rank rA ≤ st.sz rA) (hpowB : 2 ^ st.rank rB ≤ st.sz rB)
    (hge : st.rank rB ≤ st.rank rA) :
    let bump := decide (st.rank rA = st.rank rB)
    let st' : FState :=
      { up   := fun x => if x = rB then some rA else st.up x
      , rank := fun x => if x = rA then (if bump then st.rank rA + 1 else st.rank rA) else st.rank x
      , sz   := fun x => if x = rA then st.sz rA + st.sz rB else st.sz x }
    ForestOk st' (mergePart v A B) ∧ (st.rank rA = st.rank rB → st.rank rA + 1 < 32) ∧
    st.sz rA + st.sz rB < 2 ^ 32 := by
  intro bump st'
  have hrAB_ne : rA ≠ rB := fun e => hAB (partOk_class_unique hf.part hA hB hrA (e ▸ hrB))
  have hp' := partOk_merge hf.part hA hB hAB
  have hn' := n_union hf.part hA hB hAB
  have hmem' : ∀ x, x ∈ members (mergePart v A B) ↔ x ∈ members v := fun _ => mem_members_merge hA hB
  have hAB_len : A.length + B.length ≤ (members v).length := by
    have hcl := class_len_le_members (v := mergePart v A B) (C := A ++ B) List.mem_cons_self
    rw [List.length_append, hn'] at hcl; exact hcl
  have hsz_lt : st.sz rA + st.sz rB < 2 ^ 32 := by have := hf.nBound; omega
  have hrk_lt32 : st.rank rA = st.rank rB → st.rank rA + 1 < 32 := fun heq => by
    have hpow : 2 ^ (st.rank rA + 1) ≤ A.length + B.length := by
      rw [Nat.pow_succ]; rw [← heq] at hpowB; omega
    exact pow2_lt_32 (by have := hf.nBound; omega)
  refine ⟨⟨hp', by rw [hn']; exact hf.nBound, fun x hx => ?_, fun x hx p hp => ?_, fun C hC => ?_, fun x hx => ?_⟩,
    hrk_lt32, hsz_lt⟩
  · have hxm := (hmem' x).mp hx
    by_cases hxa : x = rA
    · subst hxa
      simp only [st', ↓reduceIte, bump]
      split
      · next heq => exact hrk_lt32 (of_decide_eq_true heq)
      · exact hf.rankBound x hxm
    · simp only [st', hxa, ↓reduceIte]; exact hf.rankBound x hxm
  · have hxm := (hmem' x).mp hx
    by_cases hxb : x = rB
    · subst x
      simp only [st', ↓reduceIte, Option.some.injEq] at hp
      subst hp
      have hram : rA ∈ members (mergePart v A B) := (hmem' rA).mpr (List.mem_flatten.mpr ⟨A, hA, hrA⟩)
      have hsame : InSameClass (mergePart v A B) rB rA :=
        ⟨A ++ B, List.mem_cons_self, List.mem_append_right _ hrB, List.mem_append_left _ hrA⟩
      have hlt : st'.rank rB < st'.rank rA := by
        simp only [st', hrAB_ne.symm, ↓reduceIte, bump]
        by_cases heq : st.rank rA = st.rank rB
        · simp [heq]
        · simp [heq]; omega
      exact ⟨hram, hsame, hlt⟩
    · simp only [st', hxb, ↓reduceIte] at hp
      obtain ⟨hpm, ⟨D, hDv, hxD, hpD⟩, hlt⟩ := hf.rankLt x hxm p hp
      have hxa : x ≠ rA := fun e => by subst e; rw [hupA] at hp; cases hp
      have hlt' : st'.rank x < st'.rank p := by
        simp only [st', hxa, ↓reduceIte]
        by_cases hpa : p = rA
        · subst hpa; simp only [↓reduceIte, bump]; split <;> omega
        · simp only [hpa, ↓reduceIte]; exact hlt
      have hsame' : InSameClass (mergePart v A B) x p :=
        (same_union hf.part hA hB hAB hrA hrB).mpr (Or.inl ⟨D, hDv, hxD, hpD⟩)
      exact ⟨(hmem' p).mpr hpm, hsame', hlt'⟩
  · rcases List.mem_cons.mp hC with rfl | hCf
    · refine ⟨rA, List.mem_append_left _ hrA, by simp [st', hrAB_ne, hupA], fun y hy huy => ?_,
        by simp [st', hszA, hszB], ?_⟩
      · rcases List.mem_append.mp hy with hyA | hyB
        · have hyb : y ≠ rB := fun e => hAB (partOk_class_unique hf.part hA hB hyA (e ▸ hrB))
          simp only [st', hyb, ↓reduceIte] at huy
          exact huniqA y hyA huy
        · by_cases hyb : y = rB
          · subst hyb; simp [st'] at huy
          · simp only [st', hyb, ↓reduceIte] at huy
            exact absurd (huniqB y hyB huy) hyb
      · simp only [st', ↓reduceIte, bump]
        by_cases heq : st.rank rA = st.rank rB
        · simp only [heq, decide_true, ↓reduceIte]; rw [Nat.pow_succ]; rw [heq] at hpowA; omega
        · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
    · have ⟨hCv, hCne⟩ := List.mem_filter.mp hCf
      have ⟨hCA, hCB⟩ := of_decide_eq_true hCne
      obtain ⟨rC, hrC, hupC, huniqC, hszC, hpowC⟩ := hf.classRoot C hCv
      have hneA : ∀ y ∈ C, y ≠ rA := fun y hy e => hCA (partOk_class_unique hf.part hCv hA hy (e ▸ hrA))
      have hneB : ∀ y ∈ C, y ≠ rB := fun y hy e => hCB (partOk_class_unique hf.part hCv hB hy (e ▸ hrB))
      refine ⟨rC, hrC, by simp [st', hneB rC hrC, hupC], fun y hy huy => ?_,
        by simp [st', hneA rC hrC, hszC], by simp [st', hneA rC hrC, hpowC]⟩
      simp only [st', hneB y hy, ↓reduceIte] at huy
      exact huniqC y hy huy
  · have hxm := (hmem' x).mp hx
    by_cases hxa : x = rA
    · subst hxa; simp [st', hsz_lt]
    · simp only [st', hxa, ↓reduceIte]; exact hf.szBound x hxm

/-- **`Union(a, b)`** when `a` and `b` are in the same class: returns `false`, keeps `Rep` on `v`
and keeps `rootOf` for every member. -/
theorem union_same (c : FieldCtx) (p : Program) (hv : Valid c)
    (hlk : lookupFun p (c.fn "Union") = .ok (unionDef c))
    (hlkF : lookupFun p (c.fn "Find") = .ok (findDef c))
    {m : Mem} {o a b : Path} {v : List (List Path)}
    (hown : OwnerAt c o) (hr : Rep c m o v)
    (ha : a ∈ members v) (hb : b ∈ members v) (hsame : InSameClass v a b) (d : Nat) :
    ∃ m', callAt p (d + 1) m (c.fn "Union") (argsV c o ++ [.ptr a, .ptr b]) = .ok (m', some (.bool false)) ∧
      Rep c m' o v ∧ (∀ x ∈ members v, rootOf c m' x = rootOf c m x) := by
  have ⟨st0, _, he0, _⟩ := hr
  have hfr := frame_fnP (c := c) (m := m) hown (glob_of_enc hown he0) (op := "Union")
    (ps := [("a", c.eT), ("b", c.eT)]) (r := some (.scalar .bool))
    (ls := [ptrL "_ra" c.elem, ptrL "_rb" c.elem])
    (body := [ callTo "_ra" (c.fn "Find") (c.args ++ [rv "a"])
             , callTo "_rb" (c.fn "Find") (c.args ++ [rv "b"])
             , when (eq (rv "_ra") (rv "_rb")) [ret (bl false)]
             , ifte (lt (rf "_ra" (rankF c)) (rf "_rb" (rankF c)))
                 [ set (fx "_ra" (upF c)) (rv "_rb")
                 , set (fx "_rb" (szF c)) (add (rf "_rb" (szF c)) (rf "_ra" (szF c))) ]
                 [ set (fx "_rb" (upF c)) (rv "_ra")
                 , set (fx "_ra" (szF c)) (add (rf "_ra" (szF c)) (rf "_rb" (szF c)))
                 , when (eq (rf "_ra" (rankF c)) (rf "_rb" (rankF c)))
                     [ set (fx "_ra" (rankF c)) (add (rf "_ra" (rankF c)) (u8l 1)) ] ]
             , set (c.pf "nclass") (sub (c.rpf "nclass") (u32l 1))
             , ret (bl true) ])
    (by cases hc : c.glob <;> (simp only [FieldCtx.args, hc]; rfl)) (by simp [ptrL, nul]) (vs := [.ptr a, .ptr b]) rfl
  generalize hloc : frameOf c o [("a", c.eT), ("b", c.eT)] [.ptr a, .ptr b]
    [ptrL "_ra" c.elem, ptrL "_rb" c.elem] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have haL : loc.get? "a" = some (.ptr a) := by rw [← hloc]; frame_get hown
  have hbL : loc.get? "b" = some (.ptr b) := by rw [← hloc]; frame_get hown
  have hra0 : (loc.get? "_ra").isSome := by rw [← hloc]; frame_get hown
  have hrb0 : (loc.get? "_rb").isSome := by rw [← hloc]; frame_get hown
  obtain ⟨m1, hc1, hr1, hrt1, -⟩ := find_spec c p hv hlkF hown hr ha d
  obtain ⟨m2, hc2, hr2, hrt2, -⟩ := find_spec c p hv hlkF hown hr1 hb d
  have hreq : rootOf c m1 b = rootOf c m a := by
    rw [hrt1 b hb]; exact ((root_iff hr ha hb).mpr hsame).symm
  let l1 := loc.set "_ra" (.ptr (rootOf c m a))
  have h1p : l1.get? "parent" = some (.ptr o) := by simp only [l1]; rw [Env.get?_set_ne _ (by decide)]; exact hpar
  have h1b : l1.get? "b" = some (.ptr b) := by simp only [l1]; rw [Env.get?_set_ne _ (by decide)]; exact hbL
  have h1ra : l1.get? "_ra" = some (.ptr (rootOf c m a)) := gss hra0
  have h1rb0 : (l1.get? "_rb").isSome := get?_set_isSome hrb0
  let l2 := l1.set "_rb" (.ptr (rootOf c m1 b))
  have h2ra : l2.get? "_ra" = some (.ptr (rootOf c m a)) := by simp only [l2]; rw [Env.get?_set_ne _ (by decide)]; exact h1ra
  have h2rb : l2.get? "_rb" = some (.ptr (rootOf c m a)) := by rw [← hreq]; exact gss h1rb0
  obtain ⟨m', _, hcall, rfl, hR', hRt'⟩ :=
    callAt_some (P := fun m' val => val = .bool false ∧ Rep c m' o v ∧
      ∀ x ∈ members v, rootOf c m' x = rootOf c m x) hlk hfr rfl (by
      refine ex_call_to (d := d) hra0 (c_args_one (fun _ => hpar) haL) hc1 ?_
      refine ex_call_to (d := d) h1rb0 (c_args_one (fun _ => h1p) h1b) hc2 ?_
      have heq_ev : evalExpr (m2.toStore l2) (eq (rv "_ra") (rv "_rb")) = .ok (.bool true) := by
        simpa using ev_eq_ptr h2ra h2rb
      refine ex_when heq_ev ?_
      simp only [if_true, List.cons_append]
      exact ex_ret (x_ret_some rfl) ⟨.bool false, rfl, rfl, hr2, fun x hx => (hrt2 x hx).trans (hrt1 x hx)⟩)
  exact ⟨m', hcall, hR', hRt'⟩

/-- **`Union(a, b)`** when `a ∈ A` and `b ∈ B` lie in distinct classes `A ≠ B` of `v`:
merges them by rank into `mergePart v A B` (or `mergePart v B A` when `rank(rA) < rank(rB)`),
returning `true`. Specifically, returns `true` and establishes `Rep c m' o ((A ++ B) :: rest)`
(modulo swapping `A`/`B` to match `mergePart v A B` — both have identical partition semantics!). -/
theorem union_merged (c : FieldCtx) (p : Program) (hv : Valid c)
    (hlk : lookupFun p (c.fn "Union") = .ok (unionDef c))
    (hlkF : lookupFun p (c.fn "Find") = .ok (findDef c))
    {m : Mem} {o a b : Path} {v : List (List Path)} {A B : List Path}
    (hown : OwnerAt c o) (hr : Rep c m o v)
    (hA : A ∈ v) (hB : B ∈ v) (hAB : A ≠ B) (haA : a ∈ A) (hbB : b ∈ B) (d : Nat) :
    ∃ m' v', callAt p (d + 1) m (c.fn "Union") (argsV c o ++ [.ptr a, .ptr b]) = .ok (m', some (.bool true)) ∧
      Rep c m' o v' ∧ (v' = mergePart v A B ∨ v' = mergePart v B A) := by
  have ⟨st0, _, he0, _⟩ := hr
  have ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := valid_ne hv
  have ha : a ∈ members v := List.mem_flatten.mpr ⟨A, hA, haA⟩
  have hb : b ∈ members v := List.mem_flatten.mpr ⟨B, hB, hbB⟩
  have hfr := frame_fnP (c := c) (m := m) hown (glob_of_enc hown he0) (op := "Union")
    (ps := [("a", c.eT), ("b", c.eT)]) (r := some (.scalar .bool))
    (ls := [ptrL "_ra" c.elem, ptrL "_rb" c.elem])
    (body := [ callTo "_ra" (c.fn "Find") (c.args ++ [rv "a"])
             , callTo "_rb" (c.fn "Find") (c.args ++ [rv "b"])
             , when (eq (rv "_ra") (rv "_rb")) [ret (bl false)]
             , ifte (lt (rf "_ra" (rankF c)) (rf "_rb" (rankF c)))
                 [ set (fx "_ra" (upF c)) (rv "_rb")
                 , set (fx "_rb" (szF c)) (add (rf "_rb" (szF c)) (rf "_ra" (szF c))) ]
                 [ set (fx "_rb" (upF c)) (rv "_ra")
                 , set (fx "_ra" (szF c)) (add (rf "_ra" (szF c)) (rf "_rb" (szF c)))
                 , when (eq (rf "_ra" (rankF c)) (rf "_rb" (rankF c)))
                     [ set (fx "_ra" (rankF c)) (add (rf "_ra" (rankF c)) (u8l 1)) ] ]
             , set (c.pf "nclass") (sub (c.rpf "nclass") (u32l 1))
             , ret (bl true) ])
    (by cases hc : c.glob <;> (simp only [FieldCtx.args, hc]; rfl)) (by simp [ptrL, nul]) (vs := [.ptr a, .ptr b]) rfl
  generalize hloc : frameOf c o [("a", c.eT), ("b", c.eT)] [.ptr a, .ptr b]
    [ptrL "_ra" c.elem, ptrL "_rb" c.elem] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have haL : loc.get? "a" = some (.ptr a) := by rw [← hloc]; frame_get hown
  have hbL : loc.get? "b" = some (.ptr b) := by rw [← hloc]; frame_get hown
  have hra0 : (loc.get? "_ra").isSome := by rw [← hloc]; frame_get hown
  have hrb0 : (loc.get? "_rb").isSome := by rw [← hloc]; frame_get hown
  obtain ⟨m1, hc1, hr1, hrt1, -⟩ := find_spec c p hv hlkF hown hr ha d
  obtain ⟨m2, hc2, hr2, hrt2, -⟩ := find_spec c p hv hlkF hown hr1 hb d
  obtain ⟨st, hf, he, hsep⟩ := hr2
  obtain ⟨rA, hrA, hupA, huniqA, hszA, hpowA⟩ := hf.classRoot A hA
  obtain ⟨rB, hrB, hupB, huniqB, hszB, hpowB⟩ := hf.classRoot B hB
  have hrAm : rA ∈ members v := List.mem_flatten.mpr ⟨A, hA, hrA⟩
  have hrBm : rB ∈ members v := List.mem_flatten.mpr ⟨B, hB, hrB⟩
  have hra_eq : rootOf c m a = rA := by
    rw [← hrt1 a ha, ← hrt2 a ha]; exact rootOf_eq_class_root hf he hA hrA hupA huniqA haA
  have hrb_eq : rootOf c m1 b = rB := by
    rw [← hrt2 b hb]; exact rootOf_eq_class_root hf he hB hrB hupB huniqB hbB
  have hrAB_ne : rA ≠ rB := fun e => hAB (partOk_class_unique hf.part hA hB hrA (e ▸ hrB))
  have hvpos : 0 < v.length := by cases v with | nil => cases hA | cons _ _ => simp
  have hvlt : v.length < 2 ^ 32 := by have := v_len_le_members hf.part; have := hf.nBound; omega
  let l1 := loc.set "_ra" (.ptr (rootOf c m a))
  have h1p : l1.get? "parent" = some (.ptr o) := by simp only [l1]; rw [Env.get?_set_ne _ (by decide)]; exact hpar
  have h1b : l1.get? "b" = some (.ptr b) := by simp only [l1]; rw [Env.get?_set_ne _ (by decide)]; exact hbL
  have h1ra : l1.get? "_ra" = some (.ptr rA) := by rw [← hra_eq]; exact gss hra0
  have h1rb0 : (l1.get? "_rb").isSome := get?_set_isSome hrb0
  let l2 := l1.set "_rb" (.ptr (rootOf c m1 b))
  have h2p : l2.get? "parent" = some (.ptr o) := by simp only [l2]; rw [Env.get?_set_ne _ (by decide)]; exact h1p
  have h2ra : l2.get? "_ra" = some (.ptr rA) := by simp only [l2]; rw [Env.get?_set_ne _ (by decide)]; exact h1ra
  have h2rb : l2.get? "_rb" = some (.ptr rB) := by rw [← hrb_eq]; exact gss h1rb0
  have hrrA := he.rowRd rA hrAm
  have hrrB := he.rowRd rB hrBm
  have hs8 : UInt8.size = 256 := rfl
  have hrkA_nat : (UInt8.ofNat (st.rank rA)).toNat = st.rank rA :=
    UInt8.toNat_ofNat_of_lt' (by have := hf.rankBound rA hrAm; omega)
  have hrkB_nat : (UInt8.ofNat (st.rank rB)).toNat = st.rank rB :=
    UInt8.toNat_ofNat_of_lt' (by have := hf.rankBound rB hrBm; omega)
  -- Helper: finish `nclass -= 1; return true` from any memory `mMid` encoding `st'` except `nclass` is still `v.length`.
  have finishLink : ∀ (v' : List (List Path)) (st' : FState) (mMid : Mem),
      v' = mergePart v A B ∨ v' = mergePart v B A →
      ForestOk st' v' →
      rdP mMid o (c.pfN "n") = some (.u32 (UInt32.ofNat (members v').length)) →
      rdP mMid o (c.pfN "nclass") = some (.u32 (UInt32.ofNat v.length)) →
      (∀ x ∈ members v',
        rdP mMid x (upF c) = some (encP (st'.up x)) ∧
        rdP mMid x (rankF c) = some (.u8 (UInt8.ofNat (st'.rank x))) ∧
        rdP mMid x (szF c) = some (.u32 (UInt32.ofNat (st'.sz x))) ∧
        rdP mMid x (inF c) = some (.bool true)) →
      Ex p (cl p (d + 1)) [set (c.pf "nclass") (sub (c.rpf "nclass") (u32l 1)), ret (bl true)] (mMid.toStore l2)
        (fun σ' oc => ∃ w, outV oc = some w ∧ w = .bool true ∧ ∃ v'', Rep c σ'.toMem o v'' ∧ (v'' = mergePart v A B ∨ v'' = mergePart v B A)) := by
    intro v' st' mMid hv' hf' hnM hncM hrowM
    have hmemEq : ∀ x, x ∈ members v' ↔ x ∈ members v := fun x => by
      rcases hv' with rfl | rfl
      · exact mem_members_merge hA hB
      · exact mem_members_merge hB hA
    have hnc_len : v'.length = v.length - 1 := by
      rcases hv' with rfl | rfl
      · have := nclass_union hf.part hA hB hAB; omega
      · have := nclass_union hf.part hB hA hAB.symm; omega
    have hsub_ev : evalExpr (mMid.toStore l2) (sub (c.rpf "nclass") (u32l 1)) =
        .ok (.u32 (UInt32.ofNat (v.length - 1))) := by
      refine (ev_bin_ok (by decide) (by decide) (ev_pq h2p hncM) rfl rfl).trans ?_
      congr 2; exact u32_sub1_nat hvpos hvlt
    let mFin := wrP mMid o (c.pfN "nclass") (.u32 (UInt32.ofNat (v.length - 1)))
    have hsep' : SepOn o (· ∈ members v') := fun x y hx hy =>
      hsep x y (hx.imp_right (hmemEq x).mp) (hy.imp_right (hmemEq y).mp)
    have heFin : Enc c mFin o st' (members v').length v'.length (· ∈ members v') := by
      refine ⟨?_, ?_, fun x hx => ?_⟩
      · simp only [mFin, rdP_wrP (Sep.refl o), h15, false_and, and_false, ↓reduceIte]; exact hnM
      · rw [hnc_len]; simp only [mFin, rdP_wrP (Sep.refl o), true_and, ↓reduceIte, hncM, Option.isSome_some]
      · have hsep_ox : Sep o x := hsep' o x (Or.inl rfl) (Or.inr hx)
        have hrx := hrowM x hx
        simp only [mFin, rdP_wrP hsep_ox, h5, h9, h12, h14, false_and, and_false, ↓reduceIte]
        exact hrx
    refine ex_cons (x_set_pq h2p hncM hsub_ev) ?_
    exact ex_ret (x_ret_some rfl) ⟨.bool true, rfl, rfl, v', ⟨st', hf', heFin, hsep'⟩, hv'⟩
  obtain ⟨m', _, hcall, rfl, v', hRep', hv'⟩ :=
    callAt_some (P := fun m' val => val = .bool true ∧ ∃ v', Rep c m' o v' ∧ (v' = mergePart v A B ∨ v' = mergePart v B A))
      hlk hfr rfl (by
      refine ex_call_to (d := d) hra0 (c_args_one (fun _ => hpar) haL) hc1 ?_
      refine ex_call_to (d := d) h1rb0 (c_args_one (fun _ => h1p) h1b) hc2 ?_
      have hne_ev : evalExpr (m2.toStore l2) (eq (rv "_ra") (rv "_rb")) = .ok (.bool false) := by
        simpa [hrAB_ne] using ev_eq_ptr h2ra h2rb
      refine ex_when hne_ev ?_
      simp only [Bool.false_eq_true, if_false, List.nil_append]
      have hlt_ev : evalExpr (m2.toStore l2) (lt (rf "_ra" (rankF c)) (rf "_rb" (rankF c))) =
          .ok (.bool (decide (st.rank rA < st.rank rB))) := by
        refine (ev_bin_ok (by decide) (by decide) (ev_pq h2ra hrrA.2.1) (ev_pq h2rb hrrB.2.1) rfl).trans ?_
        simp only [UInt8.lt_iff_toNat_lt, hrkA_nat, hrkB_nat]
      refine ex_if hlt_ev ?_
      by_cases hlt : st.rank rA < st.rank rB
      · -- Case `rank rA < rank rB`: link `rA` under `rB`, `rB.sz += rA.sz`, `v' = mergePart v B A`
        simp only [hlt, decide_true, if_true, List.cons_append, List.nil_append]
        obtain ⟨hf', _, hsz_lt⟩ := forest_union_link hf hB hA hAB.symm hrB hrA hupB hupA huniqB huniqA hszB hszA hpowB hpowA (by omega)
        have hnb : (st.rank rB = st.rank rA) = false := by simp; omega
        let m3 := wrP m2 rA (upF c) (.ptr rB)
        have hsep_AB : Sep rA rB := hsep rA rB (Or.inr hrAm) (Or.inr hrBm)
        have hsep_Ao : Sep rA o := hsep rA o (Or.inr hrAm) (Or.inl rfl)
        have hsep_Bo : Sep rB o := hsep rB o (Or.inr hrBm) (Or.inl rfl)
        have hszB3 : rdP m3 rB (szF c) = some (.u32 (UInt32.ofNat (st.sz rB))) := by
          simp only [m3, rdP_wrP hsep_AB, h2.symm, false_and, and_false, ↓reduceIte]; exact hrrB.2.2.1
        have hszA3 : rdP m3 rA (szF c) = some (.u32 (UInt32.ofNat (st.sz rA))) := by
          simp only [m3, rdP_wrP (Sep.refl rA), h2.symm, false_and, and_false, ↓reduceIte]; exact hrrA.2.2.1
        have hadd_ev : evalExpr (m3.toStore l2) (add (rf "_rb" (szF c)) (rf "_ra" (szF c))) =
            .ok (.u32 (UInt32.ofNat (st.sz rB + st.sz rA))) := by
          refine (ev_bin_ok (by decide) (by decide) (ev_pq h2rb hszB3) (ev_pq h2ra hszA3) rfl).trans ?_
          congr 2; exact u32_add_nat hsz_lt
        let m4 := wrP m3 rB (szF c) (.u32 (UInt32.ofNat (st.sz rB + st.sz rA)))
        refine ex_cons (x_set_pq h2ra hrrA.1 (ev_var h2rb)) ?_
        refine ex_cons (x_set_pq h2rb hszB3 hadd_ev) ?_
        refine finishLink (mergePart v B A) _ m4 (Or.inr rfl) hf' ?_ ?_ (fun x hx => ?_)
        · rw [n_union hf.part hB hA hAB.symm]
          simp only [m4, m3, rdP_wrP hsep_Bo, rdP_wrP hsep_Ao, h11.symm, h4.symm, false_and, and_false, ↓reduceIte]; exact he.nRd
        · simp only [m4, m3, rdP_wrP hsep_Bo, rdP_wrP hsep_Ao, h12.symm, h5.symm, false_and, and_false, ↓reduceIte]; exact he.ncRd
        · have hxm := (mem_members_merge hB hA).mp hx
          have hrx := he.rowRd x hxm
          have hsep_Ax : Sep rA x := hsep rA x (Or.inr hrAm) (Or.inr hxm)
          have hsep_Bx : Sep rB x := hsep rB x (Or.inr hrBm) (Or.inr hxm)
          refine ⟨?_, ?_, ?_, ?_⟩
          · by_cases hxa : x = rA
            · subst hxa
              simp only [m4, m3, rdP_wrP hsep_Bx, rdP_wrP (Sep.refl x), h2, false_and, and_false, ↓reduceIte,
                true_and, hrrA.1, Option.isSome_some, encP]
            · simp only [m4, m3, rdP_wrP hsep_Bx, rdP_wrP hsep_Ax, h2, Ne.symm hxa, false_and, and_false, ↓reduceIte, hxa]
              exact hrx.1
          · have hneq_rk : decide (st.rank rB = st.rank rA) = false := decide_eq_false (by omega)
            simp only [m4, m3, rdP_wrP hsep_Bx, rdP_wrP hsep_Ax, h6, h1.symm, false_and, and_false, ↓reduceIte, hneq_rk, Bool.false_eq_true]
            split
            · next e => subst e; exact hrx.2.1
            · exact hrx.2.1
          · by_cases hxb : x = rB
            · subst hxb
              simp only [m4, rdP_wrP (Sep.refl x), true_and, if_true, hszB3, Option.isSome_some]
            · simp only [m4, m3, rdP_wrP hsep_Bx, rdP_wrP hsep_Ax, Ne.symm hxb, h2.symm, false_and, and_false, ↓reduceIte, hxb]
              exact hrx.2.2.1
          · simp only [m4, m3, rdP_wrP hsep_Bx, rdP_wrP hsep_Ax, h10.symm, h3.symm, false_and, and_false, ↓reduceIte]
            exact hrx.2.2.2
      · -- Case `rank rB ≤ rank rA`: link `rB` under `rA`, `rA.sz += rB.sz`, maybe bump `rA.rank`, `v' = mergePart v A B`
        simp only [hlt, decide_false, Bool.false_eq_true, if_false, List.cons_append, List.nil_append]
        obtain ⟨hf', hrk_lt32, hsz_lt⟩ := forest_union_link hf hA hB hAB hrA hrB hupA hupB huniqA huniqB hszA hszB hpowA hpowB (by omega)
        let m3 := wrP m2 rB (upF c) (.ptr rA)
        have hsep_BA : Sep rB rA := hsep rB rA (Or.inr hrBm) (Or.inr hrAm)
        have hsep_Ao : Sep rA o := hsep rA o (Or.inr hrAm) (Or.inl rfl)
        have hsep_Bo : Sep rB o := hsep rB o (Or.inr hrBm) (Or.inl rfl)
        have hszA3 : rdP m3 rA (szF c) = some (.u32 (UInt32.ofNat (st.sz rA))) := by
          simp only [m3, rdP_wrP hsep_BA, h2.symm, false_and, and_false, ↓reduceIte]; exact hrrA.2.2.1
        have hszB3 : rdP m3 rB (szF c) = some (.u32 (UInt32.ofNat (st.sz rB))) := by
          simp only [m3, rdP_wrP (Sep.refl rB), h2.symm, false_and, and_false, ↓reduceIte]; exact hrrB.2.2.1
        have hadd_ev : evalExpr (m3.toStore l2) (add (rf "_ra" (szF c)) (rf "_rb" (szF c))) =
            .ok (.u32 (UInt32.ofNat (st.sz rA + st.sz rB))) := by
          refine (ev_bin_ok (by decide) (by decide) (ev_pq h2ra hszA3) (ev_pq h2rb hszB3) rfl).trans ?_
          congr 2; exact u32_add_nat hsz_lt
        let m4 := wrP m3 rA (szF c) (.u32 (UInt32.ofNat (st.sz rA + st.sz rB)))
        have hrkA4 : rdP m4 rA (rankF c) = some (.u8 (UInt8.ofNat (st.rank rA))) := by
          simp only [m4, m3, rdP_wrP (Sep.refl rA), rdP_wrP hsep_BA, h6, h1.symm, false_and, and_false, ↓reduceIte]; exact hrrA.2.1
        have hrkB4 : rdP m4 rB (rankF c) = some (.u8 (UInt8.ofNat (st.rank rB))) := by
          simp only [m4, m3, rdP_wrP (Sep.symm hsep_BA), rdP_wrP (Sep.refl rB), h6, h1.symm, false_and, and_false, ↓reduceIte]; exact hrrB.2.1
        have heq_rk : evalExpr (m4.toStore l2) (eq (rf "_ra" (rankF c)) (rf "_rb" (rankF c))) =
            .ok (.bool (decide (st.rank rA = st.rank rB))) := by
          refine (ev_bin_ok (by decide) (by decide) (ev_pq h2ra hrkA4) (ev_pq h2rb hrkB4) rfl).trans ?_
          by_cases h : st.rank rA = st.rank rB
          · simp [h]
          · have hne_u : UInt8.ofNat (st.rank rA) ≠ UInt8.ofNat (st.rank rB) := fun e =>
              h (by rw [← hrkA_nat, ← hrkB_nat, e])
            simp [h, hne_u]
        refine ex_cons (x_set_pq h2rb hrrB.1 (ev_var h2ra)) ?_
        refine ex_cons (x_set_pq h2ra hszA3 hadd_ev) ?_
        refine ex_when heq_rk ?_
        by_cases heq : st.rank rA = st.rank rB
        · simp only [heq, decide_true, if_true, List.cons_append, List.nil_append]
          have hrk_inc_lt : st.rank rA + 1 < 256 := by have := hrk_lt32 heq; omega
          have hinc_ev : evalExpr (m4.toStore l2) (add (rf "_ra" (rankF c)) (u8l 1)) =
              .ok (.u8 (UInt8.ofNat (st.rank rA + 1))) := by
            refine (ev_bin_ok (by decide) (by decide) (ev_pq h2ra hrkA4) rfl rfl).trans ?_
            congr 2; exact u8_add1_nat hrk_inc_lt
          let m5 := wrP m4 rA (rankF c) (.u8 (UInt8.ofNat (st.rank rA + 1)))
          refine ex_cons (x_set_pq h2ra hrkA4 hinc_ev) ?_
          refine finishLink (mergePart v A B) _ m5 (Or.inl rfl) hf' ?_ ?_ (fun x hx => ?_)
          · rw [n_union hf.part hA hB hAB]
            simp only [m5, m4, m3, rdP_wrP hsep_Ao, rdP_wrP hsep_Bo, h8.symm, h11.symm, h4.symm, false_and, and_false, ↓reduceIte]; exact he.nRd
          · simp only [m5, m4, m3, rdP_wrP hsep_Ao, rdP_wrP hsep_Bo, h9.symm, h12.symm, h5.symm, false_and, and_false, ↓reduceIte]; exact he.ncRd
          · have hxm := (mem_members_merge hA hB).mp hx
            have hrx := he.rowRd x hxm
            have hsep_Ax : Sep rA x := hsep rA x (Or.inr hrAm) (Or.inr hxm)
            have hsep_Bx : Sep rB x := hsep rB x (Or.inr hrBm) (Or.inr hxm)
            refine ⟨?_, ?_, ?_, ?_⟩
            · by_cases hxb : x = rB
              · subst hxb
                simp only [m5, m4, m3, rdP_wrP hsep_Ax, rdP_wrP (Sep.refl x), h1, h2, false_and, and_false, ↓reduceIte,
                  true_and, hrrB.1, Option.isSome_some, encP]
              · simp only [m5, m4, m3, rdP_wrP hsep_Ax, rdP_wrP hsep_Bx, h1, h2, Ne.symm hxb, false_and, and_false, ↓reduceIte, hxb]
                exact hrx.1
            · by_cases hxa : x = rA
              · subst hxa
                simp only [m5, rdP_wrP (Sep.refl x), true_and, if_true, hrkA4, Option.isSome_some, heq, decide_true]
              · simp only [m5, m4, m3, rdP_wrP hsep_Ax, rdP_wrP hsep_Bx, Ne.symm hxa, h6, h1.symm, false_and, and_false, ↓reduceIte, hxa]
                exact hrx.2.1
            · by_cases hxa : x = rA
              · subst hxa
                simp only [m5, m4, rdP_wrP (Sep.refl x), h6.symm, false_and, and_false, ↓reduceIte, true_and, hszA3, Option.isSome_some]
              · simp only [m5, m4, m3, rdP_wrP hsep_Ax, rdP_wrP hsep_Bx, h6.symm, Ne.symm hxa, h2.symm, false_and, and_false, ↓reduceIte, hxa]
                exact hrx.2.2.1
            · simp only [m5, m4, m3, rdP_wrP hsep_Ax, rdP_wrP hsep_Bx, h7.symm, h10.symm, h3.symm, false_and, and_false, ↓reduceIte]
              exact hrx.2.2.2
        · simp only [heq, decide_false, Bool.false_eq_true, if_false, List.nil_append]
          refine finishLink (mergePart v A B) _ m4 (Or.inl rfl) hf' ?_ ?_ (fun x hx => ?_)
          · rw [n_union hf.part hA hB hAB]
            simp only [m4, m3, rdP_wrP hsep_Ao, rdP_wrP hsep_Bo, h11.symm, h4.symm, false_and, and_false, ↓reduceIte]; exact he.nRd
          · simp only [m4, m3, rdP_wrP hsep_Ao, rdP_wrP hsep_Bo, h12.symm, h5.symm, false_and, and_false, ↓reduceIte]; exact he.ncRd
          · have hxm := (mem_members_merge hA hB).mp hx
            have hrx := he.rowRd x hxm
            have hsep_Ax : Sep rA x := hsep rA x (Or.inr hrAm) (Or.inr hxm)
            have hsep_Bx : Sep rB x := hsep rB x (Or.inr hrBm) (Or.inr hxm)
            refine ⟨?_, ?_, ?_, ?_⟩
            · by_cases hxb : x = rB
              · subst hxb
                simp only [m4, m3, rdP_wrP hsep_Ax, rdP_wrP (Sep.refl x), h2, false_and, and_false, ↓reduceIte,
                  true_and, hrrB.1, Option.isSome_some, encP]
              · simp only [m4, m3, rdP_wrP hsep_Ax, rdP_wrP hsep_Bx, h2, Ne.symm hxb, false_and, and_false, ↓reduceIte, hxb]
                exact hrx.1
            · simp only [m4, m3, rdP_wrP hsep_Ax, rdP_wrP hsep_Bx, h6, h1.symm, false_and, and_false, ↓reduceIte, heq, decide_false, Bool.false_eq_true]
              split
              · next e => subst e; exact hrx.2.1
              · exact hrx.2.1
            · by_cases hxa : x = rA
              · subst hxa
                simp only [m4, rdP_wrP (Sep.refl x), true_and, if_true, hszA3, Option.isSome_some]
              · simp only [m4, m3, rdP_wrP hsep_Ax, rdP_wrP hsep_Bx, Ne.symm hxa, h2.symm, false_and, and_false, ↓reduceIte, hxa]
                exact hrx.2.2.1
            · simp only [m4, m3, rdP_wrP hsep_Ax, rdP_wrP hsep_Bx, h10.symm, h3.symm, false_and, and_false, ↓reduceIte]
              exact hrx.2.2.2)
  exact ⟨m', v', hcall, hRep', hv'⟩

/-! ## `SameQ` and `ClassN` -/

/-- **`SameQ(a, b)`**: returns `decide (InSameClass v a b)`, keeping `Rep` on `v` and all `rootOf`. -/
theorem sameQ_spec (c : FieldCtx) (p : Program) (hv : Valid c)
    (hlk : lookupFun p (c.fn "SameQ") = .ok (sameQDef c))
    (hlkF : lookupFun p (c.fn "Find") = .ok (findDef c))
    {m : Mem} {o a b : Path} {v : List (List Path)}
    (hown : OwnerAt c o) (hr : Rep c m o v)
    (ha : a ∈ members v) (hb : b ∈ members v) (d : Nat) :
    ∃ m', callAt p (d + 1) m (c.fn "SameQ") (argsV c o ++ [.ptr a, .ptr b]) =
        .ok (m', some (.bool (decide (InSameClass v a b)))) ∧
      Rep c m' o v ∧ (∀ x ∈ members v, rootOf c m' x = rootOf c m x) := by
  have hfr := frame_fnP_noglob (c := c) (m := m) (o := o) (op := "SameQ")
    (ps := [("a", c.eT), ("b", c.eT)]) (r := some (.scalar .bool))
    (ls := [ptrL "_ra" c.elem, ptrL "_rb" c.elem])
    (body := [ callTo "_ra" (c.fn "Find") (c.args ++ [rv "a"])
             , callTo "_rb" (c.fn "Find") (c.args ++ [rv "b"])
             , ret (eq (rv "_ra") (rv "_rb")) ])
    (by intro hg; cases hc : c.glob with | none => exact absurd hc hg | some g => simp only [FieldCtx.args, hc]; rfl)
    (by simp [ptrL, nul]) (vs := [.ptr a, .ptr b]) rfl
  generalize hloc : frameNoGlob c o [("a", c.eT), ("b", c.eT)] [.ptr a, .ptr b]
    [ptrL "_ra" c.elem, ptrL "_rb" c.elem] = loc at hfr
  have hpar : c.glob = none → loc.get? "parent" = some (.ptr o) := fun hc => by
    rw [← hloc]; simp only [frameNoGlob, hc]; rfl
  have haL : loc.get? "a" = some (.ptr a) := by
    rw [← hloc]; cases hc : c.glob <;> (simp only [frameNoGlob, hc]; rfl)
  have hbL : loc.get? "b" = some (.ptr b) := by
    rw [← hloc]; cases hc : c.glob <;> (simp only [frameNoGlob, hc]; rfl)
  have hra0 : (loc.get? "_ra").isSome := by
    rw [← hloc]; cases hc : c.glob <;> (simp only [frameNoGlob, hc]; rfl)
  have hrb0 : (loc.get? "_rb").isSome := by
    rw [← hloc]; cases hc : c.glob <;> (simp only [frameNoGlob, hc]; rfl)
  obtain ⟨m1, hc1, hr1, hrt1, -⟩ := find_spec c p hv hlkF hown hr ha d
  obtain ⟨m2, hc2, hr2, hrt2, -⟩ := find_spec c p hv hlkF hown hr1 hb d
  let l1 := loc.set "_ra" (.ptr (rootOf c m a))
  have h1p : c.glob = none → l1.get? "parent" = some (.ptr o) := fun hc => by
    simp only [l1]; rw [Env.get?_set_ne _ (by decide)]; exact hpar hc
  have h1b : l1.get? "b" = some (.ptr b) := by simp only [l1]; rw [Env.get?_set_ne _ (by decide)]; exact hbL
  have h1ra : l1.get? "_ra" = some (.ptr (rootOf c m a)) := gss hra0
  have h1rb0 : (l1.get? "_rb").isSome := get?_set_isSome hrb0
  let l2 := l1.set "_rb" (.ptr (rootOf c m1 b))
  have h2ra : l2.get? "_ra" = some (.ptr (rootOf c m a)) := by simp only [l2]; rw [Env.get?_set_ne _ (by decide)]; exact h1ra
  have h2rb : l2.get? "_rb" = some (.ptr (rootOf c m b)) := by rw [← hrt1 b hb]; exact gss h1rb0
  have hdec : decide (rootOf c m a = rootOf c m b) = decide (InSameClass v a b) := by
    by_cases h : InSameClass v a b
    · have h1 := (root_iff hr ha hb).mpr h; simp [h, h1]
    · have h1 : rootOf c m a ≠ rootOf c m b := fun e => h ((root_iff hr ha hb).mp e)
      simp [h, h1]
  obtain ⟨m', _, hcall, rfl, hR', hRt'⟩ :=
    callAt_some (P := fun m' val => val = .bool (decide (InSameClass v a b)) ∧ Rep c m' o v ∧
      ∀ x ∈ members v, rootOf c m' x = rootOf c m x) hlk hfr rfl (by
      refine ex_call_to (d := d) hra0 (c_args_one hpar haL) hc1 ?_
      refine ex_call_to (d := d) h1rb0 (c_args_one h1p h1b) hc2 ?_
      refine ex_ret (x_ret_some (by rw [ev_eq_ptr h2ra h2rb, hdec])) ?_
      exact ⟨.bool (decide (InSameClass v a b)), rfl, rfl, hr2, fun x hx => (hrt2 x hx).trans (hrt1 x hx)⟩)
  exact ⟨m', hcall, hR', hRt'⟩

/-- **`ClassN(row)`**: returns the size `C.length` of `q`'s class `C ∈ v`, keeping `Rep` and `rootOf`. -/
theorem classN_spec (c : FieldCtx) (p : Program) (hv : Valid c)
    (hlk : lookupFun p (c.fn "ClassN") = .ok (classNDef c))
    (hlkF : lookupFun p (c.fn "Find") = .ok (findDef c))
    {m : Mem} {o q : Path} {v : List (List Path)} {C : List Path}
    (hown : OwnerAt c o) (hr : Rep c m o v) (hC : C ∈ v) (hqC : q ∈ C) (d : Nat) :
    ∃ m', callAt p (d + 1) m (c.fn "ClassN") (argsV c o ++ [.ptr q]) =
        .ok (m', some (.u32 (UInt32.ofNat C.length))) ∧
      Rep c m' o v ∧ (∀ x ∈ members v, rootOf c m' x = rootOf c m x) := by
  have hq : q ∈ members v := List.mem_flatten.mpr ⟨C, hC, hqC⟩
  have hfr := frame_fnP_noglob (c := c) (m := m) (o := o) (op := "ClassN")
    (ps := [("row", c.eT)]) (r := some (.scalar .u32)) (ls := [ptrL "_r" c.elem])
    (body := [ callTo "_r" (c.fn "Find") (c.args ++ [rv "row"])
             , ret (rf "_r" (szF c)) ])
    (by intro hg; cases hc : c.glob with | none => exact absurd hc hg | some g => simp only [FieldCtx.args, hc]; rfl)
    (by simp [ptrL, nul]) (vs := [.ptr q]) rfl
  generalize hloc : frameNoGlob c o [("row", c.eT)] [.ptr q] [ptrL "_r" c.elem] = loc at hfr
  have hpar : c.glob = none → loc.get? "parent" = some (.ptr o) := fun hc => by
    rw [← hloc]; simp only [frameNoGlob, hc]; rfl
  have hrow : loc.get? "row" = some (.ptr q) := by
    rw [← hloc]; cases hc : c.glob <;> (simp only [frameNoGlob, hc]; rfl)
  have hr0 : (loc.get? "_r").isSome := by
    rw [← hloc]; cases hc : c.glob <;> (simp only [frameNoGlob, hc]; rfl)
  obtain ⟨m1, hc1, hr1, hrt1, -⟩ := find_spec c p hv hlkF hown hr hq d
  have ⟨st1, hf1, he1, _⟩ := hr1
  obtain ⟨r, hrC, hupR, huniq, hszR, -⟩ := hf1.classRoot C hC
  have hrm : r ∈ members v := List.mem_flatten.mpr ⟨C, hC, hrC⟩
  have hrt_eq : rootOf c m q = r := by
    rw [← hrt1 q hq]; exact rootOf_eq_class_root hf1 he1 hC hrC hupR huniq hqC
  let l1 := loc.set "_r" (.ptr (rootOf c m q))
  have h1r : l1.get? "_r" = some (.ptr r) := by rw [← hrt_eq]; exact gss hr0
  have hsz_rd : rdP m1 r (szF c) = some (.u32 (UInt32.ofNat C.length)) := by
    rw [← hszR]; exact (he1.rowRd r hrm).2.2.1
  obtain ⟨m', _, hcall, rfl, hR', hRt'⟩ :=
    callAt_some (P := fun m' val => val = .u32 (UInt32.ofNat C.length) ∧ Rep c m' o v ∧
      ∀ x ∈ members v, rootOf c m' x = rootOf c m x) hlk hfr rfl (by
      refine ex_call_to (d := d) hr0 (c_args_one hpar hrow) hc1 ?_
      exact ex_ret (x_ret_some (ev_pq h1r hsz_rd)) ⟨.u32 (UInt32.ofNat C.length), rfl, rfl, hr1, hrt1⟩)
  exact ⟨m', hcall, hR', hRt'⟩

end Amcc.Gen.Ufind
