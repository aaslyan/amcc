import Amcc.CSubset.Sanity

/-!
# Byte spans: what they read, and that they write nothing

Card `csubset-bytespan`, §3 item 5. A span value `.span P o n` holds the
path `P` of a `u8` array, not its bytes, so:

* the four span forms, unfolded (`evalExpr_spanOf_ok` …), and the span
  operations, characterised (`spanOfLoc_ok`, `spanOfLoc_inv`,
  `spanAtV_ok`, `spanAtV_inv`, `spanSubV_ok`, `spanLenV_span`, and the
  out-of-bounds cases, which are `Err.span`);
* **reads only the array's path**: a span read, and making a span, give the
  same answer in any store that reads the same at `P` (`spanAtV_frame`,
  `spanOfLoc_frame`); a write at a path not overlapping `P` is not seen
  (`spanAtV_writePath_disjoint`);
* **reads memory when read**: a write of byte `j` of the array is seen by a
  span made before it (`spanAtV_write_elem`), and the other bytes read as
  before (`spanAtV_write_elem_ne`);
* **writes nothing**: expressions return a value, not a store; a span
  assigned to a local changes no memory (`assign_local_toMem`). No statement
  writes through a span: `Stmt.assign`'s target is an `LVal`, which has no
  span form, so every existing frame lemma stands as it is.
-/

namespace CSubset

/-! ## The forms, unfolded -/

theorem evalExpr_spanOf_ok {σ : Store} {l : LVal} {eo en : Expr} {P : Path} {o n : UInt32}
    (hl : resolve σ l = .ok (.glb P)) (ho : evalExpr σ eo = .ok (.u32 o))
    (hn : evalExpr σ en = .ok (.u32 n)) :
    evalExpr σ (.spanOf l eo en) = spanOfLoc σ (.glb P) (.u32 o) (.u32 n) := by
  simp only [evalExpr, hl, ho, hn, bind, Except.bind]

theorem evalExpr_spanLen_ok {σ : Store} {e : Expr} {v : Value} (he : evalExpr σ e = .ok v) :
    evalExpr σ (.spanLen e) = spanLenV v := by
  simp only [evalExpr, he, bind, Except.bind]

theorem evalExpr_spanAt_ok {σ : Store} {e ei : Expr} {v : Value} {i : UInt32}
    (he : evalExpr σ e = .ok v) (hi : evalExpr σ ei = .ok (.u32 i)) :
    evalExpr σ (.spanAt e ei) = spanAtV σ v (.u32 i) := by
  simp only [evalExpr, he, hi, bind, Except.bind]

theorem evalExpr_spanSub_ok {σ : Store} {e eo en : Expr} {v : Value} {o n : UInt32}
    (he : evalExpr σ e = .ok v) (ho : evalExpr σ eo = .ok (.u32 o))
    (hn : evalExpr σ en = .ok (.u32 n)) :
    evalExpr σ (.spanSub e eo en) = spanSubV v (.u32 o) (.u32 n) := by
  simp only [evalExpr, he, ho, hn, bind, Except.bind]

/-! ## The operations, characterised -/

theorem Store.rootVal_isSome_of_readPath {σ : Store} {P : Path} {v : Value}
    (h : σ.readPath P = some v) : (σ.rootVal P.root).isSome := by
  unfold Store.readPath at h
  cases hr : σ.rootVal P.root with
  | none => rw [hr] at h; cases h
  | some _ => rfl

theorem spanOfLoc_ok {σ : Store} {P : Path} {vs : List Value} {o n : UInt32}
    (hP : σ.readPath P = some (.arr vs)) (hb : o.toNat + n.toNat ≤ vs.length) :
    spanOfLoc σ (.glb P) (.u32 o) (.u32 n) = .ok (.span P o.toNat n.toNat) := by
  simp only [spanOfLoc, hP, if_pos hb]

theorem spanOfLoc_oob {σ : Store} {P : Path} {vs : List Value} {o n : UInt32}
    (hP : σ.readPath P = some (.arr vs)) (hb : vs.length < o.toNat + n.toNat) :
    spanOfLoc σ (.glb P) (.u32 o) (.u32 n) = .error .span := by
  simp only [spanOfLoc, hP, if_neg (Nat.not_le.mpr hb)]

/-- A span is made only from a `u32` offset and length within an array. -/
theorem spanOfLoc_inv {σ : Store} {l : Loc} {x y v : Value} (h : spanOfLoc σ l x y = .ok v) :
    ∃ P o n vs, l = .glb P ∧ x = .u32 o ∧ y = .u32 n ∧ σ.readPath P = some (.arr vs)
      ∧ o.toNat + n.toNat ≤ vs.length ∧ v = .span P o.toNat n.toNat := by
  match l, x, y, h with
  | .glb P, .u32 o, .u32 n, h =>
    simp only [spanOfLoc] at h
    split at h
    · rename_i vs hP
      split at h
      · cases h; exact ⟨P, o, n, vs, rfl, rfl, rfl, hP, by assumption, rfl⟩
      · cases h
    · cases h

theorem spanLenV_span (P : Path) (o n : Nat) :
    spanLenV (.span P o n) = .ok (.u32 (UInt32.ofNat n)) := rfl

theorem spanAtV_ok {σ : Store} {P : Path} {vs : List Value} {o n : Nat} {i : UInt32} {b : UInt8}
    (hP : σ.readPath P = some (.arr vs)) (hi : i.toNat < n)
    (hb : vs[o + i.toNat]? = some (.u8 b)) :
    spanAtV σ (.span P o n) (.u32 i) = .ok (.u8 b) := by
  obtain ⟨rv, hrv⟩ := Option.isSome_iff_exists.mp (Store.rootVal_isSome_of_readPath hP)
  simp only [spanAtV, if_pos hi, hrv, hP, hb]

theorem spanAtV_oob {σ : Store} {P : Path} {o n : Nat} {i : UInt32} (hi : n ≤ i.toNat) :
    spanAtV σ (.span P o n) (.u32 i) = .error .span := by
  simp only [spanAtV, if_neg (Nat.not_lt.mpr hi)]

/-- A span read succeeds only in bounds, on a `u8` of the array as it is. -/
theorem spanAtV_inv {σ : Store} {v x w : Value} (h : spanAtV σ v x = .ok w) :
    ∃ P o n i vs b, v = .span P o n ∧ x = .u32 i ∧ i.toNat < n
      ∧ σ.readPath P = some (.arr vs) ∧ vs[o + i.toNat]? = some (.u8 b) ∧ w = .u8 b := by
  match v, x, h with
  | .span P o n, .u32 i, h =>
    simp only [spanAtV] at h
    split at h
    · rename_i hi
      split at h
      · cases h
      · split at h
        · rename_i vs hP
          split at h
          · rename_i b hb
            cases h
            exact ⟨P, o, n, i, vs, b, rfl, rfl, hi, hP, hb, rfl⟩
          · cases h
          · cases h
        · cases h
    · cases h

theorem spanSubV_ok {P : Path} {o n : Nat} {a b : UInt32} (hb : a.toNat + b.toNat ≤ n) :
    spanSubV (.span P o n) (.u32 a) (.u32 b) = .ok (.span P (o + a.toNat) b.toNat) := by
  simp only [spanSubV, if_pos hb]

theorem spanSubV_oob {P : Path} {o n : Nat} {a b : UInt32} (hb : n < a.toNat + b.toNat) :
    spanSubV (.span P o n) (.u32 a) (.u32 b) = .error .span := by
  simp only [spanSubV, if_neg (Nat.not_le.mpr hb)]

theorem spanSubV_inv {v x y w : Value} (h : spanSubV v x y = .ok w) :
    ∃ P o n a b, v = .span P o n ∧ x = .u32 a ∧ y = .u32 b ∧ a.toNat + b.toNat ≤ n
      ∧ w = .span P (o + a.toNat) b.toNat := by
  match v, x, y, h with
  | .span P o n, .u32 a, .u32 b, h =>
    simp only [spanSubV] at h
    split at h
    · cases h; exact ⟨P, o, n, a, b, rfl, rfl, rfl, by assumption, rfl⟩
    · cases h

/-- **A span stays inside its array**: made by `spanOf` and narrowed by
`spanSub`, its end is within the array's length. -/
def SpanIn (σ : Store) : Value → Prop
  | .span P o n => ∃ vs, σ.readPath P = some (.arr vs) ∧ o + n ≤ vs.length
  | _ => False

theorem spanIn_of_spanOfLoc {σ : Store} {l : Loc} {x y v : Value}
    (h : spanOfLoc σ l x y = .ok v) : SpanIn σ v := by
  obtain ⟨P, o, n, vs, -, -, -, hP, hb, rfl⟩ := spanOfLoc_inv h
  exact ⟨vs, hP, hb⟩

theorem spanIn_of_spanSubV {σ : Store} {v x y w : Value} (hv : SpanIn σ v)
    (h : spanSubV v x y = .ok w) : SpanIn σ w := by
  obtain ⟨P, o, n, a, b, rfl, -, -, hb, rfl⟩ := spanSubV_inv h
  obtain ⟨vs, hP, hn⟩ := hv
  exact ⟨vs, hP, by omega⟩

/-- In bounds of a span inside its array, `spanAt` reads byte `o + i`. -/
theorem spanAtV_of_spanIn {σ : Store} {P : Path} {o n : Nat} {i : UInt32} {vs : List Value}
    {b : UInt8} (hP : σ.readPath P = some (.arr vs)) (hi : i.toNat < n)
    (hb : vs[o + i.toNat]? = some (.u8 b)) :
    spanAtV σ (.span P o n) (.u32 i) = .ok (.u8 b) := spanAtV_ok hP hi hb

/-! ## Frame: a span reads only its array's path -/

/-- **A span read depends on the array's path only.** -/
theorem spanAtV_frame {σ σ' : Store} {P : Path} {o n : Nat} {x w : Value}
    (hP : σ'.readPath P = σ.readPath P) (h : spanAtV σ (.span P o n) x = .ok w) :
    spanAtV σ' (.span P o n) x = .ok w := by
  obtain ⟨P', o', n', i, vs, b, he, rfl, hi, hr, hb, rfl⟩ := spanAtV_inv h
  cases he
  exact spanAtV_ok (hP.trans hr) hi hb

/-- **Making a span depends on the array's path only.** -/
theorem spanOfLoc_frame {σ σ' : Store} {P : Path} {x y v : Value}
    (hP : σ'.readPath P = σ.readPath P) (h : spanOfLoc σ (.glb P) x y = .ok v) :
    spanOfLoc σ' (.glb P) x y = .ok v := by
  obtain ⟨P', o, n, vs, he, rfl, rfl, hr, hb, rfl⟩ := spanOfLoc_inv h
  cases he
  exact spanOfLoc_ok (hP.trans hr) hb

/-- `writePath` keeps every root live that was live. -/
theorem Store.rootVal_isSome_writePath {σ σ' : Store} {q : Path} {w : Value}
    (h : σ.writePath q w = some σ') (r : Root) :
    (σ'.rootVal r).isSome = (σ.rootVal r).isSome := by
  simp only [Store.writePath] at h
  cases hr : σ.rootVal q.root with
  | none => rw [hr] at h; cases h
  | some rv =>
    rw [hr] at h
    simp only at h
    cases hs : rv.setPath q.steps w with
    | none => rw [hs] at h; cases h
    | some rv' =>
      rw [hs] at h
      cases h
      by_cases e : r = q.root
      · subst e; rw [Store.rootVal_setRoot_self, hr]; rfl
      · rw [Store.rootVal_setRoot_ne _ e]

/-- Two stores that agree at `P`, and on whether its root is live, give the
same answer to every span read over `P`, errors included. -/
theorem spanAtV_congr {σ σ' : Store} {P : Path} {o n : Nat} (x : Value)
    (hr : (σ'.rootVal P.root).isSome = (σ.rootVal P.root).isSome)
    (hP : σ'.readPath P = σ.readPath P) :
    spanAtV σ' (.span P o n) x = spanAtV σ (.span P o n) x := by
  cases x with
  | u32 i =>
    simp only [spanAtV, hP]
    cases h1 : σ.rootVal P.root <;> cases h2 : σ'.rootVal P.root <;>
      simp_all
  | _ => rfl

/-- **A write elsewhere is not seen**: a write at a path not overlapping the
span's array leaves every span read over it as it was. -/
theorem spanAtV_writePath_disjoint {σ σ' : Store} {q P : Path} {w : Value} {o n : Nat}
    (hw : σ.writePath q w = some σ') (hd : q.overlaps P = false) (x : Value) :
    spanAtV σ' (.span P o n) x = spanAtV σ (.span P o n) x :=
  spanAtV_congr x (Store.rootVal_isSome_writePath hw _)
    (Store.readPath_writePath_disjoint hw hd)

/-! ## A span reads memory when it is read -/

theorem Value.getPath_setPath_snoc {s : PathStep} {w : Value} :
    ∀ {ss : List PathStep} {v v' u : Value}, v.setPath (ss ++ [s]) w = some v' →
      v.getPath ss = some u → ∃ u', u.setStep s w = some u' ∧ v'.getPath ss = some u'
  | [], v, v', u, h, hu => by
    simp only [Value.getPath, Option.some.injEq] at hu
    subst hu
    simp only [List.nil_append, Value.setPath] at h
    cases hg : v.getStep s with
    | none => rw [hg] at h; cases h
    | some x => rw [hg] at h; exact ⟨v', h, rfl⟩
  | t :: ss, v, v', u, h, hu => by
    simp only [List.cons_append, Value.setPath] at h
    simp only [Value.getPath] at hu
    cases hg : v.getStep t with
    | none => rw [hg] at hu; cases hu
    | some x =>
      rw [hg] at h hu
      simp only at h hu
      cases hx : x.setPath (ss ++ [s]) w with
      | none => rw [hx] at h; cases h
      | some x' =>
        rw [hx] at h
        obtain ⟨u', hu', hx'⟩ := Value.getPath_setPath_snoc hx hu
        refine ⟨u', hu', ?_⟩
        simp only [Value.getPath, Value.getStep_setStep h, hx']

/-- A write one step below `P` is a `setStep` of what `P` holds. -/
theorem Store.readPath_writePath_snoc {σ σ' : Store} {P : Path} {s : PathStep} {w u : Value}
    (hP : σ.readPath P = some u) (hw : σ.writePath ⟨P.root, P.steps ++ [s]⟩ w = some σ') :
    ∃ u', u.setStep s w = some u' ∧ σ'.readPath P = some u' := by
  unfold Store.readPath at hP
  simp only [Store.writePath] at hw
  cases hr : σ.rootVal P.root with
  | none => rw [hr] at hP; cases hP
  | some rv =>
    rw [hr] at hP hw
    simp only at hP hw
    cases hs : rv.setPath (P.steps ++ [s]) w with
    | none => rw [hs] at hw; cases hw
    | some rv' =>
      rw [hs] at hw
      cases hw
      obtain ⟨u', hu', hg⟩ := Value.getPath_setPath_snoc hs hP
      refine ⟨u', hu', ?_⟩
      unfold Store.readPath
      rw [Store.rootVal_setRoot_self, hr]
      exact hg

/-- **A write of byte `j` is seen**: a span over the array, made before the
write, reads the new byte at `o + i = j`. -/
theorem spanAtV_write_elem {σ σ' : Store} {P : Path} {vs : List Value} {j : Nat} {b : UInt8}
    {o n : Nat} {i : UInt32} (hP : σ.readPath P = some (.arr vs))
    (hw : σ.writePath ⟨P.root, P.steps ++ [.idx j]⟩ (.u8 b) = some σ')
    (hi : i.toNat < n) (hj : o + i.toNat = j) :
    spanAtV σ' (.span P o n) (.u32 i) = .ok (.u8 b) := by
  obtain ⟨u', hu', hr⟩ := Store.readPath_writePath_snoc hP hw
  simp only [Value.setStep] at hu'
  split at hu'
  · rename_i hlt
    cases hu'
    exact spanAtV_ok hr hi (by rw [hj]; simp [hlt])
  · cases hu'

/-- And the other bytes read as before. -/
theorem spanAtV_write_elem_ne {σ σ' : Store} {P : Path} {vs : List Value} {j : Nat} {b : UInt8}
    {o n : Nat} (hP : σ.readPath P = some (.arr vs))
    (hw : σ.writePath ⟨P.root, P.steps ++ [.idx j]⟩ (.u8 b) = some σ') (i : UInt32)
    (hj : o + i.toNat ≠ j) :
    spanAtV σ' (.span P o n) (.u32 i) = spanAtV σ (.span P o n) (.u32 i) := by
  obtain ⟨u', hu', hr⟩ := Store.readPath_writePath_snoc hP hw
  simp only [Value.setStep] at hu'
  split at hu'
  · cases hu'
    have hroot : (σ'.rootVal P.root).isSome = (σ.rootVal P.root).isSome :=
      Store.rootVal_isSome_writePath hw _
    simp only [spanAtV, hr, hP]
    cases h1 : σ.rootVal P.root <;> cases h2 : σ'.rootVal P.root <;>
      simp_all [List.getElem?_set_ne (Ne.symm hj)]
  · cases hu'

/-! ## A span writes nothing -/

/-- Assigning a local, a span among them, changes no memory: only the frame. -/
theorem assign_local_toMem {p : Program} {callee} {x : Ident} {e : Expr}
    {σ σ' : Store} {out : Outcome}
    (h : execAt p callee (.assign (.var x) e) σ = .ok (σ', out)) :
    σ'.toMem = σ.toMem := by
  simp only [execAt] at h
  obtain ⟨loc, hres, h⟩ := bindOk h
  obtain ⟨v, _, h⟩ := bindOk h
  obtain ⟨σ'', hw, h⟩ := bindOk h
  cases h
  cases Sanity.resolve_var_inv hres
  simp only [writeLoc] at hw
  split at hw
  · cases hw; rfl
  · exact Except.noConfusion hw

end CSubset
