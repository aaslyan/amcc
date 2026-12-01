import Amcc.Gen.Basic
import Amcc.Logic.Path
import Amcc.Logic.Ex
import Amcc.Logic.Fresh

/-!
# Clearing a row field by field, from AMCC's semantics

`zeroAt structs l t` (`Amcc/Gen/Basic.lean`) is the statement list a
generated function uses to set an object to the zero of its type: a
scalar to `0`, a pointer to `NULL`, a struct field by field, an array left
alone. `Tpool`'s `AllocMaybe` runs it on a row taken off the free list.

This module proves what the list does, for any struct table:
* `zw structs n t`: the writes it performs, each a path below the object
  (fields and, inside an inline array, indices), the expression written and
  its value; `zeroAtF_chain` says the list is exactly those assignments, at
  the object reached by a chain of steps from a pointer local (`lvChain`);
* `ex_writes`: a list of such assignments, at pairwise disjoint paths that
  are all readable, runs, leaves each path holding its value, and writes
  nothing else (`PWrites`).

The paths must be disjoint — no write's path a prefix of another's — which
holds when every struct's field names are distinct (`Tpool.ZOk`, decidable,
so a schema checks it by `decide`).
-/

namespace Amcc.Gen

open CSubset Amcc.Logic Amcc.Exec

/-! ## Paths below an object, and the lvalues that reach them -/

/-- The object reached from `P` by the steps `fs`. -/
def pathApp (P : Path) (fs : List PathStep) : Path := ⟨P.root, P.steps ++ fs⟩

/-- One step as an lvalue: a field, or a constant subscript. -/
def stepLV (l : LVal) : PathStep → LVal
  | .fld f => .fld l f
  | .idx i => .idx l (.lit i)

/-- `x->s₁s₂…`: the lvalue reaching the steps `fs` from the pointer local `x`. -/
def lvChain (x : Ident) (fs : List PathStep) : LVal := fs.foldl stepLV (.deref x)

theorem lvChain_snoc (x : Ident) (fs : List PathStep) (s : PathStep) :
    lvChain x (fs ++ [s]) = stepLV (lvChain x fs) s := by
  simp [lvChain, List.foldl_append]

theorem pathApp_nil (P : Path) : pathApp P [] = P := by cases P; simp [pathApp]

theorem getPath_append : ∀ (v : Value) (s t : List PathStep),
    v.getPath (s ++ t) = (v.getPath s).bind (fun u => u.getPath t)
  | v, [], t => by simp [Value.getPath]
  | v, a :: s, t => by
    simp only [List.cons_append, Value.getPath]
    cases v.getStep a with
    | none => rfl
    | some u => exact getPath_append u s t

/-- A path below a readable one is readable only if the path itself is: the
prefix of a readable path is readable. -/
theorem readMem_prefix {m : Mem} {r : Root} {s t : List PathStep}
    (h : (readMem m ⟨r, s ++ t⟩).isSome) : (readMem m ⟨r, s⟩).isSome := by
  have hro : r.isRo = false := readMem_isSome_not_isRo h
  simp only [readMem, hro, Bool.false_eq_true, ↓reduceIte, Store.readPath] at h ⊢
  cases hv : (m.toStore []).rootVal r with
  | none => simp [hv] at h
  | some v =>
    simp only [hv] at h ⊢
    rw [getPath_append] at h
    cases hs : v.getPath s with
    | none => simp [hs] at h
    | some _ => rfl

/-- A chain of steps from any lvalue. -/
def chainFrom (l : LVal) (fs : List PathStep) : LVal := fs.foldl stepLV l

theorem lvChain_eq (x : Ident) (fs : List PathStep) : lvChain x fs = chainFrom (.deref x) fs := rfl

/-- One step from an object: readable below it means the step resolves. -/
theorem resolve_step {m : Mem} {loc : Env} {l : LVal} {Q : Path} {s : PathStep}
    (hl : resolve (m.toStore loc) l = .ok (.glb Q)) (hq : (readMem m ⟨Q.root, Q.steps ++ [s]⟩).isSome) :
    resolve (m.toStore loc) (stepLV l s) = .ok (.glb ⟨Q.root, Q.steps ++ [s]⟩) := by
  have hro : Q.root.isRo = false := readMem_isSome_not_isRo (p := ⟨Q.root, Q.steps ++ [s]⟩) hq
  cases s with
  | fld f =>
    simp only [stepLV, resolve, hl, bind, Except.bind]
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hq
    rw [readPath_of_readMem hw]
  | idx i =>
    have harr : ∃ vs, readMem m Q = some (.arr vs) ∧ i < vs.length := by
      simp only [readMem, hro, Bool.false_eq_true, ↓reduceIte, Store.readPath] at hq ⊢
      cases hv : (m.toStore []).rootVal Q.root with
      | none => simp [hv] at hq
      | some v =>
        simp only [hv] at hq ⊢
        rw [getPath_append] at hq
        cases hu : v.getPath Q.steps with
        | none => simp [hu] at hq
        | some u =>
          simp only [hu, Option.bind_some] at hq
          cases u with
          | arr vs =>
            simp only [Value.getPath, Value.getStep] at hq
            cases hvi : vs[i]? with
            | none => simp [hvi] at hq
            | some _ => exact ⟨vs, rfl, (List.getElem?_eq_some_iff.mp hvi).1⟩
          | _ => simp [Value.getPath, Value.getStep] at hq
    obtain ⟨vs, hvs, hi⟩ := harr
    simp only [stepLV, resolve, evalIndex, hl, bind, Except.bind]
    rw [readMem_toStore m loc Q hro, hvs]
    simp [hi]

theorem resolve_chainFrom {m : Mem} {loc : Env} : ∀ (fs : List PathStep) (l : LVal) (Q : Path),
    resolve (m.toStore loc) l = .ok (.glb Q) → (readMem m (pathApp Q fs)).isSome →
      resolve (m.toStore loc) (chainFrom l fs) = .ok (.glb (pathApp Q fs))
  | [], l, Q, hl, _ => by rw [pathApp_nil]; exact hl
  | s :: fs, l, Q, hl, h => by
    have hq : (readMem m ⟨Q.root, Q.steps ++ [s]⟩).isSome := by
      have : pathApp Q (s :: fs) = ⟨Q.root, (Q.steps ++ [s]) ++ fs⟩ := by simp [pathApp]
      rw [this] at h
      exact readMem_prefix h
    have e : pathApp Q (s :: fs) = pathApp ⟨Q.root, Q.steps ++ [s]⟩ fs := by simp [pathApp]
    rw [e] at h ⊢
    exact resolve_chainFrom fs (stepLV l s) _ (resolve_step hl hq) h

/-- **Resolving a chain of fields.** From a pointer local holding `P`, the
chain `x->fs` names the object `P.fs` when that object can be read. -/
theorem resolve_chain {m : Mem} {loc : Env} {x : Ident} {P : Path} (hx : loc.get? x = some (.ptr P))
    (fs : List PathStep) (h : (readMem m (pathApp P fs)).isSome) :
    resolve (m.toStore loc) (lvChain x fs) = .ok (.glb (pathApp P fs)) := by
  have h0 : (readMem m P).isSome := by
    have : pathApp P fs = ⟨P.root, P.steps ++ fs⟩ := rfl
    rw [this] at h
    have := readMem_prefix h
    cases P; exact this
  have hroot : ∃ v, (m.toStore loc).rootVal P.root = some v := by
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h0
    have hr := readPath_of_readMem (loc := loc) hu
    simp only [Store.readPath] at hr
    cases hv : (m.toStore loc).rootVal P.root with
    | none => simp [hv] at hr
    | some v => exact ⟨v, rfl⟩
  obtain ⟨v, hv⟩ := hroot
  have hd : resolve (m.toStore loc) (.deref x) = .ok (.glb P) := by
    simp only [resolve, Store.getLocal, Mem.toStore] at hv ⊢
    rw [hx]; simp only; rw [hv]
  rw [lvChain_eq]
  exact resolve_chainFrom fs _ P hd h

/-! ## A write at any path -/

/-- Write the object at path `P` (unchanged when it is not there). -/
def wrAt (m : Mem) (P : Path) (w : Value) : Mem :=
  match (m.toStore []).writePath P w with
  | some σ => σ.toMem
  | none => m

theorem wrP_eq_wrAt (m : Mem) (q : Path) (f : Ident) (w : Value) : wrP m q f w = wrAt m (fldPath q f) w := rfl

theorem readMem_wrAt_of {m : Mem} {P Q : Path} {w : Value} (h : P.overlaps Q = false) :
    readMem (wrAt m P w) Q = readMem m Q := by
  unfold wrAt
  cases hw : (m.toStore []).writePath P w with
  | none => rfl
  | some σ =>
    simp only
    have := Store.readPath_writePath_disjoint hw h
    simp only [readMem] at this ⊢
    split
    · rfl
    · rw [← this]
      simp only [Mem.toStore, Store.toMem]
      have hl := Store.writePath_loc hw
      simp only [Mem.toStore] at hl
      rcases σ with ⟨_, loc, _, _, _, _, _, _, _⟩
      simp only at hl
      subst hl
      rfl

theorem readMem_wrAt_self {m : Mem} {P : Path} (h : (readMem m P).isSome) (w : Value) :
    readMem (wrAt m P w) P = some w := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
  have hro : P.root.isRo = false := readMem_not_isRo hv
  obtain ⟨σ, hσ⟩ := Store.writePath_isSome (w := w) (readPath_of_readMem hv)
  unfold wrAt
  rw [hσ]
  simp only [readMem, hro, Bool.false_eq_true, ↓reduceIte]
  have := Store.readPath_writePath_self hσ
  rw [← this]
  have hl := Store.writePath_loc hσ
  simp only [Mem.toStore] at hl
  rcases σ with ⟨_, loc, _, _, _, _, _, _, _⟩
  simp only at hl
  subst hl
  rfl

theorem wrAt_next (m : Mem) (P : Path) (w : Value) : (wrAt m P w).next = m.next := by
  unfold wrAt
  cases hw : (m.toStore []).writePath P w with
  | none => rfl
  | some σ =>
    have := Store.writePath_next hw
    simp only [Mem.toStore] at this
    simpa [Store.toMem] using this

theorem wrAt_fresh {m : Mem} (h : m.Fresh) (P : Path) (w : Value) : (wrAt m P w).Fresh := by
  unfold wrAt
  cases hw : (m.toStore []).writePath P w with
  | none => exact h
  | some σ =>
    simp only [Store.writePath] at hw
    cases hr : (m.toStore []).rootVal P.root with
    | none => simp [hr] at hw
    | some rv =>
      simp only [hr] at hw
      cases hs : rv.setPath P.steps w with
      | none => simp [hs] at hw
      | some rv' =>
        simp only [hs, Option.some.injEq] at hw
        subst hw
        intro x hx
        cases hroot : P.root with
        | glob g => simp only [hroot, Store.setRoot, Store.toMem, Mem.toStore] at hx ⊢; exact h x hx
        | blk b =>
          simp only [hroot, Store.setRoot, Store.toMem, Mem.toStore] at hx ⊢
          by_cases e : x = b
          · subst e
            have := h x hx
            simp [Store.rootVal, Mem.toStore, hroot, this] at hr
          · rw [Heap.get?_set_ne _ e]; exact h x hx
        | ro g => simp only [hroot, Store.setRoot, Store.toMem, Mem.toStore] at hx ⊢; exact h x hx

theorem PWrites.wrAt {W : Path → Prop} {m m' : Mem} (h : PWrites W m m') {P : Path}
    (hq : W P) (w : Value) : PWrites W m (Amcc.Gen.wrAt m' P w) := by
  refine ⟨by rw [wrAt_next]; exact h.1, fun r hr hs => ?_⟩
  rw [readMem_wrAt_of (hr _ hq)]
  exact h.2 r hr hs

/-- An assignment to an lvalue naming a readable path writes that path. -/
theorem x_assign_path {p : Program} {c : Cl} {m : Mem} {loc : Env} {l : LVal} {e : Expr} {P : Path}
    {w : Value} (hl : resolve (m.toStore loc) l = .ok (.glb P)) (hr : (readMem m P).isSome)
    (he : evalExpr (m.toStore loc) e = .ok w) :
    execAt p c (.assign l e) (m.toStore loc) = .ok ((wrAt m P w).toStore loc, .normal) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hr
  have hro : P.root.isRo = false := readMem_not_isRo hv
  obtain ⟨σ, hσ⟩ := Store.writePath_isSome (σ := m.toStore []) (w := w) (readPath_of_readMem hv)
  have hw := writePath_toStore (loc := loc) hσ
  rw [execAt_assign', hl, he]
  simp only [bind, Except.bind, writeLoc, hro, Bool.false_eq_true, ↓reduceIte]
  rw [hw]
  simp only [wrAt, hσ]

/-! ## The writes `zeroAtF` performs -/

/-- The value `litOf t 0` evaluates to. -/
def zval : ScalarTy → Value
  | .u8 => .u8 (0 : Nat).toUInt8
  | .u32 => .u32 (0 : Nat).toUInt32
  | .u64 => .u64 (0 : Nat).toUInt64
  | .bool => .bool ((0 : Nat) != 0)

theorem ev_litOf_zero {σ : Store} (t : ScalarTy) : evalExpr σ (litOf t 0) = .ok (zval t) := by
  cases t <;> rfl

/-- The writes `zeroAtF structs n · t` performs: a path below the object, the
expression written, its value. -/
def zw (structs : List StructDef) : Nat → Ty → List (List PathStep × Expr × Value)
  | 0, _ => []
  | _ + 1, .scalar t => [([], litOf t 0, zval t)]
  | _ + 1, .ptr (.strct e) => [([], nul e, .null)]
  | _ + 1, .ptr t => [([], .null t, .null)]
  | n + 1, .strct s => match structs.find? (fun d => d.name == s) with
    | some d => d.fields.flatMap (fun (f, t) => (zw structs n t).map (fun (q, e, v) => (.fld f :: q, e, v)))
    | none => []
  | n + 1, .arr t k => (List.range k).flatMap (fun i => (zw structs n t).map (fun (q, e, v) => (.idx i :: q, e, v)))
  | _ + 1, .span => []

theorem zw_eval (structs : List StructDef) : ∀ n t, ∀ w ∈ zw structs n t, ∀ σ, evalExpr σ w.2.1 = .ok w.2.2
  | 0, _, w, hw, _ => by simp [zw] at hw
  | _ + 1, .scalar t, w, hw, σ => by simp [zw] at hw; subst hw; exact ev_litOf_zero t
  | _ + 1, .ptr (.strct e), w, hw, σ => by simp [zw] at hw; subst hw; rfl
  | _ + 1, .ptr (.scalar _), w, hw, σ => by simp [zw] at hw; subst hw; rfl
  | _ + 1, .ptr (.ptr _), w, hw, σ => by simp [zw] at hw; subst hw; rfl
  | _ + 1, .ptr (.arr _ _), w, hw, σ => by simp [zw] at hw; subst hw; rfl
  | _ + 1, .ptr .span, w, hw, σ => by simp [zw] at hw; subst hw; rfl
  | _ + 1, .span, w, hw, _ => by simp [zw] at hw
  | n + 1, .strct s, w, hw, σ => by
    simp only [zw] at hw
    split at hw
    · simp only [List.mem_flatMap, List.mem_map] at hw
      obtain ⟨⟨f, t⟩, -, ⟨q, e, v⟩, hq, rfl⟩ := hw
      exact zw_eval structs n t (q, e, v) hq σ
    · simp at hw
  | n + 1, .arr t k, w, hw, σ => by
    simp only [zw, List.mem_flatMap, List.mem_map] at hw
    obtain ⟨i, -, ⟨q, e, v⟩, hq, rfl⟩ := hw
    exact zw_eval structs n t (q, e, v) hq σ

/-- **What `zeroAtF` is**: one assignment per write, at the chain of steps. -/
theorem zeroAtF_chain (structs : List StructDef) (x : Ident) :
    ∀ n t (fs : List PathStep), zeroAtF structs n (lvChain x fs) t =
      (zw structs n t).map (fun w => set (lvChain x (fs ++ w.1)) w.2.1)
  | 0, _, _ => by simp [zeroAtF, zw]
  | _ + 1, .scalar t, fs => by simp [zeroAtF, zw]
  | _ + 1, .ptr (.strct e), fs => by simp [zeroAtF, zw]
  | _ + 1, .ptr (.scalar _), fs => by simp [zeroAtF, zw]
  | _ + 1, .ptr (.ptr _), fs => by simp [zeroAtF, zw]
  | _ + 1, .ptr (.arr _ _), fs => by simp [zeroAtF, zw]
  | _ + 1, .ptr .span, fs => by simp [zeroAtF, zw]
  | _ + 1, .span, fs => by simp [zeroAtF, zw]
  | n + 1, .strct s, fs => by
    simp only [zeroAtF, zw]
    cases hf : structs.find? (fun d => d.name == s) with
    | none => rfl
    | some d =>
      simp only
      rw [List.map_flatMap]
      congr 1
      funext ft
      obtain ⟨f, t⟩ := ft
      simp only
      rw [show LVal.fld (lvChain x fs) f = lvChain x (fs ++ [.fld f]) from (lvChain_snoc x fs (.fld f)).symm,
        zeroAtF_chain structs x n t (fs ++ [PathStep.fld f]), List.map_map]
      congr 1
      funext w
      simp [List.append_assoc]
  | n + 1, .arr t k, fs => by
    simp only [zeroAtF, zw]
    rw [List.map_flatMap]
    congr 1
    funext i
    rw [show LVal.idx (lvChain x fs) (.lit i) = lvChain x (fs ++ [.idx i]) from (lvChain_snoc x fs (.idx i)).symm,
      zeroAtF_chain structs x n t (fs ++ [PathStep.idx i]), List.map_map]
    congr 1
    funext w
    simp [List.append_assoc]

/-! ## Running disjoint writes -/

/-- Two paths neither of which extends the other. -/
def Disj (q r : List PathStep) : Prop := ¬ q <+: r ∧ ¬ r <+: q

instance (q r : List PathStep) : Decidable (Disj q r) := by unfold Disj; exact inferInstance

theorem Disj.symm {q r : List PathStep} (h : Disj q r) : Disj r q := ⟨h.2, h.1⟩

theorem isPrefixOf_append_same {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (s a b : List α), (s ++ a).isPrefixOf (s ++ b) = a.isPrefixOf b
  | [], a, b => rfl
  | x :: s, a, b => by simp [List.isPrefixOf, isPrefixOf_append_same s a b]

theorem overlaps_pathApp {P : Path} {fs q r : List PathStep} (h : Disj q r) :
    (pathApp P (fs ++ q)).overlaps (pathApp P (fs ++ r)) = false := by
  simp only [Path.overlaps, pathApp, ← List.append_assoc]
  rw [isPrefixOf_append_same, isPrefixOf_append_same]
  have h1 : q.isPrefixOf r = false := by
    cases e : q.isPrefixOf r
    · rfl
    · exact absurd (List.isPrefixOf_iff_prefix.mp e) h.1
  have h2 : r.isPrefixOf q = false := by
    cases e : r.isPrefixOf q
    · rfl
    · exact absurd (List.isPrefixOf_iff_prefix.mp e) h.2
  simp [h1, h2]

/-- **A list of disjoint writes.** Assignments at the chains `x->fs.q` of the
writes `ws` (pairwise disjoint, all readable, constant expressions) run; after
them each path holds its value, and only those paths were written. -/
theorem ex_writes {prog : Program} {c : Cl} {Q : CSubset.Store → Outcome → Prop} {as : List Stmt}
    {loc : Env} {x : Ident} {P : Path} (hx : loc.get? x = some (.ptr P)) (fs : List PathStep) :
    ∀ (ws : List (List PathStep × Expr × Value)) (m : Mem),
      ws.Pairwise (fun a b => Disj a.1 b.1) →
      (∀ w ∈ ws, (readMem m (pathApp P (fs ++ w.1))).isSome) →
      (∀ w ∈ ws, ∀ σ, evalExpr σ w.2.1 = .ok w.2.2) →
      (∀ m', (∀ w ∈ ws, readMem m' (pathApp P (fs ++ w.1)) = some w.2.2) →
        PWrites (fun r => ∃ w ∈ ws, r = pathApp P (fs ++ w.1)) m m' → (m.Fresh → m'.Fresh) → m'.next = m.next →
        Ex prog c as (m'.toStore loc) Q) →
      Ex prog c (ws.map (fun w => set (lvChain x (fs ++ w.1)) w.2.1) ++ as) (m.toStore loc) Q
  | [], m, _, _, _, k => by
    simpa using k m (by simp) (PWrites.refl _ m) id rfl
  | w :: ws, m, hd, hr, he, k => by
    rw [List.pairwise_cons] at hd
    have hrw := hr w (by simp)
    have h1 := x_assign_path (p := prog) (c := c) (l := lvChain x (fs ++ w.1)) (e := w.2.1)
      (resolve_chain hx _ hrw) hrw (he w (by simp) _)
    refine ex_cons h1 ?_
    refine ex_writes hx fs ws (wrAt m (pathApp P (fs ++ w.1)) w.2.2) hd.2 (fun w' hw' => ?_)
      (fun w' hw' => he w' (by simp [hw'])) (fun m' hv hpw hfr hnx => k m' (fun w'' hw'' => ?_) ?_
        (fun h => hfr (wrAt_fresh h _ _)) (by rw [hnx, wrAt_next]))
    · rw [readMem_wrAt_of (overlaps_pathApp (hd.1 w' hw'))]; exact hr w' (by simp [hw'])
    · rcases List.mem_cons.mp hw'' with rfl | hw''
      · have hself := readMem_wrAt_self hrw w''.2.2 (m := m)
        rw [hpw.2 _ (fun r ⟨w', hw', e⟩ => e ▸ overlaps_pathApp (hd.1 w' hw').symm) (by rw [hself]; rfl), hself]
      · exact hv w'' hw''
    · have h0 : PWrites (fun r => ∃ w' ∈ w :: ws, r = pathApp P (fs ++ w'.1)) m
          (wrAt m (pathApp P (fs ++ w.1)) w.2.2) :=
        Amcc.Gen.PWrites.wrAt (PWrites.refl _ m) ⟨w, by simp, rfl⟩ _
      exact h0.trans (hpw.mono (fun r ⟨w', hw', e⟩ => ⟨w', by simp [hw'], e⟩))

/-! ## Preserving inline byte-array lengths across clearing writes -/

private theorem setStep_arr_len {vs : List Value} {s : PathStep} {w u' : Value}
    (hs : (Value.arr vs).setStep s w = some u') :
    ∃ vs', u' = .arr vs' ∧ vs'.length = vs.length := by
  cases s with
  | fld _ => simp [Value.setStep] at hs
  | idx i =>
    simp only [Value.setStep] at hs
    split at hs
    · cases hs; exact ⟨vs.set i w, rfl, List.length_set⟩
    · cases hs

private theorem setPath_arr_len_inner {vs : List Value} {s : PathStep} {rest : List PathStep}
    {w u' : Value} (hp : (Value.arr vs).setPath (s :: rest) w = some u') :
    ∃ vs', u' = .arr vs' ∧ vs'.length = vs.length := by
  simp only [Value.setPath] at hp
  cases hg : (Value.arr vs).getStep s with
  | none => simp [hg] at hp
  | some v1 =>
    simp only [hg] at hp
    cases hr : v1.setPath rest w with
    | none => simp [hr] at hp
    | some v1' =>
      simp only [hr] at hp
      exact setStep_arr_len hp

private theorem setPath_fld_arr_len {rv rv' : Value} {f g : Ident} {rest : List PathStep}
    {w : Value} {vs : List Value}
    (hf : rv.getStep (.fld f) = some (.arr vs))
    (hne : g = f → rest ≠ [])
    (hp : rv.setPath (.fld g :: rest) w = some rv') :
    ∃ vs', rv'.getStep (.fld f) = some (.arr vs') ∧ vs'.length = vs.length := by
  cases rv with
  | strct fs =>
    simp only [Value.setPath] at hp
    cases hg : (Value.strct fs).getStep (.fld g) with
    | none => simp [hg] at hp
    | some v1 =>
      simp only [hg] at hp
      cases hr : v1.setPath rest w with
      | none => simp [hr] at hp
      | some v1' =>
        simp only [hr] at hp
        by_cases eg : g = f
        · subst eg
          cases rest with
          | nil => exact absurd rfl (hne rfl)
          | cons s rest' =>
            rw [hf] at hg; cases hg
            obtain ⟨vs', rfl, hlen⟩ := setPath_arr_len_inner hr
            exact ⟨vs', Value.getStep_setStep hp, hlen⟩
        · exact ⟨vs, (Value.getStep_setStep_ne (by simp [eg]) hp).trans hf, rfl⟩
  | _ => simp [Value.getStep] at hf

/-- Writing any non-whole-field path inside row `b` preserves the array length of field `f`. -/
theorem wrAt_row_arr_len {m : Mem} {b : Nat} {f : Ident} {vs : List Value} {st : List PathStep}
    {w : Value} (hf : rdP m (⟨.blk b, []⟩ : Path) f = some (.arr vs))
    (hhead : ∃ g rest, st = .fld g :: rest) (hne : st ≠ [.fld f]) :
    ∃ vs', rdP (wrAt m (pathApp ⟨.blk b, []⟩ st) w) ⟨.blk b, []⟩ f = some (.arr vs') ∧
      vs'.length = vs.length := by
  obtain ⟨g, rest, rfl⟩ := hhead
  unfold wrAt
  cases hw : (m.toStore []).writePath (pathApp ⟨.blk b, []⟩ (.fld g :: rest)) w with
  | none => exact ⟨vs, hf, rfl⟩
  | some σ =>
    simp only [Store.writePath, pathApp, List.nil_append] at hw
    cases hrv : (m.toStore []).rootVal (.blk b) with
    | none => simp [hrv] at hw
    | some rv =>
      simp only [hrv] at hw
      cases hsp : rv.setPath (.fld g :: rest) w with
      | none => simp [hsp] at hw
      | some rv' =>
        simp only [hsp, Option.some.injEq] at hw
        subst hw
        have hgf : rv.getStep (.fld f) = some (.arr vs) := by
          simp only [rdP, readMem, fldPath, List.nil_append, Root.isRo, Bool.false_eq_true, ↓reduceIte,
            Store.readPath, hrv, Value.getPath] at hf
          cases hg : rv.getStep (.fld f) with
          | none => simp [hg] at hf
          | some u => simp only [hg] at hf; exact hf
        have hne' : g = f → rest ≠ [] := fun eg er => hne (by rw [eg, er])
        obtain ⟨vs', hgf', hlen⟩ := setPath_fld_arr_len hgf hne' hsp
        refine ⟨vs', ?_, hlen⟩
        have hrv' : (((m.toStore []).setRoot (.blk b) rv').toMem).hp.get? b = some rv' := by
          simp only [Store.setRoot, Store.toMem, Mem.toStore, Heap.get?_set_self]
          simp only [Store.rootVal, Mem.toStore] at hrv
          rw [hrv]; rfl
        simp only [rdP, readMem, fldPath, List.nil_append, Root.isRo, Bool.false_eq_true, ↓reduceIte,
          Store.readPath, Store.rootVal]
        rw [show ((((m.toStore []).setRoot (.blk b) rv').toMem).toStore []).hp.get? b = some rv' from hrv']
        simp only [Value.getPath, hgf']

/-- Variant of `ex_writes` that also preserves array lengths of fields `f` whose whole path `[.fld f]`
is never written directly. -/
theorem ex_writes_arrLen {prog : Program} {c : Cl} {Q : CSubset.Store → Outcome → Prop} {as : List Stmt}
    {loc : Env} {x : Ident} {b : Nat} (hx : loc.get? x = some (.ptr ⟨.blk b, []⟩)) :
    ∀ (ws : List (List PathStep × Expr × Value)) (m : Mem),
      ws.Pairwise (fun a b => Disj a.1 b.1) →
      (∀ w ∈ ws, (readMem m (pathApp ⟨.blk b, []⟩ w.1)).isSome) →
      (∀ w ∈ ws, ∃ g rest, w.1 = .fld g :: rest) →
      (∀ w ∈ ws, ∀ σ, evalExpr σ w.2.1 = .ok w.2.2) →
      (∀ m', (∀ f vs, rdP m ⟨.blk b, []⟩ f = some (.arr vs) → (∀ w ∈ ws, w.1 ≠ [.fld f]) →
          ∃ vs', rdP m' ⟨.blk b, []⟩ f = some (.arr vs') ∧ vs'.length = vs.length) →
        Ex prog c as (m'.toStore loc) Q) →
      Ex prog c (ws.map (fun w => set (lvChain x w.1) w.2.1) ++ as) (m.toStore loc) Q
  | [], m, _, _, _, _, k => by
    simpa using k m (fun _ vs h _ => ⟨vs, h, rfl⟩)
  | w :: ws, m, hd, hr, hhd, he, k => by
    rw [List.pairwise_cons] at hd
    have hrw := hr w (by simp)
    have h1 := x_assign_path (p := prog) (c := c) (l := lvChain x w.1) (e := w.2.1)
      (resolve_chain hx _ hrw) hrw (he w (by simp) _)
    refine ex_cons h1 ?_
    refine ex_writes_arrLen hx ws (wrAt m (pathApp ⟨.blk b, []⟩ w.1) w.2.2) hd.2
      (fun w' hw' => by
        have := overlaps_pathApp (P := ⟨.blk b, []⟩) (fs := []) (hd.1 w' hw')
        simp only [List.nil_append] at this
        rw [readMem_wrAt_of this]; exact hr w' (by simp [hw']))
      (fun w' hw' => hhd w' (by simp [hw']))
      (fun w' hw' => he w' (by simp [hw']))
      (fun m' hlen => k m' fun f vs hf hne => ?_)
    obtain ⟨vs1, h1', hl1⟩ := wrAt_row_arr_len hf (hhd w (by simp)) (hne w (by simp))
    obtain ⟨vs2, h2', hl2⟩ := hlen f vs1 h1' (fun w' hw' => hne w' (by simp [hw']))
    exact ⟨vs2, h2', hl2.trans hl1⟩

end Amcc.Gen
