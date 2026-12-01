import Amcc.Logic.Basic
import Amcc.CSubset.Chain

/-!
# Fields of an object anywhere: a path

`rdB`/`wrB` (`Amcc/Logic/Basic.lean`) read and write a field of a heap block.
A generated index's owner is not always a heap block: under the root it is the
global `g_<Root>`, and an owner can be an element of an inline array inside a
global or a row (`Root.group[i]`, `Desk.slot[i]`). Every generated body reaches
its owner through a pointer `parent` (`Amcc/Gen/Basic.lean`), whose value is a
`Path`; this module reads and writes the field `f` of the object at any path
`q`, which is the path `q.f` (`CSubset.fldPath`):

* `rdP m q f`, `wrP m q f w`; read over write, by the semantics' own frame at
  path granularity (`Store.readPath_writePath_disjoint`): a write at `q.f` is
  seen at `q.f` and nowhere else, provided the other object is `q` itself or
  does not overlap it (`Sep`);
* the statement and expression rules for `x->f` with `x` holding any path
  (`x_set_pq`, `ev_pq`) — `x_set_pf`/`ev_pf` are the block-root case;
* **path footprints** for the composition law: `PWrites W m m'` (from `m` to
  `m'` only paths in `W` changed: every readable path overlapping none of
  `W` reads the same), `PReads R P` (`P` depends only on the paths in `R`),
  and `pframe`: an operation writing `W` keeps every property reading `R`
  when no path of `R` overlaps one of `W`.
-/

namespace Amcc.Logic

open CSubset

/-- Field `f` of the object at path `q`. -/
def rdP (m : Mem) (q : Path) (f : Ident) : Option Value := readMem m (fldPath q f)

/-- Write field `f` of the object at path `q` (unchanged when the field is
not there). -/
def wrP (m : Mem) (q : Path) (f : Ident) (w : Value) : Mem :=
  match (m.toStore []).writePath (fldPath q f) w with
  | some σ => σ.toMem
  | none => m

/-- Two objects a field write can confuse: the same one (their fields differ
by name), or two that do not overlap. -/
def Sep (q r : Path) : Prop := q = r ∨ q.overlaps r = false

theorem Sep.refl (q : Path) : Sep q q := Or.inl rfl

theorem Sep.symm {q r : Path} (h : Sep q r) : Sep r q := by
  rcases h with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (by rw [overlaps_symm]; exact h)

/-! ## Read over write -/

theorem getPath_isSome_of_setPath {w : Value} :
    ∀ {ss : List PathStep} {v v' : Value}, v.setPath ss w = some v' → (v.getPath ss).isSome := by
  intro ss
  induction ss with
  | nil => intro v v' _; rfl
  | cons s ss ih =>
    intro v v' h
    simp only [Value.setPath] at h
    simp only [Value.getPath]
    cases hs : v.getStep s with
    | none => rw [hs] at h; exact Option.noConfusion h
    | some v1 =>
      rw [hs] at h
      simp only at h ⊢
      cases h2 : v1.setPath ss w with
      | none => rw [h2] at h; exact Option.noConfusion h
      | some v2 => exact ih h2

theorem readMem_wrP_of {m : Mem} {q : Path} {f : Ident} {w : Value} {p : Path}
    (h : (fldPath q f).overlaps p = false) : readMem (wrP m q f w) p = readMem m p := by
  unfold wrP
  cases hw : (m.toStore []).writePath (fldPath q f) w with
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

theorem rdP_wrP_self {m : Mem} {q : Path} {f : Ident} (h : (rdP m q f).isSome) (w : Value) :
    rdP (wrP m q f w) q f = some w := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
  have hro : (fldPath q f).root.isRo = false := readMem_not_isRo hv
  obtain ⟨σ, hσ⟩ := Store.writePath_isSome (w := w) (readPath_of_readMem hv)
  unfold rdP wrP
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

theorem rdP_wrP_fld (m : Mem) (q : Path) {f g : Ident} (h : g ≠ f) (w : Value) :
    rdP (wrP m q f w) q g = rdP m q g :=
  readMem_wrP_of (fldPath_ne_disjoint (Ne.symm h))

theorem rdP_wrP_sep (m : Mem) {q r : Path} (h : q.overlaps r = false) (f g : Ident) (w : Value) :
    rdP (wrP m q f w) r g = rdP m r g :=
  readMem_wrP_of (fldPath_disjoint h)

/-- **Read over write**, for two objects that are `Sep`. -/
theorem rdP_wrP {m : Mem} {q r : Path} (hs : Sep q r) (f g : Ident) (w : Value) :
    rdP (wrP m q f w) r g =
      if q = r ∧ g = f ∧ (rdP m q f).isSome then some w else rdP m r g := by
  rcases hs with rfl | hs
  · by_cases hg : g = f
    · subst hg
      by_cases hsm : (rdP m q g).isSome
      · rw [if_pos ⟨rfl, rfl, hsm⟩]; exact rdP_wrP_self hsm w
      · rw [if_neg (fun h => hsm h.2.2)]
        by_cases hro : (fldPath q g).root.isRo = true
        · simp only [rdP, readMem, hro, ↓reduceIte]
        · have hro' : (fldPath q g).root.isRo = false := Bool.eq_false_iff.mpr hro
          have : (m.toStore []).writePath (fldPath q g) w = none := by
            cases hw : (m.toStore []).writePath (fldPath q g) w with
            | none => rfl
            | some σ =>
              exfalso; apply hsm
              simp only [Store.writePath] at hw
              simp only [rdP, readMem, hro', Bool.false_eq_true, ↓reduceIte, Store.readPath]
              cases hr : (m.toStore []).rootVal (fldPath q g).root with
              | none => simp [hr] at hw
              | some v =>
                simp only [hr] at hw ⊢
                cases hs : v.setPath (fldPath q g).steps w with
                | none => simp [hs] at hw
                | some v' => exact getPath_isSome_of_setPath hs
          unfold wrP; rw [this]
    · rw [if_neg (fun h => hg h.2.1)]; exact rdP_wrP_fld m q hg w
  · have hne : q ≠ r := fun e => by
      subst e
      have : q.steps.isPrefixOf q.steps = true := by simp [List.isPrefixOf_iff_prefix]
      simp [Path.overlaps, this] at hs
    rw [if_neg (fun h => hne h.1)]; exact rdP_wrP_sep m hs f g w

theorem wrP_next (m : Mem) (q : Path) (f : Ident) (w : Value) : (wrP m q f w).next = m.next := by
  unfold wrP
  cases hw : (m.toStore []).writePath (fldPath q f) w with
  | none => rfl
  | some σ => exact Store.writePath_next hw

theorem wrP_al_eq (m : Mem) (q : Path) (f : Ident) (w : Value) : (wrP m q f w).al = m.al := by
  unfold wrP
  split
  · rename_i σ h
    simp only [Store.writePath] at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h
        cases (fldPath q f).root <;> simp [Store.setRoot, Store.toMem, Mem.toStore]
  · rfl

theorem wrP_ah_eq (m : Mem) (q : Path) (f : Ident) (w : Value) : (wrP m q f w).ah = m.ah := by
  unfold wrP
  split
  · rename_i σ h
    simp only [Store.writePath] at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h
        cases (fldPath q f).root <;> simp [Store.setRoot, Store.toMem, Mem.toStore]
  · rfl

/-! ## Statement and expression rules -/

section rules

variable {p : Program} {c : Stmt → Store → Except Err (Store × Outcome)} {m : Mem} {loc : Env}

theorem writePath_toStore {q : Path} {w : Value} {σ : Store}
    (h : (m.toStore []).writePath q w = some σ) :
    (m.toStore loc).writePath q w = some (σ.toMem.toStore loc) := by
  simp only [Store.writePath] at h ⊢
  have hr : (m.toStore loc).rootVal q.root = (m.toStore []).rootVal q.root := by
    cases q.root <;> rfl
  rw [hr]
  cases hv : (m.toStore []).rootVal q.root with
  | none => simp [hv] at h
  | some v =>
    simp only [hv] at h ⊢
    cases hs : v.setPath q.steps w with
    | none => simp [hs] at h
    | some v' =>
      simp only [hs, Option.some.injEq] at h ⊢
      subst h
      cases q.root <;> rfl

theorem ev_pq {x f : Ident} {q : Path} {w : Value} (hx : loc.get? x = some (.ptr q))
    (hf : rdP m q f = some w) : evalExpr (m.toStore loc) (.rd (.fld (.deref x) f)) = .ok w := by
  have hr : (m.toStore loc).readPath (fldPath q f) = some w := readPath_of_readMem hf
  have hroot : ∃ v, (m.toStore loc).rootVal q.root = some v := by
    simp only [Store.readPath, fldPath] at hr
    cases h : (m.toStore loc).rootVal q.root with
    | none => simp [h] at hr
    | some v => exact ⟨v, rfl⟩
  obtain ⟨v, hv⟩ := hroot
  simp only [fldPath] at hr
  simp only [evalExpr, resolve, Store.getLocal, Mem.toStore, hx, readLoc, bind, Except.bind]
  simp only [Mem.toStore] at hv hr
  rw [hv]; simp only
  rw [hr]; simp only
  try rw [hr]

theorem x_set_pq {x f : Ident} {q : Path} {e : Expr} {w0 w : Value}
    (hx : loc.get? x = some (.ptr q)) (hf : rdP m q f = some w0)
    (he : evalExpr (m.toStore loc) e = .ok w) :
    execAt p c (.assign (.fld (.deref x) f) e) (m.toStore loc)
      = .ok ((wrP m q f w).toStore loc, .normal) := by
  have hro : q.root.isRo = false := readMem_not_isRo (p := fldPath q f) hf
  have hr : (m.toStore loc).readPath (fldPath q f) = some w0 := readPath_of_readMem hf
  have hroot : ∃ v, (m.toStore loc).rootVal q.root = some v := by
    simp only [Store.readPath, fldPath] at hr
    cases h : (m.toStore loc).rootVal q.root with
    | none => simp [h] at hr
    | some v => exact ⟨v, rfl⟩
  obtain ⟨v, hv⟩ := hroot
  obtain ⟨σ, hσ⟩ := Store.writePath_isSome (w := w) (readPath_of_readMem hf)
  have hw := writePath_toStore (loc := loc) hσ
  have hwrP : wrP m q f w = σ.toMem := by unfold wrP; rw [hσ]
  rw [execAt_assign']
  simp only [fldPath] at hr hw
  simp only [resolve, Store.getLocal, Mem.toStore, hx, bind, Except.bind]
  simp only [Mem.toStore] at hv hr he hw
  rw [hv]; simp only
  rw [hr]; simp only
  rw [he]; simp only [writeLoc, hro, Bool.false_eq_true, ↓reduceIte]
  rw [hw, hwrP]

end rules

/-! ## Path footprints -/

/-- **From `m` to `m'`, only the paths in `W` changed**: the counter does not
go down, and every path readable in `m` that overlaps no path of `W` reads
the same in `m'`. A whole block in `W` (its root path) covers every path in
it — which is how an operation that frees a block says so. -/
def PWrites (W : Path → Prop) (m m' : Mem) : Prop :=
  m.next ≤ m'.next ∧
    ∀ r, (∀ w, W w → w.overlaps r = false) → (readMem m r).isSome → readMem m' r = readMem m r

theorem PWrites.refl (W : Path → Prop) (m : Mem) : PWrites W m m := ⟨Nat.le_refl _, fun _ _ _ => rfl⟩

theorem PWrites.trans {W : Path → Prop} {m₁ m₂ m₃ : Mem} (h₁ : PWrites W m₁ m₂) (h₂ : PWrites W m₂ m₃) :
    PWrites W m₁ m₃ := by
  refine ⟨Nat.le_trans h₁.1 h₂.1, fun r hr hs => ?_⟩
  have e1 := h₁.2 r hr hs
  rw [h₂.2 r hr (by rw [e1]; exact hs), e1]

theorem PWrites.mono {W W' : Path → Prop} (hle : ∀ w, W w → W' w) {m m' : Mem} (h : PWrites W m m') :
    PWrites W' m m' :=
  ⟨h.1, fun r hr hs => h.2 r (fun w hw => hr w (hle w hw)) hs⟩

/-- A field write inside the footprint writes only the footprint. -/
theorem PWrites.wrP {W : Path → Prop} {m m' : Mem} (h : PWrites W m m') {q : Path} {f : Ident}
    (hq : W (fldPath q f)) (w : Value) : PWrites W m (Amcc.Logic.wrP m' q f w) := by
  refine ⟨by rw [wrP_next]; exact h.1, fun r hr hs => ?_⟩
  rw [readMem_wrP_of (hr _ hq)]
  exact h.2 r hr hs

/-- **`P` depends only on the paths in `R`.** -/
def PReads (R : Path → Prop) (P : Mem → Prop) : Prop :=
  ∀ m m' : Mem, (∀ r, R r → readMem m' r = readMem m r) → P m → P m'

/-- **The frame rule at path granularity.** An operation writing only `W`
keeps every property reading only `R`, when no path of `R` overlaps a path
of `W` and every path of `R` is readable before. -/
theorem pframe {W R : Path → Prop} {P : Mem → Prop} {m m' : Mem} (hw : PWrites W m m')
    (hr : PReads R P) (hd : ∀ r w, R r → W w → w.overlaps r = false)
    (hs : ∀ r, R r → (readMem m r).isSome) (hP : P m) : P m' :=
  hr m m' (fun r hrr => hw.2 r (fun w hww => hd r w hrr hww) (hs r hrr)) hP

/-- `List.erase` on paths under the two `BEq` instances in play (the model's,
from `DecidableEq`, and `Path`'s own) is the same. -/
theorem erase_eq (qs : List Path) (q : Path) :
    @List.erase Path instBEqOfDecidableEq qs q = qs.erase q := by
  induction qs with
  | nil => rfl
  | cons a l ih =>
    simp only [List.erase_cons]
    by_cases h : a = q
    · subst h; simp
    · simp [h, ih]

/-- A block's value, as the read of its root. -/
theorem readMem_blk_root (m : Mem) (b : Nat) : readMem m ⟨.blk b, []⟩ = m.hp.get? b := by
  simp only [readMem, Store.readPath, Store.rootVal, Mem.toStore]
  cases Heap.get? m.hp b <;> rfl

theorem overlaps_of_root_ne {p q : Path} (h : p.root ≠ q.root) : p.overlaps q = false := by
  simp [Path.overlaps, h]

/-! ## Blocks of pointers

A block holding an array of pointers (a hash's buckets) has no field paths
in it: a readable field is outside every such block. -/

/-- A pointer or `NULL`. -/
def IsPtrV : Value → Prop
  | .null => True
  | .ptr _ => True
  | _ => False

theorem getPath_ptrv_fld {v : Value} (hv : IsPtrV v) : ∀ (st : List PathStep) (f : Ident), v.getPath (st ++ [.fld f]) = none
  | [], f => by cases v <;> simp_all [IsPtrV, Value.getPath, Value.getStep]
  | s :: st, f => by cases v <;> simp_all [IsPtrV, Value.getPath, Value.getStep]

theorem getPath_arr_fld {vs : List Value} (hvs : ∀ v ∈ vs, IsPtrV v) :
    ∀ (st : List PathStep) (f : Ident), (Value.arr vs).getPath (st ++ [.fld f]) = none
  | [], f => by simp [Value.getPath, Value.getStep]
  | s :: st, f => by
    cases s with
    | fld g => simp [Value.getPath, Value.getStep]
    | idx i =>
      simp only [List.cons_append, Value.getPath, Value.getStep]
      cases h : vs[i]? with
      | none => rfl
      | some v => exact getPath_ptrv_fld (hvs v (List.mem_of_getElem? h)) st f

/-- **A readable field is not inside a block of pointers.** -/
theorem fld_not_ptrarr {m : Mem} {b : Nat} {vs : List Value} (hb : readMem m ⟨.blk b, []⟩ = some (.arr vs))
    (hvs : ∀ v ∈ vs, IsPtrV v) {x : Path} {f : Ident} (hx : (readMem m (fldPath x f)).isSome) : x.root ≠ .blk b := by
  intro e
  have hroot : readMem m ⟨.blk b, []⟩ = m.hp.get? b := by
    simp only [readMem, Store.readPath, Store.rootVal, Mem.toStore]
    cases Heap.get? m.hp b <;> rfl
  rw [hroot] at hb
  simp only [readMem, Store.readPath, fldPath, e, Store.rootVal, Mem.toStore, hb] at hx
  rw [getPath_arr_fld hvs] at hx
  exact absurd hx (by simp)

/-! ## Blocks of small records

An open hash's slot array holds records of a row pointer and a hash. A
readable field inside such a block is one of the record's own names `F`, so
a field of any other name is outside it. `F = []` is the block of pointers
above. -/

/-- A value with nothing below it: a scalar or a pointer. -/
def LeafV : Value → Prop
  | .strct _ => False
  | .arr _ => False
  | _ => True

/-- An element of an index's block: a pointer, or a record whose fields are
named in `F` and hold leaves. -/
def ElemV (F : List Ident) : Value → Prop
  | .null => True
  | .ptr _ => True
  | .strct fs => ∀ fv ∈ fs, fv.1 ∈ F ∧ LeafV fv.2
  | _ => False

theorem IsPtrV.elemV {v : Value} (h : IsPtrV v) (F : List Ident) : ElemV F v := by
  cases v <;> simp_all [IsPtrV, ElemV]

theorem getPath_leaf {v : Value} (hv : LeafV v) (s : PathStep) (st : List PathStep) :
    v.getPath (s :: st) = none := by
  cases v <;> cases s <;> simp_all [LeafV, Value.getPath, Value.getStep]

theorem Env.get?_mem : ∀ {fs : Env} {g : Ident} {u : Value}, Env.get? fs g = some u → (g, u) ∈ fs
  | [], _, _, h => by simp [Env.get?] at h
  | (k, v) :: rest, g, u, h => by
    simp only [Env.get?] at h
    split at h
    · rename_i hk; subst hk; cases h; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (Env.get?_mem h)

theorem getPath_elem_fld {F : List Ident} {v : Value} (hv : ElemV F v) {f : Ident} (hf : f ∉ F) :
    ∀ st : List PathStep, v.getPath (st ++ [.fld f]) = none
  | [] => by
    cases v with
    | strct fs =>
      simp only [List.nil_append, Value.getPath, Value.getStep]
      cases h : Env.get? fs f with
      | none => rfl
      | some u => exact absurd ((hv _ (Env.get?_mem h)).1) hf
    | _ => simp_all [ElemV, Value.getPath, Value.getStep]
  | s :: st => by
    cases v with
    | strct fs =>
      cases s with
      | fld g =>
        simp only [List.cons_append, Value.getPath, Value.getStep]
        cases h : Env.get? fs g with
        | none => rfl
        | some u =>
          simp only
          rw [show st ++ [PathStep.fld f] = (st ++ [.fld f]) from rfl]
          cases hst : st ++ [PathStep.fld f] with
          | nil => simp at hst
          | cons s' st' => exact getPath_leaf (hv _ (Env.get?_mem h)).2 s' st'
      | idx i => simp [Value.getPath, Value.getStep]
    | _ => simp_all [ElemV, Value.getPath, Value.getStep]

theorem getPath_arr_elem_fld {F : List Ident} {vs : List Value} (hvs : ∀ v ∈ vs, ElemV F v) {f : Ident}
    (hf : f ∉ F) : ∀ (st : List PathStep), (Value.arr vs).getPath (st ++ [.fld f]) = none
  | [] => by simp [Value.getPath, Value.getStep]
  | s :: st => by
    cases s with
    | fld g => simp [Value.getPath, Value.getStep]
    | idx i =>
      simp only [List.cons_append, Value.getPath, Value.getStep]
      cases h : vs[i]? with
      | none => rfl
      | some v => exact getPath_elem_fld (hvs v (List.mem_of_getElem? h)) hf st

/-- **A readable field not named in `F` is not inside a block of `F`-records
(or pointers).** -/
theorem fld_not_elemarr {m : Mem} {b : Nat} {vs : List Value} (hb : readMem m ⟨.blk b, []⟩ = some (.arr vs))
    {F : List Ident} (hvs : ∀ v ∈ vs, ElemV F v) {x : Path} {f : Ident} (hx : (readMem m (fldPath x f)).isSome)
    (hf : f ∉ F) : x.root ≠ .blk b := by
  intro e
  have hroot : readMem m ⟨.blk b, []⟩ = m.hp.get? b := by
    simp only [readMem, Store.readPath, Store.rootVal, Mem.toStore]
    cases Heap.get? m.hp b <;> rfl
  rw [hroot] at hb
  simp only [readMem, Store.readPath, fldPath, e, Store.rootVal, Mem.toStore, hb] at hx
  rw [getPath_arr_elem_fld hvs hf] at hx
  exact absurd hx (by simp)

/-! ## Writing what is there

A write of the value a field already holds changes nothing (`wrP_self`):
`Env.set`, `Heap.set`, `List.set` and `Value.setPath` all give back what they
were given. -/

theorem env_set_self : ∀ (e : Env) (x : Ident) (v : Value), e.get? x = some v → e.set x v = e
  | [], _, _, h => by simp [Env.get?] at h
  | (k, w) :: rest, x, v, h => by
    simp only [Env.get?] at h
    simp only [Env.set]
    split
    · next e => simp only [e, if_true, Option.some.injEq] at h; subst e; rw [h]
    · next e => simp only [e, if_false] at h; rw [env_set_self rest x v h]

theorem heap_set_self : ∀ (hp : Heap) (b : Nat) (v : Value), hp.get? b = some v → hp.set b v = hp
  | [], _, _, h => by simp [Heap.get?] at h
  | (k, w) :: rest, b, v, h => by
    simp only [Heap.get?] at h
    simp only [Heap.set]
    split
    · next e => simp only [e, if_true, Option.some.injEq] at h; subst e; rw [h]
    · next e => simp only [e, if_false] at h; rw [heap_set_self rest b v h]

theorem setStep_self {v w : Value} {st : PathStep} (h : v.getStep st = some w) : v.setStep st w = some v := by
  cases v <;> cases st <;> simp only [Value.getStep] at h <;> try cases h
  · next fs f => simp only [Value.setStep, h, Option.isSome_some, if_true, env_set_self fs f w h]
  · next vs i =>
    have hi : i < vs.length := by
      rcases Nat.lt_or_ge i vs.length with hi | hi
      · exact hi
      · rw [List.getElem?_eq_none hi] at h; cases h
    have e : vs[i]'hi = w := by rw [List.getElem?_eq_getElem hi] at h; exact Option.some.inj h
    simp only [Value.setStep, hi, if_true, Option.some.injEq, Value.arr.injEq, ← e]
    exact List.set_getElem_self hi

theorem setPath_self : ∀ (ss : List PathStep) (v w : Value), v.getPath ss = some w → v.setPath ss w = some v
  | [], v, w, h => by simp only [Value.getPath, Option.some.injEq] at h; subst h; rfl
  | st :: ss, v, w, h => by
    simp only [Value.getPath] at h
    split at h
    · next v' hv' => simp only [Value.setPath, hv', setPath_self ss v' w h, setStep_self hv']
    · cases h

/-- **Writing a field the value it holds** leaves memory as it was. -/
theorem wrP_self {m : Mem} {q : Path} {f : Ident} {v : Value} (h : rdP m q f = some v) : wrP m q f v = m := by
  have hro : (fldPath q f).root.isRo = false := readMem_not_isRo h
  simp only [rdP, readMem, hro, Bool.false_eq_true, ↓reduceIte, Store.readPath] at h
  unfold wrP Store.writePath
  split at h
  · cases h
  · next rv hr =>
    rw [setPath_self _ _ _ h]
    simp only
    cases hroot : (fldPath q f).root with
    | glob g =>
      have : (m.toStore []).glb.get? g = some rv := by simpa [Store.rootVal, hroot] using hr
      simp only [Store.setRoot, Store.toMem, env_set_self _ _ _ this]; rfl
    | blk b =>
      have : Heap.get? (m.toStore []).hp b = some rv := by simpa [Store.rootVal, hroot] using hr
      simp only [Store.setRoot, Store.toMem, heap_set_self _ _ _ this]; rfl
    | ro g =>
      have : (m.toStore []).ro.get? g = some rv := by simpa [Store.rootVal, hroot] using hr
      simp only [Store.setRoot, Store.toMem, env_set_self _ _ _ this]; rfl

end Amcc.Logic
