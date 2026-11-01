import Amcc.Logic.Basic

/-!
# The frame property of AMCC's evaluator

A CSubset program reaches the heap only through paths, and a path's root is
a global or a heap block. This file proves, for every program and every
statement, that a run which succeeds on a memory holding only some blocks
runs identically on any larger memory, and leaves the extra blocks as they
were: the frame rule of separation logic, for AMCC's big-step semantics
(`CSubset.execAt`, `execStmt`, `callAt`).

## The relation

`StR K E s b`: store `b` is store `s` with extra heap blocks. They agree on
the globals, the frame and the allocation counter; the blocks of `s` are
among those `K` selects (`out`); and `b` holds, at each block `K` selects,
what `s` holds, and at every other block `x`, the fixed `E x` (`hp`).
`MR K E ms mb` is the same between two memories.

## The theorems

* `StR.evalExpr`, `StR.resolve`: an expression or lvalue that evaluates in
  `s` evaluates to the same value or location in `b`.
* `StR.execAt`, `StR.execStmt`: a statement that runs in `s` runs in `b`
  with the same outcome, and the two final stores are again related, with
  the same `K` and `E`: the extra blocks are untouched.
* `callAt_frame`: the same for a whole call.
* `restrict m K`: memory `m` cut down to the blocks `K` selects, and
  `callAt_split`: a call that succeeds on `restrict m K` succeeds, with the
  same result, on every memory that agrees with `m` where `K` holds (and on
  the globals); afterwards that memory holds the restricted run's blocks
  where `K` holds and its old blocks everywhere else.

Its use for a container's footprint is `Amcc/Logic/Footprint.lean`.
-/

namespace Amcc.Logic.Frame

open CSubset Amcc.Logic

/-! ## Relating results -/

/-- `Rel r x y`: if `x` succeeds then `y` succeeds, with an `r`-related
result. -/
def Rel {α β : Type} (r : α → β → Prop) (x : Except Err α) (y : Except Err β) : Prop :=
  ∀ a, x = .ok a → ∃ b, y = .ok b ∧ r a b

theorem rel_bind {α β γ δ : Type} {r : α → β → Prop} {r' : γ → δ → Prop}
    {x : Except Err α} {y : Except Err β} {f : α → Except Err γ} {g : β → Except Err δ}
    (h : Rel r x y) (hf : ∀ a b, r a b → Rel r' (f a) (g b)) : Rel r' (x >>= f) (y >>= g) := by
  intro c hc
  cases hx : x with
  | error e => rw [hx] at hc; cases hc
  | ok a =>
    rw [hx] at hc
    obtain ⟨b, hy, hab⟩ := h a hx
    rw [hy]
    exact hf a b hab c hc

/-- `rel_bind`, with the first computation's result known. -/
theorem rel_bind_ok {α β γ δ : Type} {r : α → β → Prop} {r' : γ → δ → Prop}
    {x : Except Err α} {y : Except Err β} {f : α → Except Err γ} {g : β → Except Err δ}
    (h : Rel r x y) (hf : ∀ a b, x = .ok a → r a b → Rel r' (f a) (g b)) :
    Rel r' (x >>= f) (y >>= g) := by
  intro c hc
  cases hx : x with
  | error e => rw [hx] at hc; cases hc
  | ok a =>
    rw [hx] at hc
    obtain ⟨b, hy, hab⟩ := h a hx
    rw [hy]
    exact hf a b hx hab c hc

theorem rel_eq_refl {α : Type} (x : Except Err α) : Rel Eq x x := fun a h => ⟨a, h, rfl⟩

theorem rel_error {α β : Type} {r : α → β → Prop} (e : Err) (y : Except Err β) :
    Rel r (.error e : Except Err α) y := fun _ h => by cases h

theorem rel_ok {α β : Type} {r : α → β → Prop} {a : α} {b : β} (h : r a b) :
    Rel r (.ok a : Except Err α) (.ok b) := fun _ e => by cases e; exact ⟨b, rfl, h⟩

theorem heap_get?_filter (K : Nat → Bool) :
    ∀ (h : Heap) (x : Nat), Heap.get? (h.filter (fun kv => K kv.1)) x = if K x = true then h.get? x else none
  | [], x => by simp [Heap.get?]
  | (k, v) :: t, x => by
    by_cases hk : K k = true
    · rw [List.filter_cons_of_pos (by simpa using hk)]
      simp only [Heap.get?]
      by_cases e : k = x
      · subst e; simp [hk]
      · simp only [e, if_false]; exact heap_get?_filter K t x
    · rw [List.filter_cons_of_neg (by simpa using hk)]
      rw [heap_get?_filter K t x]
      by_cases e : k = x
      · subst e; simp [hk]
      · simp [Heap.get?, e]

/-! ## Stores with extra blocks -/

/-- Store `b` is store `s` plus the blocks `E` outside `K`. -/
structure StR (K : Nat → Bool) (E : Nat → Option Value) (s b : Store) : Prop where
  glb : b.glb = s.glb
  loc : b.loc = s.loc
  next : b.next = s.next
  ah : b.ah = s.ah
  al : b.al = s.al
  ro : b.ro = s.ro
  out : ∀ x, K x = false → s.hp.get? x = none
  hp : ∀ x, b.hp.get? x = if K x = true then s.hp.get? x else E x
  /-- Every identity not yet issued is selected, so a block allocated during
  the run is one both stores hold alike. -/
  fresh : ∀ x, s.next ≤ x → K x = true

/-- Memory `mb` is memory `ms` plus the blocks `E` outside `K`. -/
structure MR (K : Nat → Bool) (E : Nat → Option Value) (ms mb : Mem) : Prop where
  glb : mb.glb = ms.glb
  next : mb.next = ms.next
  ah : mb.ah = ms.ah
  al : mb.al = ms.al
  ro : mb.ro = ms.ro
  out : ∀ x, K x = false → ms.hp.get? x = none
  hp : ∀ x, mb.hp.get? x = if K x = true then ms.hp.get? x else E x
  fresh : ∀ x, ms.next ≤ x → K x = true

variable {K : Nat → Bool} {E : Nat → Option Value}

theorem MR.st {ms mb : Mem} (R : MR K E ms mb) (loc : Env) :
    StR K E (ms.toStore loc) (mb.toStore loc) :=
  ⟨R.glb, rfl, R.next, R.ah, R.al, R.ro, R.out, R.hp, R.fresh⟩

theorem StR.toMem {s b : Store} (R : StR K E s b) : MR K E s.toMem b.toMem :=
  ⟨R.glb, R.next, R.ah, R.al, R.ro, R.out, R.hp, R.fresh⟩

theorem StR.withLoc {s b : Store} (R : StR K E s b) (loc : Env) :
    StR K E (s.toMem.toStore loc) (b.toMem.toStore loc) := R.toMem.st loc

section store
variable {s b : Store}

theorem StR.rootVal (R : StR K E s b) {r : Root} {v : Value} (h : s.rootVal r = some v) :
    b.rootVal r = some v := by
  cases r with
  | glob g => simp only [Store.rootVal, R.glb] at h ⊢; exact h
  | blk x =>
    simp only [Store.rootVal] at h ⊢
    rw [R.hp x]
    cases hk : K x
    · rw [R.out x hk] at h; cases h
    · simpa using h
  | ro g => simp only [Store.rootVal, R.ro] at h ⊢; exact h

theorem StR.readPath (R : StR K E s b) {p : Path} {v : Value} (h : s.readPath p = some v) :
    b.readPath p = some v := by
  unfold Store.readPath at h ⊢
  cases hr : s.rootVal p.root with
  | none => rw [hr] at h; cases h
  | some rv => rw [hr] at h; rw [R.rootVal hr]; exact h

theorem StR.setRoot (R : StR K E s b) {r : Root} (hr : (s.rootVal r).isSome) (w : Value) :
    StR K E (s.setRoot r w) (b.setRoot r w) := by
  cases r with
  | glob g =>
    exact ⟨by simp only [Store.setRoot, R.glb], R.loc, R.next, R.ah, R.al, R.ro, R.out, R.hp, R.fresh⟩
  | blk x =>
    have hk : K x = true := by
      cases e : K x
      · simp [Store.rootVal, R.out x e] at hr
      · rfl
    refine ⟨R.glb, R.loc, R.next, R.ah, R.al, R.ro, fun y hy => ?_, fun y => ?_, R.fresh⟩
    · have hne : y ≠ x := fun e => by rw [e, hk] at hy; cases hy
      simp only [Store.setRoot]; rw [Heap.get?_set_ne _ hne]; exact R.out y hy
    · simp only [Store.setRoot]
      by_cases e : y = x
      · subst e; simp only [Heap.get?_set_self, R.hp y, hk, if_true]
      · rw [Heap.get?_set_ne _ e, Heap.get?_set_ne _ e, R.hp y]
  | ro g =>
    exact ⟨R.glb, R.loc, R.next, R.ah, R.al, by simp only [Store.setRoot, R.ro], R.out, R.hp, R.fresh⟩

theorem StR.writePath (R : StR K E s b) {p : Path} {w : Value} {s' : Store}
    (h : s.writePath p w = some s') : ∃ b', b.writePath p w = some b' ∧ StR K E s' b' := by
  unfold Store.writePath at h ⊢
  cases hr : s.rootVal p.root with
  | none => rw [hr] at h; cases h
  | some rv =>
    rw [hr] at h; rw [R.rootVal hr]
    simp only at h ⊢
    cases hs : rv.setPath p.steps w with
    | none => rw [hs] at h; cases h
    | some rv' =>
      rw [hs] at h; cases h
      exact ⟨_, rfl, R.setRoot (by rw [hr]; rfl) rv'⟩

theorem StR.getLocal (R : StR K E s b) (x : Ident) : b.getLocal x = s.getLocal x := by
  simp only [Store.getLocal, R.loc]

theorem StR.setLocal (R : StR K E s b) (x : Ident) (v : Value) :
    StR K E (s.setLocal x v) (b.setLocal x v) :=
  ⟨R.glb, by simp only [Store.setLocal, R.loc], R.next, R.ah, R.al, R.ro, R.out, R.hp, R.fresh⟩

theorem StR.evalIndex (R : StR K E s b) (i : Index) : evalIndex b i = evalIndex s i := by
  cases i <;> simp only [CSubset.evalIndex, R.getLocal]

theorem StR.resolve (R : StR K E s b) : ∀ l : LVal, Rel Eq (resolve s l) (resolve b l)
  | .var x => by simp only [CSubset.resolve, R.getLocal]; exact rel_eq_refl _
  | .glob g => by simp only [CSubset.resolve, R.glb, R.ro]; exact rel_eq_refl _
  | .deref p => by
    simp only [CSubset.resolve, R.getLocal]
    intro a h
    cases hp : s.getLocal p with
    | none => rw [hp] at h; cases h
    | some v =>
      rw [hp] at h
      cases v with
      | ptr path =>
        simp only at h ⊢
        cases hr : s.rootVal path.root with
        | none => rw [hr] at h; cases h
        | some rv => rw [hr] at h; rw [R.rootVal hr]; exact ⟨a, h, rfl⟩
      | _ => exact ⟨a, h, rfl⟩
  | .fld l f => by
    simp only [CSubset.resolve]
    refine rel_bind (R.resolve l) fun a _ hab => ?_
    subst hab
    intro c hc
    cases a with
    | lcl _ => cases hc
    | glb path =>
      simp only at hc ⊢
      cases hr : s.readPath ⟨path.root, path.steps ++ [.fld f]⟩ with
      | none => rw [hr] at hc; cases hc
      | some v => rw [hr] at hc; rw [R.readPath hr]; exact ⟨c, hc, rfl⟩
  | .idx l i => by
    simp only [CSubset.resolve, R.evalIndex]
    refine rel_bind (rel_eq_refl _) fun n _ hn => ?_
    subst hn
    refine rel_bind (R.resolve l) fun a _ hab => ?_
    subst hab
    intro c hc
    cases a with
    | lcl _ => cases hc
    | glb path =>
      simp only at hc ⊢
      cases hr : s.readPath path with
      | none => rw [hr] at hc; cases hc
      | some v =>
        rw [hr] at hc; rw [R.readPath hr]
        exact ⟨c, hc, rfl⟩

theorem StR.readLoc (R : StR K E s b) (l : Loc) : Rel Eq (readLoc s l) (readLoc b l) := by
  cases l with
  | lcl x => simp only [CSubset.readLoc, R.getLocal]; exact rel_eq_refl _
  | glb p =>
    intro a h
    simp only [CSubset.readLoc] at h ⊢
    cases hr : s.readPath p with
    | none => rw [hr] at h; cases h
    | some v => rw [hr] at h; rw [R.readPath hr]; exact ⟨a, h, rfl⟩

theorem StR.writeLoc (R : StR K E s b) (l : Loc) (v : Value) :
    Rel (StR K E) (writeLoc s l v) (writeLoc b l v) := by
  cases l with
  | lcl x =>
    intro a h
    simp only [CSubset.writeLoc, R.getLocal] at h ⊢
    cases hx : s.getLocal x with
    | none => rw [hx] at h; cases h
    | some _ => rw [hx] at h; cases h; exact ⟨_, rfl, R.setLocal x v⟩
  | glb p =>
    intro a h
    simp only [CSubset.writeLoc] at h ⊢
    split at h
    · cases h
    · next hro =>
      simp only [hro, ↓reduceIte]
      cases hw : s.writePath p v with
      | none => rw [hw] at h; cases h
      | some s' =>
        rw [hw] at h; cases h
        obtain ⟨b', hb, R'⟩ := R.writePath hw
        rw [hb]; exact ⟨b', rfl, R'⟩

theorem StR.spanOfLoc (R : StR K E s b) (l : Loc) (o n : Value) :
    Rel Eq (spanOfLoc s l o n) (spanOfLoc b l o n) := by
  intro a h
  match l, o, n with
  | .glb p, .u32 o, .u32 n =>
    simp only [CSubset.spanOfLoc] at h ⊢
    cases hr : s.readPath p with
    | none => rw [hr] at h; cases h
    | some v => rw [hr] at h; rw [R.readPath hr]; exact ⟨a, h, rfl⟩
  | .lcl _, _, _ | .glb _, .u8 _, _ | .glb _, .u64 _, _ | .glb _, .bool _, _
  | .glb _, .null, _ | .glb _, .ptr _, _ | .glb _, .strct _, _ | .glb _, .arr _, _
  | .glb _, .span _ _ _, _
  | .glb _, .u32 _, .u8 _ | .glb _, .u32 _, .u64 _ | .glb _, .u32 _, .bool _
  | .glb _, .u32 _, .null | .glb _, .u32 _, .ptr _ | .glb _, .u32 _, .strct _
  | .glb _, .u32 _, .arr _ | .glb _, .u32 _, .span _ _ _ =>
    simp [CSubset.spanOfLoc] at h

theorem StR.spanAtV (R : StR K E s b) (v i : Value) :
    Rel Eq (spanAtV s v i) (spanAtV b v i) := by
  intro a h
  cases v <;> cases i <;> try (simp [CSubset.spanAtV] at h)
  rename_i p o n i
  simp only [CSubset.spanAtV] at h ⊢
  split at h
  · cases hr : s.rootVal p.root with
    | none => rw [hr] at h; cases h
    | some rv =>
      rw [hr] at h
      cases hp : s.readPath p with
      | none => rw [hp] at h; cases h
      | some w =>
        rw [hp] at h
        rw [if_pos (by assumption), R.rootVal hr, R.readPath hp]
        exact ⟨a, h, rfl⟩
  · cases h

theorem StR.evalExpr (R : StR K E s b) : ∀ e : Expr, Rel Eq (evalExpr s e) (evalExpr b e)
  | .lit l => by cases l <;> exact rel_eq_refl _
  | .null _ => rel_eq_refl _
  | .rd l => by
    simp only [CSubset.evalExpr]
    exact rel_bind (R.resolve l) fun a _ h => by subst h; exact R.readLoc a
  | .un o e => by
    simp only [CSubset.evalExpr]
    exact rel_bind (R.evalExpr e) fun a _ h => by subst h; exact rel_eq_refl _
  | .cast t e => by
    simp only [CSubset.evalExpr]
    exact rel_bind (R.evalExpr e) fun a _ h => by subst h; exact rel_eq_refl _
  | .addr l => by
    simp only [CSubset.evalExpr]
    exact rel_bind (R.resolve l) fun a _ h => by subst h; exact rel_eq_refl _
  | .cond c e₁ e₂ => by
    simp only [CSubset.evalExpr]
    refine rel_bind (R.evalExpr c) fun a _ h => ?_
    subst h
    cases a with
    | bool x =>
      cases x
      · exact R.evalExpr e₂
      · exact R.evalExpr e₁
    | _ => exact rel_eq_refl _
  | .bin o e₁ e₂ => by
    cases o
    case land =>
      simp only [CSubset.evalExpr]
      refine rel_bind (R.evalExpr e₁) fun a _ h => ?_
      subst h
      cases a with
      | bool x =>
        cases x
        · exact rel_eq_refl _
        · exact rel_bind (R.evalExpr e₂) fun a _ h => by subst h; exact rel_eq_refl _
      | _ => exact rel_eq_refl _
    case lor =>
      simp only [CSubset.evalExpr]
      refine rel_bind (R.evalExpr e₁) fun a _ h => ?_
      subst h
      cases a with
      | bool x =>
        cases x
        · exact rel_bind (R.evalExpr e₂) fun a _ h => by subst h; exact rel_eq_refl _
        · exact rel_eq_refl _
      | _ => exact rel_eq_refl _
    all_goals
      simp only [CSubset.evalExpr]
      exact rel_bind (R.evalExpr e₁) fun a _ h => by
        subst h; exact rel_bind (R.evalExpr e₂) fun a _ h => by subst h; exact rel_eq_refl _
  | .spanOf l o n => by
    simp only [CSubset.evalExpr]
    refine rel_bind (R.resolve l) fun a _ h => ?_
    subst h
    refine rel_bind (R.evalExpr o) fun x _ h => ?_
    subst h
    refine rel_bind (R.evalExpr n) fun y _ h => ?_
    subst h
    exact R.spanOfLoc a x y
  | .spanLen e => by
    simp only [CSubset.evalExpr]
    exact rel_bind (R.evalExpr e) fun a _ h => by subst h; exact rel_eq_refl _
  | .spanAt e i => by
    simp only [CSubset.evalExpr]
    refine rel_bind (R.evalExpr e) fun a _ h => ?_
    subst h
    refine rel_bind (R.evalExpr i) fun x _ h => ?_
    subst h
    exact R.spanAtV a x
  | .spanSub e o n => by
    simp only [CSubset.evalExpr]
    refine rel_bind (R.evalExpr e) fun a _ h => ?_
    subst h
    refine rel_bind (R.evalExpr o) fun x _ h => ?_
    subst h
    exact rel_bind (R.evalExpr n) fun y _ h => by subst h; exact rel_eq_refl _

theorem StR.mapM_evalExpr (R : StR K E s b) :
    ∀ es : List Expr, Rel Eq (es.mapM (CSubset.evalExpr s)) (es.mapM (CSubset.evalExpr b))
  | [] => rel_eq_refl _
  | e :: es => by
    simp only [List.mapM_cons]
    exact rel_bind (R.evalExpr e) fun a _ h => by
      subst h; exact rel_bind (R.mapM_evalExpr es) fun a _ h => by subst h; exact rel_eq_refl _

end store

theorem MR.buildFrame {ms mb : Mem} (R : MR K E ms mb) (fd : FunDef) (vs : List Value) :
    Rel Eq (buildFrame ms fd vs) (buildFrame mb fd vs) := by
  simp only [CSubset.buildFrame]
  refine rel_bind (rel_eq_refl _) fun a _ h => ?_
  subst h
  suffices H : ∀ (ls : List LocalDef) (acc : Env), Rel Eq
      (ls.foldlM (fun acc ld => do
        let v ← evalExpr (ms.toStore acc) ld.init; Except.ok (acc ++ [(ld.name, v)])) acc)
      (ls.foldlM (fun acc ld => do
        let v ← evalExpr (mb.toStore acc) ld.init; Except.ok (acc ++ [(ld.name, v)])) acc) from
    H _ _
  intro ls
  induction ls with
  | nil => intro acc; exact rel_eq_refl _
  | cons ld ls ih =>
    intro acc
    simp only [List.foldlM_cons]
    refine rel_bind (r := Eq) (rel_bind ((R.st acc).evalExpr ld.init) fun a _ h => ?_) fun a _ h => ?_
    · subst h; exact rel_eq_refl _
    · subst h; exact ih a

/-! ## Allocation -/

theorem StR.allocReq (R : StR K E s b) (p : Program) (t : Ty) (n : Option Index) :
    allocReq p b t n = allocReq p s t n := by
  cases n <;> simp only [CSubset.allocReq, R.evalIndex]

/-- **A fresh block.** Both stores get it, at the same identity, which the
relation selects (`fresh`). -/
theorem StR.allocBlock (R : StR K E s b) (v : Value) (ev : AllocEv) :
    StR K E { (s.allocBlock v).1 with ah := ev :: s.ah } { (b.allocBlock v).1 with ah := ev :: s.ah } := by
  have hk : K s.next = true := R.fresh _ (Nat.le_refl _)
  refine ⟨R.glb, R.loc, by simp only [Store.allocBlock, R.next], rfl, R.al, R.ro, fun y hy => ?_,
    fun y => ?_, fun y hy => R.fresh y ?_⟩
  · have hne : s.next ≠ y := fun e => by rw [← e, hk] at hy; cases hy
    simp only [Store.allocBlock, Heap.get?, hne, if_false]; exact R.out y hy
  · simp only [Store.allocBlock, Heap.get?, R.next]
    by_cases e : s.next = y
    · subst e; simp [hk]
    · simp only [e, if_false]; exact R.hp y
  · simp only [Store.allocBlock] at hy; omega

/-- **A free.** A block the smaller store holds is one the relation selects,
so both stores drop it. -/
theorem StR.freeBlock (R : StR K E s b) {x : Nat} (hx : K x = true) (ev : AllocEv) :
    StR K E { s.freeBlock x with ah := ev :: s.ah } { b.freeBlock x with ah := ev :: s.ah } := by
  have hf : ∀ (h : Heap) y, Heap.get? (h.filter (fun kv => !(kv.1 == x))) y =
      if y = x then none else h.get? y := by
    intro h y
    rw [heap_get?_filter (fun k => !(k == x)) h y]
    by_cases e : y = x <;> simp [e]
  refine ⟨R.glb, R.loc, R.next, rfl, R.al, R.ro, fun y hy => ?_, fun y => ?_, R.fresh⟩
  · simp only [Store.freeBlock, hf]; split
    · rfl
    · exact R.out y hy
  · simp only [Store.freeBlock, hf]
    by_cases e : y = x
    · subst e; simp [hx]
    · simp only [e, if_false]; exact R.hp y

/-! ## Statements -/

/-- The related outcomes of two runs. -/
def OutR (K : Nat → Bool) (E : Nat → Option Value) (x : Store × Outcome) (y : Store × Outcome) :
    Prop :=
  StR K E x.1 y.1 ∧ x.2 = y.2

/-- Two callees that run related stores to related outcomes, on statements
without host calls (the relation says nothing about the trace and the host,
on which a host call depends). -/
def CalleeR (K : Nat → Bool) (E : Nat → Option Value)
    (c₁ c₂ : Stmt → Store → Except Err (Store × Outcome)) : Prop :=
  ∀ st, st.hostFree = true → ∀ s b, StR K E s b → Rel (OutR K E) (c₁ st s) (c₂ st b)

theorem forLoop_frame {B₁ B₂ : Store → Except Err (Store × Outcome)} {x : Ident}
    (hB : ∀ s b, StR K E s b → Rel (OutR K E) (B₁ s) (B₂ b)) :
    ∀ (rem i : Nat) (s b : Store), StR K E s b →
      Rel (OutR K E) (forLoop B₁ x i rem s) (forLoop B₂ x i rem b)
  | 0, i, s, b, R => by
    simp only [forLoop]; exact rel_ok ⟨R.setLocal _ _, rfl⟩
  | rem + 1, i, s, b, R => by
    simp only [forLoop]
    refine rel_bind (hB _ _ (R.setLocal _ _)) fun a c h => ?_
    obtain ⟨R1, ho⟩ := h
    obtain ⟨s1, o⟩ := a
    obtain ⟨b1, o'⟩ := c
    simp only at ho R1; subst ho
    cases o with
    | normal => exact forLoop_frame hB rem (i + 1) s1 b1 R1
    | ret v => exact rel_ok ⟨R1, rfl⟩

theorem forLoopW_frame {B₁ B₂ : Store → Except Err (Store × Outcome)} {g : Expr} {x : Ident}
    (hB : ∀ s b, StR K E s b → Rel (OutR K E) (B₁ s) (B₂ b)) :
    ∀ (rem i : Nat) (s b : Store), StR K E s b →
      Rel (OutR K E) (forLoopW B₁ g x i rem s) (forLoopW B₂ g x i rem b)
  | 0, i, s, b, R => by
    simp only [forLoopW]; exact rel_ok ⟨R.setLocal _ _, rfl⟩
  | rem + 1, i, s, b, R => by
    simp only [forLoopW]
    have R0 := R.setLocal x (.u32 (UInt32.ofNat i))
    refine rel_bind (R0.evalExpr g) fun v _ h => ?_
    subst h
    cases v with
    | bool y =>
      cases y with
      | false => exact rel_ok ⟨R0, rfl⟩
      | true =>
        refine rel_bind (hB _ _ R0) fun a c h => ?_
        obtain ⟨R1, ho⟩ := h
        obtain ⟨s1, o⟩ := a
        obtain ⟨b1, o'⟩ := c
        simp only at ho R1; subst ho
        cases o with
        | normal => exact forLoopW_frame hB rem (i + 1) s1 b1 R1
        | ret v => exact rel_ok ⟨R1, rfl⟩
    | _ => exact rel_error _ _

theorem execAt_frame {p : Program} {c₁ c₂ : Stmt → Store → Except Err (Store × Outcome)}
    (hp : p.hostFree = true) (hc : CalleeR K E c₁ c₂) : ∀ (st : Stmt), st.hostFree = true →
      ∀ (s b : Store), StR K E s b → Rel (OutR K E) (execAt p c₁ st s) (execAt p c₂ st b)
  | .skip, _, s, b, R => by simp only [execAt]; exact rel_ok ⟨R, rfl⟩
  | .assign l e, _, s, b, R => by
    simp only [execAt]
    refine rel_bind (R.resolve l) fun a _ h => ?_
    subst h
    refine rel_bind (R.evalExpr e) fun v _ h => ?_
    subst h
    refine rel_bind (R.writeLoc a v) fun s' b' R' => ?_
    exact rel_ok ⟨R', rfl⟩
  | .seq s₁ s₂, hs, s, b, R => by
    simp only [Stmt.hostFree, Bool.and_eq_true] at hs
    simp only [execAt]
    refine rel_bind (execAt_frame hp hc s₁ hs.1 s b R) fun a c h => ?_
    obtain ⟨R1, ho⟩ := h
    obtain ⟨s1, o⟩ := a
    obtain ⟨b1, o'⟩ := c
    simp only at ho R1; subst ho
    cases o with
    | normal => exact execAt_frame hp hc s₂ hs.2 s1 b1 R1
    | ret v => exact rel_ok ⟨R1, rfl⟩
  | .cond e s₁ s₂, hs, s, b, R => by
    simp only [Stmt.hostFree, Bool.and_eq_true] at hs
    simp only [execAt]
    refine rel_bind (R.evalExpr e) fun a _ h => ?_
    subst h
    cases a with
    | bool x =>
      cases x
      · exact execAt_frame hp hc s₂ hs.2 s b R
      · exact execAt_frame hp hc s₁ hs.1 s b R
    | _ => exact rel_error _ _
  | .forN x i body, hs, s, b, R => by
    simp only [Stmt.hostFree] at hs
    simp only [execAt, R.evalIndex]
    refine rel_bind (rel_eq_refl _) fun n _ h => ?_
    subst h
    exact forLoop_frame (fun s b R => execAt_frame hp hc body hs s b R) n 0 s b R
  | .forW x i g body, hs, s, b, R => by
    simp only [Stmt.hostFree] at hs
    simp only [execAt, R.evalIndex]
    refine rel_bind (rel_eq_refl _) fun n _ h => ?_
    subst h
    exact forLoopW_frame (fun s b R => execAt_frame hp hc body hs s b R) n 0 s b R
  | .ret none, _, s, b, R => by simp only [execAt]; exact rel_ok ⟨R, rfl⟩
  | .ret (some e), _, s, b, R => by
    simp only [execAt]
    refine rel_bind (R.evalExpr e) fun v _ h => ?_
    subst h
    exact rel_ok ⟨R, rfl⟩
  -- A trap stops both runs with the same error, whatever the memory: no
  -- `.ok` on the small side, so nothing to relate.
  | .trap k, _, s, b, R => by simp only [execAt]; exact rel_error _ _
  | .alloc x t n, _, s, b, R => by
    simp only [execAt, R.allocReq, R.next, R.ah]
    refine rel_bind (rel_eq_refl _) fun rv _ h => ?_
    subst h
    obtain ⟨r, v⟩ := rv
    simp only
    have hgr : b.al.grant s.ah r = s.al.grant s.ah r := by rw [R.al]
    rw [hgr]
    by_cases hg : s.al.grant s.ah r = true
    · rw [if_pos hg, if_pos hg]
      exact rel_bind ((R.allocBlock v (.alloc r s.next)).writeLoc _ _) fun _ _ R' => rel_ok ⟨R', rfl⟩
    · rw [if_neg hg, if_neg hg]
      have R1 : StR K E { s with ah := .refuse r :: s.ah }
          { b with next := s.next, ah := .refuse r :: s.ah } :=
        ⟨R.glb, R.loc, rfl, rfl, R.al, R.ro, R.out, R.hp, R.fresh⟩
      exact rel_bind (r := StR K E) (R1.writeLoc _ _) fun _ _ R' => rel_ok ⟨R', rfl⟩
  | .free x _, _, s, b, R => by
    intro a h
    simp only [execAt] at h ⊢
    rw [R.getLocal]
    split at h
    · rename_i bk hx
      split at h
      · rename_i v hv
        cases h
        have hk : K bk = true := by
          cases e : K bk
          · rw [R.out bk e] at hv; cases hv
          · rfl
        have hb : b.hp.get? bk = s.hp.get? bk := by rw [R.hp bk, if_pos hk]
        rw [hb, hv, R.ah]
        exact ⟨_, rfl, R.freeBlock hk _, rfl⟩
      · cases h
    all_goals cases h
  -- No host call: the relation does not carry the trace and the host.
  | .host _ _ _, hs, _, _, _ => by simp [Stmt.hostFree] at hs
  | .call dst f args, _, s, b, R => by
    simp only [execAt]
    refine rel_bind_ok (rel_eq_refl _) fun fd _ hfd h => ?_
    subst h
    have hfb : fd.body.hostFree = true := by
      simp only [Program.hostFree, List.all_eq_true] at hp; exact hp fd (lookupFun_mem hfd)
    refine rel_bind (R.mapM_evalExpr args) fun vs _ h => ?_
    subst h
    refine rel_bind (R.toMem.buildFrame fd vs) fun fr _ h => ?_
    subst h
    refine rel_bind (hc fd.body hfb _ _ (R.toMem.st fr)) fun a c h => ?_
    obtain ⟨R1, ho⟩ := h
    obtain ⟨s1, o⟩ := a
    obtain ⟨b1, o'⟩ := c
    simp only at ho R1; subst ho
    have R2 : StR K E (s1.toMem.toStore s.loc) (b1.toMem.toStore b.loc) := by
      rw [R.loc]; exact R1.withLoc s.loc
    cases dst with
    | none => exact rel_ok ⟨R2, rfl⟩
    | some x =>
      cases o with
      | normal => exact rel_error _ _
      | ret v =>
        cases v with
        | none => exact rel_error _ _
        | some v =>
          simp only
          refine rel_bind (R2.writeLoc (.lcl x) v) fun s3 b3 R3 => ?_
          exact rel_ok ⟨R3, rfl⟩

theorem execStmt_frame {p : Program} (hp : p.hostFree = true) :
    ∀ (d : Nat), CalleeR K E (execStmt p d) (execStmt p d)
  | 0 => fun st hs s b R => by
    simp only [execStmt]
    exact execAt_frame hp (fun _ _ _ _ _ => rel_error _ _) st hs s b R
  | d + 1 => fun st hs s b R => by
    simp only [execStmt]
    exact execAt_frame hp (execStmt_frame hp d) st hs s b R

/-! ## Calls -/

/-- **The frame rule for a call.** A call that returns on memory `ms`
returns the same value on any memory `mb` that is `ms` plus extra blocks,
and leaves the extra blocks untouched. For a program without host calls
(the container templates): a host call's result depends on the trace and the host,
which the relation does not carry. -/
theorem callAt_frame {p : Program} (hp : p.hostFree = true) {d : Nat} {ms mb ms' : Mem} {f : Ident}
    {args : List Value} {v : Option Value} (R : MR K E ms mb) (h : callAt p d ms f args = .ok (ms', v)) :
    ∃ mb', callAt p d mb f args = .ok (mb', v) ∧ MR K E ms' mb' := by
  have H : Rel (fun (x y : Mem × Option Value) => MR K E x.1 y.1 ∧ x.2 = y.2)
      (callAt p d ms f args) (callAt p d mb f args) := by
    simp only [callAt]
    refine rel_bind_ok (rel_eq_refl _) fun fd _ hfd h => ?_
    subst h
    have hfb : fd.body.hostFree = true := by
      simp only [Program.hostFree, List.all_eq_true] at hp; exact hp fd (lookupFun_mem hfd)
    refine rel_bind (R.buildFrame fd args) fun fr _ h => ?_
    subst h
    refine rel_bind (execStmt_frame hp d fd.body hfb _ _ (R.st fr)) fun a c h => ?_
    obtain ⟨R1, ho⟩ := h
    obtain ⟨s1, o⟩ := a
    obtain ⟨b1, o'⟩ := c
    simp only at ho R1; subst ho
    cases o with
    | normal => exact rel_ok ⟨R1.toMem, rfl⟩
    | ret v => exact rel_ok ⟨R1.toMem, rfl⟩
  obtain ⟨⟨mb', v'⟩, hb, R', hv⟩ := H _ h
  simp only at hv R'
  subst hv
  exact ⟨mb', hb, R'⟩

/-! ## Restricting a memory -/

/-- Memory `m` with only the blocks `K` selects. -/
def restrict (m : Mem) (K : Nat → Bool) : Mem := { m with hp := m.hp.filter (fun kv => K kv.1) }

/-- The blocks `restrict m K` leaves out. -/
def rest (m : Mem) (K : Nat → Bool) : Nat → Option Value :=
  fun x => if K x = true then none else m.hp.get? x

theorem restrict_get? (m : Mem) (K : Nat → Bool) (x : Nat) :
    (restrict m K).hp.get? x = if K x = true then m.hp.get? x else none :=
  heap_get?_filter K m.hp x

/-- A memory `m₂` that agrees with `m` on the globals, the counter, the
allocator and the blocks `K` selects is `restrict m K` plus its own other
blocks, when `K` selects every identity not yet issued. -/
theorem MR.restrict_of {m m₂ : Mem} {K : Nat → Bool} (hg : m₂.glb = m.glb) (hn : m₂.next = m.next)
    (ha : m₂.ah = m.ah) (hal : m₂.al = m.al) (hfr : ∀ x, m.next ≤ x → K x = true)
    (hK : ∀ x, K x = true → m₂.hp.get? x = m.hp.get? x) (hro : m₂.ro = m.ro := by rfl) :
    MR K (rest m₂ K) (restrict m K) m₂ where
  glb := hg
  next := hn
  ah := ha
  al := hal
  ro := hro
  out x hx := by rw [restrict_get?]; simp [hx]
  hp x := by
    rw [restrict_get?]
    by_cases hk : K x = true
    · simp [hk, hK x hk]
    · simp [hk, Frame.rest]
  fresh := hfr

theorem MR.restrict (m : Mem) (K : Nat → Bool) (hfr : ∀ x, m.next ≤ x → K x = true) :
    MR K (rest m K) (restrict m K) m :=
  MR.restrict_of rfl rfl rfl rfl hfr fun _ _ => rfl

/-- **A call on the restricted memory is the call on every memory that
agrees with it there.** Let `K` select every identity not yet issued. If the
call returns on `restrict m K`, then on every memory `m₂` with `m`'s
globals, counter, allocator and blocks where `K` holds (`m` itself, or `m`
after any writes to other blocks) it returns the same value; afterwards the
blocks `K` selects are the restricted run's, and every other block of `m₂`
is what it was. The blocks the call allocated are among those `K` selects. -/
theorem callAt_split {p : Program} (hp : p.hostFree = true) {d : Nat} {m m₂ ms' : Mem} {f : Ident}
    {args : List Value} {v : Option Value} {K : Nat → Bool}
    (hfr : ∀ x, m.next ≤ x → K x = true)
    (h : callAt p d (restrict m K) f args = .ok (ms', v))
    (hg : m₂.glb = m.glb) (hn : m₂.next = m.next) (ha : m₂.ah = m.ah) (hal : m₂.al = m.al)
    (hK : ∀ x, K x = true → m₂.hp.get? x = m.hp.get? x) (hro : m₂.ro = m.ro := by rfl) :
    ∃ m', callAt p d m₂ f args = .ok (m', v) ∧ m'.glb = ms'.glb ∧ m'.next = ms'.next ∧
      m'.ah = ms'.ah ∧ m'.al = ms'.al ∧
      (∀ x, K x = false → ms'.hp.get? x = none) ∧
      (∀ x, K x = true → m'.hp.get? x = ms'.hp.get? x) ∧
      (∀ x, K x = false → m'.hp.get? x = m₂.hp.get? x) := by
  obtain ⟨m', hc, R⟩ := callAt_frame hp (MR.restrict_of hg hn ha hal hfr hK hro) h
  refine ⟨m', hc, R.glb, R.next, R.ah, R.al, R.out, fun x hx => by rw [R.hp x, if_pos hx],
    fun x hx => ?_⟩
  rw [R.hp x]; simp [hx, Frame.rest]

end Amcc.Logic.Frame
