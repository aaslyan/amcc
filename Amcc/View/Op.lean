import Amcc.View.Frame

/-!
# An operation on one index instance

`op_frame` is the one frame theorem of the view: an operation that changes
index `k` at owner `o` only, writing the owner's names of `k`, the names `k`
writes on some of its rows `R`, and `k`'s blocks at `o`, keeps every other
part of `Abs`. Given the new representation at `(k, o)` and the readiness of
the rows that left, memory holds the database with that one list replaced.
Insert and remove (`Amcc/View/Ix*.lean`) are its two instances.

What keeps the parts apart is the schema's names (`NamesOk`, decided per
schema): different indexes use different names, an index's owner names are
not its row names, no index name is a value field or an inline array, and
the pools' head names are not index names.
-/

namespace Amcc.View

open CSubset Amcc.Logic Amcc.Gen Amcc.Gen.Xref
open Amcc.Gen.Tpool (rowP)

/-- `s` with index `k`'s list at `o` replaced by `l`, its room set to `c`, and its backing block set to `b`. -/
def State.setIxCB {np ni : Nat} (s : State np ni) (k : Fin ni) (o : Obj) (l : List Nat) (c : Nat)
    (b : Option Nat) : State np ni :=
  { s with ix   := fun k' o' => if k' = k ∧ o' = o then l else s.ix k' o',
           cap  := fun k' o' => if k' = k ∧ o' = o then c else s.cap k' o',
           iblk := fun k' o' => if k' = k ∧ o' = o then b else s.iblk k' o' }

/-- `s` with index `k`'s list at `o` replaced by `l` and its room there set to `c`. -/
def State.setIxC {np ni : Nat} (s : State np ni) (k : Fin ni) (o : Obj) (l : List Nat) (c : Nat) : State np ni :=
  { s with ix := fun k' o' => if k' = k ∧ o' = o then l else s.ix k' o',
           cap := fun k' o' => if k' = k ∧ o' = o then c else s.cap k' o' }

theorem State.setIxC_eq_setIxCB {np ni : Nat} (s : State np ni) (k : Fin ni) (o : Obj) (l : List Nat) (c : Nat) :
    s.setIxC k o l c = s.setIxCB k o l c (s.iblk k o) := by
  cases s; simp only [State.setIxC, State.setIxCB, State.mk.injEq, true_and, and_true]
  funext k' o'
  split
  · next h => obtain ⟨rfl, rfl⟩ := h; rfl
  · rfl

/-- `s` with index `k`'s list at `o` replaced by `l`. -/
def State.setIx {np ni : Nat} (s : State np ni) (k : Fin ni) (o : Obj) (l : List Nat) : State np ni :=
  s.setIxC k o l (s.cap k o)

@[simp] theorem State.setIxCB_live {np ni : Nat} (s : State np ni) (k : Fin ni) (o : Obj)
    (l : List Nat) (c : Nat) (b : Option Nat) :
    (s.setIxCB k o l c b).live = s.live := rfl
@[simp] theorem State.setIxCB_free {np ni : Nat} (s : State np ni) (k : Fin ni) (o : Obj)
    (l : List Nat) (c : Nat) (b : Option Nat) :
    (s.setIxCB k o l c b).free = s.free := rfl
@[simp] theorem State.setIxCB_val {np ni : Nat} (s : State np ni) (k : Fin ni) (o : Obj)
    (l : List Nat) (c : Nat) (b : Option Nat) :
    (s.setIxCB k o l c b).val = s.val := rfl
@[simp] theorem State.setIxCB_sval {np ni : Nat} (s : State np ni) (k : Fin ni) (o : Obj)
    (l : List Nat) (c : Nat) (b : Option Nat) :
    (s.setIxCB k o l c b).sval = s.sval := rfl
@[simp] theorem State.setIxCB_self {np ni : Nat} (s : State np ni) (k : Fin ni) (o : Obj)
    (l : List Nat) (c : Nat) (b : Option Nat) :
    (s.setIxCB k o l c b).ix k o = l := by simp [State.setIxCB]
@[simp] theorem State.setIxCB_capSelf {np ni : Nat} (s : State np ni) (k : Fin ni) (o : Obj)
    (l : List Nat) (c : Nat) (b : Option Nat) :
    (s.setIxCB k o l c b).cap k o = c := by simp [State.setIxCB]
@[simp] theorem State.setIxCB_iblkSelf {np ni : Nat} (s : State np ni) (k : Fin ni) (o : Obj)
    (l : List Nat) (c : Nat) (b : Option Nat) :
    (s.setIxCB k o l c b).iblk k o = b := by simp [State.setIxCB]
theorem State.setIxCB_other {np ni : Nat} (s : State np ni) {k k' : Fin ni} {o o' : Obj}
    (l : List Nat) (c : Nat) (b : Option Nat) (h : ¬ (k' = k ∧ o' = o)) :
    (s.setIxCB k o l c b).ix k' o' = s.ix k' o' := by simp [State.setIxCB, h]
theorem State.setIxCB_capOther {np ni : Nat} (s : State np ni) {k k' : Fin ni} {o o' : Obj}
    (l : List Nat) (c : Nat) (b : Option Nat) (h : ¬ (k' = k ∧ o' = o)) :
    (s.setIxCB k o l c b).cap k' o' = s.cap k' o' := by simp [State.setIxCB, h]
theorem State.setIxCB_iblkOther {np ni : Nat} (s : State np ni) {k k' : Fin ni} {o o' : Obj}
    (l : List Nat) (c : Nat) (b : Option Nat) (h : ¬ (k' = k ∧ o' = o)) :
    (s.setIxCB k o l c b).iblk k' o' = s.iblk k' o' := by simp [State.setIxCB, h]

@[simp] theorem State.setIxC_live {np ni : Nat} (s : State np ni) (k : Fin ni) (o : Obj) (l : List Nat) (c : Nat) :
    (s.setIxC k o l c).live = s.live := rfl
@[simp] theorem State.setIxC_val {np ni : Nat} (s : State np ni) (k : Fin ni) (o : Obj) (l : List Nat) (c : Nat) :
    (s.setIxC k o l c).val = s.val := rfl
@[simp] theorem State.setIxC_self {np ni : Nat} (s : State np ni) (k : Fin ni) (o : Obj) (l : List Nat) (c : Nat) :
    (s.setIxC k o l c).ix k o = l := by simp [State.setIxC]
theorem State.setIxC_other {np ni : Nat} (s : State np ni) {k k' : Fin ni} {o o' : Obj} (l : List Nat) (c : Nat)
    (h : ¬ (k' = k ∧ o' = o)) : (s.setIxC k o l c).ix k' o' = s.ix k' o' := by simp [State.setIxC, h]
theorem State.setIxC_capOther {np ni : Nat} (s : State np ni) {k k' : Fin ni} {o o' : Obj} (l : List Nat) (c : Nat)
    (h : ¬ (k' = k ∧ o' = o)) : (s.setIxC k o l c).cap k' o' = s.cap k' o' := by simp [State.setIxC, h]
@[simp] theorem State.setIxC_iblk {np ni : Nat} (s : State np ni) (k k' : Fin ni) (o o' : Obj) (l : List Nat) (c : Nat) :
    (s.setIxC k o l c).iblk k' o' = s.iblk k' o' := rfl

@[simp] theorem State.setIx_live {np ni : Nat} (s : State np ni) (k : Fin ni) (o : Obj) (l : List Nat) :
    (s.setIx k o l).live = s.live := rfl
@[simp] theorem State.setIx_val {np ni : Nat} (s : State np ni) (k : Fin ni) (o : Obj) (l : List Nat) :
    (s.setIx k o l).val = s.val := rfl
@[simp] theorem State.setIx_self {np ni : Nat} (s : State np ni) (k : Fin ni) (o : Obj) (l : List Nat) :
    (s.setIx k o l).ix k o = l := by simp [State.setIx, State.setIxC]
theorem State.setIx_other {np ni : Nat} (s : State np ni) {k k' : Fin ni} {o o' : Obj} (l : List Nat)
    (h : ¬ (k' = k ∧ o' = o)) : (s.setIx k o l).ix k' o' = s.ix k' o' := by simp [State.setIx, State.setIxC, h]

theorem nodup_of_flatMap {α β : Type} {f : α → List β} {x : α} :
    ∀ {l : List α}, x ∈ l → (l.flatMap f).Nodup → (f x).Nodup
  | z :: l, hx, h => by
    rw [List.flatMap_cons, List.nodup_append] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact nodup_of_flatMap hx h.2.1

theorem flatMap_apart {α β : Type} {f : α → List β} {x y : α} {a : β} :
    ∀ {l : List α}, x ∈ l → y ∈ l → x ≠ y → (l.flatMap f).Nodup → a ∈ f x → a ∈ f y → False
  | z :: l, hx, hy, hne, h, ha, hb => by
    rw [List.flatMap_cons, List.nodup_append] at h
    obtain ⟨-, hl, hd⟩ := h
    rcases List.mem_cons.mp hx with ex | hx' <;> rcases List.mem_cons.mp hy with ey | hy'
    · exact hne (ex.trans ey.symm)
    · subst ex; exact hd a ha a (List.mem_flatMap.mpr ⟨y, hy', hb⟩) rfl
    · subst ey; exact hd a hb a (List.mem_flatMap.mpr ⟨x, hx', ha⟩) rfl
    · exact flatMap_apart hx' hy' hne hl ha hb

namespace VSch

variable {p : Program} (V : VSch p)

/-- Every value field's name. -/
def valNames : List Ident :=
  V.rootVals ++
  V.rootInls.flatMap (fun a => V.rootInlVals a.1) ++
  V.rootSubs.flatMap V.rootSubVals ++
  (List.finRange V.np).flatMap fun t =>
    V.rowVals t ++
    (V.inls t).flatMap (fun a => V.inlVals t a.1) ++
    (V.subs t).flatMap (V.subVals t)

/-- Every inline array's name (on the root and on all pools). -/
def inlNames : List Ident :=
  V.rootInls.map (·.1) ++ (List.finRange V.np).flatMap (fun t => (V.inls t).map (·.1))

/-- Every embedded struct field name (the last step of every chain in `rootSubs` and `subs`). -/
def subNames : List Ident :=
  (V.rootSubs ++ (List.finRange V.np).flatMap V.subs).filterMap List.getLast?

/-- Every non-empty prefix of every declared embedded struct chain is also declared. -/
def SubPref : Prop :=
  (∀ p ∈ V.rootSubs, p ≠ [] ∧ ∀ q, q ≠ [] → q.isPrefixOf p = true → q ∈ V.rootSubs) ∧
  (∀ t, ∀ p ∈ V.subs t, p ≠ [] ∧ ∀ q, q ≠ [] → q.isPrefixOf p = true → q ∈ V.subs t)

/-- Owner kind `w` refers to a declared inline array or embedded struct chain. -/
def OwnDeclared : Own V.np → Prop
  | .root          => True
  | .rootInl f n   => (f, n) ∈ V.rootInls
  | .rootSub f fs  => (f :: fs) ∈ V.rootSubs
  | .rows _        => True
  | .inl t f n     => (f, n) ∈ V.inls t
  | .sub t f fs    => (f :: fs) ∈ V.subs t

/-- Two owner kinds never name the same object: different pools, inline arrays, or sub-struct chains. -/
def ownApartK (w w' : Own V.np) : Bool :=
  match w, w' with
  | .root, .root => false
  | .rootInl a _, .rootInl a' _ => a != a'
  | .rootSub f fs, .rootSub f' fs' => f != f' || fs != fs'
  | .rows t, .rows t' => t != t'
  | .inl t a _, .inl t' a' _ => t != t' || a != a'
  | .sub t f fs, .sub t' f' fs' => t != t' || f != f' || fs != fs'
  | _, _ => true

/-- Two indexes' owners are never the same object. -/
def ownApart (k k' : Fin V.ni) : Bool := V.ownApartK (V.own k) (V.own k')

/-- **The schema's names keep its parts apart.** -/
structure NamesOk : Prop where
  poolOrd : V.PoolOrd
  subPref : V.SubPref
  poolOwnDecl : ∀ t, V.OwnDeclared (V.poolOwn t)
  ownDecl : ∀ k, V.OwnDeclared (V.own k)
  tOwnDecl : ∀ c w, (c, w) ∈ V.tarys → V.OwnDeclared w
  ixx : ∀ k k', k ≠ k' → ∀ f, (f ∈ (V.ix k).on ∨ f ∈ (V.ix k).wn) → f ∉ (V.ix k').rn
  ixxW : ∀ k k', k ≠ k' → ∀ f ∈ (V.ix k).wn, f ∉ (V.ix k').on
  /-- Two indexes share an owner name only when their owners are never the same object. -/
  ixxO : ∀ k k', k ≠ k' → ∀ f ∈ (V.ix k).on, f ∈ (V.ix k').on → V.ownApart k k' = true
  onrn : ∀ k, ∀ f ∈ (V.ix k).on, f ∉ (V.ix k).rn
  wnrn : ∀ k, ∀ f ∈ (V.ix k).wn, f ∈ (V.ix k).rn
  vals : ∀ k f, (f ∈ (V.ix k).on ∨ f ∈ (V.ix k).wn) → f ∉ V.valNames
  inlI : ∀ k f, (f ∈ (V.ix k).on ∨ f ∈ (V.ix k).rn) → f ∉ V.inlNames
  subI : ∀ k f, (f ∈ (V.ix k).on ∨ f ∈ (V.ix k).rn) → f ∉ V.subNames
  /-- The root's value fields are not named like its own inline arrays or embedded structs. -/
  inlVRoot : ∀ g ∈ V.rootVals, ∀ n, (g, n) ∉ V.rootInls
  subVRoot : ∀ g ∈ V.rootVals, [g] ∉ V.rootSubs
  subVRootSub : ∀ p ∈ V.rootSubs, ∀ g ∈ V.rootSubVals p, (p ++ [g]) ∉ V.rootSubs
  /-- A row's value fields are not named like its own inline arrays or embedded structs. -/
  inlVRow : ∀ t g, g ∈ V.rowVals t → ∀ n, (g, n) ∉ V.inls t
  subVRow : ∀ t g, g ∈ V.rowVals t → [g] ∉ V.subs t
  subVRowSub : ∀ t, ∀ p ∈ V.subs t, ∀ g ∈ V.subVals t p, (p ++ [g]) ∉ V.subs t
  free : ∀ k t, Tpool.freeF (V.pool t) ∉ (V.ix k).on
  freeR : ∀ k t, Tpool.freeF (V.pool t) ∉ (V.ix k).rn
  freeInl : ∀ t, Tpool.freeF (V.pool t) ∉ V.inlNames
  freeSub : ∀ t, Tpool.freeF (V.pool t) ∉ V.subNames
  root : ∀ k, V.own k = .root → (V.ixc k).glob = some V.g
  nonroot : ∀ k, V.own k ≠ .root → (V.ixc k).glob = none
  inlElem : ∀ k t f n, V.own k = .inl t f n → V.elem k ≠ t
  subElem : ∀ k t f fs, V.own k = .sub t f fs → V.elem k ≠ t
  /-- An ordered index reads its key. -/
  keyIn : ∀ k f, V.keyF k = some f → f ∈ (V.ix k).rn
  /-- No value field is a pool's head. -/
  freeV : ∀ t, Tpool.freeF (V.pool t) ∉ V.valNames
  /-- An array's owner fields are no other part's names. -/
  tnames : ∀ c w, (c, w) ∈ V.tarys → ∀ f, (f = Tary.nF c ∨ f = Tary.mF c ∨ f = Tary.eF c) →
    f ∉ V.inlNames ∧ f ∉ V.subNames ∧ f ∉ V.valNames ∧ f ∉ V.A ∧ (∀ k, f ∉ (V.ix k).on ∧ f ∉ (V.ix k).wn) ∧
      ∀ t, f ≠ Tpool.freeF (V.pool t)
  tnamesR : ∀ c w, (c, w) ∈ V.tarys → ∀ f, (f = Tary.nF c ∨ f = Tary.mF c ∨ f = Tary.eF c) →
    ∀ k, f ∉ (V.ix k).rn
  tdist : ∀ c w c' w', (c, w) ∈ V.tarys → (c', w') ∈ V.tarys → c ≠ c' →
    ∀ f, (f = Tary.nF c ∨ f = Tary.mF c ∨ f = Tary.eF c) → f ≠ Tary.nF c' ∧ f ≠ Tary.mF c' ∧ f ≠ Tary.eF c'
  /-- An array's elements have a leaf named unlike any index's block records. -/
  tleaf : ∀ c w, (c, w) ∈ V.tarys → ∃ z ∈ Tpool.Zw V.structs c.elem, ∃ st g, z.1 = st ++ [.fld g] ∧ g ∉ V.A
  /-- Tracked `Smallstr` fields `(f, N)` and their count byte `n_f` are disjoint from
  inline arrays, embedded structs, value fields of the same pool, index owner/written names,
  pool free/next pointers, and `Tary` owner fields. -/
  strDisj : ∀ t f N, (f, N) ∈ V.strFlds t → ∀ g, (g = f ∨ g = Smallstr.cntF f) →
    g ∉ V.inlNames ∧ g ∉ V.subNames ∧ g ∉ V.rowVals t ∧
    (∀ k, g ∉ (V.ix k).on ∧ g ∉ (V.ix k).wn) ∧
    (∀ t', g ≠ Tpool.freeF (V.pool t') ∧ g ≠ Tpool.nextF (V.pool t')) ∧
    (∀ c w, (c, w) ∈ V.tarys → g ≠ Tary.nF c ∧ g ≠ Tary.mF c ∧ g ≠ Tary.eF c)
  /-- Tracked `Smallstr` fields on pool `t` have distinct names, and none collides with another's count byte. -/
  strPairDisj : ∀ t, ((V.strFlds t).map Prod.fst).Nodup ∧
    ∀ f N f' N', (f, N) ∈ V.strFlds t → (f', N') ∈ V.strFlds t → f ≠ Smallstr.cntF f'
  /-- Any index on pool `t` that reads a tracked `Smallstr` field `f` or its count byte `n_f`
  must have `strKey = some f`. -/
  strIxRn : ∀ t f N, (f, N) ∈ V.strFlds t → ∀ k, V.elem k = t →
    (f ∈ (V.ix k).rn ∨ Smallstr.cntF f ∈ (V.ix k).rn) → (V.ix k).strKey = some f

/-- `a` is an inline array of the root global or of a live row at root `r`. -/
def InlAt (s : State V.np V.ni) (r : Root) (a : Ident) : Prop :=
  (r = .glob V.g ∧ ∃ n, (a, n) ∈ V.rootInls) ∨
  (∃ t, ∃ b ∈ V.allLive s t, r = .blk b ∧ ∃ n, (a, n) ∈ V.inls t)

/-- `p` is a declared embedded struct chain of the root global or of a live row at root `r`. -/
def SubAt (s : State V.np V.ni) (r : Root) (p : List Ident) : Prop :=
  (r = .glob V.g ∧ p ∈ V.rootSubs) ∨
  (∃ t, ∃ b ∈ V.allLive s t, r = .blk b ∧ p ∈ V.subs t)

/-- An inline element is an element of a declared inline array. -/
def InlOk (s : State V.np V.ni) (y : Obj) : Prop := ∀ r a i, y = .inl r a i → V.InlAt s r a

/-- An embedded struct object has a declared embedded struct chain. -/
def SubOk (s : State V.np V.ni) (y : Obj) : Prop := ∀ r f fs, y = .sub r f fs → V.SubAt s r (f :: fs)

/-- An object is well-nested (declared inline array and declared embedded struct chain). -/
def ObjOk (s : State V.np V.ni) (y : Obj) : Prop := V.InlOk s y ∧ V.SubOk s y

/-- A field of `x` is not a declared inline array of `x`. -/
def NotInl (s : State V.np V.ni) (x : Obj) (f : Ident) : Prop := ∀ r, x = Obj.base r → ¬ V.InlAt s r f

/-- A field of `x` is not a declared embedded struct field of `x`. -/
def NotSub (s : State V.np V.ni) (x : Obj) (f : Ident) : Prop :=
  (∀ r, x = Obj.base r → ¬ V.SubAt s r [f]) ∧
  (∀ r f1 fs1, x = .sub r f1 fs1 → ¬ V.SubAt s r (f1 :: fs1 ++ [f]))

/-- A field of `x` is neither a declared inline array nor a declared embedded struct field of `x`. -/
def NotNest (s : State V.np V.ni) (x : Obj) (f : Ident) : Prop := V.NotInl s x f ∧ V.NotSub s x f

theorem inlAt_name {s : State V.np V.ni} {r : Root} {a : Ident} (h : V.InlAt s r a) : a ∈ V.inlNames := by
  unfold inlNames
  rcases h with ⟨-, n, hn⟩ | ⟨t, _, -, -, n, hn⟩
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨(a, n), hn, rfl⟩)
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, List.mem_finRange t, List.mem_map.mpr ⟨(a, n), hn, rfl⟩⟩)

theorem subAt_last_name {s : State V.np V.ni} {r : Root} {p : List Ident} {f : Ident}
    (h : V.SubAt s r p) (hl : p.getLast? = some f) : f ∈ V.subNames := by
  unfold subNames
  refine List.mem_filterMap.mpr ⟨p, ?_, hl⟩
  rcases h with ⟨-, hp⟩ | ⟨t, _, -, -, hp⟩
  · exact List.mem_append_left _ hp
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, List.mem_finRange t, hp⟩)

theorem subAt_prefix (hP : V.SubPref) {s : State V.np V.ni} {r : Root} {p q : List Ident}
    (hp : V.SubAt s r p) (hq : q ≠ []) (hpre : q.isPrefixOf p = true) : V.SubAt s r q := by
  rcases hp with ⟨hr, hp⟩ | ⟨t, b, hb, hr, hp⟩
  · exact Or.inl ⟨hr, (hP.1 p hp).2 q hq hpre⟩
  · exact Or.inr ⟨t, b, hb, hr, (hP.2 t p hp).2 q hq hpre⟩

theorem notInl_of_name {s : State V.np V.ni} {x : Obj} {f : Ident} (h : f ∉ V.inlNames) : V.NotInl s x f :=
  fun _ _ hi => h (V.inlAt_name hi)

private theorem getLast?_append_singleton {α : Type} (l : List α) (a : α) :
    (l ++ [a]).getLast? = some a := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => simpa [List.getLast?] using ih

theorem notSub_of_name {s : State V.np V.ni} {x : Obj} {f : Ident} (h : f ∉ V.subNames) : V.NotSub s x f :=
  ⟨fun _ _ hs => h (V.subAt_last_name hs rfl),
   fun _ f1 fs1 _ hs => h (V.subAt_last_name hs (getLast?_append_singleton (f1 :: fs1) f))⟩

theorem notNest_of_name {s : State V.np V.ni} {x : Obj} {f : Ident}
    (hi : f ∉ V.inlNames) (hs : f ∉ V.subNames) : V.NotNest s x f :=
  ⟨V.notInl_of_name hi, V.notSub_of_name hs⟩

theorem objOk_row {s : State V.np V.ni} (b : Nat) : V.ObjOk s (.row b) :=
  ⟨fun _ _ _ e => (by cases e), fun _ _ _ e => (by cases e)⟩

theorem objOk_glob {s : State V.np V.ni} (g : Ident) : V.ObjOk s (.glob g) :=
  ⟨fun _ _ _ e => (by cases e), fun _ _ _ e => (by cases e)⟩

theorem ownerK_objOk {s : State V.np V.ni} {w : Own V.np} (hd : V.OwnDeclared w) {o : Obj}
    (ho : V.OwnerK s w o) : V.ObjOk s o := by
  unfold OwnerK at ho
  cases w with
  | root => subst ho; exact V.objOk_glob V.g
  | rootInl f n =>
    obtain ⟨j, -, rfl⟩ := ho
    refine ⟨fun r a i e => ?_, fun _ _ _ e => (by cases e)⟩
    obtain ⟨rfl, rfl, -⟩ := Obj.inl.inj e
    exact Or.inl ⟨rfl, n, hd⟩
  | rootSub f fs =>
    subst ho
    refine ⟨fun _ _ _ e => (by cases e), fun r f' fs' e => ?_⟩
    obtain ⟨rfl, rfl, rfl⟩ := Obj.sub.inj e
    exact Or.inl ⟨rfl, hd⟩
  | rows t =>
    obtain ⟨b, -, rfl⟩ := ho; exact V.objOk_row b
  | inl t f n =>
    obtain ⟨b, hb, j, -, rfl⟩ := ho
    refine ⟨fun r a i e => ?_, fun _ _ _ e => (by cases e)⟩
    obtain ⟨rfl, rfl, -⟩ := Obj.inl.inj e
    exact Or.inr ⟨t, b, hb, rfl, n, hd⟩
  | sub t f fs =>
    obtain ⟨b, hb, rfl⟩ := ho
    refine ⟨fun _ _ _ e => (by cases e), fun r f' fs' e => ?_⟩
    obtain ⟨rfl, rfl, rfl⟩ := Obj.sub.inj e
    exact Or.inr ⟨t, b, hb, rfl, hd⟩

theorem owner_objOk (hN : V.NamesOk) {s : State V.np V.ni} {k : Fin V.ni} {o : Obj} (ho : V.Owner s k o) :
    V.ObjOk s o := V.ownerK_objOk (hN.ownDecl k) (by unfold Owner at ho; exact ho)

theorem poolOwner_objOk (hN : V.NamesOk) {s : State V.np V.ni} {t : Fin V.np} {o : Obj}
    (ho : V.OwnerK s (V.poolOwn t) o) : V.ObjOk s o := V.ownerK_objOk (hN.poolOwnDecl t) ho

theorem taryOwner_objOk (hN : V.NamesOk) {s : State V.np V.ni} {c : FieldCtx} {w : Own V.np}
    (hcw : (c, w) ∈ V.tarys) {o : Obj} (ho : V.OwnerK s w o) : V.ObjOk s o :=
  V.ownerK_objOk (hN.tOwnDecl c w hcw) ho

theorem ownerK_afree {s : State V.np V.ni} {w : Own V.np} {o : Obj} (ho : V.OwnerK s w o) (B : List Ident)
    (g : Ident) : AFree B o g := by
  unfold OwnerK at ho
  cases w with
  | root => subst ho; exact AFree.glob B _ g
  | rootInl _ _ => obtain ⟨i, -, rfl⟩ := ho; exact AFree.inl B _ _ _ g
  | rootSub _ _ => subst ho; exact AFree.sub B _ _ _ g
  | rows t => obtain ⟨b, -, rfl⟩ := ho; exact AFree.row B b g
  | inl t f n => obtain ⟨b, -, i, -, rfl⟩ := ho; exact AFree.inl B _ _ _ g
  | sub t f fs => obtain ⟨b, -, rfl⟩ := ho; exact AFree.sub B _ _ _ g

theorem ownerK_not_elem {s : State V.np V.ni} {w : Own V.np} {o : Obj} (ho : V.OwnerK s w o) :
    ∀ b i, o ≠ .elem b i := by
  intro b i e; subst e
  unfold OwnerK at ho
  cases w with
  | root => cases ho
  | rootInl _ _ => obtain ⟨_, -, e⟩ := ho; cases e
  | rootSub _ _ => cases ho
  | rows t => obtain ⟨_, -, e⟩ := ho; cases e
  | inl t f n => obtain ⟨_, -, _, -, e⟩ := ho; cases e
  | sub t f fs => obtain ⟨_, -, e⟩ := ho; cases e

theorem valAt_objOk {s : State V.np V.ni} {y : Obj} {g : Ident} (h : V.ValAt s y g) : V.ObjOk s y := by
  refine ⟨fun r a i e => ?_, fun r f fs e => ?_⟩
  · subst e
    cases r with
    | glob g' =>
      obtain ⟨rfl, n, hn, -, -⟩ := h
      exact Or.inl ⟨rfl, n, hn⟩
    | ro _ => exact h.elim
    | blk b =>
      obtain ⟨t, hb, n, hn, -, -⟩ := h
      exact Or.inr ⟨t, b, hb, rfl, n, hn⟩
  · subst e
    cases r with
    | glob g' =>
      obtain ⟨rfl, hp, -⟩ := h
      exact Or.inl ⟨rfl, hp⟩
    | ro _ => exact h.elim
    | blk b =>
      obtain ⟨t, hb, hp, -⟩ := h
      exact Or.inr ⟨t, b, hb, rfl, hp⟩

theorem valAt_name {s : State V.np V.ni} {y : Obj} {g : Ident} (h : V.ValAt s y g) : g ∈ V.valNames := by
  unfold valNames
  match y, h with
  | .glob _, ⟨_, hg⟩ =>
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hg))
  | .inl (.glob _) a _, ⟨_, n, hn, _, hg⟩ =>
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨(a, n), hn, hg⟩)))
  | .sub (.glob _) f1 fs, ⟨_, hp, hg⟩ =>
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨f1 :: fs, hp, hg⟩))
  | .row b, ⟨t, _, hg⟩ =>
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, List.mem_finRange t,
      List.mem_append_left _ (List.mem_append_left _ hg)⟩)
  | .inl (.blk b) a i, ⟨t, _, n, hn, _, hg⟩ =>
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, List.mem_finRange t,
      List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(a, n), hn, hg⟩))⟩)
  | .sub (.blk b) f1 fs, ⟨t, _, hp, hg⟩ =>
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, List.mem_finRange t,
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨f1 :: fs, hp, hg⟩)⟩)

theorem valAt_afree {s : State V.np V.ni} {y : Obj} {g : Ident} (h : V.ValAt s y g) (B : List Ident) :
    AFree B y g := by
  intro b i e; subst e; exact h.elim

/-- **No clash, by names.** Written and read fields clash only as the same
field of the same object, when neither side's names are inline arrays or embedded structs. -/
theorem noclash_of (hP : V.SubPref) {s : State V.np V.ni} {WS RS : Obj → Ident → Prop}
    (hwN : ∀ x f, WS x f → V.NotNest s x f) (hwI : ∀ x f, WS x f → V.ObjOk s x)
    (hrN : ∀ y g, RS y g → V.NotNest s y g) (hrI : ∀ y g, RS y g → V.ObjOk s y)
    (h : ∀ x f, WS x f → RS x f → False) : NoClash WS RS := by
  rintro x f y g hx hy (⟨rfl, rfl⟩ | ⟨r, i, rfl, rfl⟩ | ⟨r, i, rfl, rfl⟩ | hsub | hsub)
  · exact h x f hx hy
  · exact (hwN _ f hx).1 r rfl ((hrI _ _ hy).1 r f i rfl)
  · exact (hrN _ g hy).1 r rfl ((hwI _ _ hx).1 r g i rfl)
  · cases y with
    | sub r f2 fs2 =>
      have hs := (hrI _ _ hy).2 r f2 fs2 rfl
      rcases hsub with ⟨rfl, rfl⟩ | ⟨f1, fs1, rfl, hpre⟩
      · exact (hwN _ _ hx).2.1 r rfl (V.subAt_prefix hP hs (List.cons_ne_nil _ _) (by simp [List.isPrefixOf]))
      · exact (hwN _ _ hx).2.2 r f1 fs1 rfl (V.subAt_prefix hP hs (List.cons_ne_nil _ _) hpre)
    | _ => exact hsub.elim
  · cases x with
    | sub r f2 fs2 =>
      have hs := (hwI _ _ hx).2 r f2 fs2 rfl
      rcases hsub with ⟨rfl, rfl⟩ | ⟨f1, fs1, rfl, hpre⟩
      · exact (hrN _ _ hy).2.1 r rfl (V.subAt_prefix hP hs (List.cons_ne_nil _ _) (by simp [List.isPrefixOf]))
      · exact (hrN _ _ hy).2.2 r f1 fs1 rfl (V.subAt_prefix hP hs (List.cons_ne_nil _ _) hpre)
    | _ => exact hsub.elim

/-- Every live owner's free+live rows of pool `t` are duplicate-free. -/
theorem pool_nodup_at {s : State V.np V.ni} {F : Fin V.np → Obj → List Nat}
    (h : (V.poolRows s F).Nodup) {t : Fin V.np} {o : Obj} (ho : V.OwnerK s (V.poolOwn t) o) :
    (F t o ++ s.live t o).Nodup := by
  have ht := nodup_of_flatMap (f := fun t => (V.ownersOf s (V.poolOwn t)).flatMap fun o => F t o ++ s.live t o)
    (List.mem_finRange t) h
  exact nodup_of_flatMap (f := fun o => F t o ++ s.live t o) ((V.mem_ownersOf_iff' s _ _).mpr ho) ht

/-- A live row is not free in any pool at any owner. -/
theorem live_not_free (hord : V.PoolOrd) {s : State V.np V.ni} {F : Fin V.np → Obj → List Nat}
    (h : (V.poolRows s F).Nodup)
    (hpe : ∀ t o, ¬ V.OwnerK s (V.poolOwn t) o → F t o = [] ∧ s.live t o = [])
    {t t' : Fin V.np} {o : Obj} {b : Nat}
    (hb : b ∈ V.allLive s t') : b ∉ F t o := by
  intro hf
  have ho : V.OwnerK s (V.poolOwn t) o := Classical.byContradiction fun hno => by
    rw [(hpe t o hno).1] at hf; cases hf
  obtain ⟨o', ho', hbo'⟩ := (V.mem_allLive_iff hord s t' b).mp hb
  by_cases e : t = t'
  · subst e
    have ht := nodup_of_flatMap (f := fun t => (V.ownersOf s (V.poolOwn t)).flatMap fun o => F t o ++ s.live t o)
      (List.mem_finRange t) h
    by_cases eo : o = o'
    · subst eo
      exact (List.nodup_append.mp (V.pool_nodup_at h ho)).2.2 b hf b hbo' rfl
    · exact flatMap_apart (f := fun o => F t o ++ s.live t o)
        ((V.mem_ownersOf_iff' s _ _).mpr ho) ((V.mem_ownersOf_iff' s _ _).mpr ho') eo ht
        (List.mem_append_left _ hf) (List.mem_append_right _ hbo')
  · exact flatMap_apart (f := fun t => (V.ownersOf s (V.poolOwn t)).flatMap fun o => F t o ++ s.live t o)
      (List.mem_finRange t) (List.mem_finRange t') e h
      (List.mem_flatMap.mpr ⟨o, (V.mem_ownersOf_iff' s _ _).mpr ho, List.mem_append_left _ hf⟩)
      (List.mem_flatMap.mpr ⟨o', (V.mem_ownersOf_iff' s _ _).mpr ho', List.mem_append_right _ hbo'⟩)

/-- A live row belongs to one pool and one owner. -/
theorem live_apart_at {s : State V.np V.ni} {F : Fin V.np → Obj → List Nat}
    (h : (V.poolRows s F).Nodup)
    (hpe : ∀ t o, ¬ V.OwnerK s (V.poolOwn t) o → F t o = [] ∧ s.live t o = [])
    {t t' : Fin V.np} {o o' : Obj} {b : Nat}
    (hb : b ∈ s.live t o) (hb' : b ∈ s.live t' o') : t = t' ∧ o = o' := by
  have ho : V.OwnerK s (V.poolOwn t) o := Classical.byContradiction fun hno => by
    rw [(hpe t o hno).2] at hb; cases hb
  have ho' : V.OwnerK s (V.poolOwn t') o' := Classical.byContradiction fun hno => by
    rw [(hpe t' o' hno).2] at hb'; cases hb'
  have ht : t = t' := Classical.byContradiction fun e =>
    flatMap_apart (f := fun t => (V.ownersOf s (V.poolOwn t)).flatMap fun o => F t o ++ s.live t o)
      (List.mem_finRange t) (List.mem_finRange t') e h
      (List.mem_flatMap.mpr ⟨o, (V.mem_ownersOf_iff' s _ _).mpr ho, List.mem_append_right _ hb⟩)
      (List.mem_flatMap.mpr ⟨o', (V.mem_ownersOf_iff' s _ _).mpr ho', List.mem_append_right _ hb'⟩)
  subst ht
  refine ⟨rfl, Classical.byContradiction fun eo => ?_⟩
  have htf := nodup_of_flatMap (f := fun t => (V.ownersOf s (V.poolOwn t)).flatMap fun o => F t o ++ s.live t o)
    (List.mem_finRange t) h
  exact flatMap_apart (f := fun o => F t o ++ s.live t o)
    ((V.mem_ownersOf_iff' s _ _).mpr ho) ((V.mem_ownersOf_iff' s _ _).mpr ho') eo htf
    (List.mem_append_right _ hb) (List.mem_append_right _ hb')

/-- A row is in one pool. -/
theorem live_apart (hord : V.PoolOrd) {s : State V.np V.ni} {F : Fin V.np → Obj → List Nat}
    (h : (V.poolRows s F).Nodup)
    (hpe : ∀ t o, ¬ V.OwnerK s (V.poolOwn t) o → F t o = [] ∧ s.live t o = [])
    {t t' : Fin V.np} {b : Nat}
    (hb : b ∈ V.allLive s t) (hb' : b ∈ V.allLive s t') : t = t' := by
  obtain ⟨o, _, hbo⟩ := (V.mem_allLive_iff hord s t b).mp hb
  obtain ⟨o', _, hbo'⟩ := (V.mem_allLive_iff hord s t' b).mp hb'
  exact (V.live_apart_at h hpe hbo hbo').1

/-- A free row belongs to one pool and one owner. -/
theorem free_apart_at {s : State V.np V.ni} {F : Fin V.np → Obj → List Nat}
    (h : (V.poolRows s F).Nodup)
    (hpe : ∀ t o, ¬ V.OwnerK s (V.poolOwn t) o → F t o = [] ∧ s.live t o = [])
    {t t' : Fin V.np} {o o' : Obj} {b : Nat}
    (hb : b ∈ F t o) (hb' : b ∈ F t' o') : t = t' ∧ o = o' := by
  have ho : V.OwnerK s (V.poolOwn t) o := Classical.byContradiction fun hno => by
    rw [(hpe t o hno).1] at hb; cases hb
  have ho' : V.OwnerK s (V.poolOwn t') o' := Classical.byContradiction fun hno => by
    rw [(hpe t' o' hno).1] at hb'; cases hb'
  have ht : t = t' := Classical.byContradiction fun e =>
    flatMap_apart (f := fun t => (V.ownersOf s (V.poolOwn t)).flatMap fun o => F t o ++ s.live t o)
      (List.mem_finRange t) (List.mem_finRange t') e h
      (List.mem_flatMap.mpr ⟨o, (V.mem_ownersOf_iff' s _ _).mpr ho, List.mem_append_left _ hb⟩)
      (List.mem_flatMap.mpr ⟨o', (V.mem_ownersOf_iff' s _ _).mpr ho', List.mem_append_left _ hb'⟩)
  subst ht
  refine ⟨rfl, Classical.byContradiction fun eo => ?_⟩
  have htf := nodup_of_flatMap (f := fun t => (V.ownersOf s (V.poolOwn t)).flatMap fun o => F t o ++ s.live t o)
    (List.mem_finRange t) h
  exact flatMap_apart (f := fun o => F t o ++ s.live t o)
    ((V.mem_ownersOf_iff' s _ _).mpr ho) ((V.mem_ownersOf_iff' s _ _).mpr ho') eo htf
    (List.mem_append_left _ hb) (List.mem_append_left _ hb')

/-- A sublist of a `flatMap` where each image is a suffix is duplicate-free. -/
theorem nodup_flatMap_right {α β : Type} {f g : α → List β} :
    ∀ {l : List α}, (l.flatMap fun x => f x ++ g x).Nodup → (l.flatMap g).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    rw [List.flatMap_cons, List.nodup_append] at h ⊢
    obtain ⟨hab, hrest, hdisj⟩ := h
    have hab' := List.nodup_append.mp hab
    refine ⟨hab'.2.1, nodup_flatMap_right hrest, fun x hx y hy => ?_⟩
    exact hdisj x (List.mem_append_right _ hx) y (by
      obtain ⟨z, hz, hyz⟩ := List.mem_flatMap.mp hy
      exact List.mem_flatMap.mpr ⟨z, hz, List.mem_append_right _ hyz⟩)

/-- Every pool's combined live row list is duplicate-free. -/
theorem allLive_nodup (hord : V.PoolOrd) {s : State V.np V.ni} {F : Fin V.np → Obj → List Nat}
    (h : (V.poolRows s F).Nodup) (t : Fin V.np) : (V.allLive s t).Nodup := by
  rw [V.allLive_eq_flatMap hord s t]
  have ht := nodup_of_flatMap (f := fun t => (V.ownersOf s (V.poolOwn t)).flatMap fun o => F t o ++ s.live t o)
    (List.mem_finRange t) h
  exact nodup_flatMap_right ht

private theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b)
    {l : List α} (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hm
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hm
    exact h.1 (hinj _ _ hfb ▸ hb)

/-- `ownersOf` is duplicate-free for any owner kind under `poolRows.Nodup`. -/
theorem ownersOf_nodup (hord : V.PoolOrd) {s : State V.np V.ni} {F : Fin V.np → Obj → List Nat}
    (h : (V.poolRows s F).Nodup) (w : Own V.np) : (V.ownersOf s w).Nodup := by
  cases w with
  | root => simp [ownersOf]
  | rootInl f n =>
    exact nodup_map_inj (fun _ _ hij => by cases hij; rfl) List.nodup_range
  | rootSub f fs => simp [ownersOf]
  | rows t =>
    exact nodup_map_inj (fun _ _ hab => by cases hab; rfl) (V.allLive_nodup hord h t)
  | inl t f n =>
    simp only [ownersOf]
    have hnd := V.allLive_nodup hord h t
    generalize V.allLive s t = l at hnd ⊢
    induction l with
    | nil => simp
    | cons b bs ih =>
      rw [List.nodup_cons] at hnd
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨nodup_map_inj (fun _ _ hij => by cases hij; rfl) List.nodup_range, ih hnd.2, ?_⟩
      intro x hx y hy e
      subst e
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
      obtain ⟨b', hb', hy'⟩ := List.mem_flatMap.mp hy
      obtain ⟨j, -, heq⟩ := List.mem_map.mp hy'
      cases heq
      exact hnd.1 hb'
  | sub t f fs =>
    exact nodup_map_inj (fun _ _ hab => by cases hab; rfl) (V.allLive_nodup hord h t)

/-- A value field is neither one of its owner's inline arrays nor one of its owner's embedded structs. -/
theorem notNest_val (hN : V.NamesOk) {s : State V.np V.ni} {F : Fin V.np → Obj → List Nat}
    (h : (V.poolRows s F).Nodup)
    (hpe : ∀ t o, ¬ V.OwnerK s (V.poolOwn t) o → F t o = [] ∧ s.live t o = [])
    {y : Obj} {g : Ident} (hy : V.ValAt s y g) : V.NotNest s y g := by
  refine ⟨fun r hr hi => ?_, ⟨fun r hr hs => ?_, fun r f1 fs1 hy' hs => ?_⟩⟩
  · rcases hi with ⟨rfl, n, hn⟩ | ⟨t', b, hb', rfl, n, hn⟩
    · subst hr; exact hN.inlVRoot g hy.2 n hn
    · subst hr
      obtain ⟨t, hb, hg⟩ := hy
      obtain rfl := V.live_apart hN.poolOrd h hpe hb hb'
      exact hN.inlVRow t g hg n hn
  · rcases hs with ⟨rfl, hp⟩ | ⟨t', b, hb', rfl, hp⟩
    · subst hr; exact hN.subVRoot g hy.2 hp
    · subst hr
      obtain ⟨t, hb, hg⟩ := hy
      obtain rfl := V.live_apart hN.poolOrd h hpe hb hb'
      exact hN.subVRow t g hg hp
  · subst hy'
    rcases hs with ⟨rfl, hp⟩ | ⟨t', b, hb', rfl, hp⟩
    · obtain ⟨_, hsub, hg⟩ := hy
      exact hN.subVRootSub (f1 :: fs1) hsub g hg hp
    · obtain ⟨t, hb, hsub, hg⟩ := hy
      obtain rfl := V.live_apart hN.poolOrd h hpe hb hb'
      exact hN.subVRowSub t (f1 :: fs1) hsub g hg hp

/-- Owners of owner kinds that are apart are different objects. -/
theorem ownerK_apart (hord : V.PoolOrd) {s : State V.np V.ni} {F : Fin V.np → Obj → List Nat}
    (h : (V.poolRows s F).Nodup)
    (hpe : ∀ t o, ¬ V.OwnerK s (V.poolOwn t) o → F t o = [] ∧ s.live t o = [])
    {w w' : Own V.np} {o : Obj}
    (h1 : V.OwnerK s w o) (h2 : V.OwnerK s w' o) (ha : V.ownApartK w w' = true) : False := by
  unfold OwnerK at h1 h2
  unfold ownApartK at ha
  cases w with
  | root =>
    subst h1
    cases w' with
    | root => cases ha
    | rootInl _ _ => obtain ⟨_, -, e⟩ := h2; cases e
    | rootSub _ _ => cases h2
    | rows _ => obtain ⟨_, -, e⟩ := h2; cases e
    | inl _ _ _ => obtain ⟨_, -, _, -, e⟩ := h2; cases e
    | sub _ _ _ => obtain ⟨_, -, e⟩ := h2; cases e
  | rootInl a n =>
    obtain ⟨i, -, rfl⟩ := h1
    cases w' with
    | root => cases h2
    | rootInl a' n' =>
      obtain ⟨i', -, e⟩ := h2
      cases e
      simp at ha
    | rootSub _ _ => cases h2
    | rows _ => obtain ⟨_, -, e⟩ := h2; cases e
    | inl _ _ _ => obtain ⟨_, -, _, -, e⟩ := h2; cases e
    | sub _ _ _ => obtain ⟨_, -, e⟩ := h2; cases e
  | rootSub f fs =>
    subst h1
    cases w' with
    | root => cases h2
    | rootInl _ _ => obtain ⟨_, -, e⟩ := h2; cases e
    | rootSub f' fs' =>
      cases h2
      simp at ha
    | rows _ => obtain ⟨_, -, e⟩ := h2; cases e
    | inl _ _ _ => obtain ⟨_, -, _, -, e⟩ := h2; cases e
    | sub _ _ _ => obtain ⟨_, -, e⟩ := h2; cases e
  | rows t =>
    obtain ⟨b, hb, rfl⟩ := h1
    cases w' with
    | root => cases h2
    | rootInl _ _ => obtain ⟨_, -, e⟩ := h2; cases e
    | rootSub _ _ => cases h2
    | rows t' =>
      obtain ⟨b', hb', e⟩ := h2
      cases e
      simp only [bne_iff_ne, ne_eq] at ha
      exact ha (V.live_apart hord h hpe hb hb')
    | inl _ _ _ => obtain ⟨_, -, _, -, e⟩ := h2; cases e
    | sub _ _ _ => obtain ⟨_, -, e⟩ := h2; cases e
  | inl t a n =>
    obtain ⟨b, hb, i, -, rfl⟩ := h1
    cases w' with
    | root => cases h2
    | rootInl _ _ => obtain ⟨_, -, e⟩ := h2; cases e
    | rootSub _ _ => cases h2
    | rows _ => obtain ⟨_, -, e⟩ := h2; cases e
    | inl t' a' n' =>
      obtain ⟨b', hb', i', -, e⟩ := h2
      cases e
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at ha
      rcases ha with ha | ha
      · exact ha (V.live_apart hord h hpe hb hb')
      · exact ha trivial
    | sub _ _ _ => obtain ⟨_, -, e⟩ := h2; cases e
  | sub t f fs =>
    obtain ⟨b, hb, rfl⟩ := h1
    cases w' with
    | root => cases h2
    | rootInl _ _ => obtain ⟨_, -, e⟩ := h2; cases e
    | rootSub _ _ => cases h2
    | rows _ => obtain ⟨_, -, e⟩ := h2; cases e
    | inl _ _ _ => obtain ⟨_, -, _, -, e⟩ := h2; cases e
    | sub t' f' fs' =>
      obtain ⟨b', hb', e⟩ := h2
      cases e
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at ha
      rcases ha with (ha | ha) | ha
      · exact ha (V.live_apart hord h hpe hb hb')
      · exact ha trivial
      · exact ha trivial

/-- Owners of indexes whose owners are apart are different objects. -/
theorem owner_apart (hord : V.PoolOrd) {s : State V.np V.ni} {F : Fin V.np → Obj → List Nat}
    (h : (V.poolRows s F).Nodup)
    (hpe : ∀ t o, ¬ V.OwnerK s (V.poolOwn t) o → F t o = [] ∧ s.live t o = [])
    {k k' : Fin V.ni} {o : Obj}
    (h1 : V.Owner s k o) (h2 : V.Owner s k' o) (ha : V.ownApart k k' = true) : False :=
  V.ownerK_apart hord h hpe h1 h2 ha

private theorem asFlds_eq_some : ∀ {st : List PathStep} {fs : List Ident},
    asFlds st = some fs → st = fs.map PathStep.fld
  | [], fs, h => by simp [asFlds] at h; subst h; rfl
  | .fld f :: rest, fs, h => by
    simp only [asFlds, Option.map_eq_some_iff] at h
    obtain ⟨fs', h1, rfl⟩ := h
    rw [asFlds_eq_some h1]; rfl
  | .idx _ :: _, _, h => by simp [asFlds] at h

private theorem split_last_of_ge2 {α : Type} : ∀ (fs : List α), fs.length ≥ 2 →
    ∃ p g, p ≠ [] ∧ fs.dropLast = p ∧ fs = p ++ [g]
  | [], h => by simp at h
  | [_], h => by simp at h
  | [a, b], _ => ⟨[a], b, List.cons_ne_nil _ _, rfl, rfl⟩
  | a :: b :: c :: rest, _ => by
    obtain ⟨p, g, hp, hdl, heq⟩ := split_last_of_ge2 (b :: c :: rest) (by simp)
    exact ⟨a :: p, g, List.cons_ne_nil _ _,
      by show a :: (b :: c :: rest).dropLast = a :: p; rw [hdl],
      by rw [heq]; rfl⟩

theorem leafB_cases {t : Fin V.np} {st : List PathStep} (h : V.LeafB t st = true) :
    (∃ g, st = [.fld g] ∧ (∀ n, (g, n) ∉ V.inls t) ∧ [g] ∉ V.subs t ∧ (∀ N, (g, N) ∉ V.strFlds t)) ∨
    (∃ f0 N i, (f0, N) ∈ V.strFlds t ∧ i < N + 1 ∧ st = [.fld f0, .idx i]) ∨
    (∃ a n i g, (a, n) ∈ V.inls t ∧ i < n ∧ st = [.fld a, .idx i, .fld g]) ∨
    (∃ p g, p ≠ [] ∧ p ∈ V.subs t ∧ (p ++ [g]) ∉ V.subs t ∧ st = (p ++ [g]).map PathStep.fld) := by
  unfold LeafB at h
  split at h
  · next g =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq,
      List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact Or.inl ⟨g, rfl, fun n hn => h.1.1 _ hn rfl, h.1.2, fun N hN => h.2 _ hN rfl⟩
  · next f0 i =>
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨f', N⟩, hN, rfl, hi⟩ := h
    exact Or.inr (Or.inl ⟨f', N, i, hN, hi, rfl⟩)
  · next a i g =>
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨a', n⟩, hn, rfl, hi⟩ := h
    exact Or.inr (Or.inr (Or.inl ⟨a', n, i, g, hn, hi, rfl⟩))
  · cases has : asFlds st with
    | none => rw [has] at h; cases h
    | some fs =>
      rw [has] at h
      dsimp only at h
      split at h
      · next hge =>
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
          decide_eq_true_eq, decide_eq_false_iff_not] at h
        obtain ⟨p, g, hpne, hdl, hsp⟩ := split_last_of_ge2 fs hge
        rw [hdl] at h
        refine Or.inr (Or.inr (Or.inr ⟨p, g, hpne, h.1, ?_, ?_⟩))
        · rw [← hsp]; exact h.2
        · rw [← hsp]; exact asFlds_eq_some has
      · cases h

private theorem not_prefix_idx_map_fld' (a : Ident) (i : Nat) (f : Ident) (ls : List Ident) :
    ([PathStep.fld a, .idx i, .fld f]).isPrefixOf (ls.map PathStep.fld) = false := by
  cases ls with
  | nil => rfl
  | cons l1 ls1 =>
    cases ls1 with
    | nil => simp [List.isPrefixOf]
    | cons l2 ls2 => simp [List.isPrefixOf]

private theorem not_prefix_map_fld_idx' (a : Ident) (i : Nat) (f : Ident) {p : List Ident} (hp : p ≠ []) (g : Ident) :
    ((p ++ [g]).map PathStep.fld).isPrefixOf [PathStep.fld a, .idx i, .fld f] = false := by
  cases p with
  | nil => exact absurd rfl hp
  | cons p1 ps =>
    cases ps with
    | nil => simp [List.isPrefixOf]
    | cons p2 ps2 => simp [List.isPrefixOf]

/-- **A written field that overlaps a leaf of a live row is that leaf.** -/
theorem leaf_eq (hN : V.NamesOk) {s : State V.np V.ni} {F : Fin V.np → Obj → List Nat}
    (h : (V.poolRows s F).Nodup)
    (hpe : ∀ t o, ¬ V.OwnerK s (V.poolOwn t) o → F t o = [] ∧ s.live t o = [])
    {t : Fin V.np} {b : Nat}
    (hb : b ∈ V.allLive s t) {st : List PathStep} (hst : V.LeafB t st = true) {x : Obj} {f : Ident}
    (hf : V.NotNest s x f) (hx : V.ObjOk s x)
    (hns : x = .row b → ∀ N, (f, N) ∉ V.strFlds t)
    (ho : (fldPath x.path f).overlaps (pathApp (Tpool.rowP b) st) = true) :
    fldPath x.path f = pathApp (Tpool.rowP b) st := by
  rcases V.leafB_cases hst with ⟨g, rfl, hgI, hgS, _⟩ | ⟨f0, N, i, hsf, _, rfl⟩ |
      ⟨a, n, i, g, hn, hi, rfl⟩ | ⟨p, g, hpne, hpS, hpgS, rfl⟩
  · cases x with
    | row b' =>
      simp [Obj.path, fldPath, pathApp, Tpool.rowP, Path.overlaps, List.isPrefixOf] at ho ⊢
      exact ⟨ho.1, ho.2.elim id Eq.symm⟩
    | inl r a' i' =>
      rcases hx.1 r a' i' rfl with ⟨rfl, -⟩ | ⟨t'', b'', hb'', rfl, n', hn'⟩
      · simp [Obj.path, fldPath, pathApp, Tpool.rowP, Path.overlaps] at ho
      · simp [Obj.path, fldPath, pathApp, Tpool.rowP, Path.overlaps, List.isPrefixOf] at ho
        obtain ⟨rfl, rfl⟩ := ho
        obtain rfl := V.live_apart hN.poolOrd h hpe hb hb''
        exact absurd hn' (hgI n')
    | sub r f1 fs1 =>
      rcases hx.2 r f1 fs1 rfl with ⟨rfl, -⟩ | ⟨t'', b'', hb'', rfl, hsub⟩
      · simp [Obj.path, fldPath, pathApp, Tpool.rowP, Path.overlaps] at ho
      · simp only [Obj.path, fldPath, pathApp, Tpool.rowP, List.nil_append, List.cons_append,
          Path.overlaps, List.isPrefixOf, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
          Root.blk.injEq, PathStep.fld.injEq, Bool.and_true] at ho
        obtain ⟨rfl, h2⟩ := ho
        obtain rfl := V.live_apart hN.poolOrd h hpe hb hb''
        have hf1 : f1 = g := by
          rcases h2 with ⟨rfl, h3⟩ | rfl
          · cases fs1 <;> simp at h3
          · rfl
        subst hf1
        have h1 := (hN.subPref.2 t (f1 :: fs1) hsub).2 [f1] (List.cons_ne_nil _ _) (by simp [List.isPrefixOf])
        exact absurd h1 hgS
    | glob g' => simp [Obj.path, fldPath, pathApp, Tpool.rowP, Path.overlaps] at ho
    | elem b' i' => simp [Obj.path, fldPath, pathApp, Tpool.rowP, Path.overlaps, List.isPrefixOf] at ho
  · have hsd := hN.strDisj t f0 N hsf f0 (Or.inl rfl)
    cases x with
    | row b' =>
      simp [Obj.path, fldPath, pathApp, Tpool.rowP, Path.overlaps, List.isPrefixOf] at ho
      obtain ⟨rfl, rfl⟩ := ho
      exact absurd hsf (hns rfl N)
    | inl r a' i' =>
      rcases hx.1 r a' i' rfl with ⟨rfl, -⟩ | ⟨t'', b'', hb'', rfl, n', hn'⟩
      · simp [Obj.path, fldPath, pathApp, Tpool.rowP, Path.overlaps] at ho
      · simp [Obj.path, fldPath, pathApp, Tpool.rowP, Path.overlaps, List.isPrefixOf] at ho
        obtain ⟨rfl, rfl, _⟩ := ho
        exact absurd (V.inlAt_name (Or.inr ⟨t'', b'', hb'', rfl, n', hn'⟩)) hsd.1
    | sub r f1 fs1 =>
      rcases hx.2 r f1 fs1 rfl with ⟨rfl, -⟩ | ⟨t'', b'', hb'', rfl, hsub⟩
      · simp [Obj.path, fldPath, pathApp, Tpool.rowP, Path.overlaps] at ho
      · simp only [Obj.path, fldPath, pathApp, Tpool.rowP, List.nil_append, List.cons_append,
          Path.overlaps, List.isPrefixOf, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
          Root.blk.injEq, PathStep.fld.injEq] at ho
        obtain ⟨rfl, h2⟩ := ho
        have hfalse : False := by
          cases fs1 with
          | nil => simp [List.isPrefixOf] at h2
          | cons _ _ => simp [List.isPrefixOf] at h2
        exact hfalse.elim
    | glob g' => simp [Obj.path, fldPath, pathApp, Tpool.rowP, Path.overlaps] at ho
    | elem b' i' => simp [Obj.path, fldPath, pathApp, Tpool.rowP, Path.overlaps, List.isPrefixOf] at ho
  · cases x with
    | row b' =>
      simp [Obj.path, fldPath, pathApp, Tpool.rowP, Path.overlaps, List.isPrefixOf] at ho
      obtain ⟨rfl, rfl⟩ := ho
      exact absurd (Or.inr ⟨t, b', hb, rfl, n, hn⟩) (hf.1 (.blk b') rfl)
    | inl r a' i' =>
      rcases hx.1 r a' i' rfl with ⟨rfl, -⟩ | ⟨_, b'', -, rfl, -⟩
      · simp [Obj.path, fldPath, pathApp, Tpool.rowP, Path.overlaps] at ho
      · simp [Obj.path, fldPath, pathApp, Tpool.rowP, Path.overlaps, List.isPrefixOf] at ho ⊢
        obtain ⟨rfl, h2⟩ := ho
        rcases h2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
    | sub r f1 fs1 =>
      have h' : r = .blk b ∧
          ((((f1 :: fs1) ++ [f]).map PathStep.fld).isPrefixOf [PathStep.fld a, .idx i, .fld g] = true ∨
           ([PathStep.fld a, .idx i, .fld g]).isPrefixOf (((f1 :: fs1) ++ [f]).map PathStep.fld) = true) := by
        simpa [Path.overlaps, fldPath_sub_steps, fldPath, Obj.path, pathApp, Tpool.rowP] using ho
      rw [not_prefix_map_fld_idx' a i g (List.cons_ne_nil _ _) f, not_prefix_idx_map_fld' a i g] at h'
      simp at h'
    | glob g' => simp [Obj.path, fldPath, pathApp, Tpool.rowP, Path.overlaps] at ho
    | elem b' i' => simp [Obj.path, fldPath, pathApp, Tpool.rowP, Path.overlaps, List.isPrefixOf] at ho
  · cases x with
    | row b' =>
      have h' : b' = b ∧
          (([f].map PathStep.fld).isPrefixOf ((p ++ [g]).map PathStep.fld) = true ∨
           ((p ++ [g]).map PathStep.fld).isPrefixOf ([f].map PathStep.fld) = true) := by
        simpa [Path.overlaps, fldPath, Obj.path, pathApp, Tpool.rowP] using ho
      obtain ⟨rfl, h2⟩ := h'
      rw [isPrefixOf_map_fld, isPrefixOf_map_fld] at h2
      rcases h2 with h2 | h2
      · have hpf : [f].isPrefixOf p = true := by
          cases p with
          | nil => exact absurd rfl hpne
          | cons p1 ps => simpa [List.isPrefixOf] using h2
        have hs := (hN.subPref.2 t p hpS).2 [f] (List.cons_ne_nil _ _) hpf
        exact absurd (Or.inr ⟨t, b', hb, rfl, hs⟩) (hf.2.1 (.blk b') rfl)
      · cases p with
        | nil => exact absurd rfl hpne
        | cons p1 ps => cases ps <;> simp [List.isPrefixOf] at h2
    | inl r a' i' =>
      have h' : r = .blk b ∧
          (([PathStep.fld a', .idx i', .fld f]).isPrefixOf ((p ++ [g]).map PathStep.fld) = true ∨
           ((p ++ [g]).map PathStep.fld).isPrefixOf [PathStep.fld a', .idx i', .fld f] = true) := by
        simpa [Path.overlaps, fldPath, Obj.path, pathApp, Tpool.rowP] using ho
      rw [not_prefix_idx_map_fld' a' i' f, not_prefix_map_fld_idx' a' i' f hpne g] at h'
      simp at h'
    | sub r f1 fs1 =>
      have h' : r = .blk b ∧
          ((((f1 :: fs1) ++ [f]).map PathStep.fld).isPrefixOf ((p ++ [g]).map PathStep.fld) = true ∨
           ((p ++ [g]).map PathStep.fld).isPrefixOf (((f1 :: fs1) ++ [f]).map PathStep.fld) = true) := by
        simpa [Path.overlaps, fldPath_sub_steps, fldPath, Obj.path, pathApp, Tpool.rowP] using ho
      obtain ⟨rfl, h2⟩ := h'
      rw [isPrefixOf_map_fld, isPrefixOf_map_fld] at h2
      rcases h2 with h2 | h2
      · rcases prefix_append_singleton h2 with ⟨he, rfl⟩ | hpre
        · simp [fldPath, Obj.path, pathApp, Tpool.rowP, List.map_append, ← he]
        · have hs := (hN.subPref.2 t p hpS).2 (f1 :: fs1 ++ [f]) (List.cons_ne_nil _ _) hpre
          exact absurd (Or.inr ⟨t, b, hb, rfl, hs⟩) (hf.2.2 (.blk b) f1 fs1 rfl)
      · rcases prefix_append_singleton h2 with ⟨he, rfl⟩ | hpre
        · simp [fldPath, Obj.path, pathApp, Tpool.rowP, List.map_append, he]
        · rcases hx.2 (.blk b) f1 fs1 rfl with ⟨habs, -⟩ | ⟨t'', b'', hb'', hbb, hsub⟩
          · cases habs
          · cases hbb
            obtain rfl := V.live_apart hN.poolOrd h hpe hb hb''
            have hs := (hN.subPref.2 t (f1 :: fs1) hsub).2 (p ++ [g]) (List.append_ne_nil_of_left_ne_nil hpne _) hpre
            exact absurd hs hpgS
    | glob g' => simp [Obj.path, fldPath, pathApp, Tpool.rowP, Path.overlaps] at ho
    | elem b' i' =>
      cases p with
      | nil => exact absurd rfl hpne
      | cons _ _ => simp [Obj.path, fldPath, pathApp, Tpool.rowP, Path.overlaps, List.isPrefixOf] at ho

/-- **Clearability is kept** by writes after which every written leaf of a live row is readable. -/
theorem clear_keep {s : State V.np V.ni} {m m' : Mem}
    (hc : ∀ t, V.flatB t = true → ∀ b ∈ V.allLive s t, Tpool.Clearable (V.pool t) V.structs m b) {W : Path → Prop}
    (hw : PWrites W m m')
    (hW : ∀ w, W w → ∀ t, V.flatB t = true → ∀ b, b ∈ V.allLive s t → ∀ z ∈ Tpool.Zw V.structs (V.pool t).elem,
      w.overlaps (pathApp (Tpool.rowP b) z.1) = true → (readMem m' (pathApp (Tpool.rowP b) z.1)).isSome) :
    ∀ t, V.flatB t = true → ∀ b ∈ V.allLive s t, Tpool.Clearable (V.pool t) V.structs m' b := by
  intro t ht b hb z hz
  by_cases h : ∃ w, W w ∧ w.overlaps (pathApp (Tpool.rowP b) z.1) = true
  · obtain ⟨w, hw', ho⟩ := h
    exact hW w hw' t ht b hb z hz ho
  · rw [hw.2 _ (fun w hw' => by
      cases e : w.overlaps (pathApp (Tpool.rowP b) z.1)
      · rfl
      · exact absurd ⟨w, hw', e⟩ h) (hc t ht b hb z hz)]
    exact hc t ht b hb z hz

/-- An owner's object starts at the root global or at a live row. -/
theorem owner_root {s : State V.np V.ni} {k : Fin V.ni} {o : Obj} (ho : V.Owner s k o) :
    o.path.root = .glob V.g ∨ ∃ t b, b ∈ V.allLive s t ∧ o.path.root = .blk b := by
  unfold Owner at ho
  cases hk : V.own k with
  | root => rw [hk] at ho; subst ho; exact Or.inl rfl
  | rootInl _ _ => rw [hk] at ho; obtain ⟨i, -, rfl⟩ := ho; exact Or.inl rfl
  | rootSub _ _ => rw [hk] at ho; subst ho; exact Or.inl rfl
  | rows t => rw [hk] at ho; obtain ⟨b, hb, rfl⟩ := ho; exact Or.inr ⟨t, b, hb, rfl⟩
  | inl t f n => rw [hk] at ho; obtain ⟨b, hb, i, -, rfl⟩ := ho; exact Or.inr ⟨t, b, hb, rfl⟩
  | sub t f fs => rw [hk] at ho; obtain ⟨b, hb, rfl⟩ := ho; exact Or.inr ⟨t, b, hb, rfl⟩

theorem owner_root' {s : State V.np V.ni} {w : Own V.np} {o : Obj} (ho : V.OwnerK s w o) :
    o.path.root = .glob V.g ∨ ∃ t b, b ∈ V.allLive s t ∧ o.path.root = .blk b := by
  unfold OwnerK at ho
  cases w with
  | root => subst ho; exact Or.inl rfl
  | rootInl _ _ => obtain ⟨i, -, rfl⟩ := ho; exact Or.inl rfl
  | rootSub _ _ => subst ho; exact Or.inl rfl
  | rows t => obtain ⟨b, hb, rfl⟩ := ho; exact Or.inr ⟨t, b, hb, rfl⟩
  | inl t f n => obtain ⟨b, hb, i, -, rfl⟩ := ho; exact Or.inr ⟨t, b, hb, rfl⟩
  | sub t f fs => obtain ⟨b, hb, rfl⟩ := ho; exact Or.inr ⟨t, b, hb, rfl⟩

theorem key_setIx (s : State V.np V.ni) (k : Fin V.ni) (o : Obj) (l : List Nat) :
    V.key (s.setIx k o l) = V.key s := rfl

theorem owner_setIx (s : State V.np V.ni) (k : Fin V.ni) (o : Obj) (l : List Nat) :
    V.Owner (s.setIx k o l) = V.Owner s := rfl

theorem key_setIxCB (s : State V.np V.ni) (k : Fin V.ni) (o : Obj) (l : List Nat) (c : Nat) (b : Option Nat) :
    V.key (s.setIxCB k o l c b) = V.key s := rfl

theorem owner_setIxCB (s : State V.np V.ni) (k : Fin V.ni) (o : Obj) (l : List Nat) (c : Nat) (b : Option Nat) :
    V.Owner (s.setIxCB k o l c b) = V.Owner s := rfl

theorem key_setIxC (s : State V.np V.ni) (k : Fin V.ni) (o : Obj) (l : List Nat) (c : Nat) :
    V.key (s.setIxC k o l c) = V.key s := rfl

theorem owner_setIxC (s : State V.np V.ni) (k : Fin V.ni) (o : Obj) (l : List Nat) (c : Nat) :
    V.Owner (s.setIxC k o l c) = V.Owner s := rfl

/-- The writes of an operation on index `k` at owner `o`, on its rows `R`. -/
def opWS (k : Fin V.ni) (o : Obj) (R : Nat → Prop) (x : Obj) (f : Ident) : Prop :=
  (x = o ∧ f ∈ (V.ix k).on) ∨ (∃ r, R r ∧ x = .row r ∧ f ∈ (V.ix k).wn)

end VSch

theorem NoClash.mono {WS RS RS' : Obj → Ident → Prop} (h : NoClash WS RS) (hr : ∀ y g, RS' y g → RS y g) :
    NoClash WS RS' := fun x f y g hx hy => h x f y g hx (hr y g hy)

section frame

variable {p : Program} {V : VSch p} {m m' : Mem} {s : State V.np V.ni} {F : Fin V.np → Obj → List Nat}

/-- The writes on index `k` at `o` clash with no field of another instance's representation. -/
theorem opWS_noclash_rep (hN : V.NamesOk)
    (hnd : (V.poolRows s F).Nodup)
    (hpe : ∀ t o, ¬ V.OwnerK s (V.poolOwn t) o → F t o = [] ∧ s.live t o = [])
    {k : Fin V.ni} {o : Obj} (ho : V.Owner s k o) {R : Nat → Prop}
    (hRo : ∀ r o', R r → r ∈ s.ix k o' → o' = o) {k' : Fin V.ni} {o' : Obj} (ho' : V.Owner s k' o')
    (hne : ¬ (k' = k ∧ o' = o)) : NoClash (V.opWS k o R) (V.repRS s k' o') := by
  refine V.noclash_of hN.subPref (s := s) ?_ ?_ ?_ ?_ ?_
  · rintro x f (⟨-, hf⟩ | ⟨r, -, -, hf⟩)
    · exact V.notNest_of_name (hN.inlI k f (Or.inl hf)) (hN.subI k f (Or.inl hf))
    · exact V.notNest_of_name (hN.inlI k f (Or.inr (hN.wnrn k f hf))) (hN.subI k f (Or.inr (hN.wnrn k f hf)))
  · rintro x f (⟨rfl, -⟩ | ⟨r, -, rfl, -⟩)
    · exact V.owner_objOk hN ho
    · exact V.objOk_row r
  · rintro y g (⟨-, hg⟩ | ⟨r, -, -, hg⟩)
    · exact V.notNest_of_name (hN.inlI k' g (Or.inl hg)) (hN.subI k' g (Or.inl hg))
    · exact V.notNest_of_name (hN.inlI k' g (Or.inr hg)) (hN.subI k' g (Or.inr hg))
  · rintro y g (⟨rfl, -⟩ | ⟨r, -, rfl, -⟩)
    · exact V.owner_objOk hN ho'
    · exact V.objOk_row r
  · intro x f hx hy
    by_cases hk : k' = k
    · subst hk
      have hoo : o' ≠ o := fun e => hne ⟨rfl, e⟩
      rcases hx with ⟨rfl, hf⟩ | ⟨r, hr, rfl, hf⟩ <;> rcases hy with ⟨e1, hg⟩ | ⟨r', hr', e1, hg⟩
      · exact hoo e1.symm
      · exact hN.onrn k' f hf hg
      · exact hN.onrn k' f hg (hN.wnrn k' f hf)
      · cases e1; exact hoo (hRo r o' hr hr')
    · have hkk : k ≠ k' := fun e => hk e.symm
      rcases hx with ⟨rfl, hf⟩ | ⟨r, -, -, hf⟩ <;> rcases hy with ⟨e1, hg⟩ | ⟨r', -, -, hg⟩
      · subst e1; exact V.owner_apart hN.poolOrd hnd hpe ho ho' (hN.ixxO k k' hkk f hf hg)
      · exact hN.ixx k k' hkk f (Or.inl hf) hg
      · exact hN.ixxW k k' hkk f hf hg
      · exact hN.ixx k k' hkk f (Or.inr hf) hg

/-- **The frame theorem of the view (with backing-block update).** An operation
that changes index `k` at owner `o` alone, writing its owner names there, the
names it writes on the rows `R`, and its blocks at `o`, keeps every other part
of `Abs`: memory holds the database with `k`'s list, room, and backing block
at `o` updated. -/
theorem op_frameB (hN : V.NamesOk) (hA : V.AbsF m s F) {k : Fin V.ni} {o : Obj} (ho : V.Owner s k o)
    {R : Nat → Prop} (hRl : ∀ r, R r → r ∈ V.allLive s (V.elem k))
    (hRo : ∀ r o', R r → r ∈ s.ix k o' → o' = o) (hRv : ∀ r ∈ s.ix k o, R r)
    (hRr : ∀ r, R r → ∀ f ∈ (V.ix k).rn, (rdP m (rowP r) f).isSome)
    (hpw : PWrites (fun w => NameFp (· = o.path) (V.ix k).on w ∨
      NameFp (fun x => ∃ r, R r ∧ x = rowP r) (V.ix k).wn w ∨ (V.ix k).aux m o.path w) m m')
    (hf' : m'.Fresh) {l : List Nat}
    (hrep : (V.spec s k).Rep m' o.path ((V.ix k).tv (V.key s k) (l.map rowP)))
    (haux : ∀ w, (V.ix k).aux m' o.path w → (V.ix k).aux m o.path w ∨ ∃ b, m.next ≤ b ∧ w = ⟨.blk b, []⟩)
    (hl : ∀ r ∈ l, r ∈ V.allLive s (V.elem k))
    (hlu : ∀ r ∈ l, ∀ o', o' ≠ o → r ∉ s.ix k o')
    (hrdy : ∀ r, R r → r ∉ l → (V.ix k).RReady (V.key s k) m' (rowP r))
    {c' : Nat} (hroom : (V.ix k).room m' o.path = c')
    {b' : Option Nat} (hblk : (V.ix k).blk m' o.path = b') :
    V.AbsF m' (s.setIxCB k o l c' b') F := by
  have hRep := hA.rep k o ho
  have hauxE : ∀ w, (V.spec s k).aux m o.path w ↔ (V.ix k).aux m o.path w := by
    intro w; rw [(V.ix k).aux_eq]
  -- the writes
  have hw : Wr V.A m m' (V.opWS k o R) (fun b => (V.ix k).aux m o.path ⟨.blk b, []⟩) := by
    refine ⟨⟨_, hpw, fun w hw => ?_⟩, fun b hb => ?_, hA.fresh, hf'⟩
    · rcases hw with ⟨x, f, rfl, hf, rfl⟩ | ⟨x, f, ⟨r, hr, rfl⟩, hf, rfl⟩ | hx
      · exact Or.inl ⟨o, f, Or.inl ⟨rfl, hf⟩, rfl⟩
      · exact Or.inl ⟨.row r, f, Or.inr ⟨r, hr, rfl, hf⟩, rfl⟩
      · obtain ⟨b, vs, rfl, -, -⟩ := (V.spec s k).auxPtr hRep _ ((hauxE _).mpr hx)
        exact Or.inr ⟨b, hx, rfl⟩
    · obtain ⟨b', vs, e, hvs, hp⟩ := (V.spec s k).auxPtr hRep _ ((hauxE _).mpr hb)
      simp only [Path.mk.injEq, Root.blk.injEq, and_true] at e
      subst e
      exact Or.inr ⟨vs, hvs, fun v hv => ElemV.mono (fun f hf => V.auxF_sub_A k f
        (by rw [← (V.ix k).auxF_eq (V.key s k)]; exact hf)) (hp v hv)⟩
  have hwN : ∀ x f, V.opWS k o R x f → V.NotNest s x f := by
    rintro x f (⟨-, hf⟩ | ⟨r, -, -, hf⟩)
    · exact V.notNest_of_name (hN.inlI k f (Or.inl hf)) (hN.subI k f (Or.inl hf))
    · exact V.notNest_of_name (hN.inlI k f (Or.inr (hN.wnrn k f hf))) (hN.subI k f (Or.inr (hN.wnrn k f hf)))
  have hwI : ∀ x f, V.opWS k o R x f → V.ObjOk s x := by
    rintro x f (⟨rfl, -⟩ | ⟨r, -, rfl, -⟩)
    · exact V.owner_objOk hN ho
    · exact V.objOk_row r
  have hwo : ∀ x f, V.opWS k o R x f → (∃ g, (readMem m (fldPath x.path g)).isSome ∧ AFree V.A x g) ∨
      ∃ b, x.path.root = .blk b ∧ m.next ≤ b := by
    rintro x f (⟨rfl, hf⟩ | ⟨r, hr, rfl, hf⟩)
    · exact Or.inl ⟨f, (V.spec s k).repReadable hRep _ (Or.inl ⟨x.path, f, rfl,
        by rw [(V.ix k).on_eq]; exact hf, rfl⟩), V.owner_afree ho _ f⟩
    · exact Or.inl ⟨f, hRr r hr f (hN.wnrn k f hf), AFree.row _ r f⟩
  -- an owner's own names, for the blocks
  have hauxK : ∀ k' o', V.Owner s k' o' → ¬ (k' = k ∧ o' = o) →
      ∀ w, (V.ix k').aux m' o'.path w ↔ (V.ix k').aux m o'.path w := fun k' o' ho' hne =>
    aux_keep (hA.rep k' o' ho') ho' hw ((opWS_noclash_rep hN hA.nodup hA.pempty ho hRo ho' hne).mono
      (fun y g h => Or.inl h))
  have hold : ∀ k' o' w, V.Owner s k' o' → (V.ix k').aux m o'.path w → ∀ b, w = ⟨.blk b, []⟩ → b < m.next := by
    intro k' o' w ho' ha b e
    obtain ⟨b', vs, rfl, hvs, -⟩ := (V.spec s k').auxPtr (hA.rep k' o' ho') _
      (by rw [(V.ix k').aux_eq]; exact ha)
    simp only [Path.mk.injEq, Root.blk.injEq, and_true] at e
    subst e
    exact readMem_root_lt hA.fresh (P := ⟨.blk b', []⟩) rfl (by rw [hvs]; rfl)
  refine
    { fresh := hf'
      pool := fun t po hpo => ?_
      pempty := hA.pempty
      nodup := hA.nodup
      freeN := hA.freeN
      clear := V.clear_keep hA.clear hpw (fun w hwW t ht b hb z hz hov => ?_)
      val := fun y g hy => ?_
      sbytes := fun t po b hpo hb f N hsf => ?_
      sval := fun t b hb f N hsf => ?_
      rep := fun k' o' ho' => ?_
      empty := fun k' o' hno => ?_
      live := fun k' o' b hb => ?_
      uniq := fun k' o1 o2 b h1 h2 => ?_
      ready := fun k' b hb hno => ?_
      room := fun k' o' ho' => ?_
      iblk := fun k' o' ho' => ?_
      ary := fun c w hcw o' ho' => ?_
      apos := hA.apos
      aapart := hA.aapart
      apart := fun k1 o1 k2 o2 h1 h2 hne w a1 a2 => ?_ }
  · -- the pools
    have hncPool : NoClash (V.opWS k o R) (fun y g => y = po ∧ g = Tpool.freeF (V.pool t)) :=
      V.noclash_of hN.subPref hwN hwI
        (fun _ g ⟨_, hg⟩ => hg ▸ V.notNest_of_name (hN.freeInl t) (hN.freeSub t))
        (fun _ _ ⟨e, _⟩ => e ▸ V.poolOwner_objOk hN hpo)
        (fun x f hx ⟨_, hf⟩ => by
          subst hf
          rcases hx with ⟨-, hf⟩ | ⟨r, -, -, hf⟩
          · exact hN.free k t hf
          · exact hN.freeR k t (hN.wnrn k _ hf))
    refine pool_keep hw (hA.pool t po hpo) (V.ownerK_afree hpo _ _) (fun x f hx => ?_)
    refine ⟨hncPool x f po (Tpool.freeF (V.pool t)) hx ⟨rfl, rfl⟩, fun b hbF e => ?_⟩
    rcases hx with ⟨rfl, -⟩ | ⟨r, hr, rfl, -⟩
    · rcases V.owner_root ho with e' | ⟨t', b', hb', e'⟩
      · rw [e'] at e; cases e
      · rw [e'] at e; cases e
        exact V.live_not_free hN.poolOrd hA.nodup hA.pempty hb' hbF
    · have hrb : r = b := by simpa [Obj.path] using e
      subst hrb; exact V.live_not_free hN.poolOrd hA.nodup hA.pempty (hRl r hr) hbF
  · -- the clearable rows
    have hzl := V.flat_leaf ht z hz
    rcases hwW with ⟨x, f, rfl, hf, rfl⟩ | ⟨x, f, ⟨r, hr, rfl⟩, hf, rfl⟩ | hx
    · rw [← V.leaf_eq hN hA.nodup hA.pempty hb hzl (x := o)
        (V.notNest_of_name (hN.inlI k f (Or.inl hf)) (hN.subI k f (Or.inl hf)))
        (V.owner_objOk hN ho)
        (fun _ N hsf => (hN.strDisj t f N hsf f (Or.inl rfl)).2.2.2.1 k |>.1 hf) hov]
      exact (V.spec s k).repReadable hrep _ (Or.inl ⟨o.path, f, rfl, by rw [(V.ix k).on_eq]; exact hf, rfl⟩)
    · rw [← V.leaf_eq hN hA.nodup hA.pempty hb hzl (x := .row r)
        (V.notNest_of_name (hN.inlI k f (Or.inr (hN.wnrn k f hf))) (hN.subI k f (Or.inr (hN.wnrn k f hf))))
        (V.objOk_row r)
        (fun _ N hsf => (hN.strDisj t f N hsf f (Or.inl rfl)).2.2.2.1 k |>.2 hf) hov]
      by_cases hl' : r ∈ l
      · exact (V.spec s k).repReadable hrep _ (Or.inr ⟨rowP r, f,
          ((V.ix k).rows_tv _ _ _).mpr (List.mem_map_of_mem hl'), by rw [(V.ix k).rn_eq]; exact hN.wnrn k f hf, rfl⟩)
      · have hS : (V.spec s k).Ready m' (rowP r) ((V.ix k).tv _ []) (rowP r) :=
          ((V.ix k).ready_tv _ _ _ _ _).mpr (hrdy r hr hl')
        exact (V.spec s k).readyReadable hS _ ⟨rowP r, f, rfl, by rw [(V.ix k).rn_eq]; exact hN.wnrn k f hf, rfl⟩
    · exfalso
      obtain ⟨b', vs, rfl, hvs, -⟩ := (V.spec s k).auxPtr hRep _ ((hauxE _).mpr hx)
      obtain ⟨g, rest, hg⟩ := Delete.Zw_head V.structs (V.pool t).elem z hz
      have hne := Delete.fldHead_not_arr hvs (x := pathApp (rowP b) z.1) (f := g) (s := rest) (by simp [pathApp, rowP, hg])
        (hA.clear t ht b hb z hz)
      rcases Bool.eq_false_or_eq_true (decide (b = b')) with e | e
      · simp at e; subst e; exact hne (by simp [pathApp, rowP])
      · simp at e
        have : (⟨.blk b', []⟩ : Path).overlaps (pathApp (rowP b) z.1) = false :=
          overlaps_of_root_ne (by simp [pathApp, rowP]; exact fun h => e h.symm)
        rw [this] at hov; cases hov
  · -- the values
    have hag := hw.agree (RS := fun y' g' => y' = y ∧ g' = g)
      (V.noclash_of hN.subPref hwN hwI
        (fun _ _ ⟨e1, e2⟩ => by subst e1; subst e2; exact V.notNest_val hN hA.nodup hA.pempty hy)
        (fun _ _ ⟨e, _⟩ => e ▸ V.valAt_objOk hy)
        (fun x f hx ⟨e1, e2⟩ => by
          subst e1; subst e2
          rcases hx with ⟨-, hf⟩ | ⟨r, -, -, hf⟩
          · exact hN.vals k f (Or.inl hf) (V.valAt_name hy)
          · exact hN.vals k f (Or.inr hf) (V.valAt_name hy)))
      (fun y' g' ⟨e1, e2⟩ => by
        subst e1; subst e2; have := hA.val _ _ hy; simp only [rdP] at this; rw [this]; rfl)
      (fun y' g' ⟨e1, e2⟩ => by subst e1; subst e2; exact V.valAt_afree hy _)
    rw [hag y g ⟨rfl, rfl⟩]
    exact hA.val y g hy
  · -- free-row tracked Smallstr byte arrays
    obtain ⟨vs, hvs, hlen⟩ := hA.sbytes t po b hpo hb f N hsf
    have hsd := hN.strDisj t f N hsf f (Or.inl rfl)
    have hag := hw.agree (RS := fun y' g' => y' = .row b ∧ g' = f)
      (V.noclash_of hN.subPref hwN hwI
        (fun _ _ ⟨_, e2⟩ => e2 ▸ V.notNest_of_name hsd.1 hsd.2.1)
        (fun _ _ ⟨e1, _⟩ => e1 ▸ V.objOk_row b)
        (fun _ g hx ⟨_, e2⟩ => by
          subst e2
          rcases hx with ⟨-, hf⟩ | ⟨_, -, -, hf⟩
          · exact (hsd.2.2.2.1 k).1 hf
          · exact (hsd.2.2.2.1 k).2 hf))
      (fun _ _ ⟨e1, e2⟩ => by rw [e1, e2]; show (rdP m (rowP b) f).isSome; rw [hvs]; rfl)
      (fun _ _ ⟨e1, _⟩ => by rw [e1]; exact AFree.row _ b _)
    exact ⟨vs, (hag (.row b) f ⟨rfl, rfl⟩).trans hvs, hlen⟩
  · -- live-row tracked Smallstr representations
    obtain ⟨bs, kk, h1, h2, hinv, hrepS⟩ := hA.sval t b hb f N hsf
    have hkeepS : ∀ g, (g = f ∨ g = Smallstr.cntF f) → (rdP m (rowP b) g).isSome →
        rdP m' (rowP b) g = rdP m (rowP b) g := fun g hg hrd => by
      have hsd := hN.strDisj t f N hsf g hg
      exact hw.agree (RS := fun y' g' => y' = .row b ∧ g' = g)
        (V.noclash_of hN.subPref hwN hwI
          (fun _ _ ⟨_, e2⟩ => e2 ▸ V.notNest_of_name hsd.1 hsd.2.1)
          (fun _ _ ⟨e1, _⟩ => e1 ▸ V.objOk_row b)
          (fun _ g' hx ⟨_, e2⟩ => by
            subst e2
            rcases hx with ⟨-, hf⟩ | ⟨_, -, -, hf⟩
            · exact (hsd.2.2.2.1 k).1 hf
            · exact (hsd.2.2.2.1 k).2 hf))
        (fun _ _ ⟨e1, e2⟩ => by rw [e1, e2]; exact hrd)
        (fun _ _ ⟨e1, _⟩ => by rw [e1]; exact AFree.row _ b _)
        (.row b) g ⟨rfl, rfl⟩
    exact ⟨bs, kk, (hkeepS f (Or.inl rfl) (by rw [h1]; rfl)).trans h1,
      (hkeepS _ (Or.inr rfl) (by rw [h2]; rfl)).trans h2, hinv, hrepS⟩
  · -- the representations
    by_cases e : k' = k ∧ o' = o
    · obtain ⟨rfl, rfl⟩ := e
      simpa [VSch.viewOf, VSch.spec, VSch.key_setIxCB] using hrep
    · have hv : V.viewOf (s.setIxCB k o l c' b') k' o' = V.viewOf s k' o' := by
        simp only [VSch.viewOf, VSch.key_setIxCB, State.setIxCB_other _ _ _ _ e]
      rw [hv]
      exact rep_keep hA ho' hw (opWS_noclash_rep hN hA.nodup hA.pempty ho hRo ho' e) hwo
        (fun b h1 h2 => hA.apart k o k' o' ho ho' (fun e' => e ⟨(Prod.mk.inj e').1.symm,
          (Prod.mk.inj e').2.symm⟩) _ h1 h2)
  · -- empty at a non-owner
    by_cases e : k' = k ∧ o' = o
    · obtain ⟨rfl, rfl⟩ := e; exact absurd ho hno
    · rw [State.setIxCB_other _ _ _ _ e]; exact hA.empty k' o' hno
  · -- members are live
    by_cases e : k' = k ∧ o' = o
    · obtain ⟨rfl, rfl⟩ := e
      simp only [State.setIxCB_self] at hb
      exact hl b hb
    · rw [State.setIxCB_other _ _ _ _ e] at hb; exact hA.live k' o' b hb
  · -- one owner per member
    by_cases e1 : k' = k ∧ o1 = o <;> by_cases e2 : k' = k ∧ o2 = o
    · exact e1.2.trans e2.2.symm
    · obtain ⟨rfl, rfl⟩ := e1
      simp only [State.setIxCB_self] at h1
      rw [State.setIxCB_other _ _ _ _ e2] at h2
      exact absurd h2 (hlu b h1 o2 (fun e => e2 ⟨rfl, e⟩))
    · obtain ⟨rfl, rfl⟩ := e2
      simp only [State.setIxCB_self] at h2
      rw [State.setIxCB_other _ _ _ _ e1] at h1
      exact absurd h1 (hlu b h2 o1 (fun e => e1 ⟨rfl, e⟩))
    · rw [State.setIxCB_other _ _ _ _ e1] at h1
      rw [State.setIxCB_other _ _ _ _ e2] at h2
      exact hA.uniq k' o1 o2 b h1 h2
  · -- readiness
    rw [VSch.key_setIxCB]
    by_cases hk : k' = k
    · subst hk
      by_cases hR : R b
      · exact hrdy b hR (by simpa using hno o)
      · have hold' : ∀ o', b ∉ s.ix k' o' := by
          intro o' hb'
          by_cases eo : o' = o
          · subst eo; exact hR (hRv b hb')
          · exact hno o' (by rw [State.setIxCB_other _ _ _ _ (fun e => eo e.2)]; exact hb')
        refine ready_keep hw (hA.ready k' b hb hold') (V.noclash_of hN.subPref hwN hwI
          (fun _ g ⟨_, hg⟩ => V.notNest_of_name (hN.inlI k' g (Or.inr hg)) (hN.subI k' g (Or.inr hg)))
          (fun _ _ ⟨e, _⟩ => e ▸ V.objOk_row b) ?_)
        rintro x f (⟨rfl, hf⟩ | ⟨r, hr, rfl, hf⟩) ⟨e, hg⟩
        · exact hN.onrn k' f hf hg
        · cases e; exact hR hr
    · have hold' : ∀ o', b ∉ s.ix k' o' := fun o' hb' =>
        hno o' (by rw [State.setIxCB_other _ _ _ _ (fun e => hk e.1)]; exact hb')
      have hkk : k ≠ k' := fun e => hk e.symm
      refine ready_keep hw (hA.ready k' b hb hold') (V.noclash_of hN.subPref hwN hwI
        (fun _ g ⟨_, hg⟩ => V.notNest_of_name (hN.inlI k' g (Or.inr hg)) (hN.subI k' g (Or.inr hg)))
        (fun _ _ ⟨e, _⟩ => e ▸ V.objOk_row b) ?_)
      rintro x f (⟨-, hf⟩ | ⟨r, -, -, hf⟩) ⟨-, hg⟩
      · exact hN.ixx k k' hkk f (Or.inl hf) hg
      · exact hN.ixx k k' hkk f (Or.inr hf) hg
  · -- the rooms
    by_cases e : k' = k ∧ o' = o
    · obtain ⟨rfl, rfl⟩ := e; simp [State.setIxCB, hroom]
    · have hon := hw.agree (RS := fun y g => y = o' ∧ g ∈ (V.ix k').on)
        ((opWS_noclash_rep hN hA.nodup hA.pempty ho hRo ho' e).mono (fun y g h => Or.inl h))
        (fun y g ⟨e1, hg⟩ => by
          subst e1; exact (V.spec s k').repReadable (hA.rep k' y ho') _ (Or.inl ⟨y.path, g, rfl,
            by rw [(V.ix k').on_eq]; exact hg, rfl⟩))
        (fun y g ⟨e1, _⟩ => by subst e1; exact V.owner_afree ho' _ g)
      rw [(V.ix k').room_reads m m' o'.path (fun f hf => hon o' f ⟨rfl, hf⟩), State.setIxCB_capOther _ _ _ _ e]
      exact hA.room k' o' ho'
  · -- the backing blocks
    by_cases e : k' = k ∧ o' = o
    · obtain ⟨rfl, rfl⟩ := e; simp [State.setIxCB, hblk]
    · have hon := hw.agree (RS := fun y g => y = o' ∧ g ∈ (V.ix k').on)
        ((opWS_noclash_rep hN hA.nodup hA.pempty ho hRo ho' e).mono (fun y g h => Or.inl h))
        (fun y g ⟨e1, hg⟩ => by
          subst e1; exact (V.spec s k').repReadable (hA.rep k' y ho') _ (Or.inl ⟨y.path, g, rfl,
            by rw [(V.ix k').on_eq]; exact hg, rfl⟩))
        (fun y g ⟨e1, _⟩ => by subst e1; exact V.owner_afree ho' _ g)
      rw [(V.ix k').blk_reads m m' o'.path (fun f hf => hon o' f ⟨rfl, hf⟩), State.setIxCB_iblkOther _ _ _ _ e]
      exact hA.iblk k' o' ho'
  · -- the arrays
    have hT := hA.ary c w hcw o' ho'
    have tn := hN.tnames c w hcw
    have hrd : ∀ f, (f = Tary.nF c ∨ f = Tary.mF c ∨ f = Tary.eF c) → (readMem m (fldPath o'.path f)).isSome := by
      rintro f (rfl | rfl | rfl)
      · have := hT.n; simp only [rdP] at this; rw [this]; rfl
      · have := hT.max; simp only [rdP] at this; rw [this]; rfl
      · have := hT.elems; simp only [rdP] at this; rw [this]; rfl
    have hnc : NoClash (V.opWS k o R) (fun y g => y = o' ∧ (g = Tary.nF c ∨ g = Tary.mF c ∨ g = Tary.eF c)) :=
      V.noclash_of hN.subPref hwN hwI
        (fun y g ⟨_, hg⟩ => V.notNest_of_name (tn g hg).1 (tn g hg).2.1)
        (fun y g ⟨e, _⟩ => e ▸ V.taryOwner_objOk hN hcw ho')
        (fun x f hx ⟨e, hf⟩ => by
          subst e
          rcases hx with ⟨-, hf'⟩ | ⟨r, -, -, hf'⟩
          · exact ((tn f hf).2.2.2.2.1 k).1 hf'
          · exact ((tn f hf).2.2.2.2.1 k).2 hf')
    refine ary_keep hT hpw (fun w0 hw0 => ⟨fun f hf => ?_, fun b hB i hi => ⟨?_, fun z hz => ?_⟩⟩)
    · rcases hw0 with ⟨x, g, rfl, hg, rfl⟩ | ⟨x, g, ⟨r, hr, rfl⟩, hg, rfl⟩ | hx
      · cases e : (fldPath o.path g).overlaps (fldPath o'.path f)
        · rfl
        · exact absurd (ofp_clash o o' g f e) (hnc o g o' f (Or.inl ⟨rfl, hg⟩) ⟨rfl, hf⟩)
      · show (fldPath (Obj.row r).path g).overlaps (fldPath o'.path f) = false
        cases e : (fldPath (Obj.row r).path g).overlaps (fldPath o'.path f)
        · rfl
        · exact absurd (ofp_clash (.row r) o' g f e) (hnc (.row r) g o' f (Or.inr ⟨r, hr, rfl, hg⟩) ⟨rfl, hf⟩)
      · obtain ⟨b', vs, rfl, hvs, hp⟩ := (V.spec s k).auxPtr hRep _ ((hauxE _).mpr hx)
        exact overlaps_of_root_ne (fun e => fld_not_elemarr hvs hp (hrd f hf)
          (fun h => (tn f hf).2.2.2.1 (V.auxF_sub_A k f (by rw [← (V.ix k).auxF_eq (V.key s k)]; exact h))) e.symm)
    · rcases hw0 with ⟨x, g, rfl, hg, rfl⟩ | ⟨x, g, ⟨r, hr, rfl⟩, hg, rfl⟩ | hx
      · exact obj_fld_idx (V.ownerK_not_elem (w := V.own k) (by
          unfold VSch.Owner at ho; unfold VSch.OwnerK; exact ho)) g b i []
      · exact obj_fld_idx (x := .row r) (fun _ _ e => by cases e) g b i []
      · obtain ⟨b', vs, rfl, hvs, hp⟩ := (V.spec s k).auxPtr hRep _ ((hauxE _).mpr hx)
        obtain ⟨z0, hz0, st0, g0, hst0, hg0⟩ := hN.tleaf c w hcw
        have hbb := ary_not_arr hT hB hi ⟨z0, hz0, st0, g0, hst0, fun h => hg0 (V.auxF_sub_A k g0
          (by rw [← (V.ix k).auxF_eq (V.key s k)]; exact h))⟩ hvs hp
        exact overlaps_of_root_ne (by simp [Tary.elemP]; exact fun e => hbb e.symm)
    · rcases hw0 with ⟨x, g, rfl, hg, rfl⟩ | ⟨x, g, ⟨r, hr, rfl⟩, hg, rfl⟩ | hx
      · exact obj_fld_idx (V.ownerK_not_elem (w := V.own k) (by
          unfold VSch.Owner at ho; unfold VSch.OwnerK; exact ho)) g b i z.1
      · exact obj_fld_idx (x := .row r) (fun _ _ e => by cases e) g b i z.1
      · obtain ⟨b', vs, rfl, hvs, hp⟩ := (V.spec s k).auxPtr hRep _ ((hauxE _).mpr hx)
        obtain ⟨z0, hz0, st0, g0, hst0, hg0⟩ := hN.tleaf c w hcw
        have hbb := ary_not_arr hT hB hi ⟨z0, hz0, st0, g0, hst0, fun h => hg0 (V.auxF_sub_A k g0
          (by rw [← (V.ix k).auxF_eq (V.key s k)]; exact h))⟩ hvs hp
        exact overlaps_of_root_ne (by simp [pathApp, Tary.elemP]; exact fun e => hbb e.symm)
  · -- the blocks
    rw [VSch.owner_setIxCB] at h1 h2
    by_cases e1 : k1 = k ∧ o1 = o <;> by_cases e2 : k2 = k ∧ o2 = o
    · exact hne (by rw [e1.1, e1.2, e2.1, e2.2])
    · obtain ⟨rfl, rfl⟩ := e1
      have a2' := (hauxK k2 o2 h2 e2 w).mp a2
      rcases haux w a1 with a1' | ⟨b, hb, rfl⟩
      · exact hA.apart k1 o1 k2 o2 h1 h2 hne w a1' a2'
      · have := hold k2 o2 _ h2 a2' b rfl; omega
    · obtain ⟨rfl, rfl⟩ := e2
      have a1' := (hauxK k1 o1 h1 e1 w).mp a1
      rcases haux w a2 with a2' | ⟨b, hb, rfl⟩
      · exact hA.apart k1 o1 k2 o2 h1 h2 hne w a1' a2'
      · have := hold k1 o1 _ h1 a1' b rfl; omega
    · exact hA.apart k1 o1 k2 o2 h1 h2 hne w ((hauxK k1 o1 h1 e1 w).mp a1) ((hauxK k2 o2 h2 e2 w).mp a2)

/-- **The frame theorem of the view** (backing block unchanged). -/
theorem op_frame (hN : V.NamesOk) (hA : V.AbsF m s F) {k : Fin V.ni} {o : Obj} (ho : V.Owner s k o)
    {R : Nat → Prop} (hRl : ∀ r, R r → r ∈ V.allLive s (V.elem k))
    (hRo : ∀ r o', R r → r ∈ s.ix k o' → o' = o) (hRv : ∀ r ∈ s.ix k o, R r)
    (hRr : ∀ r, R r → ∀ f ∈ (V.ix k).rn, (rdP m (rowP r) f).isSome)
    (hpw : PWrites (fun w => NameFp (· = o.path) (V.ix k).on w ∨
      NameFp (fun x => ∃ r, R r ∧ x = rowP r) (V.ix k).wn w ∨ (V.ix k).aux m o.path w) m m')
    (hf' : m'.Fresh) {l : List Nat}
    (hrep : (V.spec s k).Rep m' o.path ((V.ix k).tv (V.key s k) (l.map rowP)))
    (haux : ∀ w, (V.ix k).aux m' o.path w → (V.ix k).aux m o.path w ∨ ∃ b, m.next ≤ b ∧ w = ⟨.blk b, []⟩)
    (hl : ∀ r ∈ l, r ∈ V.allLive s (V.elem k))
    (hlu : ∀ r ∈ l, ∀ o', o' ≠ o → r ∉ s.ix k o')
    (hrdy : ∀ r, R r → r ∉ l → (V.ix k).RReady (V.key s k) m' (rowP r))
    {c' : Nat} (hroom : (V.ix k).room m' o.path = c')
    (hblk : (V.ix k).blk m' o.path = s.iblk k o) :
    V.AbsF m' (s.setIxC k o l c') F := by
  rw [State.setIxC_eq_setIxCB]
  exact op_frameB hN hA ho hRl hRo hRv hRr hpw hf' hrep haux hl hlu hrdy hroom hblk

end frame

end Amcc.View
