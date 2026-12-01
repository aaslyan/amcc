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

/-- `s` with index `k`'s list at `o` replaced by `l` and its room there set to `c`. -/
def State.setIxC {np ni : Nat} (s : State np ni) (k : Fin ni) (o : Obj) (l : List Nat) (c : Nat) : State np ni :=
  { s with ix := fun k' o' => if k' = k ∧ o' = o then l else s.ix k' o',
           cap := fun k' o' => if k' = k ∧ o' = o then c else s.cap k' o' }

/-- `s` with index `k`'s list at `o` replaced by `l`. -/
def State.setIx {np ni : Nat} (s : State np ni) (k : Fin ni) (o : Obj) (l : List Nat) : State np ni :=
  s.setIxC k o l (s.cap k o)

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
  V.rootVals ++ (List.finRange V.np).flatMap (fun t => V.rowVals t ++ (V.inls t).flatMap (fun a => V.inlVals t a.1))

/-- Every inline array's name. -/
def inlNames : List Ident := (List.finRange V.np).flatMap (fun t => (V.inls t).map (·.1))

/-- Two owner kinds never name the same object: different pools, or different inline arrays. -/
def ownApartK (w w' : Own V.np) : Bool :=
  match w, w' with
  | .root, .root => false
  | .rows t, .rows t' => t != t'
  | .inl t a _, .inl t' a' _ => t != t' || a != a'
  | _, _ => true

/-- Two indexes' owners are never the same object. -/
def ownApart (k k' : Fin V.ni) : Bool := V.ownApartK (V.own k) (V.own k')

/-- **The schema's names keep its parts apart.** -/
structure NamesOk : Prop where
  poolOrd : V.PoolOrd
  poolOwnInl : ∀ t pt f n, V.poolOwn t = .inl pt f n → (f, n) ∈ V.inls pt
  ixx : ∀ k k', k ≠ k' → ∀ f, (f ∈ (V.ix k).on ∨ f ∈ (V.ix k).wn) → f ∉ (V.ix k').rn
  ixxW : ∀ k k', k ≠ k' → ∀ f ∈ (V.ix k).wn, f ∉ (V.ix k').on
  /-- Two indexes share an owner name only when their owners are never the same object. -/
  ixxO : ∀ k k', k ≠ k' → ∀ f ∈ (V.ix k).on, f ∈ (V.ix k').on → V.ownApart k k' = true
  onrn : ∀ k, ∀ f ∈ (V.ix k).on, f ∉ (V.ix k).rn
  wnrn : ∀ k, ∀ f ∈ (V.ix k).wn, f ∈ (V.ix k).rn
  vals : ∀ k f, (f ∈ (V.ix k).on ∨ f ∈ (V.ix k).wn) → f ∉ V.valNames
  inlI : ∀ k f, (f ∈ (V.ix k).on ∨ f ∈ (V.ix k).rn) → f ∉ V.inlNames
  /-- A row's value fields are not named like its own inline arrays. -/
  inlVRow : ∀ t g, g ∈ V.rowVals t → ∀ n, (g, n) ∉ V.inls t
  free : ∀ k t, Tpool.freeF (V.pool t) ∉ (V.ix k).on
  freeR : ∀ k t, Tpool.freeF (V.pool t) ∉ (V.ix k).rn
  freeInl : ∀ t, Tpool.freeF (V.pool t) ∉ V.inlNames
  root : ∀ k, V.own k = .root → (V.ixc k).glob = some V.g
  nonroot : ∀ k t, V.own k = .rows t → (V.ixc k).glob = none
  nonrootI : ∀ k t f n, V.own k = .inl t f n → (V.ixc k).glob = none
  ownInl : ∀ k t f n, V.own k = .inl t f n → (f, n) ∈ V.inls t
  inlElem : ∀ k t f n, V.own k = .inl t f n → V.elem k ≠ t
  /-- An ordered index reads its key. -/
  keyIn : ∀ k f, V.keyF k = some f → f ∈ (V.ix k).rn
  /-- No value field is a pool's head. -/
  freeV : ∀ t, Tpool.freeF (V.pool t) ∉ V.valNames
  /-- An array's owner fields are no other part's names. -/
  tnames : ∀ c w, (c, w) ∈ V.tarys → ∀ f, (f = Tary.nF c ∨ f = Tary.mF c ∨ f = Tary.eF c) →
    f ∉ V.inlNames ∧ f ∉ V.valNames ∧ f ∉ V.A ∧ (∀ k, f ∉ (V.ix k).on ∧ f ∉ (V.ix k).wn) ∧
      ∀ t, f ≠ Tpool.freeF (V.pool t)
  tnamesR : ∀ c w, (c, w) ∈ V.tarys → ∀ f, (f = Tary.nF c ∨ f = Tary.mF c ∨ f = Tary.eF c) →
    ∀ k, f ∉ (V.ix k).rn
  tdist : ∀ c w c' w', (c, w) ∈ V.tarys → (c', w') ∈ V.tarys → c ≠ c' →
    ∀ f, (f = Tary.nF c ∨ f = Tary.mF c ∨ f = Tary.eF c) → f ≠ Tary.nF c' ∧ f ≠ Tary.mF c' ∧ f ≠ Tary.eF c'
  tOwnInl : ∀ c t a n, (c, Own.inl t a n) ∈ V.tarys → (a, n) ∈ V.inls t
  /-- An array's elements have a leaf named unlike any index's block records. -/
  tleaf : ∀ c w, (c, w) ∈ V.tarys → ∃ z ∈ Tpool.Zw V.structs c.elem, ∃ st g, z.1 = st ++ [.fld g] ∧ g ∉ V.A

/-- `a` is an inline array of the live row `b`. -/
def InlAt (s : State V.np V.ni) (b : Nat) (a : Ident) : Prop := ∃ t, b ∈ V.allLive s t ∧ ∃ n, (a, n) ∈ V.inls t

/-- An inline element is an element of one of its live row's inline arrays. -/
def InlOk (s : State V.np V.ni) (y : Obj) : Prop := ∀ r a i, y = .inl r a i → ∃ b, r = .blk b ∧ V.InlAt s b a

/-- A field of a row that is not one of the row's inline arrays. -/
def NotInl (s : State V.np V.ni) (x : Obj) (f : Ident) : Prop := ∀ b, x = .row b → ¬ V.InlAt s b f

theorem inlAt_name {s : State V.np V.ni} {b : Nat} {a : Ident} (h : V.InlAt s b a) : a ∈ V.inlNames := by
  obtain ⟨t, -, n, hn⟩ := h
  exact List.mem_flatMap.mpr ⟨t, List.mem_finRange t, List.mem_map.mpr ⟨(a, n), hn, rfl⟩⟩

theorem notInl_of_name {s : State V.np V.ni} {x : Obj} {f : Ident} (h : f ∉ V.inlNames) : V.NotInl s x f :=
  fun _ _ hi => h (V.inlAt_name hi)

theorem inlOk_row {s : State V.np V.ni} (b : Nat) : V.InlOk s (.row b) := fun _ _ _ e => by cases e

theorem owner_inlOk (hN : V.NamesOk) {s : State V.np V.ni} {k : Fin V.ni} {o : Obj} (ho : V.Owner s k o) :
    V.InlOk s o := by
  intro r a i e
  unfold Owner at ho
  cases hk : V.own k with
  | root => rw [hk] at ho; subst ho; cases e
  | rows t => rw [hk] at ho; obtain ⟨b, -, rfl⟩ := ho; cases e
  | inl t f n =>
    rw [hk] at ho
    obtain ⟨b, hb, j, -, rfl⟩ := ho
    obtain ⟨rfl, rfl, -⟩ := Obj.inl.inj e
    exact ⟨b, rfl, t, hb, n, hN.ownInl k t f n hk⟩

theorem poolOwner_inlOk (hN : V.NamesOk) {s : State V.np V.ni} {t : Fin V.np} {o : Obj}
    (ho : V.OwnerK s (V.poolOwn t) o) : V.InlOk s o := by
  intro r a i e
  unfold OwnerK at ho
  cases ht : V.poolOwn t with
  | root => rw [ht] at ho; subst ho; cases e
  | rows pt => rw [ht] at ho; obtain ⟨b, -, rfl⟩ := ho; cases e
  | inl pt f n =>
    rw [ht] at ho
    obtain ⟨b, hb, j, -, rfl⟩ := ho
    obtain ⟨rfl, rfl, -⟩ := Obj.inl.inj e
    exact ⟨b, rfl, pt, hb, n, hN.poolOwnInl t pt f n ht⟩

theorem ownerK_inlOk (hN : V.NamesOk) {s : State V.np V.ni} {c : FieldCtx} {w : Own V.np} (hcw : (c, w) ∈ V.tarys)
    {o : Obj} (ho : V.OwnerK s w o) : V.InlOk s o := by
  intro r a i e
  unfold OwnerK at ho
  cases w with
  | root => subst ho; cases e
  | rows t => obtain ⟨b, -, rfl⟩ := ho; cases e
  | inl t f n =>
    obtain ⟨b, hb, j, -, rfl⟩ := ho
    obtain ⟨rfl, rfl, -⟩ := Obj.inl.inj e
    exact ⟨b, rfl, t, hb, n, hN.tOwnInl c t f n hcw⟩

theorem ownerK_afree {s : State V.np V.ni} {w : Own V.np} {o : Obj} (ho : V.OwnerK s w o) (B : List Ident)
    (g : Ident) : AFree B o g := by
  unfold OwnerK at ho
  cases w with
  | root => subst ho; exact AFree.glob B _ g
  | rows t => obtain ⟨b, -, rfl⟩ := ho; exact AFree.row B b g
  | inl t f n => obtain ⟨b, -, i, -, rfl⟩ := ho; exact AFree.inl B _ _ _ g

theorem ownerK_not_elem {s : State V.np V.ni} {w : Own V.np} {o : Obj} (ho : V.OwnerK s w o) :
    ∀ b i, o ≠ .elem b i := by
  intro b i e; subst e
  unfold OwnerK at ho
  cases w with
  | root => cases ho
  | rows t => obtain ⟨_, -, e⟩ := ho; cases e
  | inl t f n => obtain ⟨_, -, _, -, e⟩ := ho; cases e

theorem valAt_inlOk {s : State V.np V.ni} {y : Obj} {g : Ident} (h : V.ValAt s y g) : V.InlOk s y := by
  intro r a i e
  subst e
  cases r with
  | glob _ => exact h.elim
  | ro _ => exact h.elim
  | blk b =>
    obtain ⟨t, hb, n, hn, -, -⟩ := h
    exact ⟨b, rfl, t, hb, n, hn⟩

theorem valAt_name {s : State V.np V.ni} {y : Obj} {g : Ident} (h : V.ValAt s y g) : g ∈ V.valNames := by
  unfold valNames
  match y, h with
  | .glob _, ⟨_, hg⟩ => exact List.mem_append_left _ hg
  | .row b, ⟨t, _, hg⟩ =>
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, List.mem_finRange t, List.mem_append_left _ hg⟩)
  | .inl (.blk b) a i, ⟨t, _, n, hn, _, hg⟩ =>
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, List.mem_finRange t,
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨(a, n), hn, hg⟩)⟩)

theorem valAt_afree {s : State V.np V.ni} {y : Obj} {g : Ident} (h : V.ValAt s y g) (B : List Ident) :
    AFree B y g := by
  intro b i e; subst e; exact h.elim

/-- **No clash, by names.** Written and read fields clash only as the same
field of the same object, when neither side's names are inline arrays. -/
theorem noclash_of {s : State V.np V.ni} {WS RS : Obj → Ident → Prop}
    (hwN : ∀ x f, WS x f → V.NotInl s x f) (hwI : ∀ x f, WS x f → V.InlOk s x)
    (hrN : ∀ y g, RS y g → V.NotInl s y g) (hrI : ∀ y g, RS y g → V.InlOk s y)
    (h : ∀ x f, WS x f → RS x f → False) : NoClash WS RS := by
  rintro x f y g hx hy (⟨rfl, rfl⟩ | ⟨r, i, rfl, rfl⟩ | ⟨r, i, rfl, rfl⟩)
  · exact h x f hx hy
  · obtain ⟨b, rfl, hb⟩ := hrI _ _ hy r f i rfl
    exact hwN _ f hx b rfl hb
  · obtain ⟨b, rfl, hb⟩ := hwI _ _ hx r g i rfl
    exact hrN _ g hy b rfl hb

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

/-- A value field of a row is not one of its inline arrays. -/
theorem notInl_val (hN : V.NamesOk) {s : State V.np V.ni} {F : Fin V.np → Obj → List Nat}
    (h : (V.poolRows s F).Nodup)
    (hpe : ∀ t o, ¬ V.OwnerK s (V.poolOwn t) o → F t o = [] ∧ s.live t o = [])
    {y : Obj} {g : Ident} (hy : V.ValAt s y g) : V.NotInl s y g := by
  rintro b rfl ⟨t', hb', n, hn⟩
  obtain ⟨t, hb, hg⟩ := hy
  obtain rfl := V.live_apart hN.poolOrd h hpe hb hb'
  exact hN.inlVRow t g hg n hn

/-- Owners of owner kinds that are apart are different objects. -/
theorem ownerK_apart (hord : V.PoolOrd) {s : State V.np V.ni} {F : Fin V.np → Obj → List Nat}
    (h : (V.poolRows s F).Nodup)
    (hpe : ∀ t o, ¬ V.OwnerK s (V.poolOwn t) o → F t o = [] ∧ s.live t o = [])
    {w w' : Own V.np} {o : Obj}
    (h1 : V.OwnerK s w o) (h2 : V.OwnerK s w' o) (ha : V.ownApartK w w' = true) : False := by
  unfold OwnerK at h1 h2
  unfold ownApartK at ha
  cases w <;> cases w'
  · cases ha
  · obtain ⟨b, -, rfl⟩ := h2; cases h1
  · obtain ⟨b, -, i, -, rfl⟩ := h2; cases h1
  · obtain ⟨b, -, rfl⟩ := h1; cases h2
  · next t t' =>
    obtain ⟨b, hb, rfl⟩ := h1
    obtain ⟨b', hb', e⟩ := h2
    cases e
    simp only [bne_iff_ne, ne_eq] at ha
    exact ha (V.live_apart hord h hpe hb hb')
  · obtain ⟨b, -, rfl⟩ := h1; obtain ⟨b', -, i, -, e⟩ := h2; cases e
  · obtain ⟨b, -, i, -, rfl⟩ := h1; cases h2
  · obtain ⟨b, -, i, -, rfl⟩ := h1; obtain ⟨b', -, e⟩ := h2; cases e
  · next t a n t' a' n' =>
    obtain ⟨b, hb, i, -, rfl⟩ := h1
    obtain ⟨b', hb', i', -, e⟩ := h2
    cases e
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at ha
    rcases ha with ha | ha
    · exact ha (V.live_apart hord h hpe hb hb')
    · exact ha (by simp)

/-- Owners of indexes whose owners are apart are different objects. -/
theorem owner_apart (hord : V.PoolOrd) {s : State V.np V.ni} {F : Fin V.np → Obj → List Nat}
    (h : (V.poolRows s F).Nodup)
    (hpe : ∀ t o, ¬ V.OwnerK s (V.poolOwn t) o → F t o = [] ∧ s.live t o = [])
    {k k' : Fin V.ni} {o : Obj}
    (h1 : V.Owner s k o) (h2 : V.Owner s k' o) (ha : V.ownApart k k' = true) : False :=
  V.ownerK_apart hord h hpe h1 h2 ha

theorem leafB_cases {t : Fin V.np} {st : List PathStep} (h : V.LeafB t st = true) :
    (∃ g, st = [.fld g] ∧ ∀ n, (g, n) ∉ V.inls t) ∨
      (∃ a n i g, (a, n) ∈ V.inls t ∧ i < n ∧ st = [.fld a, .idx i, .fld g]) := by
  unfold LeafB at h
  split at h
  · next g =>
    refine Or.inl ⟨g, rfl, fun n hn => ?_⟩
    simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at h
    exact h _ hn rfl
  · next a i g =>
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨a', n⟩, hn, rfl, hi⟩ := h
    exact Or.inr ⟨a', n, i, g, hn, hi, rfl⟩
  · cases h

/-- **A written field that overlaps a leaf of a live row is that leaf.** -/
theorem leaf_eq (hord : V.PoolOrd) {s : State V.np V.ni} {F : Fin V.np → Obj → List Nat}
    (h : (V.poolRows s F).Nodup)
    (hpe : ∀ t o, ¬ V.OwnerK s (V.poolOwn t) o → F t o = [] ∧ s.live t o = [])
    {t : Fin V.np} {b : Nat}
    (hb : b ∈ V.allLive s t) {st : List PathStep} (hst : V.LeafB t st = true) {x : Obj} {f : Ident}
    (hf : V.NotInl s x f) (hx : V.InlOk s x)
    (ho : (fldPath x.path f).overlaps (pathApp (Tpool.rowP b) st) = true) :
    fldPath x.path f = pathApp (Tpool.rowP b) st := by
  rcases V.leafB_cases hst with ⟨g, rfl, hg⟩ | ⟨a, n, i, g, hn, hi, rfl⟩
  · cases x with
    | row b' =>
      simp [Obj.path, fldPath, pathApp, Tpool.rowP, Path.overlaps, List.isPrefixOf] at ho ⊢
      exact ⟨ho.1, ho.2.elim id Eq.symm⟩
    | inl r a' i' =>
      obtain ⟨b'', rfl, t'', hb'', n', hn'⟩ := hx _ a' i' rfl
      simp [Obj.path, fldPath, pathApp, Tpool.rowP, Path.overlaps, List.isPrefixOf] at ho
      obtain ⟨rfl, rfl⟩ := ho
      obtain rfl := V.live_apart hord h hpe hb hb''
      exact absurd hn' (hg n')
    | glob g' => simp [Obj.path, fldPath, pathApp, Tpool.rowP, Path.overlaps] at ho
    | elem b' i' => simp [Obj.path, fldPath, pathApp, Tpool.rowP, Path.overlaps, List.isPrefixOf] at ho
  · cases x with
    | row b' =>
      simp [Obj.path, fldPath, pathApp, Tpool.rowP, Path.overlaps, List.isPrefixOf] at ho
      obtain ⟨rfl, rfl⟩ := ho
      exact absurd ⟨t, hb, n, hn⟩ (hf _ rfl)
    | inl r a' i' =>
      obtain ⟨b'', rfl, -⟩ := hx _ a' i' rfl
      simp [Obj.path, fldPath, pathApp, Tpool.rowP, Path.overlaps, List.isPrefixOf] at ho ⊢
      obtain ⟨rfl, h⟩ := ho
      rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
    | glob g' => simp [Obj.path, fldPath, pathApp, Tpool.rowP, Path.overlaps] at ho
    | elem b' i' => simp [Obj.path, fldPath, pathApp, Tpool.rowP, Path.overlaps, List.isPrefixOf] at ho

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
  | rows t => rw [hk] at ho; obtain ⟨b, hb, rfl⟩ := ho; exact Or.inr ⟨t, b, hb, rfl⟩
  | inl t f n => rw [hk] at ho; obtain ⟨b, hb, i, -, rfl⟩ := ho; exact Or.inr ⟨t, b, hb, rfl⟩

theorem owner_root' {s : State V.np V.ni} {w : Own V.np} {o : Obj} (ho : V.OwnerK s w o) :
    o.path.root = .glob V.g ∨ ∃ t b, b ∈ V.allLive s t ∧ o.path.root = .blk b := by
  unfold OwnerK at ho
  cases w with
  | root => subst ho; exact Or.inl rfl
  | rows t => obtain ⟨b, hb, rfl⟩ := ho; exact Or.inr ⟨t, b, hb, rfl⟩
  | inl t f n => obtain ⟨b, hb, i, -, rfl⟩ := ho; exact Or.inr ⟨t, b, hb, rfl⟩

theorem owner_not_inl_glob {s : State V.np V.ni} {k : Fin V.ni} {o : Obj} (ho : V.Owner s k o) (a : Ident)
    (i : Nat) : o ≠ .inl (.glob V.g) a i := by
  intro e; subst e
  unfold Owner at ho
  cases hk : V.own k with
  | root => rw [hk] at ho; cases ho
  | rows t => rw [hk] at ho; obtain ⟨b, -, e⟩ := ho; cases e
  | inl t f n => rw [hk] at ho; obtain ⟨b, -, j, -, e⟩ := ho; cases e

theorem key_setIx (s : State V.np V.ni) (k : Fin V.ni) (o : Obj) (l : List Nat) :
    V.key (s.setIx k o l) = V.key s := rfl

theorem owner_setIx (s : State V.np V.ni) (k : Fin V.ni) (o : Obj) (l : List Nat) :
    V.Owner (s.setIx k o l) = V.Owner s := rfl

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
  refine V.noclash_of (s := s) ?_ ?_ ?_ ?_ ?_
  · rintro x f (⟨-, hf⟩ | ⟨r, -, -, hf⟩)
    · exact V.notInl_of_name (hN.inlI k f (Or.inl hf))
    · exact V.notInl_of_name (hN.inlI k f (Or.inr (hN.wnrn k f hf)))
  · rintro x f (⟨rfl, -⟩ | ⟨r, -, rfl, -⟩)
    · exact V.owner_inlOk hN ho
    · exact V.inlOk_row r
  · rintro y g (⟨-, hg⟩ | ⟨r, -, -, hg⟩)
    · exact V.notInl_of_name (hN.inlI k' g (Or.inl hg))
    · exact V.notInl_of_name (hN.inlI k' g (Or.inr hg))
  · rintro y g (⟨rfl, -⟩ | ⟨r, -, rfl, -⟩)
    · exact V.owner_inlOk hN ho'
    · exact V.inlOk_row r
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

/-- **The frame theorem of the view.** An operation that changes index `k`
at owner `o` alone, writing its owner names there, the names it writes on the
rows `R`, and its blocks at `o`, keeps every other part of `Abs`: memory holds
the database with `k`'s list at `o` replaced by the new one. -/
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
    {c' : Nat} (hroom : (V.ix k).room m' o.path = c') :
    V.AbsF m' (s.setIxC k o l c') F := by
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
  have hwN : ∀ x f, V.opWS k o R x f → V.NotInl s x f := by
    rintro x f (⟨-, hf⟩ | ⟨r, -, -, hf⟩)
    · exact V.notInl_of_name (hN.inlI k f (Or.inl hf))
    · exact V.notInl_of_name (hN.inlI k f (Or.inr (hN.wnrn k f hf)))
  have hwI : ∀ x f, V.opWS k o R x f → V.InlOk s x := by
    rintro x f (⟨rfl, -⟩ | ⟨r, -, rfl, -⟩)
    · exact V.owner_inlOk hN ho
    · exact V.inlOk_row r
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
      rep := fun k' o' ho' => ?_
      empty := fun k' o' hno => ?_
      live := fun k' o' b hb => ?_
      uniq := fun k' o1 o2 b h1 h2 => ?_
      ready := fun k' b hb hno => ?_
      room := fun k' o' ho' => ?_
      ary := fun c w hcw o' ho' => ?_
      apos := hA.apos
      aapart := hA.aapart
      apart := fun k1 o1 k2 o2 h1 h2 hne w a1 a2 => ?_ }
  · -- the pools
    have hncPool : NoClash (V.opWS k o R) (fun y g => y = po ∧ g = Tpool.freeF (V.pool t)) :=
      V.noclash_of hwN hwI
        (fun _ g ⟨_, hg⟩ => hg ▸ V.notInl_of_name (hN.freeInl t))
        (fun _ _ ⟨e, _⟩ => e ▸ V.poolOwner_inlOk hN hpo)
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
    · rw [← V.leaf_eq hN.poolOrd hA.nodup hA.pempty hb hzl (x := o) (V.notInl_of_name (hN.inlI k f (Or.inl hf)))
        (V.owner_inlOk hN ho) hov]
      exact (V.spec s k).repReadable hrep _ (Or.inl ⟨o.path, f, rfl, by rw [(V.ix k).on_eq]; exact hf, rfl⟩)
    · rw [← V.leaf_eq hN.poolOrd hA.nodup hA.pempty hb hzl (x := .row r)
        (V.notInl_of_name (hN.inlI k f (Or.inr (hN.wnrn k f hf)))) (V.inlOk_row r) hov]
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
      (V.noclash_of hwN hwI (fun _ _ ⟨e1, e2⟩ => by subst e1; subst e2; exact V.notInl_val hN hA.nodup hA.pempty hy)
        (fun _ _ ⟨e, _⟩ => e ▸ V.valAt_inlOk hy)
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
  · -- the representations
    by_cases e : k' = k ∧ o' = o
    · obtain ⟨rfl, rfl⟩ := e
      simpa [VSch.viewOf, VSch.spec, VSch.key_setIxC] using hrep
    · have hv : V.viewOf (s.setIxC k o l c') k' o' = V.viewOf s k' o' := by
        simp only [VSch.viewOf, VSch.key_setIxC, State.setIxC_other _ _ _ e]
      rw [hv]
      exact rep_keep hA ho' hw (opWS_noclash_rep hN hA.nodup hA.pempty ho hRo ho' e) hwo
        (fun b h1 h2 => hA.apart k o k' o' ho ho' (fun e' => e ⟨(Prod.mk.inj e').1.symm,
          (Prod.mk.inj e').2.symm⟩) _ h1 h2)
  · -- empty at a non-owner
    by_cases e : k' = k ∧ o' = o
    · obtain ⟨rfl, rfl⟩ := e; exact absurd ho hno
    · rw [State.setIxC_other _ _ _ e]; exact hA.empty k' o' hno
  · -- members are live
    by_cases e : k' = k ∧ o' = o
    · obtain ⟨rfl, rfl⟩ := e
      simp only [State.setIxC_self] at hb
      exact hl b hb
    · rw [State.setIxC_other _ _ _ e] at hb; exact hA.live k' o' b hb
  · -- one owner per member
    by_cases e1 : k' = k ∧ o1 = o <;> by_cases e2 : k' = k ∧ o2 = o
    · exact e1.2.trans e2.2.symm
    · obtain ⟨rfl, rfl⟩ := e1
      simp only [State.setIxC_self] at h1
      rw [State.setIxC_other _ _ _ e2] at h2
      exact absurd h2 (hlu b h1 o2 (fun e => e2 ⟨rfl, e⟩))
    · obtain ⟨rfl, rfl⟩ := e2
      simp only [State.setIxC_self] at h2
      rw [State.setIxC_other _ _ _ e1] at h1
      exact absurd h1 (hlu b h2 o1 (fun e => e1 ⟨rfl, e⟩))
    · rw [State.setIxC_other _ _ _ e1] at h1
      rw [State.setIxC_other _ _ _ e2] at h2
      exact hA.uniq k' o1 o2 b h1 h2
  · -- readiness
    rw [VSch.key_setIxC]
    by_cases hk : k' = k
    · subst hk
      by_cases hR : R b
      · exact hrdy b hR (by simpa using hno o)
      · have hold' : ∀ o', b ∉ s.ix k' o' := by
          intro o' hb'
          by_cases eo : o' = o
          · subst eo; exact hR (hRv b hb')
          · exact hno o' (by rw [State.setIxC_other _ _ _ (fun e => eo e.2)]; exact hb')
        refine ready_keep hw (hA.ready k' b hb hold') (V.noclash_of hwN hwI
          (fun _ g ⟨_, hg⟩ => V.notInl_of_name (hN.inlI k' g (Or.inr hg))) (fun _ _ ⟨e, _⟩ => e ▸ V.inlOk_row b) ?_)
        rintro x f (⟨rfl, hf⟩ | ⟨r, hr, rfl, hf⟩) ⟨e, hg⟩
        · exact hN.onrn k' f hf hg
        · cases e; exact hR hr
    · have hold' : ∀ o', b ∉ s.ix k' o' := fun o' hb' =>
        hno o' (by rw [State.setIxC_other _ _ _ (fun e => hk e.1)]; exact hb')
      have hkk : k ≠ k' := fun e => hk e.symm
      refine ready_keep hw (hA.ready k' b hb hold') (V.noclash_of hwN hwI
        (fun _ g ⟨_, hg⟩ => V.notInl_of_name (hN.inlI k' g (Or.inr hg))) (fun _ _ ⟨e, _⟩ => e ▸ V.inlOk_row b) ?_)
      rintro x f (⟨-, hf⟩ | ⟨r, -, -, hf⟩) ⟨-, hg⟩
      · exact hN.ixx k k' hkk f (Or.inl hf) hg
      · exact hN.ixx k k' hkk f (Or.inr hf) hg
  · -- the rooms
    by_cases e : k' = k ∧ o' = o
    · obtain ⟨rfl, rfl⟩ := e; simp [State.setIxC, hroom]
    · have hon := hw.agree (RS := fun y g => y = o' ∧ g ∈ (V.ix k').on)
        ((opWS_noclash_rep hN hA.nodup hA.pempty ho hRo ho' e).mono (fun y g h => Or.inl h))
        (fun y g ⟨e1, hg⟩ => by
          subst e1; exact (V.spec s k').repReadable (hA.rep k' y ho') _ (Or.inl ⟨y.path, g, rfl,
            by rw [(V.ix k').on_eq]; exact hg, rfl⟩))
        (fun y g ⟨e1, _⟩ => by subst e1; exact V.owner_afree ho' _ g)
      rw [(V.ix k').room_reads m m' o'.path (fun f hf => hon o' f ⟨rfl, hf⟩), State.setIxC_capOther _ _ _ e]
      exact hA.room k' o' ho'
  · -- the arrays
    have hT := hA.ary c w hcw o' ho'
    have tn := hN.tnames c w hcw
    have hrd : ∀ f, (f = Tary.nF c ∨ f = Tary.mF c ∨ f = Tary.eF c) → (readMem m (fldPath o'.path f)).isSome := by
      rintro f (rfl | rfl | rfl)
      · have := hT.n; simp only [rdP] at this; rw [this]; rfl
      · have := hT.max; simp only [rdP] at this; rw [this]; rfl
      · have := hT.elems; simp only [rdP] at this; rw [this]; rfl
    have hnc : NoClash (V.opWS k o R) (fun y g => y = o' ∧ (g = Tary.nF c ∨ g = Tary.mF c ∨ g = Tary.eF c)) :=
      V.noclash_of hwN hwI (fun y g ⟨_, hg⟩ => V.notInl_of_name (tn g hg).1)
        (fun y g ⟨e, _⟩ => e ▸ V.ownerK_inlOk hN hcw ho')
        (fun x f hx ⟨e, hf⟩ => by
          subst e
          rcases hx with ⟨-, hf'⟩ | ⟨r, -, -, hf'⟩
          · exact ((tn f hf).2.2.2.1 k).1 hf'
          · exact ((tn f hf).2.2.2.1 k).2 hf')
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
          (fun h => (tn f hf).2.2.1 (V.auxF_sub_A k f (by rw [← (V.ix k).auxF_eq (V.key s k)]; exact h))) e.symm)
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
    rw [VSch.owner_setIxC] at h1 h2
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

end frame

end Amcc.View
