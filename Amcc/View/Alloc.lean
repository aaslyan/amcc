import Amcc.View.Read

/-!
# Taking a row from a pool, on the database

`AllocMaybe` with a non-empty free list takes some row `b` that is not live,
clears it, and makes it live. On the database (`pool_alloc`): `b` joins the
pool's live rows, the free count drops by one, every value field of the row
(and of its inline elements) holds its zero, every index treats it as ready
and outside, and every index it owns is empty. Nothing else changes. Which
row is taken is not specified: a client's proof holds for any.

What a schema must satisfy for this is decided by `zeroOkB`: the clearing
writes a zero to each value field, index field and owner field, and the keys
of a zeroed row are `0`.
-/

namespace Amcc.View

open CSubset Amcc.Logic Amcc.Gen Amcc.Exec
open Amcc.Gen.Tpool (rowP Zw Cleared PoolRep ZOk freeF nextF encR FreeSeg)

namespace VSch

variable {p : Program} (V : VSch p)

/-- The zero a new row of pool `t` holds at `st` (below the row). -/
def zeroAt (t : Fin V.np) (st : List PathStep) : Value :=
  match (Zw V.structs (V.pool t).elem).find? (fun w => decide (w.1 = st)) with
  | some w => w.2.2
  | none => .null

/-- The clearing writes `st` of pool `t`'s rows. -/
def hasZ (t : Fin V.np) (st : List PathStep) : Bool := (Zw V.structs (V.pool t).elem).any (fun w => decide (w.1 = st))

theorem cleared_at {m : Mem} {b : Nat} {t : Fin V.np} {st : List PathStep}
    (hc : Cleared (V.pool t) V.structs m b) (h : V.hasZ t st = true) :
    readMem m (pathApp (rowP b) st) = some (V.zeroAt t st) := by
  unfold zeroAt
  cases hf : (Zw V.structs (V.pool t).elem).find? (fun w => decide (w.1 = st)) with
  | none =>
    simp only [hasZ, List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨w, hw, he⟩ := h
    have := List.find?_eq_none.mp hf w hw
    simp [he] at this
  | some w =>
    have hw := List.mem_of_find?_eq_some hf
    have he := List.find?_some hf
    simp only [decide_eq_true_eq] at he
    rw [← he]; exact hc w hw

/-- **What a new row needs from the schema.** -/
structure ZeroOk : Prop where
  row : ∀ t, ∀ f ∈ V.rowVals t, V.hasZ t [.fld f] = true
  inl : ∀ t a n, (a, n) ∈ V.inls t → ∀ i < n, ∀ g ∈ V.inlVals t a, V.hasZ t [.fld a, .idx i, .fld g] = true
  sub : ∀ t, ∀ p ∈ V.subs t, ∀ g ∈ V.subVals t p, V.hasZ t ((p ++ [g]).map PathStep.fld) = true
  rz : ∀ k, ∀ x ∈ (V.ix k).rz, V.hasZ (V.elem k) [.fld x.1] = true ∧ V.zeroAt (V.elem k) [.fld x.1] = x.2
  key : ∀ k f, V.keyF k = some f → V.keyN k (V.zeroAt (V.elem k) [.fld f]) = 0
  ozR : ∀ k t, V.own k = .rows t → ∀ x ∈ (V.ix k).oz, V.hasZ t [.fld x.1] = true ∧ V.zeroAt t [.fld x.1] = x.2
  ozI : ∀ k t a n, V.own k = .inl t a n → ∀ i < n, ∀ x ∈ (V.ix k).oz,
    V.hasZ t [.fld a, .idx i, .fld x.1] = true ∧ V.zeroAt t [.fld a, .idx i, .fld x.1] = x.2
  ozS : ∀ k t f fs, V.own k = .sub t f fs → ∀ x ∈ (V.ix k).oz,
    V.hasZ t ((f :: fs ++ [x.1]).map PathStep.fld) = true ∧ V.zeroAt t ((f :: fs ++ [x.1]).map PathStep.fld) = x.2
  pzR : ∀ t' t, V.poolOwn t' = .rows t →
    V.hasZ t [.fld (freeF (V.pool t'))] = true ∧ V.zeroAt t [.fld (freeF (V.pool t'))] = .null
  pzI : ∀ t' t a n, V.poolOwn t' = .inl t a n → ∀ i < n,
    V.hasZ t [.fld a, .idx i, .fld (freeF (V.pool t'))] = true ∧ V.zeroAt t [.fld a, .idx i, .fld (freeF (V.pool t'))] = .null
  pzS : ∀ t' t f fs, V.poolOwn t' = .sub t f fs →
    V.hasZ t ((f :: fs ++ [freeF (V.pool t')]).map PathStep.fld) = true ∧
      V.zeroAt t ((f :: fs ++ [freeF (V.pool t')]).map PathStep.fld) = .null
  free : ∀ t t', t ≠ t' → freeF (V.pool t) = freeF (V.pool t') → V.ownApartK (V.poolOwn t) (V.poolOwn t') = true
  poolGlob : ∀ t, (V.pool t).glob = if V.poolOwn t = .root then some V.g else none
  tzR : ∀ c t, (c, Own.rows t) ∈ V.tarys → ∀ x ∈ Empty.taryZ c,
    V.hasZ t [.fld x.1] = true ∧ V.zeroAt t [.fld x.1] = x.2.val
  tzI : ∀ c t a n, (c, Own.inl t a n) ∈ V.tarys → ∀ i < n, ∀ x ∈ Empty.taryZ c,
    V.hasZ t [.fld a, .idx i, .fld x.1] = true ∧ V.zeroAt t [.fld a, .idx i, .fld x.1] = x.2.val
  tzS : ∀ c t f fs, (c, Own.sub t f fs) ∈ V.tarys → ∀ x ∈ Empty.taryZ c,
    V.hasZ t ((f :: fs ++ [x.1]).map PathStep.fld) = true ∧ V.zeroAt t ((f :: fs ++ [x.1]).map PathStep.fld) = x.2.val
  rzArr : ∀ k, ∀ x ∈ (V.ix k).rzArr, x ∈ V.strFlds (V.elem k)
  strZ : ∀ t f N, (f, N) ∈ V.strFlds t →
    (∀ i < N + 1, V.hasZ t [.fld f, .idx i] = true ∧ V.zeroAt t [.fld f, .idx i] = .u8 0) ∧
    V.hasZ t [.fld (Smallstr.cntF f)] = true ∧ V.zeroAt t [.fld (Smallstr.cntF f)] = .u8 0 ∧
    (∀ w ∈ Zw V.structs (V.pool t).elem, w.1 ≠ [.fld f]) ∧
    (match zeroOfTy (zeroTable p.structs) (.strct (V.pool t).elem) with
     | some z => ∃ vs, z.getStep (.fld f) = some (.arr vs) ∧ vs.length = N + 1
     | none => False)

theorem ZeroOk.root {V : VSch p} (hZ : V.ZeroOk) {t : Fin V.np} (hr : V.poolOwn t = .root) :
    (V.pool t).glob = some V.g := by
  have := hZ.poolGlob t; rw [hr, if_pos rfl] at this; exact this

theorem ownerAt_pool {V : VSch p} (hZ : V.ZeroOk) {t : Fin V.np} {s : State V.np V.ni} {po : Obj}
    (hpo : V.OwnerK s (V.poolOwn t) po) : OwnerAt (V.pool t) po.path := by
  unfold OwnerAt
  have hg := hZ.poolGlob t
  cases h : V.poolOwn t with
  | root =>
    rw [h] at hg hpo
    simp only [↓reduceIte] at hg
    subst hpo
    rw [hg]; rfl
  | rootInl _ _ | rootSub _ _ | rows _ | inl _ _ _ | sub _ _ _ =>
    rw [h] at hg
    simp only [reduceCtorEq, ↓reduceIte] at hg
    rw [hg]; trivial

/-- The database after pool `t` at owner `po` hands out row `b`. -/
def allocAt (s : State V.np V.ni) (t : Fin V.np) (po : Obj) (b : Nat) : State V.np V.ni where
  live t' o := if t' = t ∧ o = po then b :: s.live t po else s.live t' o
  free t' o := if t' = t ∧ o = po then (s.free t po).tail else s.free t' o
  val y f := match y with
    | .row b' => if b' = b then V.zeroAt t [.fld f] else s.val y f
    | .inl (.blk b') a i => if b' = b then V.zeroAt t [.fld a, .idx i, .fld f] else s.val y f
    | .sub (.blk b') f1 fs1 => if b' = b then V.zeroAt t ((f1 :: fs1 ++ [f]).map PathStep.fld) else s.val y f
    | _ => s.val y f
  sval y f := match y with
    | .row b' => if b' = b then [] else s.sval y f
    | _ => s.sval y f
  ix := s.ix
  cap k o := match o with
    | .row b' => if b' = b then (V.ix k).roomZ else s.cap k o
    | .inl (.blk b') _ _ => if b' = b then (V.ix k).roomZ else s.cap k o
    | .sub (.blk b') _ _ => if b' = b then (V.ix k).roomZ else s.cap k o
    | _ => s.cap k o
  iblk k o := match o with
    | .row b' => if b' = b then none else s.iblk k o
    | .inl (.blk b') _ _ => if b' = b then none else s.iblk k o
    | .sub (.blk b') _ _ => if b' = b then none else s.iblk k o
    | _ => s.iblk k o
  ary c o := match o with
    | .row b' => if b' = b then [] else s.ary c o
    | .inl (.blk b') _ _ => if b' = b then [] else s.ary c o
    | .sub (.blk b') _ _ => if b' = b then [] else s.ary c o
    | _ => s.ary c o
  ablk c o := match o with
    | .row b' => if b' = b then none else s.ablk c o
    | .inl (.blk b') _ _ => if b' = b then none else s.ablk c o
    | .sub (.blk b') _ _ => if b' = b then none else s.ablk c o
    | _ => s.ablk c o
  amax c o := match o with
    | .row b' => if b' = b then 0 else s.amax c o
    | .inl (.blk b') _ _ => if b' = b then 0 else s.amax c o
    | .sub (.blk b') _ _ => if b' = b then 0 else s.amax c o
    | _ => s.amax c o

/-- The database after root-owned pool `t` hands out row `b`. -/
abbrev alloc (s : State V.np V.ni) (t : Fin V.np) (b : Nat) : State V.np V.ni :=
  V.allocAt s t (.glob V.g) b

end VSch

theorem finRange_nodup : ∀ n, (List.finRange n).Nodup
  | 0 => by simp
  | n + 1 => by
    rw [List.finRange_succ]
    exact List.nodup_cons.mpr ⟨by simp [Fin.succ_ne_zero], List.Pairwise.map Fin.succ (fun a b h e => h (Fin.succ_inj.mp e)) (finRange_nodup n)⟩

theorem flatMap_insert_perm {α β : Type} [DecidableEq α] {f : α → List β} {t : α} {x : β} :
    ∀ {l : List α}, l.Nodup → t ∈ l →
      (l.flatMap (fun t' => if t' = t then x :: f t' else f t')).Perm (x :: l.flatMap f)
  | a :: l, hnd, ht => by
    simp only [List.flatMap_cons]
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hnd
    by_cases e : a = t
    · subst e
      have hc : l.flatMap (fun t' => if t' = a then x :: f t' else f t') = l.flatMap f := by
        clear hl hnd ht
        induction l with
        | nil => rfl
        | cons y l ih =>
          simp only [List.flatMap_cons]
          rw [if_neg (by intro e; subst e; exact ha (List.mem_cons_self ..)), ih (fun h => ha (List.mem_cons_of_mem _ h))]
      rw [if_pos rfl, hc]; exact .refl _
    · have ht' : t ∈ l := (List.mem_cons.mp ht).resolve_left (Ne.symm e)
      rw [if_neg e]
      exact ((flatMap_insert_perm hl ht').append_left (f a)).trans List.perm_middle

theorem nodup_perm_flatMap {α β : Type} {f g : α → List β} (h : ∀ a, (f a).Perm (g a)) :
    ∀ l : List α, (l.flatMap f).Perm (l.flatMap g)
  | [] => .refl _
  | a :: l => by simp only [List.flatMap_cons]; exact (h a).append (nodup_perm_flatMap h l)

/-- A pool keeps its representation under writes that touch neither its head nor its free rows. -/
theorem pool_keepW {c : FieldCtx} {structs : List StructDef} {o : Path} {F L : List Nat} {m m' : Mem}
    {W : Path → Prop} (hr : PoolRep c structs m o F L) (hw : PWrites W m m') (hf' : m'.Fresh)
    (hh : ∀ w, W w → w.overlaps (fldPath o (freeF c)) = false)
    (hF : ∀ w, W w → ∀ b ∈ F, w.root ≠ .blk b) : PoolRep c structs m' o F L := by
  have hk : ∀ r, (∀ w, W w → w.overlaps r = false) → (readMem m r).isSome → readMem m' r = readMem m r :=
    fun r h1 h2 => hw.2 r h1 h2
  have hfree : ∀ b ∈ F, ∀ st, (readMem m (pathApp (rowP b) st)).isSome →
      readMem m' (pathApp (rowP b) st) = readMem m (pathApp (rowP b) st) := by
    intro b hb st hs
    exact hk _ (fun w hww => overlaps_of_root_ne (by simpa [pathApp, rowP] using hF w hww b hb)) hs
  refine ⟨?_, hr.seg.frame (fun b hb => ?_), fun b hb w hw' => ?_, hr.nodup,
    fun b hb => Nat.lt_of_lt_of_le (hr.lt b hb) hw.1, hr.sep, hf'⟩
  · have := hr.head
    simp only [rdP] at this ⊢
    rw [hk _ hh (by rw [this]; rfl), this]
  · have := hfree b hb [.fld (nextF c)] (by
      have := Tpool.FreeSeg.readable hr.seg b hb
      simpa [rdP, fldPath, pathApp, rowP] using this)
    simpa [rdP, fldPath, pathApp, rowP] using this
  · rw [hfree b hb w.1 (hr.clear b hb w hw')]; exact hr.clear b hb w hw'


section alloc

variable {p : Program} {V : VSch p} {m : Mem} {s : State V.np V.ni} {F : Fin V.np → Obj → List Nat}

/-- The objects of row `b`: the row, its inline elements, and its embedded structs. -/
def OfRow (b : Nat) : Obj → Prop
  | .row b' => b' = b
  | .inl (.blk b') _ _ => b' = b
  | .sub (.blk b') _ _ => b' = b
  | _ => False

theorem ofRow_root {b : Nat} {y : Obj} (h : ¬ OfRow b y) (hy : ∀ b', y.path.root = .blk b' → OfRow b' y) :
    y.path.root ≠ .blk b := fun e => h (hy b e)

theorem root_ofRow : ∀ (y : Obj) (b : Nat), y.path.root = .blk b → (∃ i, y = .elem b i) ∨ OfRow b y
  | .row _, _, e => Or.inr (by simpa [Obj.path] using e)
  | .glob _, _, e => by simp [Obj.path] at e
  | .inl (.blk _) _ _, _, e => Or.inr (by simpa [Obj.path] using e)
  | .inl (.glob _) _ _, _, e => by simp [Obj.path] at e
  | .inl (.ro _) _ _, _, e => by simp [Obj.path] at e
  | .sub (.blk _) _ _, _, e => Or.inr (by simpa [Obj.path] using e)
  | .sub (.glob _) _ _, _, e => by simp [Obj.path] at e
  | .sub (.ro _) _ _, _, e => by simp [Obj.path] at e
  | .elem b' i, _, e => Or.inl ⟨i, by simp [Obj.path] at e; rw [e]⟩

theorem flatMap_cons_at {α β : Type} [DecidableEq α] {f : α → List β} {o : α} {b : β} :
    ∀ {l : List α}, l.Nodup → o ∈ l →
      ∃ l1 l2, l.flatMap f = l1 ++ l2 ∧
        (l.flatMap fun x => if x = o then b :: f x else f x) = l1 ++ b :: l2
  | a :: l, hnd, ho => by
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hnd
    by_cases e : a = o
    · subst e
      have hrest : l.flatMap (fun x => if x = a then b :: f x else f x) = l.flatMap f := by
        clear hl ho hnd
        induction l with
        | nil => rfl
        | cons y l ih =>
          simp only [List.flatMap_cons]
          have hne : y ≠ a := fun e => ha (e ▸ List.mem_cons_self ..)
          rw [if_neg hne, ih (fun h => ha (List.mem_cons_of_mem _ h))]
      exact ⟨[], f a ++ l.flatMap f, by simp, by simp [hrest]⟩
    · have ho' : o ∈ l := (List.mem_cons.mp ho).resolve_left (Ne.symm e)
      obtain ⟨l1, l2, h1, h2⟩ := flatMap_cons_at hl ho'
      refine ⟨f a ++ l1, l2, ?_, ?_⟩
      · rw [List.flatMap_cons, h1, List.append_assoc]
      · rw [List.flatMap_cons, if_neg e, h2, List.append_assoc]

theorem flatMap_congr_eq {α β : Type} {f g : α → List β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.flatMap_cons, h x (List.mem_cons_self ..),
      flatMap_congr_eq (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem flatMap_eq_of_insert {α β : Type} {f g : α → List β} {b : α}
    (hb : f b = []) (hfg : ∀ x, x ≠ b → f x = g x) :
    ∀ {l1 l2 : List α}, (∀ x ∈ l1, x ≠ b) → (∀ x ∈ l2, x ≠ b) →
      (l1 ++ b :: l2).flatMap f = (l1 ++ l2).flatMap g := by
  intro l1 l2 h1 h2
  have hm1 : l1.flatMap f = l1.flatMap g := by
    clear h2; induction l1 with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.flatMap_cons, hfg x (h1 x (List.mem_cons_self ..)),
        ih (fun y hy => h1 y (List.mem_cons_of_mem _ hy))]
  have hm2 : l2.flatMap f = l2.flatMap g := by
    clear h1 hm1; induction l2 with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.flatMap_cons, hfg x (h2 x (List.mem_cons_self ..)),
        ih (fun y hy => h2 y (List.mem_cons_of_mem _ hy))]
  simp [List.flatMap_append, List.flatMap_cons, hb, hm1, hm2]

theorem ownerK_not_ofRow {b : Nat} (hbl : ∀ t', b ∉ V.allLive s t') {w : Own V.np} {o : Obj}
    (ho : V.OwnerK s w o) : ¬ OfRow b o := by
  intro h
  unfold VSch.OwnerK at ho
  cases w with
  | root => subst ho; exact h
  | rootInl _ _ => obtain ⟨_, -, rfl⟩ := ho; exact h
  | rootSub _ _ => subst ho; exact h
  | rows t' => obtain ⟨b', hb', rfl⟩ := ho; simp [OfRow] at h; subst h; exact hbl _ hb'
  | inl t' f n => obtain ⟨b', hb', i, -, rfl⟩ := ho; simp [OfRow] at h; subst h; exact hbl _ hb'
  | sub t' f fs => obtain ⟨b', hb', rfl⟩ := ho; simp [OfRow] at h; subst h; exact hbl _ hb'

theorem allLive_allocAt_aux (hord : V.PoolOrd) {t : Fin V.np} {po : Obj} {b : Nat}
    (hpo : V.OwnerK s (V.poolOwn t) po) (hpo_nd : (V.ownersOf s (V.poolOwn t)).Nodup)
    (hbl : ∀ t', b ∉ V.allLive s t')
    (hpe : ∀ t' o, ¬ V.OwnerK s (V.poolOwn t') o → s.live t' o = []) :
    ∀ (k : Nat) (t' : Fin V.np), t'.val < k →
      if t' = t then
        ∃ l1 l2, V.allLive s t = l1 ++ l2 ∧ V.allLive (V.allocAt s t po b) t = l1 ++ b :: l2
      else
        V.allLive (V.allocAt s t po b) t' = V.allLive s t'
  | 0, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | k + 1, t', hlt => by
    let s' := V.allocAt s t po b
    have hlive_ofRow : ∀ t'' o, OfRow b o → s'.live t'' o = [] := by
      intro t'' o hob
      have hne : o ≠ po := fun e => ownerK_not_ofRow hbl hpo (e ▸ hob)
      have hno : ¬ V.OwnerK s (V.poolOwn t'') o := fun ho => ownerK_not_ofRow hbl ho hob
      simp [s', VSch.allocAt, hne, hpe t'' o hno]
    have hlive_ne : ∀ t'' o, t'' ≠ t → s'.live t'' o = s.live t'' o := by
      intro t'' o hne; simp [s', VSch.allocAt, hne]
    by_cases he : t' = t
    · subst t'
      rw [if_pos rfl]
      have heq_own : V.ownersOf s' (V.poolOwn t) = V.ownersOf s (V.poolOwn t) := by
        cases hpw : V.poolOwn t with
        | root | rootInl _ _ | rootSub _ _ => rfl
        | rows pt =>
          have hltp : pt.val < t.val := hord t pt (by simp [hpw, Own.parentPool])
          have ih := allLive_allocAt_aux hord hpo hpo_nd hbl hpe k pt (by omega)
          rw [if_neg (Fin.ne_of_lt hltp)] at ih
          simp [VSch.ownersOf, s', ih]
        | inl pt f n =>
          have hltp : pt.val < t.val := hord t pt (by simp [hpw, Own.parentPool])
          have ih := allLive_allocAt_aux hord hpo hpo_nd hbl hpe k pt (by omega)
          rw [if_neg (Fin.ne_of_lt hltp)] at ih
          simp [VSch.ownersOf, s', ih]
        | sub pt f fs =>
          have hltp : pt.val < t.val := hord t pt (by simp [hpw, Own.parentPool])
          have ih := allLive_allocAt_aux hord hpo hpo_nd hbl hpe k pt (by omega)
          rw [if_neg (Fin.ne_of_lt hltp)] at ih
          simp [VSch.ownersOf, s', ih]
      rw [V.allLive_eq_flatMap hord s t, V.allLive_eq_flatMap hord s' t, heq_own]
      have hpo_mem : po ∈ V.ownersOf s (V.poolOwn t) := (V.mem_ownersOf_iff' s _ _).mpr hpo
      obtain ⟨l1, l2, h1, h2⟩ := flatMap_cons_at (f := fun o => s.live t o) (b := b) hpo_nd hpo_mem
      refine ⟨l1, l2, h1, ?_⟩
      refine (flatMap_congr_eq fun o _ => ?_).trans h2
      by_cases eo : o = po
      · subst eo; simp [s', VSch.allocAt]
      · simp [s', VSch.allocAt, eo]
    · rw [if_neg he]
      rw [V.allLive_eq_flatMap hord s' t', V.allLive_eq_flatMap hord s t']
      cases hpw : V.poolOwn t' with
      | root => simp [VSch.ownersOf, hlive_ne t' _ he]
      | rootInl f n =>
        simp only [VSch.ownersOf]
        exact flatMap_congr_eq (fun o _ => hlive_ne t' o he)
      | rootSub f fs => simp [VSch.ownersOf, hlive_ne t' _ he]
      | rows pt =>
        have hltp : pt.val < t'.val := hord t' pt (by simp [hpw, Own.parentPool])
        have ih := allLive_allocAt_aux hord hpo hpo_nd hbl hpe k pt (by omega)
        by_cases ept : pt = t
        · subst pt
          rw [if_pos rfl] at ih
          obtain ⟨l1, l2, h1, h2⟩ := ih
          simp only [VSch.ownersOf, List.flatMap_map]
          rw [h1, h2]
          exact flatMap_eq_of_insert (b := b) (hlive_ofRow t' (.row b) rfl)
            (fun x _ => hlive_ne t' (.row x) he)
            (fun x hx ex => hbl t (by rw [h1, ← ex]; exact List.mem_append_left _ hx))
            (fun x hx ex => hbl t (by rw [h1, ← ex]; exact List.mem_append_right _ hx))
        · rw [if_neg ept] at ih
          simp only [VSch.ownersOf, List.flatMap_map]
          rw [ih]
          exact flatMap_congr_eq (fun x _ => hlive_ne t' (.row x) he)
      | inl pt f n =>
        have hltp : pt.val < t'.val := hord t' pt (by simp [hpw, Own.parentPool])
        have ih := allLive_allocAt_aux hord hpo hpo_nd hbl hpe k pt (by omega)
        by_cases ept : pt = t
        · subst pt
          rw [if_pos rfl] at ih
          obtain ⟨l1, l2, h1, h2⟩ := ih
          simp only [VSch.ownersOf, List.flatMap_assoc, List.flatMap_map]
          rw [h1, h2]
          refine flatMap_eq_of_insert (b := b) ?_ (fun x _ => flatMap_congr_eq fun i _ => hlive_ne t' _ he)
            (fun x hx ex => hbl t (by rw [h1, ← ex]; exact List.mem_append_left _ hx))
            (fun x hx ex => hbl t (by rw [h1, ← ex]; exact List.mem_append_right _ hx))
          have : ∀ l : List Nat, (l.flatMap fun i => s'.live t' (.inl (.blk b) f i)) = [] := by
            intro l; induction l with
            | nil => rfl
            | cons i is ih => simp [hlive_ofRow t' (.inl (.blk b) f i) rfl, ih]
          exact this (List.range n)
        · rw [if_neg ept] at ih
          simp only [VSch.ownersOf, List.flatMap_assoc, List.flatMap_map]
          rw [ih]
          exact flatMap_congr_eq (fun x _ => flatMap_congr_eq fun i _ => hlive_ne t' _ he)
      | sub pt f fs =>
        have hltp : pt.val < t'.val := hord t' pt (by simp [hpw, Own.parentPool])
        have ih := allLive_allocAt_aux hord hpo hpo_nd hbl hpe k pt (by omega)
        by_cases ept : pt = t
        · subst pt
          rw [if_pos rfl] at ih
          obtain ⟨l1, l2, h1, h2⟩ := ih
          simp only [VSch.ownersOf, List.flatMap_map]
          rw [h1, h2]
          exact flatMap_eq_of_insert (b := b) (hlive_ofRow t' (.sub (.blk b) f fs) rfl)
            (fun x _ => hlive_ne t' (.sub (.blk x) f fs) he)
            (fun x hx ex => hbl t (by rw [h1, ← ex]; exact List.mem_append_left _ hx))
            (fun x hx ex => hbl t (by rw [h1, ← ex]; exact List.mem_append_right _ hx))
        · rw [if_neg ept] at ih
          simp only [VSch.ownersOf, List.flatMap_map]
          rw [ih]
          exact flatMap_congr_eq (fun x _ => hlive_ne t' (.sub (.blk x) f fs) he)

theorem allLive_allocAt_ne (hord : V.PoolOrd) {t t' : Fin V.np} {po : Obj} {b : Nat}
    (hpo : V.OwnerK s (V.poolOwn t) po) (hpo_nd : (V.ownersOf s (V.poolOwn t)).Nodup)
    (hbl : ∀ t'', b ∉ V.allLive s t'')
    (hpe : ∀ t'' o, ¬ V.OwnerK s (V.poolOwn t'') o → s.live t'' o = [])
    (hne : t' ≠ t) : V.allLive (V.allocAt s t po b) t' = V.allLive s t' := by
  have h := allLive_allocAt_aux hord hpo hpo_nd hbl hpe V.np t' t'.isLt
  rwa [if_neg hne] at h

theorem allLive_allocAt_split (hord : V.PoolOrd) {t : Fin V.np} {po : Obj} {b : Nat}
    (hpo : V.OwnerK s (V.poolOwn t) po) (hpo_nd : (V.ownersOf s (V.poolOwn t)).Nodup)
    (hbl : ∀ t'', b ∉ V.allLive s t'')
    (hpe : ∀ t'' o, ¬ V.OwnerK s (V.poolOwn t'') o → s.live t'' o = []) :
    ∃ l1 l2, V.allLive s t = l1 ++ l2 ∧ V.allLive (V.allocAt s t po b) t = l1 ++ b :: l2 := by
  have h := allLive_allocAt_aux hord hpo hpo_nd hbl hpe V.np t t.isLt
  rwa [if_pos rfl] at h

theorem mem_allLive_allocAt (hord : V.PoolOrd) {t : Fin V.np} {po : Obj} {b : Nat}
    (hpo : V.OwnerK s (V.poolOwn t) po) (hpo_nd : (V.ownersOf s (V.poolOwn t)).Nodup)
    (hbl : ∀ t'', b ∉ V.allLive s t'')
    (hpe : ∀ t'' o, ¬ V.OwnerK s (V.poolOwn t'') o → s.live t'' o = [])
    (t' : Fin V.np) (x : Nat) :
    x ∈ V.allLive (V.allocAt s t po b) t' ↔ (t' = t ∧ x = b) ∨ x ∈ V.allLive s t' := by
  by_cases e : t' = t
  · subst e
    obtain ⟨l1, l2, h1, h2⟩ := allLive_allocAt_split hord hpo hpo_nd hbl hpe
    rw [h1, h2]
    simp only [List.mem_append, List.mem_cons, true_and]
    exact ⟨fun h => h.elim (fun h => Or.inr (Or.inl h)) (fun h => h.elim Or.inl (fun h => Or.inr (Or.inr h))),
      fun h => h.elim (fun h => Or.inr (Or.inl h)) (fun h => h.elim Or.inl (fun h => Or.inr (Or.inr h)))⟩
  · rw [allLive_allocAt_ne hord hpo hpo_nd hbl hpe e]
    simp [e]

theorem ownersOf_allocAt_eq (hord : V.PoolOrd) {t : Fin V.np} {po : Obj} {b : Nat}
    (hpo : V.OwnerK s (V.poolOwn t) po) (hpo_nd : (V.ownersOf s (V.poolOwn t)).Nodup)
    (hbl : ∀ t'', b ∉ V.allLive s t'')
    (hpe : ∀ t'' o, ¬ V.OwnerK s (V.poolOwn t'') o → s.live t'' o = [])
    {w : Own V.np} (hw : w.parentPool ≠ some t) :
    V.ownersOf (V.allocAt s t po b) w = V.ownersOf s w := by
  cases w with
  | root | rootInl _ _ | rootSub _ _ => rfl
  | rows pt =>
    have hne : pt ≠ t := fun e => hw (by simp [Own.parentPool, e])
    simp [VSch.ownersOf, allLive_allocAt_ne hord hpo hpo_nd hbl hpe hne]
  | inl pt f n =>
    have hne : pt ≠ t := fun e => hw (by simp [Own.parentPool, e])
    simp [VSch.ownersOf, allLive_allocAt_ne hord hpo hpo_nd hbl hpe hne]
  | sub pt f fs =>
    have hne : pt ≠ t := fun e => hw (by simp [Own.parentPool, e])
    simp [VSch.ownersOf, allLive_allocAt_ne hord hpo hpo_nd hbl hpe hne]

theorem poolRows_allocAt_inner_ne (hord : V.PoolOrd) {t t' : Fin V.np} {po : Obj} {b : Nat}
    {F' : Fin V.np → Obj → List Nat}
    (hpo : V.OwnerK s (V.poolOwn t) po) (hpo_nd : (V.ownersOf s (V.poolOwn t)).Nodup)
    (hbl : ∀ t'', b ∉ V.allLive s t'')
    (hpe : ∀ t'' o, ¬ V.OwnerK s (V.poolOwn t'') o → F t'' o = [] ∧ s.live t'' o = [])
    (hF' : ∀ t'' o, (t'', o) ≠ (t, po) → F' t'' o = F t'' o)
    (hne : t' ≠ t) :
    ((V.ownersOf (V.allocAt s t po b) (V.poolOwn t')).flatMap fun o => F' t' o ++ (V.allocAt s t po b).live t' o) =
      ((V.ownersOf s (V.poolOwn t')).flatMap fun o => F t' o ++ s.live t' o) := by
  have hpeL : ∀ t'' o, ¬ V.OwnerK s (V.poolOwn t'') o → s.live t'' o = [] := fun t'' o h => (hpe t'' o h).2
  have hfg : ∀ o, F' t' o ++ (V.allocAt s t po b).live t' o = F t' o ++ s.live t' o := fun o => by
    rw [hF' t' o (fun e => hne (Prod.mk.inj e).1)]; simp [VSch.allocAt, hne]
  have hof : ∀ o, OfRow b o → F' t' o ++ (V.allocAt s t po b).live t' o = [] := fun o hob => by
    rw [hfg o]
    have hno : ¬ V.OwnerK s (V.poolOwn t') o := fun ho => ownerK_not_ofRow hbl ho hob
    rw [(hpe t' o hno).1, (hpe t' o hno).2]; rfl
  cases hpw : V.poolOwn t' with
  | root => simp [VSch.ownersOf, hfg]
  | rootInl f n =>
    simp only [VSch.ownersOf]
    exact flatMap_congr_eq (fun o _ => hfg o)
  | rootSub f fs => simp [VSch.ownersOf, hfg]
  | rows pt =>
    by_cases ept : pt = t
    · subst pt
      obtain ⟨l1, l2, h1, h2⟩ := allLive_allocAt_split hord hpo hpo_nd hbl hpeL
      simp only [VSch.ownersOf, List.flatMap_map]
      rw [h1, h2]
      exact flatMap_eq_of_insert (b := b) (hof (.row b) rfl) (fun x _ => hfg (.row x))
        (fun x hx ex => hbl t (by rw [h1, ← ex]; exact List.mem_append_left _ hx))
        (fun x hx ex => hbl t (by rw [h1, ← ex]; exact List.mem_append_right _ hx))
    · have := ownersOf_allocAt_eq hord hpo hpo_nd hbl hpeL (w := .rows pt) (by simp [Own.parentPool, ept])
      rw [this]; exact flatMap_congr_eq (fun o _ => hfg o)
  | inl pt f n =>
    by_cases ept : pt = t
    · subst pt
      obtain ⟨l1, l2, h1, h2⟩ := allLive_allocAt_split hord hpo hpo_nd hbl hpeL
      simp only [VSch.ownersOf, List.flatMap_assoc, List.flatMap_map]
      rw [h1, h2]
      refine flatMap_eq_of_insert (b := b) ?_ (fun x _ => flatMap_congr_eq fun i _ => hfg _)
        (fun x hx ex => hbl t (by rw [h1, ← ex]; exact List.mem_append_left _ hx))
        (fun x hx ex => hbl t (by rw [h1, ← ex]; exact List.mem_append_right _ hx))
      have : ∀ l : List Nat, (l.flatMap fun i => F' t' (.inl (.blk b) f i) ++ (V.allocAt s t po b).live t' (.inl (.blk b) f i)) = [] := by
        intro l; induction l with
        | nil => rfl
        | cons i is ih => rw [List.flatMap_cons, hof (.inl (.blk b) f i) rfl, List.nil_append, ih]
      exact this (List.range n)
    · have := ownersOf_allocAt_eq hord hpo hpo_nd hbl hpeL (w := .inl pt f n) (by simp [Own.parentPool, ept])
      rw [this]; exact flatMap_congr_eq (fun o _ => hfg o)
  | sub pt f fs =>
    by_cases ept : pt = t
    · subst pt
      obtain ⟨l1, l2, h1, h2⟩ := allLive_allocAt_split hord hpo hpo_nd hbl hpeL
      simp only [VSch.ownersOf, List.flatMap_map]
      rw [h1, h2]
      exact flatMap_eq_of_insert (b := b) (hof (.sub (.blk b) f fs) rfl) (fun x _ => hfg (.sub (.blk x) f fs))
        (fun x hx ex => hbl t (by rw [h1, ← ex]; exact List.mem_append_left _ hx))
        (fun x hx ex => hbl t (by rw [h1, ← ex]; exact List.mem_append_right _ hx))
    · have := ownersOf_allocAt_eq hord hpo hpo_nd hbl hpeL (w := .sub pt f fs) (by simp [Own.parentPool, ept])
      rw [this]; exact flatMap_congr_eq (fun o _ => hfg o)

theorem val_alloc_other {t : Fin V.np} {po : Obj} {b : Nat} {y : Obj} (h : ¬ OfRow b y) (f : Ident) :
    (V.allocAt s t po b).val y f = s.val y f := by
  match y, h with
  | .row b', h => simp only [VSch.allocAt, OfRow] at h ⊢; simp [h]
  | .inl (.blk b') a i, h => simp only [VSch.allocAt, OfRow] at h ⊢; simp [h]
  | .sub (.blk b') f1 fs1, h => simp only [VSch.allocAt, OfRow] at h ⊢; simp [h]
  | .inl (.glob _) _ _, _ => rfl
  | .inl (.ro _) _ _, _ => rfl
  | .sub (.glob _) _ _, _ => rfl
  | .sub (.ro _) _ _, _ => rfl
  | .glob _, _ => rfl
  | .elem _ _, _ => rfl

theorem cap_alloc_other {t : Fin V.np} {po : Obj} {b : Nat} {o : Obj} (h : ¬ OfRow b o) (k : Fin V.ni) :
    (V.allocAt s t po b).cap k o = s.cap k o := by
  match o, h with
  | .row b', h => simp only [VSch.allocAt, OfRow] at h ⊢; simp [h]
  | .inl (.blk b') a i, h => simp only [VSch.allocAt, OfRow] at h ⊢; simp [h]
  | .sub (.blk b') f1 fs1, h => simp only [VSch.allocAt, OfRow] at h ⊢; simp [h]
  | .inl (.glob _) _ _, _ => rfl
  | .inl (.ro _) _ _, _ => rfl
  | .sub (.glob _) _ _, _ => rfl
  | .sub (.ro _) _ _, _ => rfl
  | .glob _, _ => rfl
  | .elem _ _, _ => rfl

theorem cap_alloc_new {t : Fin V.np} {po : Obj} {b : Nat} {o : Obj} (h : OfRow b o) (k : Fin V.ni) :
    (V.allocAt s t po b).cap k o = (V.ix k).roomZ := by
  match o, h with
  | .row b', h => simp only [OfRow] at h; subst h; simp [VSch.allocAt]
  | .inl (.blk b') a i, h => simp only [OfRow] at h; subst h; simp [VSch.allocAt]
  | .sub (.blk b') f1 fs1, h => simp only [OfRow] at h; subst h; simp [VSch.allocAt]

theorem iblk_alloc_other {t : Fin V.np} {po : Obj} {b : Nat} {o : Obj} (h : ¬ OfRow b o) (k : Fin V.ni) :
    (V.allocAt s t po b).iblk k o = s.iblk k o := by
  match o, h with
  | .row b', h => simp only [VSch.allocAt, OfRow] at h ⊢; simp [h]
  | .inl (.blk b') a i, h => simp only [VSch.allocAt, OfRow] at h ⊢; simp [h]
  | .sub (.blk b') f1 fs1, h => simp only [VSch.allocAt, OfRow] at h ⊢; simp [h]
  | .inl (.glob _) _ _, _ => rfl
  | .inl (.ro _) _ _, _ => rfl
  | .sub (.glob _) _ _, _ => rfl
  | .sub (.ro _) _ _, _ => rfl
  | .glob _, _ => rfl
  | .elem _ _, _ => rfl

theorem iblk_alloc_new {t : Fin V.np} {po : Obj} {b : Nat} {o : Obj} (h : OfRow b o) (k : Fin V.ni) :
    (V.allocAt s t po b).iblk k o = none := by
  match o, h with
  | .row b', h => simp only [OfRow] at h; subst h; simp [VSch.allocAt]
  | .inl (.blk b') a i, h => simp only [OfRow] at h; subst h; simp [VSch.allocAt]
  | .sub (.blk b') f1 fs1, h => simp only [OfRow] at h; subst h; simp [VSch.allocAt]

theorem ary_alloc_other {t : Fin V.np} {po : Obj} {b : Nat} {o : Obj} (h : ¬ OfRow b o) (c : FieldCtx) :
    (V.allocAt s t po b).ary c o = s.ary c o ∧ (V.allocAt s t po b).ablk c o = s.ablk c o ∧
      (V.allocAt s t po b).amax c o = s.amax c o := by
  match o, h with
  | .row b', h => simp only [VSch.allocAt, OfRow] at h ⊢; simp [h]
  | .inl (.blk b') a i, h => simp only [VSch.allocAt, OfRow] at h ⊢; simp [h]
  | .sub (.blk b') f1 fs1, h => simp only [VSch.allocAt, OfRow] at h ⊢; simp [h]
  | .inl (.glob _) _ _, _ => exact ⟨rfl, rfl, rfl⟩
  | .inl (.ro _) _ _, _ => exact ⟨rfl, rfl, rfl⟩
  | .sub (.glob _) _ _, _ => exact ⟨rfl, rfl, rfl⟩
  | .sub (.ro _) _ _, _ => exact ⟨rfl, rfl, rfl⟩
  | .glob _, _ => exact ⟨rfl, rfl, rfl⟩
  | .elem _ _, _ => exact ⟨rfl, rfl, rfl⟩

theorem ary_alloc_new {t : Fin V.np} {po : Obj} {b : Nat} {o : Obj} (h : OfRow b o) (c : FieldCtx) :
    (V.allocAt s t po b).ary c o = [] ∧ (V.allocAt s t po b).ablk c o = none ∧ (V.allocAt s t po b).amax c o = 0 := by
  match o, h with
  | .row b', h => simp only [OfRow] at h; subst h; simp [VSch.allocAt]
  | .inl (.blk b') a i, h => simp only [OfRow] at h; subst h; simp [VSch.allocAt]
  | .sub (.blk b') f1 fs1, h => simp only [OfRow] at h; subst h; simp [VSch.allocAt]

theorem key_alloc {t : Fin V.np} {po : Obj} {b : Nat} (k : Fin V.ni) {q : Path} (hq : q ≠ rowP b) :
    V.key (V.allocAt s t po b) k q = V.key s k q := by
  unfold VSch.key
  cases V.keyF k with
  | none => rfl
  | some f =>
    simp only
    rw [val_alloc_other]
    intro h
    match q, hq, h with
    | ⟨.blk b', []⟩, hq, h => exact hq (by simp [Obj.ofPath, OfRow] at h; rw [h]; rfl)
    | ⟨.blk _, _ :: _⟩, _, h => simp [Obj.ofPath, OfRow] at h
    | ⟨.glob _, _⟩, _, h => simp [Obj.ofPath, OfRow] at h

/-- If an inline array field `f` on row `b` has length `N + 1` and every byte `0..N` reads as `u8 0`,
then the whole array equals `List.replicate (N + 1) (.u8 0)`. -/
private theorem arr_eq_replicate_of_elems {m : Mem} {b : Nat} {f : Ident} {N : Nat} {vs : List Value}
    (harr : rdP m (rowP b) f = some (.arr vs)) (hlen : vs.length = N + 1)
    (helem : ∀ i < N + 1, readMem m (pathApp (rowP b) [.fld f, .idx i]) = some (.u8 0)) :
    vs = List.replicate (N + 1) (.u8 0) := by
  refine List.ext_getElem? (fun i => ?_)
  by_cases hi : i < N + 1
  · have hstep : readMem m (pathApp (rowP b) [.fld f, .idx i]) = vs[i]? := by
      simp only [rdP, readMem, Store.readPath, Root.isRo, Bool.false_eq_true, ↓reduceIte,
        fldPath, pathApp, rowP, List.nil_append] at harr ⊢
      cases hroot : (m.toStore []).rootVal (.blk b) with
      | none => simp [hroot] at harr
      | some v =>
        simp only [hroot, Value.getPath] at harr ⊢
        cases hfld : v.getStep (.fld f) with
        | none => simp [hfld] at harr
        | some u =>
          simp only [hfld] at harr ⊢
          cases harr
          simp only [Value.getStep]
          cases vs[i]? <;> rfl
    rw [← hstep, helem i hi, List.getElem?_replicate, if_pos hi]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_replicate, if_neg hi]

/-- **A row that was not live becomes a cleared live row of pool `t` at owner `po`**: the frame of
both ways `AllocMaybe` takes a row (off the free list, or new from the allocator). -/
theorem alloc_frame (hN : V.NamesOk) (hZ : V.ZeroOk) (hA : V.AbsF m s F) {t : Fin V.np} {po : Obj} {b : Nat}
    {m' : Mem} {F' : Fin V.np → Obj → List Nat}
    (hpo : V.OwnerK s (V.poolOwn t) po)
    (hbl : ∀ t', b ∉ V.allLive s t') (hbo : ∀ t' po', (t', po') ≠ (t, po) → b ∉ F t' po')
    (hbarr : ∀ vs, readMem m ⟨.blk b, []⟩ = some (.arr vs) → False)
    (hr' : PoolRep (V.pool t) V.structs m' po.path (F' t po) (b :: s.live t po))
    (hF' : ∀ t' po', (t', po') ≠ (t, po) → F' t' po' = F t' po')
    (hfr : F' t po = (s.free t po).tail)
    (hnd : (V.poolRows (V.allocAt s t po b) F').Nodup)
    (hcl : Cleared (V.pool t) V.structs m' b)
    (hsb : ∀ f N, (f, N) ∈ V.strFlds t → ∃ vs', rdP m' (rowP b) f = some (.arr vs') ∧ vs'.length = N + 1)
    (hpw : PWrites (fun r => r = fldPath po.path (freeF (V.pool t)) ∨
      ∃ w ∈ Zw V.structs (V.pool t).elem, r = pathApp (rowP b) w.1) m m') :
    V.AbsF m' (V.allocAt s t po b) F' := by
  have hf' : m'.Fresh := hr'.fresh
  have hpo_nd : (V.ownersOf s (V.poolOwn t)).Nodup := V.ownersOf_nodup hN.poolOrd hA.nodup (V.poolOwn t)
  have hpeL : ∀ t' o, ¬ V.OwnerK s (V.poolOwn t') o → s.live t' o = [] := fun t' o h => (hA.pempty t' o h).2
  have hpo_objOk : V.ObjOk s po := V.poolOwner_objOk hN hpo
  -- reads away from the row and the pool's head keep their values
  have away : ∀ r, r.root ≠ .blk b → r.overlaps (fldPath po.path (freeF (V.pool t))) = false →
      (readMem m r).isSome → readMem m' r = readMem m r := fun r h1 h2 h3 =>
    hpw.2 r (fun w hw => by
      rcases hw with rfl | ⟨z, -, rfl⟩
      · rw [overlaps_symm]; exact h2
      · exact overlaps_of_root_ne (by simpa [pathApp, rowP] using h1.symm)) h3
  have awayF : ∀ (y : Obj) (g : Ident), ¬ OfRow b y → (∀ i, y ≠ .elem b i) →
      ¬ Clash y g po (freeF (V.pool t)) →
      (readMem m (fldPath y.path g)).isSome → rdP m' y.path g = rdP m y.path g := by
    intro y g h1 h2 h3 h5
    refine away _ ?_ (Bool.eq_false_iff.mpr fun hov => h3 (ofp_clash y po g _ hov)) h5
    intro e
    rcases root_ofRow y b (by simpa [fldPath] using e) with ⟨i, rfl⟩ | h
    · exact h2 i rfl
    · exact h1 h
  have noClash_pool : ∀ (y : Obj) (g : Ident), V.ObjOk s y → V.NotNest s y g →
      (y = po → g ≠ freeF (V.pool t)) → ¬ Clash y g po (freeF (V.pool t)) := by
    intro y g hyI hyN hne
    exact V.noclash_of hN.subPref (WS := fun x f => x = y ∧ f = g)
      (RS := fun x f => x = po ∧ f = freeF (V.pool t))
      (fun _ _ ⟨e1, e2⟩ => e1 ▸ e2 ▸ hyN) (fun _ _ ⟨e1, _⟩ => e1 ▸ hyI)
      (fun _ _ ⟨_, e2⟩ => e2 ▸ V.notNest_of_name (hN.freeInl t) (hN.freeSub t))
      (fun _ _ ⟨e1, _⟩ => e1 ▸ hpo_objOk)
      (fun _ _ ⟨e1, e2⟩ ⟨e3, e4⟩ => hne (e1.symm.trans e3) (e2.symm.trans e4))
      y g po (freeF (V.pool t)) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  -- the old owners and live objects are not the new row's
  have own_not : ∀ k o, V.Owner s k o → ¬ OfRow b o ∧ (∀ i, o ≠ .elem b i) := by
    intro k o ho
    exact ⟨ownerK_not_ofRow hbl ho, fun i => V.ownerK_not_elem (w := V.own k) ho b i⟩
  have hlive' : ∀ t' x, x ∈ V.allLive (V.allocAt s t po b) t' ↔ (t' = t ∧ x = b) ∨ x ∈ V.allLive s t' :=
    mem_allLive_allocAt hN.poolOrd hpo hpo_nd hbl hpeL
  have hbt : ∀ t', b ∈ V.allLive (V.allocAt s t po b) t' → t' = t := fun t' h =>
    ((hlive' t' b).mp h).elim (·.1) (fun h => absurd h (hbl t'))
  have ownerK_alloc : ∀ w o, V.OwnerK (V.allocAt s t po b) w o → V.OwnerK s w o ∨ OfRow b o := by
    intro w o ho
    unfold VSch.OwnerK at ho ⊢
    cases w with
    | root | rootInl _ _ | rootSub _ _ => exact Or.inl ho
    | rows t' =>
      obtain ⟨b', hb', rfl⟩ := ho
      rcases (hlive' _ b').mp hb' with ⟨-, rfl⟩ | h
      · exact Or.inr rfl
      · exact Or.inl ⟨b', h, rfl⟩
    | inl t' f n =>
      obtain ⟨b', hb', i, hi, rfl⟩ := ho
      rcases (hlive' _ b').mp hb' with ⟨-, rfl⟩ | h
      · exact Or.inr rfl
      · exact Or.inl ⟨b', h, i, hi, rfl⟩
    | sub t' f fs =>
      obtain ⟨b', hb', rfl⟩ := ho
      rcases (hlive' _ b').mp hb' with ⟨-, rfl⟩ | h
      · exact Or.inr rfl
      · exact Or.inl ⟨b', h, rfl⟩
  have ownerK_old : ∀ w o, V.OwnerK s w o → V.OwnerK (V.allocAt s t po b) w o := by
    intro w o ho
    unfold VSch.OwnerK at ho ⊢
    cases w with
    | root | rootInl _ _ | rootSub _ _ => exact ho
    | rows t' => obtain ⟨b', hb', rfl⟩ := ho; exact ⟨b', (hlive' _ b').mpr (Or.inr hb'), rfl⟩
    | inl t' f n => obtain ⟨b', hb', i, hi, rfl⟩ := ho; exact ⟨b', (hlive' _ b').mpr (Or.inr hb'), i, hi, rfl⟩
    | sub t' f fs => obtain ⟨b', hb', rfl⟩ := ho; exact ⟨b', (hlive' _ b').mpr (Or.inr hb'), rfl⟩
  have owner_alloc : ∀ k o, V.Owner (V.allocAt s t po b) k o → V.Owner s k o ∨ OfRow b o :=
    fun k o ho => ownerK_alloc (V.own k) o ho
  have owner_old : ∀ k o, V.Owner s k o → V.Owner (V.allocAt s t po b) k o :=
    fun k o ho => ownerK_old (V.own k) o ho
  -- the zeros the new row holds
  have zero_row : ∀ f, V.hasZ t [.fld f] = true → rdP m' (rowP b) f = some (V.zeroAt t [.fld f]) :=
    fun f h => V.cleared_at hcl h
  have zero_inl : ∀ a i f, V.hasZ t [.fld a, .idx i, .fld f] = true →
      rdP m' (Obj.inl (.blk b) a i).path f = some (V.zeroAt t [.fld a, .idx i, .fld f]) :=
    fun a i f h => V.cleared_at hcl h
  have zero_sub : ∀ f fs g, V.hasZ t ((f :: fs ++ [g]).map PathStep.fld) = true →
      rdP m' (Obj.sub (.blk b) f fs).path g = some (V.zeroAt t ((f :: fs ++ [g]).map PathStep.fld)) := by
    intro f fs g h
    have hc := V.cleared_at hcl h
    simpa [rdP, fldPath, pathApp, rowP, Obj.path, List.map_append] using hc
  have new_arr : ∀ f N, (f, N) ∈ V.strFlds t → rdP m' (rowP b) f = some (.arr (List.replicate (N + 1) (.u8 0))) := by
    intro f N hsf
    obtain ⟨vs', hvs', hlen⟩ := hsb f N hsf
    have helem : ∀ i < N + 1, readMem m' (pathApp (rowP b) [.fld f, .idx i]) = some (.u8 0) := by
      intro i hi
      obtain ⟨h1, h2⟩ := (hZ.strZ t f N hsf).1 i hi
      have hc := V.cleared_at hcl h1
      rw [h2] at hc; exact hc
    rw [hvs', arr_eq_replicate_of_elems hvs' hlen helem]
  -- a new owner's zeros
  have new_zero : ∀ k o, V.Owner (V.allocAt s t po b) k o → OfRow b o →
      ∀ x ∈ (V.ix k).oz, rdP m' o.path x.1 = some x.2 := by
    intro k o ho hob x hx
    unfold VSch.Owner at ho
    cases hk : V.own k <;> rw [hk] at ho
    · subst ho; exact hob.elim
    · obtain ⟨_, -, rfl⟩ := ho; exact hob.elim
    · subst ho; exact hob.elim
    · next t'' =>
      obtain ⟨b', hb', rfl⟩ := ho
      simp only [OfRow] at hob; subst hob
      obtain rfl := hbt _ hb'
      obtain ⟨h1, h2⟩ := hZ.ozR k _ hk x hx
      have := zero_row _ h1; rw [h2] at this; exact this
    · next t'' a n =>
      obtain ⟨b', hb', i, hi, rfl⟩ := ho
      simp only [OfRow] at hob; subst hob
      obtain rfl := hbt _ hb'
      obtain ⟨h1, h2⟩ := hZ.ozI k _ a n hk i hi x hx
      have := zero_inl _ _ _ h1; rw [h2] at this; exact this
    · next t'' f fs =>
      obtain ⟨b', hb', rfl⟩ := ho
      simp only [OfRow] at hob; subst hob
      obtain rfl := hbt _ hb'
      obtain ⟨h1, h2⟩ := hZ.ozS k _ f fs hk x hx
      have := zero_sub f fs _ h1; rw [h2] at this; exact this
  have ofRow_notOwnerK : ∀ w o, OfRow b o → ¬ V.OwnerK s w o := fun w o hob ho => ownerK_not_ofRow hbl ho hob
  have ofRow_notOwner : ∀ k o, OfRow b o → ¬ V.Owner s k o := fun k o hob ho => ownerK_not_ofRow hbl ho hob
  -- po is not an array block
  have po_not_arr : ∀ b' vs, readMem m ⟨.blk b', []⟩ = some (.arr vs) → po.path.root ≠ .blk b' := by
    intro b' vs hvs er
    have hhead : (readMem m (fldPath po.path (freeF (V.pool t)))).isSome := by
      have := (hA.pool t po hpo).head
      simp only [rdP] at this; rw [this]; rfl
    rw [readMem_blk_root] at hvs
    have hne := V.ownerK_not_elem hpo
    cases po with
    | row _ | glob _ | inl _ _ _ | sub _ _ _ =>
      simp only [Obj.path, fldPath, List.nil_append, List.cons_append] at er hhead
      rw [er] at hhead
      simp [readMem, Store.readPath, Store.rootVal, Mem.toStore, hvs,
        Value.getPath, Value.getStep] at hhead
    | elem _ _ => exact absurd rfl (hne _ _)
  -- old owners' blocks and names
  have aux_away : ∀ k o w, V.Owner s k o → (V.ix k).aux m o.path w →
      (readMem m w).isSome ∧ readMem m' w = readMem m w := by
    intro k o w ho hw
    obtain ⟨b', vs, rfl, hvs, hp⟩ := (V.spec s k).auxPtr (hA.rep k o ho) _ (by rw [(V.ix k).aux_eq]; exact hw)
    have hbb : b' ≠ b := fun e => by subst e; exact hbarr vs hvs
    have hpo_ne : (⟨.blk b', []⟩ : Path).root ≠ (fldPath po.path (freeF (V.pool t))).root :=
      fun e => po_not_arr b' vs hvs (by simpa [fldPath] using e.symm)
    refine ⟨by rw [hvs]; rfl, away _ (by simpa using hbb) (overlaps_of_root_ne hpo_ne) (by rw [hvs]; rfl)⟩
  have rep_old : ∀ k o, V.Owner s k o → (V.spec s k).Rep m' o.path (V.viewOf s k o) := by
    intro k o ho
    have h0 := hA.rep k o ho
    obtain ⟨n1, n2⟩ := own_not k o ho
    refine (V.spec s k).repReads h0 (fun r hr => ?_)
    rcases hr with ⟨x, g, rfl, hg, rfl⟩ | ⟨x, g, hx, hg, rfl⟩ | hx
    · have hg' : g ∈ (V.ix k).on := by rw [← (V.ix k).on_eq (V.key s k)]; exact hg
      exact awayF o g n1 n2 (noClash_pool o g (V.owner_objOk hN ho)
        (V.notNest_of_name (hN.inlI k g (Or.inl hg')) (hN.subI k g (Or.inl hg'))) (fun _ e => hN.free k t (e ▸ hg')))
        ((V.spec s k).repReadable h0 _ (Or.inl ⟨o.path, g, rfl, hg, rfl⟩))
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (((V.ix k).rows_tv _ _ _).mp hx)
      have hab : a ≠ b := fun e => hbl _ (e ▸ hA.live k o a ha)
      have hg' : g ∈ (V.ix k).rn := by rw [← (V.ix k).rn_eq (V.key s k)]; exact hg
      exact awayF (.row a) g (by simpa [OfRow] using hab) (fun i e => by cases e)
        (noClash_pool (.row a) g (V.objOk_row a)
          (V.notNest_of_name (hN.inlI k g (Or.inr hg')) (hN.subI k g (Or.inr hg')))
          (fun _ e => hN.freeR k t (e ▸ hg')))
        ((V.spec s k).repReadable h0 _ (Or.inr ⟨rowP a, g, hx, hg, rfl⟩))
    · exact (aux_away k o r ho (by rw [← (V.ix k).aux_eq (V.key s k)]; exact hx)).2
  have aux_old : ∀ k o, V.Owner s k o → ∀ w, (V.ix k).aux m' o.path w ↔ (V.ix k).aux m o.path w := by
    intro k o ho w
    obtain ⟨n1, n2⟩ := own_not k o ho
    have h0 := hA.rep k o ho
    have := (V.spec s k).auxReads (m := m) (m' := m') (o := o.path) (fun r ⟨x, g, hx, hg, e⟩ => by
      subst hx; subst e
      have hg' : g ∈ (V.ix k).on := by rw [← (V.ix k).on_eq (V.key s k)]; exact hg
      exact awayF o g n1 n2 (noClash_pool o g (V.owner_objOk hN ho)
        (V.notNest_of_name (hN.inlI k g (Or.inl hg')) (hN.subI k g (Or.inl hg'))) (fun _ e => hN.free k t (e ▸ hg')))
        ((V.spec s k).repReadable h0 _ (Or.inl ⟨o.path, g, rfl, hg, rfl⟩))) w
    rw [(V.ix k).aux_eq] at this
    exact this
  refine
    { fresh := hf'
      pool := fun t' po' hpo' => ?_
      pempty := fun t' po' hno => ?_
      freeN := fun t' po' => ?_
      clear := fun t' ht' b' hb' => ?_
      nodup := hnd
      val := fun y f hy => ?_
      sbytes := fun t' po' b' hpo' hb' f N hsf => ?_
      sval := fun t' b' hb' f N hsf => ?_
      rep := fun k o ho => ?_
      empty := fun k o hno => hA.empty k o (fun h => hno (owner_old k o h))
      live := fun k o b' hb' => (hlive' _ b').mpr (Or.inr (hA.live k o b' hb'))
      uniq := hA.uniq
      ready := fun k b' hb' hno => ?_
      room := fun k o ho => ?_
      iblk := fun k o ho => ?_
      ary := fun c w hcw o ho => ?_
      apos := fun c w hcw o bb ho hb => ?_
      aapart := fun c w c' w' o o' bb hcw hcw' ho ho' hne hb1 hb2 => ?_
      apart := fun k o k' o' ho ho' hne w a1 a2 => ?_ }
  · -- the pools
    by_cases e : t' = t ∧ po' = po
    · obtain ⟨rfl, rfl⟩ := e
      simpa [VSch.allocAt] using hr'
    · have hne : (t', po') ≠ (t, po) := fun h => e (Prod.mk.inj h)
      simp only [VSch.allocAt, e, ↓reduceIte]
      rw [hF' t' po' hne]
      rcases ownerK_alloc (V.poolOwn t') po' hpo' with ho0 | hob
      · refine pool_keepW (hA.pool t' po' ho0) hpw hf' (fun w hw => ?_) (fun w hw b' hb' => ?_)
        · rcases hw with rfl | ⟨z, -, rfl⟩
          · refine Bool.eq_false_iff.mpr fun hov => ?_
            have hc := ofp_clash po po' (freeF (V.pool t)) (freeF (V.pool t')) hov
            refine noClash_pool po' (freeF (V.pool t')) (V.poolOwner_objOk hN ho0)
              (V.notNest_of_name (hN.freeInl t') (hN.freeSub t')) (fun epo ef => ?_) (clash_symm hc)
            subst epo
            have hnt : t' ≠ t := fun ht => hne (Prod.ext ht rfl)
            exact V.ownerK_apart hN.poolOrd hA.nodup hA.pempty ho0 hpo (hZ.free t' t hnt ef)
          · have hro : po'.path.root ≠ .blk b := by
              intro er
              rcases root_ofRow po' b er with ⟨i, rfl⟩ | h
              · exact V.ownerK_not_elem ho0 b i rfl
              · exact ownerK_not_ofRow hbl ho0 h
            exact overlaps_of_root_ne (by simpa [pathApp, rowP, fldPath] using hro.symm)
        · rcases hw with rfl | ⟨z, -, rfl⟩
          · simp only [fldPath]
            rcases V.owner_root' hpo with er | ⟨pt, pb, hpb, er⟩
            · simp [er]
            · rw [er]; intro eb; cases eb; exact V.live_not_free hN.poolOrd hA.nodup hA.pempty hpb hb'
          · intro eb
            have hbb : b = b' := by simpa [pathApp, rowP] using eb
            subst hbb; exact hbo t' po' hne hb'
      · have hno : ¬ V.OwnerK s (V.poolOwn t') po' := ofRow_notOwnerK (V.poolOwn t') po' hob
        obtain ⟨hF0, hL0⟩ := hA.pempty t' po' hno
        rw [hF0, hL0]
        refine ⟨?_, rfl, (fun _ h => by cases h), List.nodup_nil, (fun _ h => by cases h), (fun _ h => by cases h), hf'⟩
        unfold VSch.OwnerK at hpo'
        cases hpw' : V.poolOwn t' with
        | root => rw [hpw'] at hpo'; subst hpo'; exact hob.elim
        | rootInl _ _ => rw [hpw'] at hpo'; obtain ⟨_, -, rfl⟩ := hpo'; exact hob.elim
        | rootSub _ _ => rw [hpw'] at hpo'; subst hpo'; exact hob.elim
        | rows pt =>
          rw [hpw'] at hpo'
          obtain ⟨b', hb', rfl⟩ := hpo'
          simp only [OfRow] at hob; subst hob
          obtain rfl := hbt _ hb'
          obtain ⟨h1, h2⟩ := hZ.pzR t' _ hpw'
          have := zero_row _ h1; rw [h2] at this; exact this
        | inl pt a n =>
          rw [hpw'] at hpo'
          obtain ⟨b', hb', i, hi, rfl⟩ := hpo'
          simp only [OfRow] at hob; subst hob
          obtain rfl := hbt _ hb'
          obtain ⟨h1, h2⟩ := hZ.pzI t' _ a n hpw' i hi
          have := zero_inl _ _ _ h1; rw [h2] at this; exact this
        | sub pt f fs =>
          rw [hpw'] at hpo'
          obtain ⟨b', hb', rfl⟩ := hpo'
          simp only [OfRow] at hob; subst hob
          obtain rfl := hbt _ hb'
          obtain ⟨h1, h2⟩ := hZ.pzS t' _ f fs hpw'
          have := zero_sub f fs _ h1; rw [h2] at this; exact this
  · -- empty at non-owners
    have hne : (t', po') ≠ (t, po) := fun e => by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact hno (ownerK_old _ _ hpo)
    have hno0 : ¬ V.OwnerK s (V.poolOwn t') po' := fun h => hno (ownerK_old _ _ h)
    rw [hF' t' po' hne]
    simp only [VSch.allocAt, show ¬ (t' = t ∧ po' = po) from fun ⟨a, b⟩ => hne (Prod.ext a b), ↓reduceIte]
    exact hA.pempty t' po' hno0
  · -- the free lists
    by_cases e : t' = t ∧ po' = po
    · obtain ⟨rfl, rfl⟩ := e; simp [VSch.allocAt, hfr]
    · have hne : (t', po') ≠ (t, po) := fun h => e (Prod.mk.inj h)
      simp [VSch.allocAt, e, hA.freeN t' po', hF' t' po' hne]
  · -- every live row can be cleared
    intro zz hzz
    by_cases e : b' = b
    · subst e; obtain rfl := hbt _ hb'; rw [hcl zz hzz]; rfl
    · have hb0 : b' ∈ V.allLive s t' := ((hlive' _ _).mp hb').resolve_left (fun ⟨_, e'⟩ => e e')
      have hr0 := hA.clear t' ht' b' hb0 zz hzz
      cases hov : (pathApp (rowP b') zz.1).overlaps (fldPath po.path (freeF (V.pool t)))
      · rw [away _ (by simpa [pathApp, rowP] using e) hov hr0]; exact hr0
      · have heq : pathApp (rowP b') zz.1 = fldPath po.path (freeF (V.pool t)) :=
          (V.leaf_eq hN hA.nodup hA.pempty hb0 (V.flat_leaf ht' zz hzz)
            (V.notNest_of_name (hN.freeInl t) (hN.freeSub t)) hpo_objOk
            (fun _ N hsf => (hN.strDisj t' _ N hsf _ (Or.inl rfl)).2.2.2.2.1 t |>.1 rfl)
            (by rw [overlaps_symm]; exact hov)).symm
        rw [heq]
        have hh := hr'.head; simp only [rdP] at hh; rw [hh]; rfl
  · -- the values
    by_cases hob : OfRow b y
    · match y, hob, hy with
      | .row _, rfl, ⟨t'', hb'', hf''⟩ =>
        obtain rfl := hbt _ hb''
        simp only [VSch.allocAt, ↓reduceIte]
        exact zero_row f (hZ.row _ f hf'')
      | .inl (.blk _) a i, rfl, ⟨t'', hb'', n, hn, hi, hf''⟩ =>
        obtain rfl := hbt _ hb''
        simp only [VSch.allocAt, ↓reduceIte]
        exact zero_inl a i f (hZ.inl _ a n hn i hi f hf'')
      | .sub (.blk _) f1 fs1, rfl, ⟨t'', hb'', hp, hf''⟩ =>
        obtain rfl := hbt _ hb''
        simp only [VSch.allocAt, ↓reduceIte]
        exact zero_sub f1 fs1 f (hZ.sub _ (f1 :: fs1) hp f hf'')
    · have hy0 : V.ValAt s y f := by
        match y, hob, hy with
        | .glob _, _, hy => exact hy
        | .inl (.glob _) _ _, _, hy => exact hy
        | .sub (.glob _) _ _, _, hy => exact hy
        | .row b', hob, ⟨t'', hb'', hf''⟩ =>
          exact ⟨t'', ((hlive' _ _).mp hb'').resolve_left (fun ⟨_, e⟩ => hob e), hf''⟩
        | .inl (.blk b') a i, hob, ⟨t'', hb'', n, hn, hi, hf''⟩ =>
          exact ⟨t'', ((hlive' _ _).mp hb'').resolve_left (fun ⟨_, e⟩ => hob e), n, hn, hi, hf''⟩
        | .sub (.blk b') f1 fs1, hob, ⟨t'', hb'', hp, hf''⟩ =>
          exact ⟨t'', ((hlive' _ _).mp hb'').resolve_left (fun ⟨_, e⟩ => hob e), hp, hf''⟩
      rw [val_alloc_other hob]
      have hv := hA.val y f hy0
      rw [← hv]
      have hfV : f ∈ V.valNames := V.valAt_name hy0
      refine awayF y f hob (fun i e => by subst e; exact hy0.elim)
        (noClash_pool y f (V.valAt_objOk hy0) (V.notNest_val hN hA.nodup hA.pempty hy0)
          (fun _ ef => hN.freeV t (ef ▸ hfV)))
        (by simp only [rdP] at hv; rw [hv]; rfl)
  · -- free-row tracked Smallstr byte arrays
    rcases ownerK_alloc (V.poolOwn t') po' hpo' with ho0 | hob
    · have hbF : b' ∈ F t' po' ∧ b' ≠ b := by
        by_cases e : t' = t ∧ po' = po
        · obtain ⟨rfl, rfl⟩ := e
          have hb_tail : b' ∈ (F t' po').tail := by rw [hA.freeN t' po', ← hfr]; exact hb'
          have hnd_po := V.pool_nodup_at hnd (ownerK_old _ _ hpo)
          have hnb : b' ≠ b := fun eb => by
            subst eb
            exact (List.nodup_append.mp hnd_po).2.2 b' hb' b' (by simp [VSch.allocAt]) rfl
          exact ⟨List.mem_of_mem_tail hb_tail, hnb⟩
        · have hne : (t', po') ≠ (t, po) := fun h => e (Prod.mk.inj h)
          rw [hF' t' po' hne] at hb'
          exact ⟨hb', fun eb => hbo t' po' hne (eb ▸ hb')⟩
      obtain ⟨vs, hvs, hlen⟩ := hA.sbytes t' po' b' ho0 hbF.1 f N hsf
      have hsd := hN.strDisj t' f N hsf f (Or.inl rfl)
      have heq := awayF (.row b') f (by simpa [OfRow] using hbF.2) (fun _ e => by cases e)
        (noClash_pool (.row b') f (V.objOk_row b') (V.notNest_of_name hsd.1 hsd.2.1)
          (fun _ ef => (hsd.2.2.2.2.1 t).1 ef))
        (by show (rdP m (rowP b') f).isSome; rw [hvs]; rfl)
      exact ⟨vs, heq.trans hvs, hlen⟩
    · have hne : (t', po') ≠ (t, po) := fun e => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact ownerK_not_ofRow hbl hpo hob
      rw [hF' t' po' hne, (hA.pempty t' po' (ofRow_notOwnerK _ _ hob)).1] at hb'
      cases hb'
  · -- live-row tracked Smallstr representations
    by_cases e : b' = b
    · subst e
      obtain rfl := hbt _ hb'
      simp only [VSch.allocAt, ↓reduceIte]
      obtain ⟨-, hcz1, hcz2, -⟩ := hZ.strZ t' f N hsf
      have hcnt : rdP m' (rowP b') (Smallstr.cntF f) = some (.u8 0) := by
        have := zero_row _ hcz1; rw [hcz2] at this; exact this
      exact ⟨List.replicate (N + 1) 0, 0,
        by rw [List.map_replicate]; exact new_arr f N hsf,
        hcnt, ⟨List.length_replicate, Nat.zero_le N⟩, rfl⟩
    · have hb0 : b' ∈ V.allLive s t' := ((hlive' _ _).mp hb').resolve_left (fun ⟨_, e'⟩ => e e')
      simp only [VSch.allocAt, e, ↓reduceIte]
      obtain ⟨bs, kk, h1, h2, hinv, hrepS⟩ := hA.sval t' b' hb0 f N hsf
      have hkeepS : ∀ g, (g = f ∨ g = Smallstr.cntF f) → (rdP m (rowP b') g).isSome →
          rdP m' (rowP b') g = rdP m (rowP b') g := fun g hg hrd => by
        have hsd := hN.strDisj t' f N hsf g hg
        exact awayF (.row b') g (by simpa [OfRow] using e) (fun _ ex => by cases ex)
          (noClash_pool (.row b') g (V.objOk_row b') (V.notNest_of_name hsd.1 hsd.2.1)
            (fun _ ef => (hsd.2.2.2.2.1 t).1 ef)) hrd
      exact ⟨bs, kk, (hkeepS f (Or.inl rfl) (by rw [h1]; rfl)).trans h1,
        (hkeepS _ (Or.inr rfl) (by rw [h2]; rfl)).trans h2, hinv, hrepS⟩
  · -- the representations
    rcases owner_alloc k o ho with ho0 | hob
    · have h1 := rep_old k o ho0
      have hmem : ∀ a ∈ (s.ix k o).map rowP, V.key s k a = V.key (V.allocAt s t po b) k a := by
        intro a ha
        obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
        refine (key_alloc k (fun e => hbl (V.elem k) ?_)).symm
        have : a' = b := by simpa [rowP] using e
        exact this ▸ hA.live k o a' ha'
      exact (V.ix k).rep_key _ _ _ _ _ hmem h1
    · have he : (V.allocAt s t po b).ix k o = [] := hA.empty k o (ofRow_notOwner k o hob)
      show ((V.ix k).S _).Rep m' o.path ((V.ix k).tv _ (((V.allocAt s t po b).ix k o).map rowP))
      rw [he]
      exact (V.ix k).repZero _ m' o.path (new_zero k o ho hob)
  · -- readiness
    by_cases e : b' = b
    · subst e
      obtain rfl := hbt _ hb'
      refine (V.ix k).readyZero _ m' (rowP b') (fun x hx => ?_) (fun x hx => new_arr x.1 x.2 (hZ.rzArr k x hx)) ?_
      · obtain ⟨h1, h2⟩ := hZ.rz k x hx
        have := zero_row _ h1; rw [h2] at this; exact this
      · unfold VSch.key
        cases hk : V.keyF k with
        | none => rfl
        | some f =>
          simp only [Obj.ofPath_rowP, VSch.allocAt, ↓reduceIte]
          exact hZ.key k f hk
    · have hb0 : b' ∈ V.allLive s (V.elem k) := ((hlive' _ _).mp hb').resolve_left (fun ⟨_, e'⟩ => e e')
      have h0 := hA.ready k b' hb0 hno
      have h1 : (V.ix k).RReady (V.key s k) m' (rowP b') := (V.ix k).rready_reads _ m m' _ h0 (fun r ⟨x, g, hx, hg, e'⟩ => by
        subst hx; subst e'
        have hS : (V.spec s k).Ready m (rowP b') ((V.ix k).tv _ []) (rowP b') := ((V.ix k).ready_tv _ _ _ _ _).mpr h0
        have hg' : g ∈ (V.ix k).rn := by rw [← (V.ix k).rn_eq (V.key s k)]; exact hg
        exact awayF (.row b') g (by simpa [OfRow] using e) (fun i e => by cases e)
          (noClash_pool (.row b') g (V.objOk_row b')
            (V.notNest_of_name (hN.inlI k g (Or.inr hg')) (hN.subI k g (Or.inr hg')))
            (fun _ ef => hN.freeR k t (ef ▸ hg')))
          ((V.spec s k).readyReadable hS _ ⟨rowP b', g, rfl, hg, rfl⟩))
      exact (V.ix k).rready_key _ _ _ _ (key_alloc k (fun h => e (by simpa [rowP] using h))).symm h1
  · -- the rooms
    rcases owner_alloc k o ho with ho0 | hob
    · obtain ⟨n1, n2⟩ := own_not k o ho0
      rw [cap_alloc_other n1, (V.ix k).room_reads m m' o.path (fun f hf => awayF o f n1 n2
        (noClash_pool o f (V.owner_objOk hN ho0)
          (V.notNest_of_name (hN.inlI k f (Or.inl hf)) (hN.subI k f (Or.inl hf)))
          (fun _ ef => hN.free k t (ef ▸ hf)))
        ((V.spec s k).repReadable (hA.rep k o ho0) _
          (Or.inl ⟨o.path, f, rfl, by rw [(V.ix k).on_eq]; exact hf, rfl⟩)))]
      exact hA.room k o ho0
    · rw [cap_alloc_new hob]; exact (V.ix k).roomZero m' o.path (new_zero k o ho hob)
  · -- the backing blocks
    rcases owner_alloc k o ho with ho0 | hob
    · obtain ⟨n1, n2⟩ := own_not k o ho0
      rw [iblk_alloc_other n1, (V.ix k).blk_reads m m' o.path (fun f hf => awayF o f n1 n2
        (noClash_pool o f (V.owner_objOk hN ho0)
          (V.notNest_of_name (hN.inlI k f (Or.inl hf)) (hN.subI k f (Or.inl hf)))
          (fun _ ef => hN.free k t (ef ▸ hf)))
        ((V.spec s k).repReadable (hA.rep k o ho0) _
          (Or.inl ⟨o.path, f, rfl, by rw [(V.ix k).on_eq]; exact hf, rfl⟩)))]
      exact hA.iblk k o ho0
    · rw [iblk_alloc_new hob]; exact (V.ix k).blkZero m' o.path (new_zero k o ho hob)
  · -- the arrays
    rcases ownerK_alloc w o ho with ho0 | hob
    · obtain ⟨e1, e2, e3⟩ := ary_alloc_other (ownerK_not_ofRow hbl ho0) c (s := s) (t := t) (po := po)
      rw [e1, e2, e3]
      have hT := hA.ary c w hcw o ho0
      have tn := hN.tnames c w hcw
      have hpo_step : ∃ g0 rest0, (fldPath po.path (freeF (V.pool t))).steps = .fld g0 :: rest0 := by
        have hne := V.ownerK_not_elem hpo
        cases po with
        | row _ => exact ⟨freeF (V.pool t), [], rfl⟩
        | glob _ => exact ⟨freeF (V.pool t), [], rfl⟩
        | inl _ a i => exact ⟨a, [.idx i, .fld (freeF (V.pool t))], rfl⟩
        | sub _ f fs => exact ⟨f, fs.map PathStep.fld ++ [.fld (freeF (V.pool t))], rfl⟩
        | elem _ _ => exact absurd rfl (hne _ _)
      refine ary_keep hT hpw (fun w0 hw0 => ⟨fun f hf => ?_, fun b' hB i hi => ⟨?_, fun z hz => ?_⟩⟩)
      · rcases hw0 with rfl | ⟨z0, hz0, rfl⟩
        · refine Bool.eq_false_iff.mpr fun hov => ?_
          exact noClash_pool o f (V.taryOwner_objOk hN hcw ho0)
            (V.notNest_of_name (tn f hf).1 (tn f hf).2.1)
            (fun _ ef => (tn f hf).2.2.2.2.2 t ef) (clash_symm (ofp_clash po o _ f hov))
        · obtain ⟨g0, rest, hg0⟩ := Delete.Zw_head V.structs (V.pool t).elem z0 hz0
          rcases V.owner_root' ho0 with e | ⟨t', b'', hb'', e⟩
          · exact overlaps_of_root_ne (by simp [pathApp, rowP, fldPath, e])
          · exact overlaps_of_root_ne (by
              simp [pathApp, rowP, fldPath, e]; intro e'; subst e'; exact hbl _ hb'')
      · rcases hw0 with rfl | ⟨z0, hz0, rfl⟩
        · obtain ⟨g0, rest0, hst⟩ := hpo_step
          have h1 := fld_idx_disj (fldPath po.path (freeF (V.pool t))).root (.blk b') g0 i rest0 []
          cases hp0 : fldPath po.path (freeF (V.pool t)) with
          | mk r0 st0 => rw [hp0] at hst h1; simp only at hst h1; rw [hst]; simpa [Tary.elemP] using h1
        · obtain ⟨g0, rest, hg0⟩ := Delete.Zw_head V.structs (V.pool t).elem z0 hz0
          simpa [pathApp, rowP, hg0, Tary.elemP] using fld_idx_disj (.blk b) (.blk b') g0 i rest []
      · rcases hw0 with rfl | ⟨z0, hz0, rfl⟩
        · obtain ⟨g0, rest0, hst⟩ := hpo_step
          have h1 := fld_idx_disj (fldPath po.path (freeF (V.pool t))).root (.blk b') g0 i rest0 z.1
          cases hp0 : fldPath po.path (freeF (V.pool t)) with
          | mk r0 st0 => rw [hp0] at hst h1; simp only at hst h1; rw [hst]; simpa [pathApp, Tary.elemP] using h1
        · obtain ⟨g0, rest, hg0⟩ := Delete.Zw_head V.structs (V.pool t).elem z0 hz0
          simpa [pathApp, rowP, hg0, Tary.elemP] using fld_idx_disj (.blk b) (.blk b') g0 i rest z.1
    · obtain ⟨e1, e2, e3⟩ := ary_alloc_new hob c (s := s) (t := t) (po := po)
      rw [e1, e2, e3]
      refine Empty.Tary.rep_zero (fun x hx => ?_)
      unfold VSch.OwnerK at ho
      cases w with
      | root => subst ho; exact hob.elim
      | rootInl _ _ => obtain ⟨_, -, rfl⟩ := ho; exact hob.elim
      | rootSub _ _ => subst ho; exact hob.elim
      | rows t'' =>
        obtain ⟨b', hb', rfl⟩ := ho
        simp only [OfRow] at hob; subst hob
        obtain rfl := hbt _ hb'
        obtain ⟨h1, h2⟩ := hZ.tzR c _ hcw x hx
        have := zero_row _ h1; rw [h2] at this; exact this
      | inl t'' a n =>
        obtain ⟨b', hb', i, hi, rfl⟩ := ho
        simp only [OfRow] at hob; subst hob
        obtain rfl := hbt _ hb'
        obtain ⟨h1, h2⟩ := hZ.tzI c _ a n hcw i hi x hx
        have := zero_inl _ _ _ h1; rw [h2] at this; exact this
      | sub t'' f fs =>
        obtain ⟨b', hb', rfl⟩ := ho
        simp only [OfRow] at hob; subst hob
        obtain rfl := hbt _ hb'
        obtain ⟨h1, h2⟩ := hZ.tzS c _ f fs hcw x hx
        have := zero_sub f fs _ h1; rw [h2] at this; exact this
  · -- an array with a block has room
    rcases ownerK_alloc w o ho with ho0 | hob
    · obtain ⟨-, e2, e3⟩ := ary_alloc_other (ownerK_not_ofRow hbl ho0) c (s := s) (t := t) (po := po)
      rw [e2] at hb; rw [e3]; exact hA.apos c w hcw o bb ho0 hb
    · rw [(ary_alloc_new hob c (s := s) (t := t) (po := po)).2.1] at hb; cases hb
  · -- different arrays, different blocks
    rcases ownerK_alloc w o ho with ho0 | hob
    · rcases ownerK_alloc w' o' ho' with ho0' | hob'
      · rw [(ary_alloc_other (ownerK_not_ofRow hbl ho0) c (s := s) (t := t) (po := po)).2.1] at hb1
        rw [(ary_alloc_other (ownerK_not_ofRow hbl ho0') c' (s := s) (t := t) (po := po)).2.1] at hb2
        exact hA.aapart c w c' w' o o' bb hcw hcw' ho0 ho0' hne hb1 hb2
      · rw [(ary_alloc_new hob' c' (s := s) (t := t) (po := po)).2.1] at hb2; cases hb2
    · rw [(ary_alloc_new hob c (s := s) (t := t) (po := po)).2.1] at hb1; cases hb1
  · -- the blocks
    rcases owner_alloc k o ho with ho0 | hob
    · rcases owner_alloc k' o' ho' with ho0' | hob'
      · exact hA.apart k o k' o' ho0 ho0' hne w ((aux_old k o ho0 w).mp a1) ((aux_old k' o' ho0' w).mp a2)
      · exact (V.ix k').auxZero m' o'.path (new_zero k' o' ho' hob') w a2
    · exact (V.ix k).auxZero m' o.path (new_zero k o ho hob) w a1

/-- **Taking a row off a pool's free list at owner `po`, on the database.** -/
theorem pool_allocAt (hN : V.NamesOk) (hZ : V.ZeroOk) (hA : V.AbsF m s F) {t : Fin V.np} {po : Obj} {b : Nat}
    {rest : List Nat} (hpo : V.OwnerK s (V.poolOwn t) po) (hf : s.free t po = b :: rest)
    (hlk : lookupFun p ((V.pool t).fn "AllocMaybe") = .ok (Tpool.allocMaybeDef (V.pool t) V.structs))
    (hz : ZOk (V.pool t) V.structs p) (hown : OwnerAt (V.pool t) po.path) (d : Nat) :
    ∃ m', callAt p d m ((V.pool t).fn "AllocMaybe") (argsV (V.pool t) po.path) = .ok (m', some (encR (some b))) ∧
      (∀ t', b ∉ V.allLive s t') ∧ m'.next = m.next ∧ V.Abs m' (V.allocAt s t po b) := by
  have hF : F t po = b :: rest := (hA.freeN t po).trans hf
  have hr := hA.pool t po hpo
  rw [hF] at hr
  obtain ⟨m', hc, -, hr', hcl, hpw, hnx⟩ := Tpool.allocMaybe_pop hlk hz hown hr d
  have hbF : b ∈ F t po := by rw [hF]; simp
  have hbl : ∀ t', b ∉ V.allLive s t' := fun t' hb => V.live_not_free hN.poolOrd hA.nodup hA.pempty hb hbF
  let F' : Fin V.np → Obj → List Nat := fun t' po' => if t' = t ∧ po' = po then rest else F t' po'
  have hF' : ∀ t' po', (t', po') ≠ (t, po) → F' t' po' = F t' po' := fun t' po' hne => by
    simp only [F', show ¬ (t' = t ∧ po' = po) from fun ⟨a, c⟩ => hne (Prod.ext a c), ↓reduceIte]
  refine ⟨m', hc, hbl, hnx, F', alloc_frame hN hZ hA hpo hbl
    (fun t' po' hne hb' => by
      obtain ⟨rfl, rfl⟩ := V.free_apart_at hA.nodup hA.pempty hbF hb'
      exact hne rfl)
    (fun vs hvs => ?_) (by simpa [F'] using hr') hF' (by simp [F', hf]) ?_ hcl
    (fun f N hsf => by
      obtain ⟨vs, hvs, hlen⟩ := hA.sbytes t po b hpo hbF f N hsf
      obtain ⟨vs', hvs', hlen'⟩ := Tpool.allocMaybe_pop_arrLen hlk hz hown hr d hc hvs (hZ.strZ t f N hsf).2.2.2.1
      exact ⟨vs', hvs', hlen'.trans hlen⟩) hpw⟩
  · have hnext : (readMem m (fldPath (rowP b) (nextF (V.pool t)))).isSome := by
      have := Tpool.FreeSeg.readable hr.seg b (by simp)
      simpa [rdP] using this
    exact fld_not_elemarr' hvs (F := []) (fun v hv => by
      have := hnext; simp only [readMem, Store.readPath, Store.rootVal, Mem.toStore, fldPath, rowP] at this
      rw [readMem_blk_root] at hvs; simp [hvs, Value.getPath, Value.getStep] at this) hnext
      (fun i st h => by simp [rowP] at h) rfl
  · have hpo_nd : (V.ownersOf s (V.poolOwn t)).Nodup := V.ownersOf_nodup hN.poolOrd hA.nodup (V.poolOwn t)
    have hpeL : ∀ t' o, ¬ V.OwnerK s (V.poolOwn t') o → s.live t' o = [] := fun t' o h => (hA.pempty t' o h).2
    have hown_eq : V.ownersOf (V.allocAt s t po b) (V.poolOwn t) = V.ownersOf s (V.poolOwn t) :=
      ownersOf_allocAt_eq hN.poolOrd hpo hpo_nd hbl hpeL (fun h => Nat.lt_irrefl t.val (hN.poolOrd t t h))
    have hp : (V.poolRows (V.allocAt s t po b) F').Perm (V.poolRows s F) := by
      unfold VSch.poolRows
      refine nodup_perm_flatMap (fun t' => ?_) _
      by_cases e : t' = t
      · subst e
        rw [hown_eq]
        refine nodup_perm_flatMap (fun o => ?_) _
        by_cases eo : o = po
        · subst eo; simp only [F', VSch.allocAt, and_self, ↓reduceIte, hF]; exact List.perm_middle
        · simp only [F', VSch.allocAt, eo, and_false, ↓reduceIte]; exact .refl _
      · rw [poolRows_allocAt_inner_ne hN.poolOrd hpo hpo_nd hbl hA.pempty hF' e]
    exact hp.nodup_iff.mpr hA.nodup

/-- **Taking a row off a root-owned pool's free list, on the database.** -/
theorem pool_alloc (hN : V.NamesOk) (hZ : V.ZeroOk) (hA : V.AbsF m s F) {t : Fin V.np} {b : Nat} {rest : List Nat}
    (hroot : V.poolOwn t = .root) (hf : s.free t (.glob V.g) = b :: rest)
    (hlk : lookupFun p ((V.pool t).fn "AllocMaybe") = .ok (Tpool.allocMaybeDef (V.pool t) V.structs))
    (hz : ZOk (V.pool t) V.structs p) (hown : OwnerAt (V.pool t) V.gP) (d : Nat) :
    ∃ m', callAt p d m ((V.pool t).fn "AllocMaybe") (argsV (V.pool t) V.gP) = .ok (m', some (encR (some b))) ∧
      (∀ t', b ∉ V.allLive s t') ∧ m'.next = m.next ∧ V.Abs m' (V.alloc s t b) :=
  pool_allocAt hN hZ hA (by simp [VSch.OwnerK, hroot]) hf hlk hz hown d

/-- **Memory whose reads did not change holds the same database.** -/
theorem abs_nowrite (hA : V.AbsF m s F) {m' : Mem} (hw : PWrites (fun _ => False) m m') (hf' : m'.Fresh) :
    V.AbsF m' s F := by
  have ag : ∀ r, (readMem m r).isSome → readMem m' r = readMem m r := fun r hr => hw.2 r (fun _ h => h.elim) hr
  have agP : ∀ q f, (rdP m q f).isSome → rdP m' q f = rdP m q f := fun q f h => ag _ h
  have ownR : ∀ k o, V.Owner s k o → ∀ f ∈ (V.spec s k).on, rdP m' o.path f = rdP m o.path f :=
    fun k o ho f hf => agP _ _ ((V.spec s k).repReadable (hA.rep k o ho) _ (Or.inl ⟨o.path, f, rfl, hf, rfl⟩))
  have auxS : ∀ k o, V.Owner s k o → ∀ w, (V.ix k).aux m' o.path w ↔ (V.ix k).aux m o.path w := by
    intro k o ho w
    have := (V.spec s k).auxReads (m := m) (m' := m') (o := o.path)
      (fun r ⟨x, f, hx, hf, e⟩ => by subst hx; subst e; exact ownR k _ ho f hf) w
    rw [(V.ix k).aux_eq] at this; exact this
  refine
    { fresh := hf'
      pool := fun t o ho => pool_keepW (hA.pool t o ho) hw hf' (fun _ h => h.elim) (fun _ h => h.elim)
      pempty := hA.pempty
      freeN := hA.freeN
      clear := fun t ht b hb z hz => by rw [ag _ (hA.clear t ht b hb z hz)]; exact hA.clear t ht b hb z hz
      nodup := hA.nodup
      val := fun y f hy => by
        rw [agP _ _ (by rw [hA.val y f hy]; rfl)]; exact hA.val y f hy
      sbytes := fun t o b ho hb f N hsf => by
        obtain ⟨vs, hvs, hlen⟩ := hA.sbytes t o b ho hb f N hsf
        exact ⟨vs, (agP _ _ (by rw [hvs]; rfl)).trans hvs, hlen⟩
      sval := fun t b hb f N hsf => by
        obtain ⟨bs, kk, h1, h2, hinv, hrepS⟩ := hA.sval t b hb f N hsf
        exact ⟨bs, kk, (agP _ _ (by rw [h1]; rfl)).trans h1, (agP _ _ (by rw [h2]; rfl)).trans h2, hinv, hrepS⟩
      rep := fun k o ho => (V.spec s k).repReads (hA.rep k o ho) (fun r hr => by
        rcases hr with ⟨x, f, rfl, hf, rfl⟩ | ⟨x, f, hx, hf, rfl⟩ | hx
        · exact ag _ ((V.spec s k).repReadable (hA.rep k o ho) _ (Or.inl ⟨o.path, f, rfl, hf, rfl⟩))
        · exact ag _ ((V.spec s k).repReadable (hA.rep k o ho) _ (Or.inr ⟨x, f, hx, hf, rfl⟩))
        · obtain ⟨b, vs, rfl, hvs, -⟩ := (V.spec s k).auxPtr (hA.rep k o ho) _ hx
          exact ag _ (by rw [hvs]; rfl))
      empty := hA.empty
      live := hA.live
      uniq := hA.uniq
      ready := fun k b hb hno => (V.ix k).rready_reads _ m m' _ (hA.ready k b hb hno) (fun r ⟨x, f, hx, hf, e⟩ => by
        subst hx; subst e
        exact ag _ ((V.spec s k).readyReadable (((V.ix k).ready_tv _ _ (rowP b) [] _).mpr (hA.ready k b hb hno)) _
          ⟨rowP b, f, rfl, hf, rfl⟩))
      room := fun k o ho => by
        rw [(V.ix k).room_reads m m' o.path (fun f hf => ownR k o ho f (by rw [(V.ix k).on_eq]; exact hf))]
        exact hA.room k o ho
      iblk := fun k o ho => by
        rw [(V.ix k).blk_reads m m' o.path (fun f hf => ownR k o ho f (by rw [(V.ix k).on_eq]; exact hf))]
        exact hA.iblk k o ho
      ary := fun c w hcw o ho => ary_keep (hA.ary c w hcw o ho) hw (fun _ h => h.elim)
      apos := hA.apos
      aapart := hA.aapart
      apart := fun k o k' o' ho ho' hne w a1 a2 =>
        hA.apart k o k' o' ho ho' hne w ((auxS k o ho w).mp a1) ((auxS k' o' ho' w).mp a2) }

/-- **Taking a new row from the allocator at owner `po`, on the database**: the pool has no free row; the
allocator either grants a new row, cleared and live now, or refuses (the call returns `NULL`). -/
theorem pool_allocAt_new (hN : V.NamesOk) (hZ : V.ZeroOk) (hA : V.AbsF m s F) {t : Fin V.np} {po : Obj}
    (hpo : V.OwnerK s (V.poolOwn t) po) (hf : s.free t po = [])
    (hlk : lookupFun p ((V.pool t).fn "AllocMaybe") = .ok (Tpool.allocMaybeDef (V.pool t) V.structs))
    (hz : ZOk (V.pool t) V.structs p) (hown : OwnerAt (V.pool t) po.path) (d : Nat) :
    (∃ b m', callAt p d m ((V.pool t).fn "AllocMaybe") (argsV (V.pool t) po.path) = .ok (m', some (encR (some b))) ∧
      (∀ t', b ∉ V.allLive s t') ∧ b = m.next ∧ m'.next = m.next + 1 ∧ V.Abs m' (V.allocAt s t po b)) ∨
    ∃ m', callAt p d m ((V.pool t).fn "AllocMaybe") (argsV (V.pool t) po.path) = .ok (m', some (encR none)) ∧
      V.Abs m' s ∧ m.al.grant m.ah ⟨.strct (V.pool t).elem, none⟩ = false := by
  have hF : F t po = [] := (hA.freeN t po).trans hf
  have hr := hA.pool t po hpo
  rw [hF] at hr
  have hlt : ∀ t' po' x, x ∈ F t' po' ++ s.live t' po' → x < m.next := fun t' po' x hx => by
    by_cases ho' : V.OwnerK s (V.poolOwn t') po'
    · exact (hA.pool t' po' ho').lt x hx
    · obtain ⟨h1, h2⟩ := hA.pempty t' po' ho'
      rw [h1, h2] at hx; cases hx
  cases hg : m.al.grant m.ah ⟨.strct (V.pool t).elem, none⟩ with
  | true =>
    obtain ⟨m', hc, -, hr', hcl, hpw, -⟩ := Tpool.allocMaybe_new hlk hz hown hr hg d
    have hbl : ∀ t', m.next ∉ V.allLive s t' := fun t' h => by
      obtain ⟨o', -, hbo⟩ := (V.mem_allLive_iff hN.poolOrd s t' m.next).mp h
      exact Nat.lt_irrefl _ (hlt t' o' _ (List.mem_append_right _ hbo))
    have hnx : m'.next = m.next + 1 := by
      obtain ⟨z, hz0, -⟩ := hz.zero
      have he := Tpool.allocMaybe_empty hlk hown hr hz0 d
      rw [hg, if_pos rfl, hc] at he
      cases he; rfl
    refine Or.inl ⟨m.next, m', hc, hbl, rfl, hnx, F, alloc_frame hN hZ hA hpo hbl
      (fun t' po' _ h => Nat.lt_irrefl _ (hlt t' po' _ (List.mem_append_left _ h)))
      (fun vs hvs => by
        have := readMem_root_lt hA.fresh (P := ⟨.blk m.next, []⟩) rfl (by rw [hvs]; rfl); omega)
      (by rw [hF]; simpa using hr') (fun _ _ _ => rfl) (by rw [hF, hf]; rfl) ?_ hcl
      (fun f N hsf => by
        obtain ⟨z, hz0, hget⟩ := Tpool.allocMaybe_new_zeroVal hlk hz hown hr hg d hc
        have hstr := (hZ.strZ t f N hsf).2.2.2.2
        rw [hz0] at hstr
        obtain ⟨vs, hvs, hlen⟩ := hstr
        refine ⟨vs, ?_, hlen⟩
        simp [rdP, readMem, Store.readPath, Store.rootVal, Mem.toStore, Root.isRo, fldPath, rowP, hget, Value.getPath, hvs])
      (hpw.mono (fun _ h => h.elim))⟩
    have hpo_nd : (V.ownersOf s (V.poolOwn t)).Nodup := V.ownersOf_nodup hN.poolOrd hA.nodup (V.poolOwn t)
    have hpeL : ∀ t' o, ¬ V.OwnerK s (V.poolOwn t') o → s.live t' o = [] := fun t' o h => (hA.pempty t' o h).2
    have hown_eq : V.ownersOf (V.allocAt s t po m.next) (V.poolOwn t) = V.ownersOf s (V.poolOwn t) :=
      ownersOf_allocAt_eq hN.poolOrd hpo hpo_nd hbl hpeL (fun h => Nat.lt_irrefl t.val (hN.poolOrd t t h))
    have hp : (V.poolRows (V.allocAt s t po m.next) F).Perm (m.next :: V.poolRows s F) := by
      unfold VSch.poolRows
      have hmem : t ∈ List.finRange V.np := List.mem_finRange t
      refine (nodup_perm_flatMap (g := fun t' =>
          if t' = t then m.next :: (V.ownersOf s (V.poolOwn t')).flatMap (fun o => F t' o ++ s.live t' o)
          else (V.ownersOf s (V.poolOwn t')).flatMap (fun o => F t' o ++ s.live t' o))
        (fun t' => ?_) _).trans (flatMap_insert_perm (finRange_nodup V.np) hmem)
      by_cases e : t' = t
      · subst e
        dsimp only
        rw [if_pos rfl, hown_eq]
        have hpo_mem : po ∈ V.ownersOf s (V.poolOwn t') := (V.mem_ownersOf_iff' s _ _).mpr hpo
        refine (nodup_perm_flatMap (g := fun o =>
            if o = po then m.next :: (F t' o ++ s.live t' o) else F t' o ++ s.live t' o)
          (fun o => by
            by_cases eo : o = po
            · subst eo; simp only [VSch.allocAt, and_self, ↓reduceIte, hF, List.nil_append]; exact .refl _
            · simp only [VSch.allocAt, eo, and_false, ↓reduceIte]; exact .refl _) _).trans
          (flatMap_insert_perm hpo_nd hpo_mem)
      · dsimp only
        rw [if_neg e, poolRows_allocAt_inner_ne hN.poolOrd hpo hpo_nd hbl hA.pempty (fun _ _ _ => rfl) e]
    refine hp.nodup_iff.mpr (List.nodup_cons.mpr ⟨fun h => ?_, hA.nodup⟩)
    obtain ⟨t', -, h⟩ := List.mem_flatMap.mp h
    obtain ⟨o', -, h⟩ := List.mem_flatMap.mp h
    exact Nat.lt_irrefl _ (hlt t' o' _ h)
  | false =>
    obtain ⟨hc, hr'⟩ := Tpool.allocMaybe_refused hlk hz hown hr hg d
    exact Or.inr ⟨_, hc, ⟨F, abs_nowrite hA ⟨Nat.le_refl _, fun r _ _ => Tpool.readMem_refuseRow m _ r⟩ hr'.fresh⟩, rfl⟩

/-- **Taking a new row from the allocator (root-owned pool), on the database.** -/
theorem pool_alloc_new (hN : V.NamesOk) (hZ : V.ZeroOk) (hA : V.AbsF m s F) {t : Fin V.np}
    (hroot : V.poolOwn t = .root) (hf : s.free t (.glob V.g) = [])
    (hlk : lookupFun p ((V.pool t).fn "AllocMaybe") = .ok (Tpool.allocMaybeDef (V.pool t) V.structs))
    (hz : ZOk (V.pool t) V.structs p) (hown : OwnerAt (V.pool t) V.gP) (d : Nat) :
    (∃ b m', callAt p d m ((V.pool t).fn "AllocMaybe") (argsV (V.pool t) V.gP) = .ok (m', some (encR (some b))) ∧
      (∀ t', b ∉ V.allLive s t') ∧ b = m.next ∧ m'.next = m.next + 1 ∧ V.Abs m' (V.alloc s t b)) ∨
    ∃ m', callAt p d m ((V.pool t).fn "AllocMaybe") (argsV (V.pool t) V.gP) = .ok (m', some (encR none)) ∧
      V.Abs m' s ∧ m.al.grant m.ah ⟨.strct (V.pool t).elem, none⟩ = false :=
  pool_allocAt_new hN hZ hA (by simp [VSch.OwnerK, hroot]) hf hlk hz hown d

/-- **A row from an allocator that grants it (at owner `po`)**, the free list empty. -/
theorem pool_allocAt_grant (hN : V.NamesOk) (hZ : V.ZeroOk) (hA : V.AbsF m s F) {t : Fin V.np} {po : Obj}
    (hpo : V.OwnerK s (V.poolOwn t) po) (hf : s.free t po = [])
    (hlk : lookupFun p ((V.pool t).fn "AllocMaybe") = .ok (Tpool.allocMaybeDef (V.pool t) V.structs))
    (hz : ZOk (V.pool t) V.structs p) (hown : OwnerAt (V.pool t) po.path)
    (hg : m.al.grant m.ah ⟨.strct (V.pool t).elem, none⟩ = true) (d : Nat) :
    ∃ b m', callAt p d m ((V.pool t).fn "AllocMaybe") (argsV (V.pool t) po.path) = .ok (m', some (encR (some b))) ∧
      (∀ t', b ∉ V.allLive s t') ∧ b = m.next ∧ m'.next = m.next + 1 ∧ V.Abs m' (V.allocAt s t po b) := by
  rcases pool_allocAt_new hN hZ hA hpo hf hlk hz hown d with h | ⟨_, _, _, hg'⟩
  · exact h
  · rw [hg] at hg'; cases hg'

/-- **A row from an allocator that grants it (root-owned pool)**, the free list empty. -/
theorem pool_alloc_grant (hN : V.NamesOk) (hZ : V.ZeroOk) (hA : V.AbsF m s F) {t : Fin V.np}
    (hroot : V.poolOwn t = .root) (hf : s.free t (.glob V.g) = [])
    (hlk : lookupFun p ((V.pool t).fn "AllocMaybe") = .ok (Tpool.allocMaybeDef (V.pool t) V.structs))
    (hz : ZOk (V.pool t) V.structs p) (hown : OwnerAt (V.pool t) V.gP)
    (hg : m.al.grant m.ah ⟨.strct (V.pool t).elem, none⟩ = true) (d : Nat) :
    ∃ b m', callAt p d m ((V.pool t).fn "AllocMaybe") (argsV (V.pool t) V.gP) = .ok (m', some (encR (some b))) ∧
      (∀ t', b ∉ V.allLive s t') ∧ b = m.next ∧ m'.next = m.next + 1 ∧ V.Abs m' (V.alloc s t b) :=
  pool_allocAt_grant hN hZ hA (by simp [VSch.OwnerK, hroot]) hf hlk hz hown hg d

end alloc

/-- Leaf values compared (scalars, `NULL`, pointers). -/
def valEqB : Value → Value → Bool
  | .u8 a, .u8 b => a == b
  | .u32 a, .u32 b => a == b
  | .u64 a, .u64 b => a == b
  | .bool a, .bool b => a == b
  | .null, .null => true
  | .ptr a, .ptr b => a == b
  | _, _ => false

theorem valEqB_eq : ∀ {a b : Value}, valEqB a b = true → a = b
  | .u8 _, .u8 _, h | .u32 _, .u32 _, h | .u64 _, .u64 _, h | .bool _, .bool _, h | .ptr _, .ptr _, h => by
    simp [valEqB] at h; rw [h]
  | .null, .null, _ => rfl
  | .u8 _, .u32 _, h | .u8 _, .u64 _, h | .u8 _, .bool _, h | .u8 _, .null, h | .u8 _, .ptr _, h
  | .u8 _, .strct _, h | .u8 _, .arr _, h | .u32 _, .u8 _, h | .u32 _, .u64 _, h | .u32 _, .bool _, h
  | .u32 _, .null, h | .u32 _, .ptr _, h | .u32 _, .strct _, h | .u32 _, .arr _, h | .u64 _, .u8 _, h
  | .u64 _, .u32 _, h | .u64 _, .bool _, h | .u64 _, .null, h | .u64 _, .ptr _, h | .u64 _, .strct _, h
  | .u64 _, .arr _, h | .bool _, .u8 _, h | .bool _, .u32 _, h | .bool _, .u64 _, h | .bool _, .null, h
  | .bool _, .ptr _, h | .bool _, .strct _, h | .bool _, .arr _, h | .null, .u8 _, h | .null, .u32 _, h
  | .null, .u64 _, h | .null, .bool _, h | .null, .ptr _, h | .null, .strct _, h | .null, .arr _, h
  | .ptr _, .u8 _, h | .ptr _, .u32 _, h | .ptr _, .u64 _, h | .ptr _, .bool _, h | .ptr _, .null, h
  | .ptr _, .strct _, h | .ptr _, .arr _, h | .strct _, _, h | .arr _, _, h => by simp [valEqB] at h

namespace VSch

variable {p : Program} (V : VSch p)

/-- The zero check, decided. -/
def zeroOkB : Bool :=
  let ks := List.finRange V.ni
  let ts := List.finRange V.np
  let zx (t : Fin V.np) (st : List PathStep) (v : Value) : Bool := V.hasZ t st && valEqB (V.zeroAt t st) v
  ts.all (fun t => (V.rowVals t).all (fun f => V.hasZ t [.fld f])) &&
  ts.all (fun t => (V.inls t).all (fun an => (List.range an.2).all (fun i =>
    (V.inlVals t an.1).all (fun g => V.hasZ t [.fld an.1, .idx i, .fld g])))) &&
  ts.all (fun t => (V.subs t).all (fun p => (V.subVals t p).all (fun g => V.hasZ t ((p ++ [g]).map PathStep.fld)))) &&
  ks.all (fun k => (V.ix k).rz.all (fun x => zx (V.elem k) [.fld x.1] x.2)) &&
  ks.all (fun k => match V.keyF k with | some f => V.keyN k (V.zeroAt (V.elem k) [.fld f]) == 0 | none => true) &&
  ks.all (fun k => match V.own k with
    | .rows t => (V.ix k).oz.all (fun x => zx t [.fld x.1] x.2)
    | .inl t a n => (List.range n).all (fun i => (V.ix k).oz.all (fun x => zx t [.fld a, .idx i, .fld x.1] x.2))
    | .sub t f fs => (V.ix k).oz.all (fun x => zx t ((f :: fs ++ [x.1]).map PathStep.fld) x.2)
    | .root | .rootInl _ _ | .rootSub _ _ => true) &&
  ts.all (fun t' => match V.poolOwn t' with
    | .rows t => zx t [.fld (freeF (V.pool t'))] .null
    | .inl t a n => (List.range n).all (fun i => zx t [.fld a, .idx i, .fld (freeF (V.pool t'))] .null)
    | .sub t f fs => zx t ((f :: fs ++ [freeF (V.pool t')]).map PathStep.fld) .null
    | .root | .rootInl _ _ | .rootSub _ _ => true) &&
  ts.all (fun t => ts.all (fun t' => t == t' || freeF (V.pool t) != freeF (V.pool t') ||
    V.ownApartK (V.poolOwn t) (V.poolOwn t'))) &&
  ts.all (fun t => (V.pool t).glob == if V.poolOwn t == .root then some V.g else none) &&
  V.tarys.all (fun cw => match cw.2 with
    | .rows t => (Empty.taryZ cw.1).all (fun x => zx t [.fld x.1] x.2.val)
    | .inl t a n => (List.range n).all (fun i => (Empty.taryZ cw.1).all (fun x => zx t [.fld a, .idx i, .fld x.1] x.2.val))
    | .sub t f fs => (Empty.taryZ cw.1).all (fun x => zx t ((f :: fs ++ [x.1]).map PathStep.fld) x.2.val)
    | .root | .rootInl _ _ | .rootSub _ _ => true) &&
  ks.all (fun k => (V.ix k).rzArr.all (fun x => (V.strFlds (V.elem k)).contains x)) &&
  ts.all (fun t => (V.strFlds t).all (fun fn =>
    (List.range (fn.2 + 1)).all (fun i => zx t [.fld fn.1, .idx i] (.u8 0)) &&
    zx t [.fld (Smallstr.cntF fn.1)] (.u8 0) &&
    (Zw V.structs (V.pool t).elem).all (fun w => w.1 != [.fld fn.1]) &&
    match zeroOfTy (zeroTable p.structs) (.strct (V.pool t).elem) with
    | some z =>
      match z.getStep (.fld fn.1) with
      | some (.arr vs) => vs.length == fn.2 + 1
      | _ => false
    | none => false))

theorem zeroOk_of (h : V.zeroOkB = true) : V.ZeroOk := by
  simp only [zeroOkB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_const, List.mem_range,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h2s⟩, h3⟩, h4⟩, h5⟩, hpz⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  refine
    { row := h1
      inl := fun t a n hn i hi g hg => h2 t (a, n) hn i hi g hg
      sub := fun t p hp g hg => h2s t p hp g hg
      rz := fun k x hx => ⟨(h3 k x hx).1, valEqB_eq (h3 k x hx).2⟩
      key := fun k f hk => by have := h4 k; rw [hk] at this; simpa using this
      ozR := fun k t hk x hx => by
        have := h5 k; rw [hk] at this; simp only [List.all_eq_true, Bool.and_eq_true] at this
        exact ⟨(this x hx).1, valEqB_eq (this x hx).2⟩
      ozI := fun k t a n hk i hi x hx => by
        have := h5 k; rw [hk] at this
        simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true] at this
        exact ⟨(this i hi x hx).1, valEqB_eq (this i hi x hx).2⟩
      ozS := fun k t f fs hk x hx => by
        have := h5 k; rw [hk] at this; simp only [List.all_eq_true, Bool.and_eq_true] at this
        exact ⟨(this x hx).1, valEqB_eq (this x hx).2⟩
      pzR := fun t' t ht => by
        have := hpz t'; rw [ht] at this; simp only [Bool.and_eq_true] at this
        exact ⟨this.1, valEqB_eq this.2⟩
      pzI := fun t' t a n ht i hi => by
        have := hpz t'; rw [ht] at this
        simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true] at this
        exact ⟨(this i hi).1, valEqB_eq (this i hi).2⟩
      pzS := fun t' t f fs ht => by
        have := hpz t'; rw [ht] at this; simp only [Bool.and_eq_true] at this
        exact ⟨this.1, valEqB_eq this.2⟩
      free := fun t t' hne hef => ((h6 t t').resolve_left (fun h => h.elim hne (· hef)))
      poolGlob := fun t => by
        have := h7 t
        cases hpo : V.poolOwn t <;> simp_all
      tzR := fun c t hc x hx => by
        have := h8 _ hc; simp only [List.all_eq_true, Bool.and_eq_true] at this
        exact ⟨(this x hx).1, valEqB_eq (this x hx).2⟩
      tzI := fun c t a n hc i hi x hx => by
        have := h8 _ hc; simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true] at this
        exact ⟨(this i hi x hx).1, valEqB_eq (this i hi x hx).2⟩
      tzS := fun c t f fs hc x hx => by
        have := h8 _ hc; simp only [List.all_eq_true, Bool.and_eq_true] at this
        exact ⟨(this x hx).1, valEqB_eq (this x hx).2⟩
      rzArr := h9
      strZ := fun t f N hsf => by
        have ht := h10 t (f, N) hsf
        obtain ⟨⟨⟨helem, hcnt⟩, hne⟩, hzero⟩ := ht
        refine ⟨fun i hi => ⟨(helem i hi).1, valEqB_eq (helem i hi).2⟩,
          hcnt.1, valEqB_eq hcnt.2, hne, ?_⟩
        cases hz : zeroOfTy (zeroTable p.structs) (.strct (V.pool t).elem) with
        | none => rw [hz] at hzero; cases hzero
        | some z =>
          rw [hz] at hzero
          dsimp only at hzero ⊢
          cases hg : z.getStep (.fld f) with
          | none => rw [hg] at hzero; cases hzero
          | some v =>
            rw [hg] at hzero
            cases v with
            | arr vs => exact ⟨vs, rfl, by simpa using hzero⟩
            | u8 _ | u32 _ | u64 _ | bool _ | null | ptr _ | strct _ | span _ _ _ => cases hzero }

end VSch

theorem rdP_glob (m : Mem) (g f : Ident) : rdP m ⟨.glob g, []⟩ f = rdG m g f := by
  simp only [rdP, rdG, readMem, Store.readPath, Store.rootVal, Mem.toStore, fldPath, List.nil_append]
  cases Env.get? m.glb g with
  | none => rfl
  | some v =>
    simp only [Option.bind, getF, Value.getPath]
    cases v.getStep (.fld f) <;> rfl

section rules

variable {q : Program} {T : Nat → Prop}
variable {p : Program} {V : VSch p} {s : State V.np V.ni} {loc : Env} {Q : State V.np V.ni → Env → Outcome → Prop}
  {as : List Stmt}

/-- **Is the root pool empty?** The test the client makes before taking a row. -/
theorem veval_poolEmpty (t : Fin V.np) (hroot : V.poolOwn t = .root) (ty : Ty) :
    V.VEval s loc (.bin .eq (.rd (.fld (.glob V.g) (freeF (V.pool t)))) (.null ty)) (.bool (s.free t (.glob V.g)).isEmpty) := by
  intro m ⟨F, hA⟩
  have hh := (hA.pool t (.glob V.g) (by simp [VSch.OwnerK, hroot])).head
  rw [Obj.path_glob, rdP_glob] at hh
  rw [ev_bin_ok (by decide) (by decide) (ev_glob hh) rfl]
  have hn := hA.freeN t (.glob V.g)
  cases e : F t (.glob V.g) with
  | nil => rw [e] at hn; simp [Tpool.encR, ← hn]
  | cons b rest => rw [e] at hn; simp [Tpool.encR, ← hn]

/-- **Taking a row (root-owned pool)**: `x = <pool>_Alloc()`. The block goes on with some new
row `b`, live now, with its zeros; or (no free row, the allocator refuses)
the call traps (`trapNoMem`). -/
theorem vex_alloc (hN : V.NamesOk) (hZ : V.ZeroOk) (hE : ExtOf p q) {d : Nat} {t : Fin V.np} {x : Ident}
    (hroot : V.poolOwn t = .root) (hx : (loc.get? x).isSome)
    (hlkM : lookupFun p ((V.pool t).fn "AllocMaybe") = .ok (Tpool.allocMaybeDef (V.pool t) V.structs))
    (hlkA : lookupFun p ((V.pool t).fn "Alloc") = .ok (Tpool.allocDef (V.pool t)))
    (hz : ZOk (V.pool t) V.structs p) (hT : T trapNoMem)
    (hk : ∀ b, (∀ t', b ∉ V.allLive s t') →
      V.VEx q (cl q (d + 2)) as (V.alloc s t b) (loc.set x (Tpool.encR (some b))) Q T) :
    V.VEx q (cl q (d + 2)) (.call (some x) ((V.pool t).fn "Alloc") [] :: as) s loc Q T := by
  intro m ⟨F, hA⟩
  have hown : OwnerAt (V.pool t) V.gP := by unfold OwnerAt; rw [hZ.root hroot]; rfl
  have hargs : (argsV (V.pool t) V.gP) = [] := by unfold argsV; rw [hZ.root hroot]
  obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hx
  have hg := (hA.pool t (.glob V.g) (by simp [VSch.OwnerK, hroot])).glob hown
  have got : ∀ b m', callAt p d m ((V.pool t).fn "AllocMaybe") (argsV (V.pool t) V.gP) =
      .ok (m', some (Tpool.encR (some b))) → (∀ t', b ∉ V.allLive s t') → V.Abs m' (V.alloc s t b) →
      ExK q (cl q (d + 2)) (.call (some x) ((V.pool t).fn "Alloc") [] :: as) (m.toStore loc) (V.Post m Q) T := by
    intro b m' hc hbl hA'
    have hcA := Tpool.alloc_ok hlkA hown hg hc
    rw [hargs] at hcA
    exact vex_step (x_call_some hv0 rfl (callAt_extOf hE hcA)) (callAt_io V.hf hcA) hA' (hk b hbl)
  by_cases hf : s.free t (.glob V.g) ≠ []
  · obtain ⟨b, rest, he⟩ := List.exists_cons_of_ne_nil (by simpa using hf)
    obtain ⟨m', hc, hbl, -, hA'⟩ := pool_alloc hN hZ hA hroot he hlkM hz hown d
    exact got b m' hc hbl hA'
  · rcases pool_alloc_new hN hZ hA hroot (by simpa using hf) hlkM hz hown d with ⟨b, m', hc, hbl, -, -, hA'⟩ | ⟨m', hc, -, -⟩
    · exact got b m' hc hbl hA'
    · have hcA := Tpool.alloc_trap (hE.2 _ _ hlkA) hown hg (callAt_extOf hE hc)
      rw [hargs] at hcA
      exact exk_head hT (x_call_trap rfl hcA)

/-- **Taking the free list's head (root-owned pool)**: `x = <pool>_Alloc()` on a pool whose free
list starts with `b`; the block goes on with `b`, live now, with its zeros. -/
theorem vex_alloc_head (hN : V.NamesOk) (hZ : V.ZeroOk) (hE : ExtOf p q) {d : Nat} {t : Fin V.np} {x : Ident}
    (hroot : V.poolOwn t = .root) (hx : (loc.get? x).isSome) {b : Nat} {rest : List Nat}
    (hfree : s.free t (.glob V.g) = b :: rest)
    (hlkM : lookupFun p ((V.pool t).fn "AllocMaybe") = .ok (Tpool.allocMaybeDef (V.pool t) V.structs))
    (hlkA : lookupFun p ((V.pool t).fn "Alloc") = .ok (Tpool.allocDef (V.pool t)))
    (hz : ZOk (V.pool t) V.structs p)
    (hk : (∀ t', b ∉ V.allLive s t') →
      V.VEx q (cl q (d + 2)) as (V.alloc s t b) (loc.set x (Tpool.encR (some b))) Q T) :
    V.VEx q (cl q (d + 2)) (.call (some x) ((V.pool t).fn "Alloc") [] :: as) s loc Q T := by
  intro m ⟨F, hA⟩
  have hown : OwnerAt (V.pool t) V.gP := by unfold OwnerAt; rw [hZ.root hroot]; rfl
  have hargs : (argsV (V.pool t) V.gP) = [] := by unfold argsV; rw [hZ.root hroot]
  obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨m', hc, hbl, -, hA'⟩ := pool_alloc hN hZ hA hroot hfree hlkM hz hown d
  have hcA := Tpool.alloc_ok hlkA hown ((hA.pool t (.glob V.g) (by simp [VSch.OwnerK, hroot])).glob hown) hc
  rw [hargs] at hcA
  exact vex_step (x_call_some hv0 rfl (callAt_extOf hE hcA)) (callAt_io V.hf hcA) hA' (hk hbl)

end rules

end Amcc.View
