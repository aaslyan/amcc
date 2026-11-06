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
  rz : ∀ k, ∀ x ∈ (V.ix k).rz, V.hasZ (V.elem k) [.fld x.1] = true ∧ V.zeroAt (V.elem k) [.fld x.1] = x.2
  key : ∀ k f, V.keyF k = some f → V.keyN k (V.zeroAt (V.elem k) [.fld f]) = 0
  ozR : ∀ k t, V.own k = .rows t → ∀ x ∈ (V.ix k).oz, V.hasZ t [.fld x.1] = true ∧ V.zeroAt t [.fld x.1] = x.2
  ozI : ∀ k t a n, V.own k = .inl t a n → ∀ i < n, ∀ x ∈ (V.ix k).oz,
    V.hasZ t [.fld a, .idx i, .fld x.1] = true ∧ V.zeroAt t [.fld a, .idx i, .fld x.1] = x.2
  free : ∀ t t', t ≠ t' → freeF (V.pool t) ≠ freeF (V.pool t')
  root : ∀ t, (V.pool t).glob = some V.g
  tzR : ∀ c t, (c, Own.rows t) ∈ V.tarys → ∀ x ∈ Empty.taryZ c,
    V.hasZ t [.fld x.1] = true ∧ V.zeroAt t [.fld x.1] = x.2.val
  tzI : ∀ c t a n, (c, Own.inl t a n) ∈ V.tarys → ∀ i < n, ∀ x ∈ Empty.taryZ c,
    V.hasZ t [.fld a, .idx i, .fld x.1] = true ∧ V.zeroAt t [.fld a, .idx i, .fld x.1] = x.2.val

/-- The database after pool `t` hands out row `b`. -/
def alloc (s : State V.np V.ni) (t : Fin V.np) (b : Nat) : State V.np V.ni where
  live t' := if t' = t then b :: s.live t else s.live t'
  free t' := if t' = t then (s.free t).tail else s.free t'
  val y f := match y with
    | .row b' => if b' = b then V.zeroAt t [.fld f] else s.val y f
    | .inl (.blk b') a i => if b' = b then V.zeroAt t [.fld a, .idx i, .fld f] else s.val y f
    | _ => s.val y f
  ix := s.ix
  cap k o := match o with
    | .row b' => if b' = b then (V.ix k).roomZ else s.cap k o
    | .inl (.blk b') _ _ => if b' = b then (V.ix k).roomZ else s.cap k o
    | _ => s.cap k o
  ary c o := match o with
    | .row b' => if b' = b then [] else s.ary c o
    | .inl (.blk b') _ _ => if b' = b then [] else s.ary c o
    | _ => s.ary c o
  ablk c o := match o with
    | .row b' => if b' = b then none else s.ablk c o
    | .inl (.blk b') _ _ => if b' = b then none else s.ablk c o
    | _ => s.ablk c o
  amax c o := match o with
    | .row b' => if b' = b then 0 else s.amax c o
    | .inl (.blk b') _ _ => if b' = b then 0 else s.amax c o
    | _ => s.amax c o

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

variable {p : Program} {V : VSch p} {m : Mem} {s : State V.np V.ni} {F : Fin V.np → List Nat}

/-- The objects of row `b`: the row and its inline elements. -/
def OfRow (b : Nat) : Obj → Prop
  | .row b' => b' = b
  | .inl (.blk b') _ _ => b' = b
  | _ => False

theorem ofRow_root {b : Nat} {y : Obj} (h : ¬ OfRow b y) (hy : ∀ b', y.path.root = .blk b' → OfRow b' y) :
    y.path.root ≠ .blk b := fun e => h (hy b e)

theorem root_ofRow : ∀ (y : Obj) (b : Nat), y.path.root = .blk b → (∃ i, y = .elem b i) ∨ OfRow b y
  | .row _, _, e => Or.inr (by simpa [Obj.path] using e)
  | .glob _, _, e => by simp [Obj.path] at e
  | .inl (.blk _) _ _, _, e => Or.inr (by simpa [Obj.path] using e)
  | .inl (.glob _) _ _, _, e => by simp [Obj.path] at e
  | .inl (.ro _) _ _, _, e => by simp [Obj.path] at e
  | .elem b' i, _, e => Or.inl ⟨i, by simp [Obj.path] at e; rw [e]⟩

theorem val_alloc_other {t : Fin V.np} {b : Nat} {y : Obj} (h : ¬ OfRow b y) (f : Ident) :
    (V.alloc s t b).val y f = s.val y f := by
  match y, h with
  | .row b', h => simp only [VSch.alloc, OfRow] at h ⊢; simp [h]
  | .inl (.blk b') a i, h => simp only [VSch.alloc, OfRow] at h ⊢; simp [h]
  | .inl (.glob _) _ _, _ => rfl
  | .inl (.ro _) _ _, _ => rfl
  | .glob _, _ => rfl
  | .elem _ _, _ => rfl

theorem cap_alloc_other {t : Fin V.np} {b : Nat} {o : Obj} (h : ¬ OfRow b o) (k : Fin V.ni) :
    (V.alloc s t b).cap k o = s.cap k o := by
  match o, h with
  | .row b', h => simp only [VSch.alloc, OfRow] at h ⊢; simp [h]
  | .inl (.blk b') a i, h => simp only [VSch.alloc, OfRow] at h ⊢; simp [h]
  | .inl (.glob _) _ _, _ => rfl
  | .inl (.ro _) _ _, _ => rfl
  | .glob _, _ => rfl
  | .elem _ _, _ => rfl

theorem cap_alloc_new {t : Fin V.np} {b : Nat} {o : Obj} (h : OfRow b o) (k : Fin V.ni) :
    (V.alloc s t b).cap k o = (V.ix k).roomZ := by
  match o, h with
  | .row b', h => simp only [OfRow] at h; subst h; simp [VSch.alloc]
  | .inl (.blk b') a i, h => simp only [OfRow] at h; subst h; simp [VSch.alloc]

theorem ary_alloc_other {t : Fin V.np} {b : Nat} {o : Obj} (h : ¬ OfRow b o) (c : FieldCtx) :
    (V.alloc s t b).ary c o = s.ary c o ∧ (V.alloc s t b).ablk c o = s.ablk c o ∧
      (V.alloc s t b).amax c o = s.amax c o := by
  match o, h with
  | .row b', h => simp only [VSch.alloc, OfRow] at h ⊢; simp [h]
  | .inl (.blk b') a i, h => simp only [VSch.alloc, OfRow] at h ⊢; simp [h]
  | .inl (.glob _) _ _, _ => exact ⟨rfl, rfl, rfl⟩
  | .inl (.ro _) _ _, _ => exact ⟨rfl, rfl, rfl⟩
  | .glob _, _ => exact ⟨rfl, rfl, rfl⟩
  | .elem _ _, _ => exact ⟨rfl, rfl, rfl⟩

theorem ary_alloc_new {t : Fin V.np} {b : Nat} {o : Obj} (h : OfRow b o) (c : FieldCtx) :
    (V.alloc s t b).ary c o = [] ∧ (V.alloc s t b).ablk c o = none ∧ (V.alloc s t b).amax c o = 0 := by
  match o, h with
  | .row b', h => simp only [OfRow] at h; subst h; simp [VSch.alloc]
  | .inl (.blk b') a i, h => simp only [OfRow] at h; subst h; simp [VSch.alloc]

theorem key_alloc {t : Fin V.np} {b : Nat} (k : Fin V.ni) {q : Path} (hq : q ≠ rowP b) :
    V.key (V.alloc s t b) k q = V.key s k q := by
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

/-- **A row that was not live becomes a cleared live row of pool `t`**: the frame of
both ways `AllocMaybe` takes a row (off the free list, or new from the allocator). -/
theorem alloc_frame (hN : V.NamesOk) (hZ : V.ZeroOk) (hA : V.AbsF m s F) {t : Fin V.np} {b : Nat} {m' : Mem}
    {F' : Fin V.np → List Nat} (hbl : ∀ t', b ∉ s.live t') (hbo : ∀ t', t' ≠ t → b ∉ F t')
    (hbarr : ∀ vs, readMem m ⟨.blk b, []⟩ = some (.arr vs) → False)
    (hr' : PoolRep (V.pool t) V.structs m' V.gP (F' t) (b :: s.live t)) (hF' : ∀ t', t' ≠ t → F' t' = F t')
    (hfr : F' t = (s.free t).tail)
    (hnd : ((List.finRange V.np).flatMap fun t' => F' t' ++ (V.alloc s t b).live t').Nodup)
    (hcl : Cleared (V.pool t) V.structs m' b)
    (hpw : PWrites (fun r => r = fldPath V.gP (freeF (V.pool t)) ∨
      ∃ w ∈ Zw V.structs (V.pool t).elem, r = pathApp (rowP b) w.1) m m') :
    V.AbsF m' (V.alloc s t b) F' := by
  have hf' : m'.Fresh := hr'.fresh
  -- reads away from the row and the pool's head keep their values
  have away : ∀ r, r.root ≠ .blk b → r.overlaps (fldPath V.gP (freeF (V.pool t))) = false →
      (readMem m r).isSome → readMem m' r = readMem m r := fun r h1 h2 h3 =>
    hpw.2 r (fun w hw => by
      rcases hw with rfl | ⟨z, -, rfl⟩
      · rw [overlaps_symm]; exact h2
      · exact overlaps_of_root_ne (by simpa [pathApp, rowP] using h1.symm)) h3
  have awayF : ∀ (y : Obj) (g : Ident), ¬ OfRow b y → (∀ i, y ≠ .elem b i) →
      (y = .glob V.g → g ≠ freeF (V.pool t)) → (∀ a i, y ≠ .inl (.glob V.g) a i) →
      (readMem m (fldPath y.path g)).isSome → rdP m' y.path g = rdP m y.path g := by
    intro y g h1 h2 h3 h4 h5
    refine away _ ?_ ?_ h5
    · intro e
      rcases root_ofRow y b (by simpa [fldPath] using e) with ⟨i, rfl⟩ | h
      · exact h2 i rfl
      · exact h1 h
    · cases y with
      | glob g' =>
        by_cases e : g' = V.g
        · subst e; exact fldPath_ne_disjoint (h3 rfl)
        · exact overlaps_of_root_ne (by simp [Obj.path, fldPath, VSch.gP, e])
      | row a => exact overlaps_of_root_ne (by simp [Obj.path, fldPath, VSch.gP])
      | elem a i => exact overlaps_of_root_ne (by simp [Obj.path, fldPath, VSch.gP])
      | inl r a i =>
        cases r with
        | blk a' => exact overlaps_of_root_ne (by simp [Obj.path, fldPath, VSch.gP])
        | ro _ => exact overlaps_of_root_ne (by simp [Obj.path, fldPath, VSch.gP])
        | glob g' =>
          by_cases e : g' = V.g
          · subst e; exact absurd rfl (h4 a i)
          · exact overlaps_of_root_ne (by simp [Obj.path, fldPath, VSch.gP, e])
  -- the old owners and live objects are not the new row's
  have own_not : ∀ k o, V.Owner s k o → ¬ OfRow b o ∧ (∀ i, o ≠ .elem b i) ∧ (∀ a i, o ≠ .inl (.glob V.g) a i) := by
    intro k o ho
    refine ⟨fun h => ?_, fun i e => ?_, V.owner_not_inl_glob ho⟩
    · rcases V.owner_root ho with e | ⟨t', b', hb', e⟩
      · match o, h with
        | .row _, h => simp [Obj.path] at e
        | .inl (.blk _) _ _, h => simp [Obj.path] at e
      · match o, h with
        | .row b'', h => simp [OfRow] at h; subst h; simp [Obj.path] at e; subst e; exact hbl _ hb'
        | .inl (.blk b'') _ _, h => simp [OfRow] at h; subst h; simp [Obj.path] at e; subst e; exact hbl _ hb'
    · subst e
      rcases V.owner_root ho with e | ⟨t', b', hb', e⟩ <;> simp [Obj.path] at e
      · unfold VSch.Owner at ho
        cases hk : V.own k <;> rw [hk] at ho
        · cases ho
        · obtain ⟨_, _, e⟩ := ho; cases e
        · obtain ⟨_, _, _, _, e⟩ := ho; cases e
  have hlive' : ∀ t' x, x ∈ (V.alloc s t b).live t' ↔ (t' = t ∧ x = b) ∨ x ∈ s.live t' := by
    intro t' x
    simp only [VSch.alloc]
    by_cases e : t' = t
    · subst e; simp [or_comm]
    · simp [e]
  have hbt : ∀ t', b ∈ (V.alloc s t b).live t' → t' = t := fun t' h =>
    ((hlive' t' b).mp h).elim (·.1) (fun h => absurd h (hbl t'))
  have ownerK_alloc : ∀ w o, V.OwnerK (V.alloc s t b) w o → V.OwnerK s w o ∨ OfRow b o := by
    intro w o ho
    unfold VSch.OwnerK at ho ⊢
    cases w with
    | root => exact Or.inl ho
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
  have ownerK_not : ∀ w o, V.OwnerK s w o → ¬ OfRow b o := by
    intro w o ho h
    unfold VSch.OwnerK at ho
    cases w with
    | root => subst ho; exact h
    | rows t' => obtain ⟨b', hb', rfl⟩ := ho; simp [OfRow] at h; subst h; exact hbl _ hb'
    | inl t' f n => obtain ⟨b', hb', i, -, rfl⟩ := ho; simp [OfRow] at h; subst h; exact hbl _ hb'
  have owner_alloc : ∀ k o, V.Owner (V.alloc s t b) k o → V.Owner s k o ∨ OfRow b o := by
    intro k o ho
    unfold VSch.Owner at ho ⊢
    cases hk : V.own k <;> rw [hk] at ho
    · exact Or.inl ho
    · obtain ⟨b', hb', rfl⟩ := ho
      rcases (hlive' _ b').mp hb' with ⟨-, rfl⟩ | h
      · exact Or.inr rfl
      · exact Or.inl ⟨b', h, rfl⟩
    · obtain ⟨b', hb', i, hi, rfl⟩ := ho
      rcases (hlive' _ b').mp hb' with ⟨-, rfl⟩ | h
      · exact Or.inr rfl
      · exact Or.inl ⟨b', h, i, hi, rfl⟩
  have owner_old : ∀ k o, V.Owner s k o → V.Owner (V.alloc s t b) k o := by
    intro k o ho
    unfold VSch.Owner at ho ⊢
    cases hk : V.own k <;> rw [hk] at ho
    · exact ho
    · obtain ⟨b', hb', rfl⟩ := ho; exact ⟨b', (hlive' _ b').mpr (Or.inr hb'), rfl⟩
    · obtain ⟨b', hb', i, hi, rfl⟩ := ho; exact ⟨b', (hlive' _ b').mpr (Or.inr hb'), i, hi, rfl⟩
  -- the zeros the new row holds
  have zero_row : ∀ f, V.hasZ t [.fld f] = true → rdP m' (rowP b) f = some (V.zeroAt t [.fld f]) :=
    fun f h => V.cleared_at hcl h
  have zero_inl : ∀ a i f, V.hasZ t [.fld a, .idx i, .fld f] = true →
      rdP m' (Obj.inl (.blk b) a i).path f = some (V.zeroAt t [.fld a, .idx i, .fld f]) :=
    fun a i f h => V.cleared_at hcl h
  -- a new owner's zeros
  have new_zero : ∀ k o, V.Owner (V.alloc s t b) k o → OfRow b o →
      ∀ x ∈ (V.ix k).oz, rdP m' o.path x.1 = some x.2 := by
    intro k o ho hob x hx
    unfold VSch.Owner at ho
    cases hk : V.own k <;> rw [hk] at ho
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
  have ofRow_notOwner : ∀ k o, OfRow b o → ¬ V.Owner s k o := fun k o hob ho => (own_not k o ho).1 hob
  -- old owners' blocks and names
  have aux_away : ∀ k o w, V.Owner s k o → (V.ix k).aux m o.path w →
      (readMem m w).isSome ∧ readMem m' w = readMem m w := by
    intro k o w ho hw
    obtain ⟨b', vs, rfl, hvs, hp⟩ := (V.spec s k).auxPtr (hA.rep k o ho) _ (by rw [(V.ix k).aux_eq]; exact hw)
    have hbb : b' ≠ b := fun e => by subst e; exact hbarr vs hvs
    refine ⟨by rw [hvs]; rfl, away _ (by simpa using hbb) (overlaps_of_root_ne (by simp [fldPath, VSch.gP])) (by rw [hvs]; rfl)⟩
  have own_names : ∀ k o g, V.Owner s k o → g ∈ (V.ix k).on → (o = .glob V.g → g ≠ freeF (V.pool t)) :=
    fun k o g _ hg _ e => hN.free k t (e ▸ hg)
  have rep_old : ∀ k o, V.Owner s k o → (V.spec s k).Rep m' o.path (V.viewOf s k o) := by
    intro k o ho
    have h0 := hA.rep k o ho
    obtain ⟨n1, n2, n3⟩ := own_not k o ho
    refine (V.spec s k).repReads h0 (fun r hr => ?_)
    rcases hr with ⟨x, g, rfl, hg, rfl⟩ | ⟨x, g, hx, hg, rfl⟩ | hx
    · exact awayF o g n1 n2 (own_names k o g ho (by rw [← (V.ix k).on_eq (V.key s k)]; exact hg)) n3
        ((V.spec s k).repReadable h0 _ (Or.inl ⟨o.path, g, rfl, hg, rfl⟩))
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (((V.ix k).rows_tv _ _ _).mp hx)
      have hab : a ≠ b := fun e => hbl _ (e ▸ hA.live k o a ha)
      exact awayF (.row a) g (by simpa [OfRow] using hab) (fun i e => by cases e) (fun e => by cases e)
        (fun _ _ e => by cases e) ((V.spec s k).repReadable h0 _ (Or.inr ⟨rowP a, g, hx, hg, rfl⟩))
    · exact (aux_away k o r ho (by rw [← (V.ix k).aux_eq (V.key s k)]; exact hx)).2
  have aux_old : ∀ k o, V.Owner s k o → ∀ w, (V.ix k).aux m' o.path w ↔ (V.ix k).aux m o.path w := by
    intro k o ho w
    obtain ⟨n1, n2, n3⟩ := own_not k o ho
    have h0 := hA.rep k o ho
    have := (V.spec s k).auxReads (m := m) (m' := m') (o := o.path) (fun r ⟨x, g, hx, hg, e⟩ => by
      subst hx; subst e
      exact awayF o g n1 n2 (own_names k o g ho (by rw [← (V.ix k).on_eq (V.key s k)]; exact hg)) n3
        ((V.spec s k).repReadable h0 _ (Or.inl ⟨o.path, g, rfl, hg, rfl⟩))) w
    rw [(V.ix k).aux_eq] at this
    exact this
  refine
    { fresh := hf'
      pool := fun t' => ?_
      freeN := fun t' => ?_
      clear := fun t' ht' b' hb' => ?_
      nodup := ?_
      val := fun y f hy => ?_
      rep := fun k o ho => ?_
      empty := fun k o hno => ?_
      live := fun k o b' hb' => (hlive' _ b').mpr (Or.inr (hA.live k o b' hb'))
      uniq := hA.uniq
      ready := fun k b' hb' hno => ?_
      room := fun k o ho => ?_
      ary := fun c w hcw o ho => ?_
      apos := fun c w hcw o bb ho hb => ?_
      aapart := fun c w c' w' o o' bb hcw hcw' ho ho' hne hb1 hb2 => ?_
      apart := fun k o k' o' ho ho' hne w a1 a2 => ?_ }
  · -- the pools
    by_cases e : t' = t
    · subst e; simpa [VSch.alloc] using hr'
    · simp only [VSch.alloc, e, if_false]
      rw [hF' t' e]
      refine pool_keepW (hA.pool t') hpw hf' (fun w hw => ?_) (fun w hw b' hb' => ?_)
      · rcases hw with rfl | ⟨z, -, rfl⟩
        · exact fldPath_ne_disjoint (hZ.free t t' (fun e' => e e'.symm))
        · exact overlaps_of_root_ne (by simp [pathApp, rowP, fldPath, VSch.gP])
      · rcases hw with rfl | ⟨z, -, rfl⟩
        · simp [fldPath, VSch.gP]
        · intro e'
          have hbb : b = b' := by simpa [pathApp, rowP] using e'
          subst hbb
          exact hbo t' e hb'
  · -- the free counts
    by_cases e : t' = t
    · subst e; simp [VSch.alloc, hfr]
    · simp [VSch.alloc, e, hA.freeN t', hF' t' e]
  · -- every live row can be cleared
    intro zz hzz
    by_cases e : b' = b
    · subst e; obtain rfl := hbt _ hb'; rw [hcl zz hzz]; rfl
    · have hb0 : b' ∈ s.live t' := ((hlive' _ _).mp hb').resolve_left (fun ⟨_, e'⟩ => e e')
      have hr0 := hA.clear t' ht' b' hb0 zz hzz
      rw [away _ (by simpa [pathApp, rowP] using e) (overlaps_of_root_ne (by simp [pathApp, rowP, fldPath, VSch.gP])) hr0]
      exact hr0
  · -- no row twice
    exact hnd
  · -- the values
    by_cases hob : OfRow b y
    · match y, hob, hy with
      | .row _, rfl, ⟨t'', hb'', hf''⟩ =>
        obtain rfl := hbt _ hb''
        simp only [VSch.alloc, if_pos rfl]
        exact zero_row f (hZ.row _ f hf'')
      | .inl (.blk _) a i, rfl, ⟨t'', hb'', n, hn, hi, hf''⟩ =>
        obtain rfl := hbt _ hb''
        simp only [VSch.alloc, if_pos rfl]
        exact zero_inl a i f (hZ.inl _ a n hn i hi f hf'')
    · have hy0 : V.ValAt s y f := by
        match y, hob, hy with
        | .glob _, _, hy => exact hy
        | .row b', hob, ⟨t'', hb'', hf''⟩ =>
          exact ⟨t'', ((hlive' _ _).mp hb'').resolve_left (fun ⟨_, e⟩ => hob e), hf''⟩
        | .inl (.blk b') a i, hob, ⟨t'', hb'', n, hn, hi, hf''⟩ =>
          exact ⟨t'', ((hlive' _ _).mp hb'').resolve_left (fun ⟨_, e⟩ => hob e), n, hn, hi, hf''⟩
      rw [val_alloc_other hob]
      have hv := hA.val y f hy0
      rw [← hv]
      refine awayF y f hob (fun i e => by subst e; exact hy0.elim) (fun e => by
          subst e; exact fun e' => hN.freeV t (e' ▸ hy0.2)) (fun a i e => by subst e; exact hy0.elim)
        (by simp only [rdP] at hv; rw [hv]; rfl)
  · -- the representations
    rcases owner_alloc k o ho with ho0 | hob
    · have h1 := rep_old k o ho0
      have hmem : ∀ a ∈ (s.ix k o).map rowP, V.key s k a = V.key (V.alloc s t b) k a := by
        intro a ha
        obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
        refine (key_alloc k (fun e => hbl (V.elem k) ?_)).symm
        have : a' = b := by simpa [rowP] using e
        exact this ▸ hA.live k o a' ha'
      exact (V.ix k).rep_key _ _ _ _ _ hmem h1
    · have he : (V.alloc s t b).ix k o = [] := hA.empty k o (ofRow_notOwner k o hob)
      show ((V.ix k).S _).Rep m' o.path ((V.ix k).tv _ (((V.alloc s t b).ix k o).map rowP))
      rw [he]
      exact (V.ix k).repZero _ m' o.path (new_zero k o ho hob)
  · -- empty at a non-owner
    exact hA.empty k o (fun h => hno (owner_old k o h))
  · -- readiness
    by_cases e : b' = b
    · subst e
      obtain rfl := hbt _ hb'
      refine (V.ix k).readyZero _ m' (rowP b') (fun x hx => ?_) ?_
      · obtain ⟨h1, h2⟩ := hZ.rz k x hx
        have := zero_row _ h1; rw [h2] at this; exact this
      · unfold VSch.key
        cases hk : V.keyF k with
        | none => rfl
        | some f =>
          simp only [Obj.ofPath_rowP, VSch.alloc, if_pos rfl]
          exact hZ.key k f hk
    · have hb0 : b' ∈ s.live (V.elem k) := ((hlive' _ _).mp hb').resolve_left (fun ⟨_, e'⟩ => e e')
      have h0 := hA.ready k b' hb0 hno
      have h1 : (V.ix k).RReady (V.key s k) m' (rowP b') := (V.ix k).rready_reads _ m m' _ h0 (fun r ⟨x, g, hx, hg, e'⟩ => by
        subst hx; subst e'
        have hS : (V.spec s k).Ready m (rowP b') ((V.ix k).tv _ []) (rowP b') := ((V.ix k).ready_tv _ _ _ _ _).mpr h0
        exact awayF (.row b') g (by simpa [OfRow] using e) (fun i e => by cases e) (fun e => by cases e)
          (fun _ _ e => by cases e) ((V.spec s k).readyReadable hS _ ⟨rowP b', g, rfl, hg, rfl⟩))
      exact (V.ix k).rready_key _ _ _ _ (key_alloc k (fun h => e (by simpa [rowP] using h))).symm h1
  · -- the rooms
    rcases owner_alloc k o ho with ho0 | hob
    · obtain ⟨n1, n2, n3⟩ := own_not k o ho0
      rw [cap_alloc_other n1, (V.ix k).room_reads m m' o.path (fun f hf => awayF o f n1 n2
        (own_names k o f ho0 hf) n3 ((V.spec s k).repReadable (hA.rep k o ho0) _
          (Or.inl ⟨o.path, f, rfl, by rw [(V.ix k).on_eq]; exact hf, rfl⟩)))]
      exact hA.room k o ho0
    · rw [cap_alloc_new hob]; exact (V.ix k).roomZero m' o.path (new_zero k o ho hob)
  · -- the arrays
    rcases ownerK_alloc w o ho with ho0 | hob
    · obtain ⟨e1, e2, e3⟩ := ary_alloc_other (ownerK_not w o ho0) c (s := s) (t := t)
      rw [e1, e2, e3]
      have hT := hA.ary c w hcw o ho0
      have tn := hN.tnames c w hcw
      refine ary_keep hT hpw (fun w0 hw0 => ⟨fun f hf => ?_, fun b' hB i hi => ⟨?_, fun z hz => ?_⟩⟩)
      · rcases hw0 with rfl | ⟨z0, hz0, rfl⟩
        · rcases V.owner_root' ho0 with e | ⟨t', b'', hb'', e⟩
          · have : o = .glob V.g := by
              unfold VSch.OwnerK at ho0
              cases w with
              | root => exact ho0
              | rows _ => obtain ⟨_, _, rfl⟩ := ho0; simp [Obj.path] at e
              | inl _ _ _ => obtain ⟨_, _, _, _, rfl⟩ := ho0; simp [Obj.path] at e
            subst this
            exact fldPath_ne_disjoint (fun e' => (tn f hf).2.2.2.2 t e'.symm)
          · exact overlaps_of_root_ne (by simp [fldPath, VSch.gP, e])
        · obtain ⟨g0, rest, hg0⟩ := Delete.Zw_head V.structs (V.pool t).elem z0 hz0
          rcases V.owner_root' ho0 with e | ⟨t', b'', hb'', e⟩
          · exact overlaps_of_root_ne (by simp [pathApp, rowP, fldPath, e])
          · exact overlaps_of_root_ne (by
              simp [pathApp, rowP, fldPath, e]; intro e'; subst e'; exact hbl _ hb'')
      · rcases hw0 with rfl | ⟨z0, hz0, rfl⟩
        · exact overlaps_of_root_ne (by simp [fldPath, VSch.gP, Tary.elemP])
        · obtain ⟨g0, rest, hg0⟩ := Delete.Zw_head V.structs (V.pool t).elem z0 hz0
          simpa [pathApp, rowP, hg0, Tary.elemP] using fld_idx_disj (.blk b) (.blk b') g0 i rest []
      · rcases hw0 with rfl | ⟨z0, hz0, rfl⟩
        · exact overlaps_of_root_ne (by simp [fldPath, VSch.gP, pathApp, Tary.elemP])
        · obtain ⟨g0, rest, hg0⟩ := Delete.Zw_head V.structs (V.pool t).elem z0 hz0
          simpa [pathApp, rowP, hg0, Tary.elemP] using fld_idx_disj (.blk b) (.blk b') g0 i rest z.1
    · obtain ⟨e1, e2, e3⟩ := ary_alloc_new hob c (s := s) (t := t)
      rw [e1, e2, e3]
      refine Empty.Tary.rep_zero (fun x hx => ?_)
      unfold VSch.OwnerK at ho
      cases w with
      | root => subst ho; exact hob.elim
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
  · -- an array with a block has room
    rcases ownerK_alloc w o ho with ho0 | hob
    · obtain ⟨-, e2, e3⟩ := ary_alloc_other (ownerK_not w o ho0) c (s := s) (t := t)
      rw [e2] at hb; rw [e3]; exact hA.apos c w hcw o bb ho0 hb
    · rw [(ary_alloc_new hob c (s := s) (t := t)).2.1] at hb; cases hb
  · -- different arrays, different blocks
    rcases ownerK_alloc w o ho with ho0 | hob
    · rcases ownerK_alloc w' o' ho' with ho0' | hob'
      · rw [(ary_alloc_other (ownerK_not w o ho0) c (s := s) (t := t)).2.1] at hb1
        rw [(ary_alloc_other (ownerK_not w' o' ho0') c' (s := s) (t := t)).2.1] at hb2
        exact hA.aapart c w c' w' o o' bb hcw hcw' ho0 ho0' hne hb1 hb2
      · rw [(ary_alloc_new hob' c' (s := s) (t := t)).2.1] at hb2; cases hb2
    · rw [(ary_alloc_new hob c (s := s) (t := t)).2.1] at hb1; cases hb1
  · -- the blocks
    rcases owner_alloc k o ho with ho0 | hob
    · rcases owner_alloc k' o' ho' with ho0' | hob'
      · exact hA.apart k o k' o' ho0 ho0' hne w ((aux_old k o ho0 w).mp a1) ((aux_old k' o' ho0' w).mp a2)
      · exact (V.ix k').auxZero m' o'.path (new_zero k' o' ho' hob') w a2
    · exact (V.ix k).auxZero m' o.path (new_zero k o ho hob) w a1

/-- **Taking a row off a pool's free list, on the database.** -/
theorem pool_alloc (hN : V.NamesOk) (hZ : V.ZeroOk) (hA : V.AbsF m s F) {t : Fin V.np} {b : Nat} {rest : List Nat}
    (hf : s.free t = b :: rest)
    (hlk : lookupFun p ((V.pool t).fn "AllocMaybe") = .ok (Tpool.allocMaybeDef (V.pool t) V.structs))
    (hz : ZOk (V.pool t) V.structs p) (hown : OwnerAt (V.pool t) V.gP) (d : Nat) :
    ∃ m', callAt p d m ((V.pool t).fn "AllocMaybe") (argsV (V.pool t) V.gP) = .ok (m', some (encR (some b))) ∧
      (∀ t', b ∉ s.live t') ∧ m'.next = m.next ∧ V.Abs m' (V.alloc s t b) := by
  have hF : F t = b :: rest := (hA.freeN t).trans hf
  have hr := hA.pool t
  rw [hF] at hr
  obtain ⟨m', hc, -, hr', hcl, hpw, hnx⟩ := Tpool.allocMaybe_pop hlk hz hown hr d
  have hbF : b ∈ F t := by rw [hF]; simp
  have hbl : ∀ t', b ∉ s.live t' := fun t' hb => V.live_not_free hA.nodup hb hbF
  refine ⟨m', hc, hbl, hnx, fun t' => if t' = t then rest else F t', alloc_frame hN hZ hA hbl
    (fun t' e hb' => flatMap_apart (f := fun t => F t ++ s.live t) (List.mem_finRange t) (List.mem_finRange t')
      (fun e'' => e e''.symm) hA.nodup (List.mem_append_left _ hbF) (List.mem_append_left _ hb'))
    (fun vs hvs => ?_) (by simpa using hr') (fun t' e => by simp [e]) ?_ ?_ hcl hpw⟩
  · have hnext : (readMem m (fldPath (rowP b) (nextF (V.pool t)))).isSome := by
      have := Tpool.FreeSeg.readable hr.seg b (by simp)
      simpa [rdP] using this
    exact fld_not_elemarr' hvs (F := []) (fun v hv => by
      have := hnext; simp only [readMem, Store.readPath, Store.rootVal, Mem.toStore, fldPath, rowP] at this
      rw [readMem_blk_root] at hvs; simp [hvs, Value.getPath, Value.getStep] at this) hnext
      (fun i st h => by simp [rowP] at h) rfl
  · simp [hf]
  · have hp : ((List.finRange V.np).flatMap fun t' =>
        (if t' = t then rest else F t') ++ (V.alloc s t b).live t').Perm
        ((List.finRange V.np).flatMap fun t' => F t' ++ s.live t') :=
      nodup_perm_flatMap (fun t' => by
        by_cases e : t' = t
        · subst e; simp only [VSch.alloc, if_pos rfl, hF]; exact List.perm_middle
        · simp only [VSch.alloc, e, if_false]; exact .refl _) _
    exact hp.nodup_iff.mpr hA.nodup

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
      pool := fun t => pool_keepW (hA.pool t) hw hf' (fun _ h => h.elim) (fun _ h => h.elim)
      freeN := hA.freeN
      clear := fun t ht b hb z hz => by rw [ag _ (hA.clear t ht b hb z hz)]; exact hA.clear t ht b hb z hz
      nodup := hA.nodup
      val := fun y f hy => by
        rw [agP _ _ (by rw [hA.val y f hy]; rfl)]; exact hA.val y f hy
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
      ary := fun c w hcw o ho => ary_keep (hA.ary c w hcw o ho) hw (fun _ h => h.elim)
      apos := hA.apos
      aapart := hA.aapart
      apart := fun k o k' o' ho ho' hne w a1 a2 =>
        hA.apart k o k' o' ho ho' hne w ((auxS k o ho w).mp a1) ((auxS k' o' ho' w).mp a2) }

/-- **Taking a new row from the allocator, on the database**: the pool has no free row; the
allocator either grants a new row, cleared and live now, or refuses (the call returns `NULL`). -/
theorem pool_alloc_new (hN : V.NamesOk) (hZ : V.ZeroOk) (hA : V.AbsF m s F) {t : Fin V.np} (hf : s.free t = [])
    (hlk : lookupFun p ((V.pool t).fn "AllocMaybe") = .ok (Tpool.allocMaybeDef (V.pool t) V.structs))
    (hz : ZOk (V.pool t) V.structs p) (hown : OwnerAt (V.pool t) V.gP) (d : Nat) :
    (∃ b m', callAt p d m ((V.pool t).fn "AllocMaybe") (argsV (V.pool t) V.gP) = .ok (m', some (encR (some b))) ∧
      (∀ t', b ∉ s.live t') ∧ b = m.next ∧ m'.next = m.next + 1 ∧ V.Abs m' (V.alloc s t b)) ∨
    ∃ m', callAt p d m ((V.pool t).fn "AllocMaybe") (argsV (V.pool t) V.gP) = .ok (m', some (encR none)) ∧
      V.Abs m' s ∧ m.al.grant m.ah ⟨.strct (V.pool t).elem, none⟩ = false := by
  have hF : F t = [] := by
    exact (hA.freeN t).trans hf
  have hr := hA.pool t
  rw [hF] at hr
  have hlt : ∀ t' x, x ∈ F t' ++ s.live t' → x < m.next := fun t' x hx => (hA.pool t').lt x hx
  cases hg : m.al.grant m.ah ⟨.strct (V.pool t).elem, none⟩ with
  | true =>
    obtain ⟨m', hc, -, hr', hcl, hpw, -⟩ := Tpool.allocMaybe_new hlk hz hown hr hg d
    have hbl : ∀ t', m.next ∉ s.live t' := fun t' h => Nat.lt_irrefl _ (hlt t' _ (List.mem_append_right _ h))
    have hnx : m'.next = m.next + 1 := by
      obtain ⟨z, hz0, -⟩ := hz.zero
      have he := Tpool.allocMaybe_empty hlk hown hr hz0 d
      rw [hg, if_pos rfl, hc] at he
      cases he; rfl
    refine Or.inl ⟨m.next, m', hc, hbl, rfl, hnx, F, alloc_frame hN hZ hA hbl
      (fun t' _ h => Nat.lt_irrefl _ (hlt t' _ (List.mem_append_left _ h)))
      (fun vs hvs => by
        have := readMem_root_lt hA.fresh (P := ⟨.blk m.next, []⟩) rfl (by rw [hvs]; rfl); omega)
      (by rw [hF]; simpa using hr') (fun _ _ => rfl) (by rw [hF, hf]; rfl) ?_ hcl (hpw.mono (fun _ h => h.elim))⟩
    have hp : ((List.finRange V.np).flatMap fun t' => F t' ++ (V.alloc s t m.next).live t').Perm
        (m.next :: (List.finRange V.np).flatMap fun t' => F t' ++ s.live t') := by
      have hmem : t ∈ List.finRange V.np := List.mem_finRange t
      refine (nodup_perm_flatMap (g := fun t' => if t' = t then m.next :: (F t' ++ s.live t') else F t' ++ s.live t')
        (fun t' => by
          by_cases e : t' = t
          · subst e; simp only [VSch.alloc, if_pos rfl, hF, List.nil_append]; exact .refl _
          · simp only [VSch.alloc, e, if_false]; exact .refl _) _).trans ?_
      exact flatMap_insert_perm (finRange_nodup V.np) hmem
    refine hp.nodup_iff.mpr (List.nodup_cons.mpr ⟨fun h => ?_, hA.nodup⟩)
    obtain ⟨t', -, h⟩ := List.mem_flatMap.mp h
    exact Nat.lt_irrefl _ (hlt t' _ h)
  | false =>
    obtain ⟨hc, hr'⟩ := Tpool.allocMaybe_refused hlk hz hown hr hg d
    exact Or.inr ⟨_, hc, ⟨F, abs_nowrite hA ⟨Nat.le_refl _, fun r _ _ => Tpool.readMem_refuseRow m _ r⟩ hr'.fresh⟩, rfl⟩

/-- **A row from an allocator that grants it**, the free list empty. -/
theorem pool_alloc_grant (hN : V.NamesOk) (hZ : V.ZeroOk) (hA : V.AbsF m s F) {t : Fin V.np} (hf : s.free t = [])
    (hlk : lookupFun p ((V.pool t).fn "AllocMaybe") = .ok (Tpool.allocMaybeDef (V.pool t) V.structs))
    (hz : ZOk (V.pool t) V.structs p) (hown : OwnerAt (V.pool t) V.gP)
    (hg : m.al.grant m.ah ⟨.strct (V.pool t).elem, none⟩ = true) (d : Nat) :
    ∃ b m', callAt p d m ((V.pool t).fn "AllocMaybe") (argsV (V.pool t) V.gP) = .ok (m', some (encR (some b))) ∧
      (∀ t', b ∉ s.live t') ∧ b = m.next ∧ m'.next = m.next + 1 ∧ V.Abs m' (V.alloc s t b) := by
  rcases pool_alloc_new hN hZ hA hf hlk hz hown d with h | ⟨_, _, _, hg'⟩
  · exact h
  · rw [hg] at hg'; cases hg'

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
  ks.all (fun k => (V.ix k).rz.all (fun x => zx (V.elem k) [.fld x.1] x.2)) &&
  ks.all (fun k => match V.keyF k with | some f => V.keyN k (V.zeroAt (V.elem k) [.fld f]) == 0 | none => true) &&
  ks.all (fun k => match V.own k with
    | .rows t => (V.ix k).oz.all (fun x => zx t [.fld x.1] x.2)
    | .inl t a n => (List.range n).all (fun i => (V.ix k).oz.all (fun x => zx t [.fld a, .idx i, .fld x.1] x.2))
    | .root => true) &&
  ts.all (fun t => ts.all (fun t' => t == t' || freeF (V.pool t) != freeF (V.pool t'))) &&
  ts.all (fun t => (V.pool t).glob == some V.g) &&
  V.tarys.all (fun cw => match cw.2 with
    | .rows t => (Empty.taryZ cw.1).all (fun x => zx t [.fld x.1] x.2.val)
    | .inl t a n => (List.range n).all (fun i => (Empty.taryZ cw.1).all (fun x => zx t [.fld a, .idx i, .fld x.1] x.2.val))
    | .root => true)

theorem zeroOk_of (h : V.zeroOkB = true) : V.ZeroOk := by
  simp only [zeroOkB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_const, List.mem_range,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  refine
    { row := h1
      inl := fun t a n hn i hi g hg => h2 t (a, n) hn i hi g hg
      rz := fun k x hx => ⟨(h3 k x hx).1, valEqB_eq (h3 k x hx).2⟩
      key := fun k f hk => by have := h4 k; rw [hk] at this; simpa using this
      ozR := fun k t hk x hx => by
        have := h5 k; rw [hk] at this; simp only [List.all_eq_true, Bool.and_eq_true] at this
        exact ⟨(this x hx).1, valEqB_eq (this x hx).2⟩
      ozI := fun k t a n hk i hi x hx => by
        have := h5 k; rw [hk] at this
        simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true] at this
        exact ⟨(this i hi x hx).1, valEqB_eq (this i hi x hx).2⟩
      free := fun t t' hne => (h6 t t').resolve_left hne
      root := h7
      tzR := fun c t hc x hx => by
        have := h8 _ hc; simp only [List.all_eq_true, Bool.and_eq_true] at this
        exact ⟨(this x hx).1, valEqB_eq (this x hx).2⟩
      tzI := fun c t a n hc i hi x hx => by
        have := h8 _ hc; simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true] at this
        exact ⟨(this i hi x hx).1, valEqB_eq (this i hi x hx).2⟩ }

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

/-- **Is the pool empty?** The test the client makes before taking a row. -/
theorem veval_poolEmpty (t : Fin V.np) (ty : Ty) :
    V.VEval s loc (.bin .eq (.rd (.fld (.glob V.g) (freeF (V.pool t)))) (.null ty)) (.bool (s.free t).isEmpty) := by
  intro m ⟨F, hA⟩
  have hh := (hA.pool t).head
  rw [VSch.gP, rdP_glob] at hh
  rw [ev_bin_ok (by decide) (by decide) (ev_glob hh) rfl]
  have hn := hA.freeN t
  cases e : F t with
  | nil => rw [e] at hn; simp [Tpool.encR, ← hn]
  | cons b rest => rw [e] at hn; simp [Tpool.encR, ← hn]

/-- **Taking a row**: `x = <pool>_Alloc()`. The block goes on with some new
row `b`, live now, with its zeros; or (no free row, the allocator refuses)
the call traps (`trapNoMem`). -/
theorem vex_alloc (hN : V.NamesOk) (hZ : V.ZeroOk) (hE : ExtOf p q) {d : Nat} {t : Fin V.np} {x : Ident}
    (hx : (loc.get? x).isSome)
    (hlkM : lookupFun p ((V.pool t).fn "AllocMaybe") = .ok (Tpool.allocMaybeDef (V.pool t) V.structs))
    (hlkA : lookupFun p ((V.pool t).fn "Alloc") = .ok (Tpool.allocDef (V.pool t)))
    (hz : ZOk (V.pool t) V.structs p) (hT : T trapNoMem)
    (hk : ∀ b, (∀ t', b ∉ s.live t') →
      V.VEx q (cl q (d + 2)) as (V.alloc s t b) (loc.set x (Tpool.encR (some b))) Q T) :
    V.VEx q (cl q (d + 2)) (.call (some x) ((V.pool t).fn "Alloc") [] :: as) s loc Q T := by
  intro m ⟨F, hA⟩
  have hown : OwnerAt (V.pool t) V.gP := by unfold OwnerAt; rw [hZ.root t]; rfl
  have hargs : (argsV (V.pool t) V.gP) = [] := by unfold argsV; rw [hZ.root t]
  obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hx
  have hg := (hA.pool t).glob hown
  have got : ∀ b m', callAt p d m ((V.pool t).fn "AllocMaybe") (argsV (V.pool t) V.gP) =
      .ok (m', some (Tpool.encR (some b))) → (∀ t', b ∉ s.live t') → V.Abs m' (V.alloc s t b) →
      ExK q (cl q (d + 2)) (.call (some x) ((V.pool t).fn "Alloc") [] :: as) (m.toStore loc) (V.Post m Q) T := by
    intro b m' hc hbl hA'
    have hcA := Tpool.alloc_ok hlkA hown hg hc
    rw [hargs] at hcA
    exact vex_step (x_call_some hv0 rfl (callAt_extOf hE hcA)) (callAt_io V.hf hcA) hA' (hk b hbl)
  by_cases hf : s.free t ≠ []
  · obtain ⟨b, rest, he⟩ := List.exists_cons_of_ne_nil (by simpa using hf)
    obtain ⟨m', hc, hbl, -, hA'⟩ := pool_alloc hN hZ hA he hlkM hz hown d
    exact got b m' hc hbl hA'
  · rcases pool_alloc_new hN hZ hA (by simpa using hf) hlkM hz hown d with ⟨b, m', hc, hbl, -, -, hA'⟩ | ⟨m', hc, -, -⟩
    · exact got b m' hc hbl hA'
    · have hcA := Tpool.alloc_trap (hE.2 _ _ hlkA) hown hg (callAt_extOf hE hc)
      rw [hargs] at hcA
      exact exk_head hT (x_call_trap rfl hcA)

/-- **Taking the free list's head**: `x = <pool>_Alloc()` on a pool whose free
list starts with `b`; the block goes on with `b`, live now, with its zeros. -/
theorem vex_alloc_head (hN : V.NamesOk) (hZ : V.ZeroOk) (hE : ExtOf p q) {d : Nat} {t : Fin V.np} {x : Ident}
    (hx : (loc.get? x).isSome) {b : Nat} {rest : List Nat} (hfree : s.free t = b :: rest)
    (hlkM : lookupFun p ((V.pool t).fn "AllocMaybe") = .ok (Tpool.allocMaybeDef (V.pool t) V.structs))
    (hlkA : lookupFun p ((V.pool t).fn "Alloc") = .ok (Tpool.allocDef (V.pool t)))
    (hz : ZOk (V.pool t) V.structs p)
    (hk : (∀ t', b ∉ s.live t') →
      V.VEx q (cl q (d + 2)) as (V.alloc s t b) (loc.set x (Tpool.encR (some b))) Q T) :
    V.VEx q (cl q (d + 2)) (.call (some x) ((V.pool t).fn "Alloc") [] :: as) s loc Q T := by
  intro m ⟨F, hA⟩
  have hown : OwnerAt (V.pool t) V.gP := by unfold OwnerAt; rw [hZ.root t]; rfl
  have hargs : (argsV (V.pool t) V.gP) = [] := by unfold argsV; rw [hZ.root t]
  obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨m', hc, hbl, -, hA'⟩ := pool_alloc hN hZ hA hfree hlkM hz hown d
  have hcA := Tpool.alloc_ok hlkA hown ((hA.pool t).glob hown) hc
  rw [hargs] at hcA
  exact vex_step (x_call_some hv0 rfl (callAt_extOf hE hcA)) (callAt_io V.hf hcA) hA' (hk hbl)

end rules

end Amcc.View
