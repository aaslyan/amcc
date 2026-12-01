import Amcc.View.Ins
import Amcc.Gen.PtrProof

/-!
# Field access on the database

`field_read`: a value field of a live object reads as the database says.
`field_write`: writing a value field that no index reads (not an owner name,
not a row name, so not a key) keeps `Abs`, with that one value changed.
Writing an index's key needs the row out of the index first, which is the
honest rule; the keyed indexes give their own write rule for a row outside
them (later).
-/

namespace Amcc.View

open CSubset Amcc.Logic Amcc.Gen Amcc.Gen.Xref
open Amcc.Gen.Tpool (rowP)

/-- `s` with the value field `g` of `y` set to `v`. -/
def State.setVal {np ni : Nat} (s : State np ni) (y : Obj) (g : Ident) (v : Value) : State np ni :=
  { s with val := fun y' g' => if y' = y ∧ g' = g then v else s.val y' g' }

@[simp] theorem State.setVal_live {np ni : Nat} (s : State np ni) (y : Obj) (g : Ident) (v : Value) :
    (s.setVal y g v).live = s.live := rfl
@[simp] theorem State.setVal_ix {np ni : Nat} (s : State np ni) (y : Obj) (g : Ident) (v : Value) :
    (s.setVal y g v).ix = s.ix := rfl
@[simp] theorem State.setVal_self {np ni : Nat} (s : State np ni) (y : Obj) (g : Ident) (v : Value) :
    (s.setVal y g v).val y g = v := by simp [State.setVal]

namespace VSch

variable {p : Program} (V : VSch p)

/-- No index reads or writes the name `g`. -/
def FieldFree (g : Ident) : Prop := ∀ k, g ∉ (V.ix k).on ∧ g ∉ (V.ix k).rn

theorem key_setVal (hN : V.NamesOk) {g : Ident} (hg : V.FieldFree g) (s : State V.np V.ni) (y : Obj)
    (v : Value) (k : Fin V.ni) : V.key (s.setVal y g v) k = V.key s k := by
  funext q
  unfold key
  cases hk : V.keyF k with
  | none => rfl
  | some f =>
    have hfg : f ≠ g := fun e => (hg k).2 (e ▸ hN.keyIn k f hk)
    simp [State.setVal, hfg]

/-- **Writing `g` of `y` with `v` keeps every index**: no index's owner names `g`, and an index that
reads `g` (its key) on `y`'s pool holds no row `y`, and `v` is a key for it. -/
def WriteOk (s : State V.np V.ni) (y : Obj) (g : Ident) (v : Value) : Prop :=
  ∀ k, g ∉ (V.ix k).on ∧ (g ∈ (V.ix k).rn → ∀ b, y = .row b → b ∈ V.allLive s (V.elem k) →
    (∀ o, b ∉ s.ix k o) ∧ V.keyF k = some g ∧ (V.ix k).kOk g v (V.keyN k v))

theorem writeOk_of_free {g : Ident} (hg : V.FieldFree g) (s : State V.np V.ni) (y : Obj) (v : Value) :
    V.WriteOk s y g v := fun k => ⟨(hg k).1, fun h => absurd h (hg k).2⟩

/-- `g` is, for every index that reads it, a `u64` key: decided per schema. -/
def keyWriteB (g : Ident) : Bool :=
  (List.finRange V.ni).all (fun k => !(V.ix k).on.contains g &&
    (!(V.ix k).rn.contains g || (V.keyF k == some g && (V.ix k).kT == some (g, .u64))))

/-- **Writing a `u64` key** of a row that is in none of the indexes it keys. -/
theorem writeOk_u64 {g : Ident} (hst : V.keyWriteB g = true) (hkn : ∀ k v, V.keyN k v = natOfV v)
    {s : State V.np V.ni} {b : Nat} (hmem : ∀ k, g ∈ (V.ix k).rn → ∀ o, b ∉ s.ix k o) (x : UInt64) :
    V.WriteOk s (.row b) g (.u64 x) := by
  intro k
  simp only [keyWriteB, List.all_eq_true, List.mem_finRange, forall_const, Bool.and_eq_true, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not, Bool.or_eq_true, beq_iff_eq] at hst
  obtain ⟨h1, h2⟩ := hst k
  refine ⟨h1, fun hg b' e _ => ?_⟩
  cases e
  rcases h2 with h2 | ⟨hk, hkt⟩
  · exact absurd hg h2
  · refine ⟨hmem k hg, hk, ?_⟩
    rw [hkn]
    exact (V.ix k).kOk_of g .u64 _ hkt rfl

theorem key_setVal' (_hN : V.NamesOk) (s : State V.np V.ni) (y : Obj) (g : Ident) (v : Value) (k : Fin V.ni)
    (q : Path) (h : ¬ (V.keyF k = some g ∧ Obj.ofPath q = y)) : V.key (s.setVal y g v) k q = V.key s k q := by
  unfold key
  cases hk : V.keyF k with
  | none => rfl
  | some f =>
    simp only [State.setVal]
    rw [if_neg (fun ⟨e1, e2⟩ => h ⟨by rw [hk, e2], e1⟩)]

end VSch

variable {p : Program} {V : VSch p} {m : Mem} {s : State V.np V.ni} {F : Fin V.np → Obj → List Nat}

/-- **Reading a value field.** -/
theorem field_read (hA : V.AbsF m s F) {y : Obj} {g : Ident} (hy : V.ValAt s y g) :
    rdP m y.path g = some (s.val y g) := hA.val y g hy

/-- **Writing a value field**, under `WriteOk`: no index reads it, or only as the key of indexes
the row is not in. -/
theorem field_writeW (hN : V.NamesOk) (hA : V.AbsF m s F) {y : Obj} {g : Ident} (hy : V.ValAt s y g)
    {v : Value} (hg : V.WriteOk s y g v) : V.AbsF (wrP m y.path g v) (s.setVal y g v) F := by
  have hrd : (readMem m (fldPath y.path g)).isSome := by
    have := hA.val y g hy; simp only [rdP] at this; rw [this]; rfl
  have hw : Wr V.A m (wrP m y.path g v) (fun x f => x = y ∧ f = g) (fun _ => False) :=
    Wr.wrP hA.fresh y g v
  have hpw : PWrites (fun w => w = fldPath y.path g) m (wrP m y.path g v) :=
    ⟨by rw [wrP_next]; exact Nat.le_refl _, fun r hr _ => readMem_wrP_of (hr _ rfl)⟩
  have hwN : ∀ x f, (x = y ∧ f = g) → V.NotNest s x f := fun _ _ ⟨e1, e2⟩ => by
    subst e1; subst e2; exact V.notNest_val hN hA.nodup hA.pempty hy
  have hwI : ∀ x f, (x = y ∧ f = g) → V.ObjOk s x := fun _ _ ⟨e, _⟩ => e ▸ V.valAt_objOk hy
  have hkey := V.key_setVal' hN s y g v
  have hwn : ∀ k, g ∉ (V.ix k).wn := fun k h => hN.vals k g (Or.inr h) (V.valAt_name hy)
  have hreps : ∀ k o, V.Owner s k o → NoClash (fun x f => x = y ∧ f = g) (V.repRS s k o) := by
    intro k o ho
    refine V.noclash_of hN.subPref hwN hwI ?_ ?_ ?_
    · rintro y' g' (⟨-, hg'⟩ | ⟨r, -, -, hg'⟩)
      · exact V.notNest_of_name (hN.inlI k g' (Or.inl hg')) (hN.subI k g' (Or.inl hg'))
      · exact V.notNest_of_name (hN.inlI k g' (Or.inr hg')) (hN.subI k g' (Or.inr hg'))
    · rintro y' g' (⟨rfl, -⟩ | ⟨r, -, rfl, -⟩)
      · exact V.owner_objOk hN ho
      · exact V.objOk_row r
    · rintro x f ⟨rfl, rfl⟩ (⟨-, hf⟩ | ⟨r, hr, e, hf⟩)
      · exact (hg k).1 hf
      · exact ((hg k).2 hf r e (hA.live k o r hr)).1 o hr
  refine
    { fresh := hw.fresh'
      pool := fun t po hpo => pool_keep hw (hA.pool t po hpo) (V.ownerK_afree hpo _ _) (fun x f ⟨ex, ef⟩ => ?_)
      pempty := hA.pempty
      nodup := hA.nodup
      freeN := hA.freeN
      clear := V.clear_keep hA.clear hpw (fun w hwW t ht b hb z hz hov => ?_)
      val := fun y' g' hy' => ?_
      sbytes := fun t po b hpo hb f N hsf => ?_
      sval := fun t b hb f N hsf => ?_
      rep := fun k o ho => ?_
      empty := hA.empty
      live := hA.live
      uniq := hA.uniq
      ready := fun k b hb hno => ?_
      room := fun k o ho => ?_
      iblk := fun k o ho => ?_
      ary := fun c w hcw o' ho' => ?_
      apos := hA.apos
      aapart := hA.aapart
      apart := fun k o k' o' ho ho' hne w a1 a2 => ?_ }
  · subst ex; subst ef
    have hnc : NoClash (fun x' f' => x' = x ∧ f' = f) (fun y' g' => y' = po ∧ g' = Tpool.freeF (V.pool t)) :=
      V.noclash_of hN.subPref hwN hwI
        (fun _ g' ⟨_, hg'⟩ => hg' ▸ V.notNest_of_name (hN.freeInl t) (hN.freeSub t))
        (fun _ _ ⟨e, _⟩ => e ▸ V.poolOwner_objOk hN hpo)
        (fun _ f' ⟨_, ef'⟩ ⟨_, hg'⟩ => by subst ef'; subst hg'; exact hN.freeV t (V.valAt_name hy))
    refine ⟨hnc x f po (Tpool.freeF (V.pool t)) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩, fun b hbF e => ?_⟩
    match x, hy with
    | .row a, ⟨t', ha, _⟩ =>
      have : a = b := by simpa [Obj.path] using e
      subst this; exact V.live_not_free hN.poolOrd hA.nodup hA.pempty ha hbF
    | .glob _, _ => simp [Obj.path] at e
    | .inl (.glob _) _ _, _ => simp [Obj.path] at e
    | .sub (.glob _) _ _, _ => simp [Obj.path] at e
    | .inl (.blk a) _ _, ⟨t', ha, _⟩ =>
      have : a = b := by simpa [Obj.path] using e
      subst this; exact V.live_not_free hN.poolOrd hA.nodup hA.pempty ha hbF
    | .sub (.blk a) _ _, ⟨t', ha, _⟩ =>
      have : a = b := by simpa [Obj.path] using e
      subst this; exact V.live_not_free hN.poolOrd hA.nodup hA.pempty ha hbF
  · subst hwW
    rw [← V.leaf_eq hN hA.nodup hA.pempty hb (V.flat_leaf ht z hz)
      (V.notNest_val hN hA.nodup hA.pempty hy) (V.valAt_objOk hy)
      (fun e N hsf => by
        subst e
        obtain ⟨t', hb', hrv⟩ := hy
        have ht' : t' = _ := V.live_apart hN.poolOrd hA.nodup hA.pempty hb' hb
        subst ht'
        exact (hN.strDisj t' g N hsf g (Or.inl rfl)).2.2.1 hrv) hov]
    have := rdP_wrP_self (m := m) (q := y.path) (f := g) (by simpa [rdP] using hrd) v
    simp only [rdP] at this; rw [this]; rfl
  · by_cases e : y' = y ∧ g' = g
    · obtain ⟨rfl, rfl⟩ := e
      simp only [State.setVal_self]
      exact rdP_wrP_self (by simpa [rdP] using hrd) v
    · have hag := hw.agree (RS := fun y'' g'' => y'' = y' ∧ g'' = g')
        (V.noclash_of hN.subPref hwN hwI
          (fun _ _ ⟨e1, e2⟩ => by subst e1; subst e2; exact V.notNest_val hN hA.nodup hA.pempty hy')
          (fun _ _ ⟨e', _⟩ => e' ▸ V.valAt_objOk hy')
          (fun x f ⟨e1, e2⟩ ⟨e3, e4⟩ => e ⟨e3 ▸ e1, e4 ▸ e2⟩))
        (fun _ _ ⟨e1, e2⟩ => by subst e1; subst e2; have := hA.val _ _ hy'; simp only [rdP] at this; rw [this]; rfl)
        (fun _ _ ⟨e1, e2⟩ => by subst e1; subst e2; exact V.valAt_afree hy' _)
      rw [hag y' g' ⟨rfl, rfl⟩, hA.val y' g' hy']
      simp [State.setVal, e]
  · obtain ⟨vs, hvs, hlen⟩ := hA.sbytes t po b hpo hb f N hsf
    have hsd := hN.strDisj t f N hsf f (Or.inl rfl)
    have hag := hw.agree (RS := fun y' g' => y' = .row b ∧ g' = f)
      (V.noclash_of hN.subPref hwN hwI
        (fun _ _ ⟨_, e2⟩ => e2 ▸ V.notNest_of_name hsd.1 hsd.2.1)
        (fun _ _ ⟨e1, _⟩ => e1 ▸ V.objOk_row b)
        (fun _ _ ⟨e1, e2⟩ ⟨e3, _⟩ => by
          have hyb : y = .row b := e1.symm.trans e3
          subst hyb
          obtain ⟨t', hb', -⟩ := hy
          exact V.live_not_free hN.poolOrd hA.nodup hA.pempty hb' hb))
      (fun _ _ ⟨e1, e2⟩ => by rw [e1, e2]; show (rdP m (rowP b) f).isSome; rw [hvs]; rfl)
      (fun _ _ ⟨e1, _⟩ => by rw [e1]; exact AFree.row _ b _)
    exact ⟨vs, (hag (.row b) f ⟨rfl, rfl⟩).trans hvs, hlen⟩
  · obtain ⟨bs, kk, h1, h2, hinv, hrepS⟩ := hA.sval t b hb f N hsf
    have hkeepS : ∀ g', (g' = f ∨ g' = Smallstr.cntF f) → (rdP m (rowP b) g').isSome →
        rdP (wrP m y.path g v) (rowP b) g' = rdP m (rowP b) g' := fun g' hg' hrd' => by
      have hsd := hN.strDisj t f N hsf g' hg'
      exact hw.agree (RS := fun y' g'' => y' = .row b ∧ g'' = g')
        (V.noclash_of hN.subPref hwN hwI
          (fun _ _ ⟨_, e2⟩ => e2 ▸ V.notNest_of_name hsd.1 hsd.2.1)
          (fun _ _ ⟨e1, _⟩ => e1 ▸ V.objOk_row b)
          (fun _ _ ⟨e1, e2⟩ ⟨e3, e4⟩ => by
            have hyb : y = .row b := e1.symm.trans e3
            have hgg : g = g' := e2.symm.trans e4
            subst hyb; subst hgg
            obtain ⟨t', hb', hrv⟩ := hy
            obtain rfl := V.live_apart hN.poolOrd hA.nodup hA.pempty hb' hb
            exact hsd.2.2.1 hrv))
        (fun _ _ ⟨e1, e2⟩ => by rw [e1, e2]; exact hrd')
        (fun _ _ ⟨e1, _⟩ => by rw [e1]; exact AFree.row _ b _)
        (.row b) g' ⟨rfl, rfl⟩
    exact ⟨bs, kk, (hkeepS f (Or.inl rfl) (by rw [h1]; rfl)).trans h1,
      (hkeepS _ (Or.inr rfl) (by rw [h2]; rfl)).trans h2, hinv, hrepS⟩
  · have h := rep_keep hA ho hw (hreps k o ho)
      (fun x f ⟨ex, _⟩ => Or.inl ⟨g, ex ▸ hrd, ex ▸ V.valAt_afree hy _⟩) (fun _ h => h.elim)
    refine (V.ix k).rep_key _ _ _ _ _ (fun a ha => (hkey k a ?_).symm) h
    rintro ⟨hk, e⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    exact ((hg k).2 (hN.keyIn k g hk) r (by simpa using e.symm) (hA.live k o r hr)).1 o hr
  · by_cases hyb : y = .row b ∧ g ∈ (V.ix k).rn
    · obtain ⟨rfl, hgr⟩ := hyb
      obtain ⟨-, hkf, hok⟩ := (hg k).2 hgr b rfl hb
      refine (V.ix k).rreadyWrite _ _ _ _ g v _ hgr (hwn k) hok ?_ (hA.ready k b hb hno) (by simpa [rdP] using hrd)
      unfold VSch.key
      rw [hkf]
      show V.keyN k ((s.setVal (Obj.row b) g v).val (Obj.ofPath (rowP b)) g) = V.keyN k v
      rw [Obj.ofPath_rowP, State.setVal_self]
    · have h1 := ready_keep hw (hA.ready k b hb hno) (V.noclash_of hN.subPref hwN hwI
        (fun _ g' ⟨_, hg'⟩ => V.notNest_of_name (hN.inlI k g' (Or.inr hg')) (hN.subI k g' (Or.inr hg')))
        (fun _ _ ⟨e, _⟩ => e ▸ V.objOk_row b)
        (fun x f ⟨e1, e2⟩ ⟨e3, hf⟩ => hyb ⟨e1.symm.trans e3, e2 ▸ hf⟩))
      refine (V.ix k).rready_key _ _ _ _ (hkey k _ ?_).symm h1
      rintro ⟨hk, e⟩
      exact hyb ⟨by simpa using e.symm, hN.keyIn k g hk⟩
  · have hon := hw.agree (RS := fun y' g' => y' = o ∧ g' ∈ (V.ix k).on) ((hreps k o ho).mono (fun _ _ h => Or.inl h))
      (fun y' g' ⟨e1, hg'⟩ => by
        subst e1; exact (V.spec s k).repReadable (hA.rep k y' ho) _ (Or.inl ⟨y'.path, g', rfl,
          by rw [(V.ix k).on_eq]; exact hg', rfl⟩))
      (fun y' g' ⟨e1, _⟩ => by subst e1; exact V.owner_afree ho _ g')
    rw [(V.ix k).room_reads _ _ o.path (fun f hf => hon o f ⟨rfl, hf⟩)]
    exact hA.room k o ho
  · have hon := hw.agree (RS := fun y' g' => y' = o ∧ g' ∈ (V.ix k).on) ((hreps k o ho).mono (fun _ _ h => Or.inl h))
      (fun y' g' ⟨e1, hg'⟩ => by
        subst e1; exact (V.spec s k).repReadable (hA.rep k y' ho) _ (Or.inl ⟨y'.path, g', rfl,
          by rw [(V.ix k).on_eq]; exact hg', rfl⟩))
      (fun y' g' ⟨e1, _⟩ => by subst e1; exact V.owner_afree ho _ g')
    rw [(V.ix k).blk_reads _ _ o.path (fun f hf => hon o f ⟨rfl, hf⟩)]
    exact hA.iblk k o ho
  · have hT := hA.ary c w hcw o' ho'
    have tn := hN.tnames c w hcw
    have hnc : NoClash (fun x f => x = y ∧ f = g)
        (fun y' g' => y' = o' ∧ (g' = Tary.nF c ∨ g' = Tary.mF c ∨ g' = Tary.eF c)) :=
      V.noclash_of hN.subPref hwN hwI
        (fun y' g' ⟨_, hg'⟩ => V.notNest_of_name (tn g' hg').1 (tn g' hg').2.1)
        (fun y' g' ⟨e', _⟩ => e' ▸ V.taryOwner_objOk hN hcw ho')
        (fun x f' ⟨e1, e2⟩ ⟨e3, hf'⟩ => by subst e2; exact (tn _ hf').2.2.1 (V.valAt_name hy))
    refine ary_keep hT hpw (fun w0 hw0 => ⟨fun f hf => ?_, fun b hB i hi => ⟨?_, fun z hz => ?_⟩⟩) <;> subst hw0
    · cases e : (fldPath y.path g).overlaps (fldPath o'.path f)
      · rfl
      · exact absurd (ofp_clash y o' g f e) (hnc y g o' f ⟨rfl, rfl⟩ ⟨rfl, hf⟩)
    · exact obj_fld_idx (fun b' i' e => by subst e; exact hy.elim) g b i []
    · exact obj_fld_idx (fun b' i' e => by subst e; exact hy.elim) g b i z.1
  · have k1 := aux_keep (hA.rep k o ho) ho hw ((hreps k o ho).mono (fun _ _ h => Or.inl h)) w
    have k2 := aux_keep (hA.rep k' o' ho') ho' hw ((hreps k' o' ho').mono (fun _ _ h => Or.inl h)) w
    exact hA.apart k o k' o' ho ho' hne w (k1.mp a1) (k2.mp a2)

/-- **Writing a value field no index reads.** -/
theorem field_write (hN : V.NamesOk) (hA : V.AbsF m s F) {y : Obj} {g : Ident} (hy : V.ValAt s y g)
    (hg : V.FieldFree g) (v : Value) : V.AbsF (wrP m y.path g v) (s.setVal y g v) F :=
  field_writeW hN hA hy (V.writeOk_of_free hg s y v)

/-- **Writing a value field the value it holds**: memory and database unchanged. -/
theorem field_write_same (hA : V.AbsF m s F) {y : Obj} {g : Ident} (hy : V.ValAt s y g) {v : Value}
    (hv : s.val y g = v) : V.AbsF (wrP m y.path g v) (s.setVal y g v) F := by
  have hr := field_read hA hy
  rw [hv] at hr
  rw [wrP_self hr]
  have e : s.setVal y g v = s := by
    cases s
    simp only [State.setVal, State.mk.injEq, and_true, true_and]
    funext y' g'
    split
    · next h => obtain ⟨rfl, rfl⟩ := h; exact hv.symm
    · rfl
  rw [e]; exact hA

/-- **A `Ptr` field's generated `Set(v)`, on the database**: the call writes the
field (no index reads it) and memory holds the database with that value. -/
theorem ptr_set (hN : V.NamesOk) (hA : V.AbsF m s F) {c : FieldCtx}
    (hlk : lookupFun p (c.fn "Set") = .ok (Ptr.setDef c)) {y : Obj} (hown : OwnerAt c y.path)
    (hy : V.ValAt s y c.fld) (hg : V.FieldFree c.fld) (v : Value) (d : Nat) :
    callAt p d m (c.fn "Set") (argsV c y.path ++ [v]) = .ok (wrP m y.path c.fld v, none) ∧
      V.AbsF (wrP m y.path c.fld v) (s.setVal y c.fld v) F :=
  ⟨Ptr.set_spec hlk hown (field_read hA hy) v d, field_write hN hA hy hg v⟩

/-- **A `Ptr` field's generated `Get()`, on the database**: the field's value, memory unchanged. -/
theorem ptr_get (hA : V.AbsF m s F) {c : FieldCtx} (hlk : lookupFun p (c.fn "Get") = .ok (Ptr.getDef c))
    {y : Obj} (hown : OwnerAt c y.path) (hy : V.ValAt s y c.fld) (d : Nat) :
    callAt p d m (c.fn "Get") (argsV c y.path) = .ok (m, some (s.val y c.fld)) :=
  Ptr.get_spec hlk hown (field_read hA hy) d

end Amcc.View
