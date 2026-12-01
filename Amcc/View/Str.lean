import Amcc.View.Footprint
import Amcc.Gen.SmallstrStrptr

/-!
# `Smallstr` (`rpascal`) operations and string-keyed `Thash.Find` on the database view

Lifts `Smallstr` (`Init`, `Add`, `SetStrptr`, `N`, byte reads) and unique string-keyed
`Thash.Find` to `V.Abs`:

* `State.setSVal`: updates a single row's tracked `Smallstr` byte sequence.
* `VSch.writeStrKeyOkB`: computable guard refusing mutation of a string field while the row
  is live in any string-keyed index whose `strKey` is that field.
* `str_write_frame`: generic `V.AbsF` frame theorem for any memory write contained in
  `Smallstr.Foot (rowP b) f` that preserves `Smallstr.Rep f N m' (rowP b) v'`.
* `str_init_abs`, `str_add_abs`, `str_setStrptr_abs`, `str_n_abs`, `str_byte_read`:
  view-level specs for `Smallstr` mutations and reads (including allocator/freshness preservation).
* `thashStr_find_span_abs`, `thashStr_find_probe_abs`: view-level specs for unique
  string-keyed `Thash.Find`.
-/

namespace Amcc.View

open CSubset Amcc.Logic Amcc.Gen Amcc.Gen.Xref Amcc.Exec Amcc.View.ExactAlloc Amcc.View.GStore
open Amcc.Gen.Tpool (rowP encR)

/-! ## 1. Updating a tracked `Smallstr` field on `State` -/

/-- `s` with the tracked `Smallstr` field `f` of `y` set to `v`. -/
def State.setSVal {np ni : Nat} (s : State np ni) (y : Obj) (f : Ident) (v : List UInt8) : State np ni :=
  { s with sval := fun y' f' => if y' = y ∧ f' = f then v else s.sval y' f' }

@[simp] theorem State.setSVal_live {np ni : Nat} (s : State np ni) (y : Obj) (f : Ident) (v : List UInt8) :
    (s.setSVal y f v).live = s.live := rfl
@[simp] theorem State.setSVal_free {np ni : Nat} (s : State np ni) (y : Obj) (f : Ident) (v : List UInt8) :
    (s.setSVal y f v).free = s.free := rfl
@[simp] theorem State.setSVal_val {np ni : Nat} (s : State np ni) (y : Obj) (f : Ident) (v : List UInt8) :
    (s.setSVal y f v).val = s.val := rfl
@[simp] theorem State.setSVal_ix {np ni : Nat} (s : State np ni) (y : Obj) (f : Ident) (v : List UInt8) :
    (s.setSVal y f v).ix = s.ix := rfl
@[simp] theorem State.setSVal_cap {np ni : Nat} (s : State np ni) (y : Obj) (f : Ident) (v : List UInt8) :
    (s.setSVal y f v).cap = s.cap := rfl
@[simp] theorem State.setSVal_iblk {np ni : Nat} (s : State np ni) (y : Obj) (f : Ident) (v : List UInt8) :
    (s.setSVal y f v).iblk = s.iblk := rfl
@[simp] theorem State.setSVal_ary {np ni : Nat} (s : State np ni) (y : Obj) (f : Ident) (v : List UInt8) :
    (s.setSVal y f v).ary = s.ary := rfl
@[simp] theorem State.setSVal_ablk {np ni : Nat} (s : State np ni) (y : Obj) (f : Ident) (v : List UInt8) :
    (s.setSVal y f v).ablk = s.ablk := rfl
@[simp] theorem State.setSVal_amax {np ni : Nat} (s : State np ni) (y : Obj) (f : Ident) (v : List UInt8) :
    (s.setSVal y f v).amax = s.amax := rfl
@[simp] theorem State.setSVal_self {np ni : Nat} (s : State np ni) (y : Obj) (f : Ident) (v : List UInt8) :
    (s.setSVal y f v).sval y f = v := by simp [State.setSVal]
theorem State.setSVal_other {np ni : Nat} (s : State np ni) {y y' : Obj} {f f' : Ident} (v : List UInt8)
    (h : ¬ (y' = y ∧ f' = f)) : (s.setSVal y f v).sval y' f' = s.sval y' f' := by
  simp [State.setSVal, h]

namespace VSch

variable {p : Program} (V : VSch p)

@[simp] theorem allLive_setSVal (s : State V.np V.ni) (y : Obj) (f : Ident) (v : List UInt8) (t : Fin V.np) :
    V.allLive (s.setSVal y f v) t = V.allLive s t := rfl

@[simp] theorem ownersOf_setSVal (s : State V.np V.ni) (y : Obj) (f : Ident) (v : List UInt8) (w : Own V.np) :
    V.ownersOf (s.setSVal y f v) w = V.ownersOf s w := rfl

@[simp] theorem owner_setSVal (s : State V.np V.ni) (y : Obj) (f : Ident) (v : List UInt8)
    (k : Fin V.ni) (o : Obj) : V.Owner (s.setSVal y f v) k o ↔ V.Owner s k o := Iff.rfl

@[simp] theorem ownerK_setSVal (s : State V.np V.ni) (y : Obj) (f : Ident) (v : List UInt8)
    (w : Own V.np) (o : Obj) : V.OwnerK (s.setSVal y f v) w o ↔ V.OwnerK s w o := Iff.rfl

@[simp] theorem valAt_setSVal (s : State V.np V.ni) (y : Obj) (f : Ident) (v : List UInt8)
    (o : Obj) (g : Ident) : V.ValAt (s.setSVal y f v) o g ↔ V.ValAt s o g := Iff.rfl

@[simp] theorem key_setSVal (s : State V.np V.ni) (y : Obj) (f : Ident) (v : List UInt8) (k : Fin V.ni) :
    V.key (s.setSVal y f v) k = V.key s k := rfl

/-- Computable guard: row `b` of pool `t` is in no string-keyed index whose `strKey` is `f`. -/
def writeStrKeyOkB (s : State V.np V.ni) (t : Fin V.np) (f : Ident) (b : Nat) : Bool :=
  (List.finRange V.ni).all fun k =>
    if V.elem k == t && (V.ix k).strKey == some f then
      (V.ownersOf s (V.own k)).all fun o => !(s.ix k o).contains b
    else true

theorem writeStrKeyOkB_sound {m : Mem} {s : State V.np V.ni} {F : Fin V.np → Obj → List Nat}
    (hA : V.AbsF m s F) {t : Fin V.np} {f : Ident} {b : Nat}
    (hok : V.writeStrKeyOkB s t f b = true) :
    ∀ k, V.elem k = t → (V.ix k).strKey = some f → ∀ o, b ∉ s.ix k o := by
  simp only [writeStrKeyOkB, List.all_eq_true, List.mem_finRange, forall_const] at hok
  intro k hek hsk o
  have hk := hok k
  simp only [hek, hsk, beq_self_eq_true, Bool.and_self, ↓reduceIte, List.all_eq_true,
    Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hk
  by_cases ho : V.Owner s k o
  · exact hk o ((V.mem_ownersOf_iff' s (V.own k) o).mpr ho)
  · rw [hA.empty k o ho]; simp

end VSch

/-! ## 2. Helpers -/

private theorem nodup_fst_eq {α β : Type} :
    ∀ {l : List (α × β)} {a : α} {b1 b2 : β},
      (l.map Prod.fst).Nodup → (a, b1) ∈ l → (a, b2) ∈ l → b1 = b2
  | [], _, _, _, _, h, _ => by cases h
  | (x, y) :: rest, a, b1, b2, hnd, h1, h2 => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp h1 with e1 | h1' <;> rcases List.mem_cons.mp h2 with e2 | h2'
    · cases e1; cases e2; rfl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1; exact absurd ⟨(_, b2), h2', rfl⟩ hnd.1
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2; exact absurd ⟨(_, b1), h1', rfl⟩ hnd.1
    · exact nodup_fst_eq hnd.2 h1' h2'

private theorem cntF_inj {f1 f2 : Ident} (h : Smallstr.cntF f1 = Smallstr.cntF f2) : f1 = f2 := by
  unfold Smallstr.cntF at h
  have h1 : ("n_" ++ f1).toList = ("n_" ++ f2).toList := congrArg String.toList h
  simp only [String.toList_append] at h1
  have h2 : f1.toList = f2.toList := List.append_cancel_left h1
  exact String.ext_iff.mpr h2

private theorem smallstr_rep_elem_isSome {f : Ident} {N : Nat} {m : Mem} {o : Path} {v : Templates.Smallstr.Str}
    (hR : Smallstr.Rep f N m o v) {i : Nat} (hi : i < N + 1) :
    (readMem m (Inlary.elemP o f i)).isSome = true := by
  obtain ⟨bs, _, hA, _, hI, _⟩ := hR
  rw [Smallstr.readMem_elemP, hA]
  simp only [Option.bind_some, Value.getStep]
  have hlt : i < (bs.map Value.u8).length := by rw [List.length_map, hI.size]; exact hi
  rw [List.getElem?_eq_getElem hlt]
  rfl

/-! ## 3. Generic frame theorem for `Smallstr` writes -/

variable {p : Program} {V : VSch p} {m m' : Mem} {s : State V.np V.ni} {F : Fin V.np → Obj → List Nat}

/-- **Writing a tracked `Smallstr` field `(f, N)` on a live row `b` of pool `t`**:
any operation whose writes stay inside `Smallstr.Foot (rowP b) f`, preserves freshness,
and establishes `Smallstr.Rep f N m' (rowP b) v'` preserves `V.AbsF` with `s.setSVal (.row b) f v'`,
provided `b` is in no index whose `strKey` is `f`. -/
theorem str_write_frame (hN : V.NamesOk) (hA : V.AbsF m s F) {t : Fin V.np} {b : Nat}
    {f : Ident} {N : Nat} {v' : Templates.Smallstr.Str}
    (hb : b ∈ V.allLive s t) (hsf : (f, N) ∈ V.strFlds t)
    (hkey : ∀ k, V.elem k = t → (V.ix k).strKey = some f → ∀ o, b ∉ s.ix k o)
    (hrep' : Smallstr.Rep f N m' (rowP b) v')
    (hpw : PWrites (Smallstr.Foot (rowP b) f) m m')
    (hfr' : m'.Fresh) :
    V.AbsF m' (s.setSVal (.row b) f v') F := by
  let WS : Obj → Ident → Prop := fun x g => x = .row b ∧ (g = f ∨ g = Smallstr.cntF f)
  have hw : Wr V.A m m' WS (fun _ => False) :=
    ⟨⟨Smallstr.Foot (rowP b) f, hpw, fun w hw => by
        rcases hw with rfl | rfl
        · exact Or.inl ⟨.row b, f, ⟨rfl, Or.inl rfl⟩, rfl⟩
        · exact Or.inl ⟨.row b, Smallstr.cntF f, ⟨rfl, Or.inr rfl⟩, rfl⟩⟩,
     fun _ h => h.elim, hA.fresh, hfr'⟩
  have hsd := hN.strDisj t f N hsf
  have hwN : ∀ x g, WS x g → V.NotNest s x g := fun _ g ⟨_, hg⟩ =>
    V.notNest_of_name (hsd g hg).1 (hsd g hg).2.1
  have hwI : ∀ x g, WS x g → V.ObjOk s x := fun _ _ ⟨ex, _⟩ => ex ▸ V.objOk_row b
  have hreps : ∀ k o, V.Owner s k o → NoClash WS (V.repRS s k o) := by
    intro k o ho
    refine V.noclash_of hN.subPref hwN hwI ?_ ?_ ?_
    · rintro y' g' (⟨-, hg'⟩ | ⟨r, -, -, hg'⟩)
      · exact V.notNest_of_name (hN.inlI k g' (Or.inl hg')) (hN.subI k g' (Or.inl hg'))
      · exact V.notNest_of_name (hN.inlI k g' (Or.inr hg')) (hN.subI k g' (Or.inr hg'))
    · rintro y' g' (⟨rfl, -⟩ | ⟨r, -, rfl, -⟩)
      · exact V.owner_objOk hN ho
      · exact V.objOk_row r
    · rintro x g ⟨rfl, hg⟩ (⟨-, hgon⟩ | ⟨r, hr, e, hgrn⟩)
      · exact (hsd g hg).2.2.2.1 k |>.1 hgon
      · have hrb : r = b := by cases e; rfl
        subst hrb
        have hek : V.elem k = t := V.live_apart hN.poolOrd hA.nodup hA.pempty (hA.live k o r hr) hb
        have hsk : (V.ix k).strKey = some f :=
          hN.strIxRn t f N hsf k hek (by rcases hg with rfl | rfl; exact Or.inl hgrn; exact Or.inr hgrn)
        exact hkey k hek hsk o hr
  have hselfRd : (rdP m (rowP b) f).isSome ∧ (rdP m (rowP b) (Smallstr.cntF f)).isSome := by
    obtain ⟨bs, k, h1, h2, -, -⟩ := hA.sval t b hb f N hsf
    exact ⟨by rw [h1]; rfl, by rw [h2]; rfl⟩
  refine
    { fresh := hfr'
      pool := fun t' po hpo => pool_keep hw (hA.pool t' po hpo) (V.ownerK_afree hpo _ _) (fun x g ⟨ex, hg⟩ => ?_)
      pempty := hA.pempty
      nodup := hA.nodup
      freeN := hA.freeN
      clear := V.clear_keep hA.clear hpw (fun w hwW t' ht' b' hb' z hz hov => ?_)
      val := fun y' g' hy' => ?_
      sbytes := fun t' po b' hpo hb' f' N' hsf' => ?_
      sval := fun t' b' hb' f' N' hsf' => ?_
      rep := fun k o ho => ?_
      empty := hA.empty
      live := hA.live
      uniq := hA.uniq
      ready := fun k b' hb' hno => ?_
      room := fun k o ho => ?_
      iblk := fun k o ho => ?_
      ary := fun c w hcw o' ho' => ?_
      apos := hA.apos
      aapart := hA.aapart
      apart := fun k o k' o' ho ho' hne w a1 a2 => ?_ }
  · subst ex
    have hnc : NoClash WS (fun y' g' => y' = po ∧ g' = Tpool.freeF (V.pool t')) :=
      V.noclash_of hN.subPref hwN hwI
        (fun _ g' ⟨_, hg'⟩ => hg' ▸ V.notNest_of_name (hN.freeInl t') (hN.freeSub t'))
        (fun _ _ ⟨e, _⟩ => e ▸ V.poolOwner_objOk hN hpo)
        (fun _ g' ⟨_, hg'⟩ ⟨_, ef'⟩ => (hsd g' hg').2.2.2.2.1 t' |>.1 ef')
    refine ⟨hnc (.row b) g po (Tpool.freeF (V.pool t')) ⟨rfl, hg⟩ ⟨rfl, rfl⟩, fun b' hbF e => ?_⟩
    have hbb : b = b' := by simpa [Obj.path] using e
    subst hbb
    exact V.live_not_free hN.poolOrd hA.nodup hA.pempty hb hbF
  · -- clearable
    have hzl := V.flat_leaf ht' z hz
    have hroot : b' = b := by
      rcases hwW with rfl | rfl <;>
        (simp only [fldPath, rowP, pathApp, Path.overlaps, Bool.and_eq_true, beq_iff_eq,
          Root.blk.injEq] at hov; exact hov.1.symm)
    subst hroot
    obtain rfl := V.live_apart hN.poolOrd hA.nodup hA.pempty hb' hb
    rcases V.leafB_cases hzl with ⟨g, hg, hgI, hgS, hgStr⟩ | ⟨f0, N0, i, hsf0, hi0, hf0⟩ |
        ⟨a, n, i, g, ha, _, haeq⟩ | ⟨p0, g, hp0ne, hp0S, _, hp0eq⟩
    · rw [hg] at hov ⊢
      rcases hwW with rfl | rfl
      · simp only [fldPath, rowP, pathApp, Path.overlaps, List.nil_append, List.isPrefixOf,
          Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, PathStep.fld.injEq, Bool.and_true] at hov
        have hfg : g = f := hov.2.elim Eq.symm id
        subst hfg
        exact absurd hsf (hgStr N)
      · simp only [fldPath, rowP, pathApp, Path.overlaps, List.nil_append, List.isPrefixOf,
          Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, PathStep.fld.injEq, Bool.and_true] at hov
        have hcg : g = Smallstr.cntF f := hov.2.elim Eq.symm id
        subst hcg
        obtain ⟨_, k, -, hC, -, -⟩ := hrep'
        show (rdP m' (rowP b') (Smallstr.cntF f)).isSome = true
        rw [hC]; rfl
    · rw [hf0] at hov ⊢
      rcases hwW with rfl | rfl
      · simp only [fldPath, rowP, pathApp, Path.overlaps, List.nil_append, List.isPrefixOf,
          Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, PathStep.fld.injEq,
          Bool.and_true, Bool.false_eq_true, and_false, or_false] at hov
        have hff : f = f0 := hov.2
        subst hff
        have hNN : N0 = N := nodup_fst_eq (hN.strPairDisj t').1 hsf0 hsf
        subst hNN
        exact smallstr_rep_elem_isSome hrep' hi0
      · simp only [fldPath, rowP, pathApp, Path.overlaps, List.nil_append, List.isPrefixOf,
          Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, PathStep.fld.injEq,
          Bool.and_true, Bool.false_eq_true, and_false, or_false] at hov
        exact absurd hov.2.symm ((hN.strPairDisj t').2 f0 N0 f N hsf0 hsf)
    · rw [haeq] at hov
      have haInl : a ∈ V.inlNames :=
        V.inlAt_name (Or.inr ⟨t', b', hb', rfl, n, ha⟩)
      rcases hwW with rfl | rfl
      · simp only [fldPath, rowP, pathApp, Path.overlaps, List.nil_append, List.isPrefixOf,
          Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, PathStep.fld.injEq,
          Bool.and_true, Bool.false_eq_true, and_false, or_false] at hov
        exact absurd (hov.2 ▸ haInl) (hsd f (Or.inl rfl)).1
      · simp only [fldPath, rowP, pathApp, Path.overlaps, List.nil_append, List.isPrefixOf,
          Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, PathStep.fld.injEq,
          Bool.and_true, Bool.false_eq_true, and_false, or_false] at hov
        exact absurd (hov.2 ▸ haInl) (hsd (Smallstr.cntF f) (Or.inr rfl)).1
    · rw [hp0eq] at hov
      cases p0 with
      | nil => exact absurd rfl hp0ne
      | cons hd tl =>
        have hhd : [hd] ∈ V.subs t' :=
          (hN.subPref.2 t' (hd :: tl) hp0S).2 [hd] (List.cons_ne_nil _ _) (by simp [List.isPrefixOf])
        have hhdSub : hd ∈ V.subNames := V.subAt_last_name (Or.inr ⟨t', b', hb', rfl, hhd⟩) rfl
        rcases hwW with rfl | rfl
        · simp only [fldPath, rowP, pathApp, List.cons_append, List.map_cons, List.nil_append,
            Path.overlaps, List.isPrefixOf, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
            PathStep.fld.injEq, Bool.and_true] at hov
          have heq : hd = f := by
            rcases hov.2 with h1 | ⟨h1, _⟩
            · exact h1.symm
            · exact h1
          exact absurd (heq ▸ hhdSub) (hsd f (Or.inl rfl)).2.1
        · simp only [fldPath, rowP, pathApp, List.cons_append, List.map_cons, List.nil_append,
            Path.overlaps, List.isPrefixOf, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
            PathStep.fld.injEq, Bool.and_true] at hov
          have heq : hd = Smallstr.cntF f := by
            rcases hov.2 with h1 | ⟨h1, _⟩
            · exact h1.symm
            · exact h1
          exact absurd (heq ▸ hhdSub) (hsd (Smallstr.cntF f) (Or.inr rfl)).2.1
  · -- val
    have hag := hw.agree (RS := fun y'' g'' => y'' = y' ∧ g'' = g')
      (V.noclash_of hN.subPref hwN hwI
        (fun _ _ ⟨e1, e2⟩ => by subst e1; subst e2; exact V.notNest_val hN hA.nodup hA.pempty hy')
        (fun _ _ ⟨e', _⟩ => e' ▸ V.valAt_objOk hy')
        (fun x g ⟨e1, hg⟩ ⟨e2, e3⟩ => by
          have hyb : y' = .row b := e2.symm.trans e1
          subst hyb; subst e3
          obtain ⟨t', hb', hrv⟩ := hy'
          obtain rfl := V.live_apart hN.poolOrd hA.nodup hA.pempty hb' hb
          exact (hsd g hg).2.2.1 hrv))
      (fun _ _ ⟨e1, e2⟩ => by subst e1; subst e2; have := hA.val _ _ hy'; simp only [rdP] at this; rw [this]; rfl)
      (fun _ _ ⟨e1, e2⟩ => by subst e1; subst e2; exact V.valAt_afree hy' _)
    rw [hag y' g' ⟨rfl, rfl⟩, hA.val y' g' hy']; rfl
  · -- sbytes
    obtain ⟨vs, hvs, hlen⟩ := hA.sbytes t' po b' hpo hb' f' N' hsf'
    have hsd' := hN.strDisj t' f' N' hsf' f' (Or.inl rfl)
    have hag := hw.agree (RS := fun y' g' => y' = .row b' ∧ g' = f')
      (V.noclash_of hN.subPref hwN hwI
        (fun _ _ ⟨_, e2⟩ => e2 ▸ V.notNest_of_name hsd'.1 hsd'.2.1)
        (fun _ _ ⟨e1, _⟩ => e1 ▸ V.objOk_row b')
        (fun _ _ ⟨e1, _⟩ ⟨e3, _⟩ => by
          have hbb : b = b' := by injection (e1.symm.trans e3)
          subst hbb
          exact V.live_not_free hN.poolOrd hA.nodup hA.pempty hb hb'))
      (fun _ _ ⟨e1, e2⟩ => by rw [e1, e2]; show (rdP m (rowP b') f').isSome; rw [hvs]; rfl)
      (fun _ _ ⟨e1, _⟩ => by rw [e1]; exact AFree.row _ b' _)
    exact ⟨vs, (hag (.row b') f' ⟨rfl, rfl⟩).trans hvs, hlen⟩
  · -- sval
    by_cases e : b' = b ∧ f' = f
    · obtain ⟨rfl, rfl⟩ := e
      obtain rfl := V.live_apart hN.poolOrd hA.nodup hA.pempty hb' hb
      have hNN : N' = N := nodup_fst_eq (hN.strPairDisj t').1 hsf' hsf
      subst hNN
      simpa only [State.setSVal_self] using hrep'
    · have hne : ¬ (Obj.row b' = .row b ∧ f' = f) := fun ⟨h1, h2⟩ => e ⟨by injection h1, h2⟩
      rw [State.setSVal_other s v' hne]
      obtain ⟨bs, kk, h1, h2, hinv, hrepS⟩ := hA.sval t' b' hb' f' N' hsf'
      have hkeepS : ∀ g', (g' = f' ∨ g' = Smallstr.cntF f') → (rdP m (rowP b') g').isSome →
          rdP m' (rowP b') g' = rdP m (rowP b') g' := fun g' hg' hrd' => by
        have hsd' := hN.strDisj t' f' N' hsf' g' hg'
        exact hw.agree (RS := fun y' g'' => y' = .row b' ∧ g'' = g')
          (V.noclash_of hN.subPref hwN hwI
            (fun _ _ ⟨_, e2⟩ => e2 ▸ V.notNest_of_name hsd'.1 hsd'.2.1)
            (fun _ _ ⟨e1, _⟩ => e1 ▸ V.objOk_row b')
            (fun x g ⟨e1, hg⟩ ⟨e3, e4⟩ => by
              have hbb : b' = b := by injection (e3.symm.trans e1)
              subst hbb
              obtain rfl := V.live_apart hN.poolOrd hA.nodup hA.pempty hb' hb
              have hff : f' ≠ f := fun h => e ⟨rfl, h⟩
              rcases hg with h1 | h1 <;> rcases hg' with h2 | h2
              · exact hff (h2.symm.trans (e4.symm.trans h1))
              · exact (hN.strPairDisj t').2 f N f' N' hsf hsf' (h1.symm.trans (e4.trans h2))
              · exact (hN.strPairDisj t').2 f' N' f N hsf' hsf (h2.symm.trans (e4.symm.trans h1))
              · exact hff (cntF_inj (h2.symm.trans (e4.symm.trans h1)))))
          (fun _ _ ⟨e1, e2⟩ => by rw [e1, e2]; exact hrd')
          (fun _ _ ⟨e1, _⟩ => by rw [e1]; exact AFree.row _ b' _)
          (.row b') g' ⟨rfl, rfl⟩
      exact ⟨bs, kk, (hkeepS f' (Or.inl rfl) (by rw [h1]; rfl)).trans h1,
        (hkeepS _ (Or.inr rfl) (by rw [h2]; rfl)).trans h2, hinv, hrepS⟩
  · -- rep
    exact rep_keep hA ho hw (hreps k o ho)
      (fun _ g ⟨ex, hg⟩ => Or.inl ⟨g, ex ▸ (by rcases hg with rfl | rfl; exact hselfRd.1; exact hselfRd.2),
        ex ▸ AFree.row _ b _⟩)
      (fun _ h => h.elim)
  · -- ready
    by_cases hhit : b' = b ∧ V.elem k = t ∧ (V.ix k).strKey = some f
    · obtain ⟨rfl, _, hsk⟩ := hhit
      exact (V.ix k).rreadyStrWrite (V.key s k) m m' (rowP b') f N v' hsk (hA.ready k b' hb' hno) hrep' hpw
    · exact ready_keep hw (hA.ready k b' hb' hno)
        (V.noclash_of hN.subPref hwN hwI
          (fun _ g' ⟨_, hg'⟩ => V.notNest_of_name (hN.inlI k g' (Or.inr hg')) (hN.subI k g' (Or.inr hg')))
          (fun _ _ ⟨e, _⟩ => e ▸ V.objOk_row b')
          (fun x g ⟨e1, hg⟩ ⟨e3, hgrn⟩ => by
            have hbb : b' = b := by injection (e3.symm.trans e1)
            subst hbb
            have hek : V.elem k = t := V.live_apart hN.poolOrd hA.nodup hA.pempty hb' hb
            have hsk : (V.ix k).strKey = some f :=
              hN.strIxRn t f N hsf k hek (by rcases hg with rfl | rfl; exact Or.inl hgrn; exact Or.inr hgrn)
            exact hhit ⟨rfl, hek, hsk⟩))
  · -- room
    have hon := hw.agree (RS := fun y' g' => y' = o ∧ g' ∈ (V.ix k).on) ((hreps k o ho).mono (fun _ _ h => Or.inl h))
      (fun y' g' ⟨e1, hg'⟩ => by
        subst e1; exact (V.spec s k).repReadable (hA.rep k y' ho) _ (Or.inl ⟨y'.path, g', rfl,
          by rw [(V.ix k).on_eq]; exact hg', rfl⟩))
      (fun y' g' ⟨e1, _⟩ => by subst e1; exact V.owner_afree ho _ g')
    rw [(V.ix k).room_reads _ _ o.path (fun g hg => hon o g ⟨rfl, hg⟩)]
    exact hA.room k o ho
  · -- iblk
    have hon := hw.agree (RS := fun y' g' => y' = o ∧ g' ∈ (V.ix k).on) ((hreps k o ho).mono (fun _ _ h => Or.inl h))
      (fun y' g' ⟨e1, hg'⟩ => by
        subst e1; exact (V.spec s k).repReadable (hA.rep k y' ho) _ (Or.inl ⟨y'.path, g', rfl,
          by rw [(V.ix k).on_eq]; exact hg', rfl⟩))
      (fun y' g' ⟨e1, _⟩ => by subst e1; exact V.owner_afree ho _ g')
    rw [(V.ix k).blk_reads _ _ o.path (fun g hg => hon o g ⟨rfl, hg⟩)]
    exact hA.iblk k o ho
  · -- ary
    have hT := hA.ary c w hcw o' ho'
    have tn := hN.tnames c w hcw
    have hnc : NoClash WS
        (fun y' g' => y' = o' ∧ (g' = Tary.nF c ∨ g' = Tary.mF c ∨ g' = Tary.eF c)) :=
      V.noclash_of hN.subPref hwN hwI
        (fun _ g' ⟨_, hg'⟩ => V.notNest_of_name (tn g' hg').1 (tn g' hg').2.1)
        (fun _ _ ⟨e', _⟩ => e' ▸ V.taryOwner_objOk hN hcw ho')
        (fun _ g ⟨_, hg⟩ ⟨_, hf'⟩ => by
          have h := (hsd g hg).2.2.2.2.2 c w hcw
          rcases hf' with rfl | rfl | rfl
          · exact h.1 rfl
          · exact h.2.1 rfl
          · exact h.2.2 rfl)
    refine ary_keep hT hpw (fun w0 hw0 => ⟨fun g hg => ?_, fun b0 hB i hi => ⟨?_, fun z hz => ?_⟩⟩)
    · rcases hw0 with rfl | rfl <;>
        (cases e : (fldPath (rowP b) _).overlaps (fldPath o'.path g)
         · rfl
         · first
           | exact absurd (ofp_clash (.row b) o' f g e) (hnc (.row b) f o' g ⟨rfl, Or.inl rfl⟩ ⟨rfl, hg⟩)
           | exact absurd (ofp_clash (.row b) o' (Smallstr.cntF f) g e)
               (hnc (.row b) (Smallstr.cntF f) o' g ⟨rfl, Or.inr rfl⟩ ⟨rfl, hg⟩))
    · rcases hw0 with rfl | rfl
      · exact obj_fld_idx (x := .row b) (fun _ _ e => by cases e) f b0 i []
      · exact obj_fld_idx (x := .row b) (fun _ _ e => by cases e) (Smallstr.cntF f) b0 i []
    · rcases hw0 with rfl | rfl
      · exact obj_fld_idx (x := .row b) (fun _ _ e => by cases e) f b0 i z.1
      · exact obj_fld_idx (x := .row b) (fun _ _ e => by cases e) (Smallstr.cntF f) b0 i z.1
  · -- apart
    have k1 := aux_keep (hA.rep k o ho) ho hw ((hreps k o ho).mono (fun _ _ h => Or.inl h)) w
    have k2 := aux_keep (hA.rep k' o' ho') ho' hw ((hreps k' o' ho').mono (fun _ _ h => Or.inl h)) w
    exact hA.apart k o k' o' ho ho' hne w (k1.mp a1) (k2.mp a2)

/-! ## 4. Concrete `Smallstr` operations lifted to `V.Abs` -/

/-- **`<Elem>_<f>_Init(row)` on the view**: clears the string to `[]`, preserving `V.Abs`
and allocator state. -/
theorem str_init_abs (hN : V.NamesOk) {m : Mem} {s : State V.np V.ni} (hA : V.Abs m s)
    {t : Fin V.np} {b : Nat} {f : Ident} {N : Nat}
    (hb : b ∈ V.allLive s t) (hsf : (f, N) ∈ V.strFlds t)
    (hkey : ∀ k, V.elem k = t → (V.ix k).strKey = some f → ∀ o, b ∉ s.ix k o)
    (hlk : lookupFun p (Templates.Smallstr.names (V.pool t).elem f).init =
      .ok (Templates.Smallstr.initDef (Templates.Smallstr.names (V.pool t).elem f) (V.pool t).elem))
    (d : Nat) :
    ∃ m', callAt p d m (Templates.Smallstr.names (V.pool t).elem f).init [.ptr (rowP b)] = .ok (m', none) ∧
      V.Abs m' (s.setSVal (.row b) f []) ∧ m'.al = m.al ∧ m'.ah = m.ah ∧ m'.next = m.next := by
  obtain ⟨F, hAF⟩ := hA
  obtain ⟨bs, k, hArr, hCnt, hInv, _⟩ := hAF.sval t b hb f N hsf
  have hc := Smallstr.init_spec (owner := (V.pool t).elem) (fld := f) hlk hCnt d
  have hrep' := Smallstr.init_rep hArr hInv.size hCnt
  have hpw := Smallstr.init_writes (fld := f) m (rowP b) (.u8 0)
  have hfr' : (wrP m (rowP b) (Smallstr.cntF f) (.u8 0)).Fresh := (callAt_fresh hc).2 hAF.fresh
  refine ⟨wrP m (rowP b) (Smallstr.cntF f) (.u8 0), hc,
    ⟨F, str_write_frame hN hAF hb hsf hkey hrep' hpw hfr'⟩,
    wrP_al .., wrP_ah .., wrP_next ..⟩

/-- **`<Elem>_<f>_Add(row, c)` on the view**: updates the string via `Smallstr.addM N v c`
(appending `c` when `|v| < N`, clipping silently at capacity `N`), preserving `V.Abs`
and allocator state. -/
theorem str_add_abs (hN : V.NamesOk) {m : Mem} {s : State V.np V.ni} (hA : V.Abs m s)
    {t : Fin V.np} {b : Nat} {f : Ident} {N : Nat}
    (hN256 : N < 256) (hb : b ∈ V.allLive s t) (hsf : (f, N) ∈ V.strFlds t)
    (hkey : ∀ k, V.elem k = t → (V.ix k).strKey = some f → ∀ o, b ∉ s.ix k o)
    (hlk : lookupFun p (Templates.Smallstr.names (V.pool t).elem f).add =
      .ok (Templates.Smallstr.addDef (Templates.Smallstr.names (V.pool t).elem f) (V.pool t).elem f N))
    (c : UInt8) (d : Nat) :
    ∃ m', callAt p d m (Templates.Smallstr.names (V.pool t).elem f).add [.ptr (rowP b), .u8 c] = .ok (m', none) ∧
      V.Abs m' (s.setSVal (.row b) f (Smallstr.addM N (s.sval (.row b) f) c)) ∧
      m'.al = m.al ∧ m'.ah = m.ah ∧ m'.next = m.next := by
  obtain ⟨F, hAF⟩ := hA
  have hR := hAF.sval t b hb f N hsf
  obtain ⟨m', hc, hR', hpw⟩ := Smallstr.add_spec hlk hN256 hR c d
  have hfr' : m'.Fresh := (callAt_fresh hc).2 hAF.fresh
  have hnoAF : m'.al = m.al ∧ m'.ah = m.ah ∧ m'.next = m.next := by
    obtain ⟨bs, k, hArr, hCnt, hInv, _⟩ := hR
    have he := Smallstr.add_exec hlk hN256 hArr hCnt hInv c d
    rw [he] at hc; cases hc
    split
    · exact ⟨by simp [Smallstr.addMem, wrP_al], by simp [Smallstr.addMem, wrP_ah], by simp [Smallstr.addMem, wrP_next]⟩
    · exact ⟨rfl, rfl, rfl⟩
  exact ⟨m', hc, ⟨F, str_write_frame hN hAF hb hsf hkey hR' hpw hfr'⟩, hnoAF⟩

/-- **`<Elem>_<f>_SetStrptr(row, span)` on the view**: assigns `src.take N` (clipped to `N`),
preserving `V.Abs` and allocator state. -/
theorem str_setStrptr_abs (hN : V.NamesOk) {m : Mem} {s : State V.np V.ni} (hA : V.Abs m s)
    {t : Fin V.np} {b : Nat} {f : Ident} {N : Nat}
    (hN256 : N < 256) (hb : b ∈ V.allLive s t) (hsf : (f, N) ∈ V.strFlds t)
    (hkey : ∀ k, V.elem k = t → (V.ix k).strKey = some f → ∀ o, b ∉ s.ix k o)
    (hlk : lookupFun p (Templates.Smallstr.names (V.pool t).elem f).setStrptr =
      .ok (Templates.Smallstr.setStrptrDef (Templates.Smallstr.names (V.pool t).elem f) (V.pool t).elem f N))
    {P : Path} {off len : Nat} {src : Templates.Smallstr.Str}
    (hS : Smallstr.SpanRep m P off len src) (d : Nat) :
    ∃ m', callAt p d m (Templates.Smallstr.names (V.pool t).elem f).setStrptr
        [.ptr (rowP b), .span P off len] = .ok (m', none) ∧
      V.Abs m' (s.setSVal (.row b) f (Smallstr.setM N src)) ∧
      m'.al = m.al ∧ m'.ah = m.ah ∧ m'.next = m.next := by
  obtain ⟨F, hAF⟩ := hA
  have hR := hAF.sval t b hb f N hsf
  obtain ⟨m', hc, hR', hpw⟩ := Smallstr.setStrptr_spec hlk hN256 hR hS d
  have hfr' : m'.Fresh := (callAt_fresh hc).2 hAF.fresh
  have hnoAF : m'.al = m.al ∧ m'.ah = m.ah ∧ m'.next = m.next := by
    have hst : stmtNoAF (fun _ => false)
        (Templates.Smallstr.setStrptrDef (Templates.Smallstr.names (V.pool t).elem f) (V.pool t).elem f N).body = true := by
      simp [Templates.Smallstr.setStrptrDef, stmtNoAF]
    obtain ⟨fd, _, _, _, hlk', _, hex, rfl, _⟩ := callAt_inv hc
    rw [hlk] at hlk'; cases hlk'
    exact execStmt_noAF_closed (okCall := fun _ => false) (fun _ _ h => by cases h) hst hex
  exact ⟨m', hc, ⟨F, str_write_frame hN hAF hb hsf hkey hR' hpw hfr'⟩, hnoAF⟩

/-- Reading a tracked `Smallstr` length via its count byte `n_f`. -/
theorem str_cnt_read {m : Mem} {s : State V.np V.ni} (hA : V.Abs m s)
    {t : Fin V.np} {b : Nat} {f : Ident} {N : Nat}
    (hb : b ∈ V.allLive s t) (hsf : (f, N) ∈ V.strFlds t) :
    rdP m (rowP b) (Smallstr.cntF f) = some (.u8 (s.sval (.row b) f).length.toUInt8) ∧
      (s.sval (.row b) f).length ≤ N := by
  obtain ⟨F, hAF⟩ := hA
  have hR := hAF.sval t b hb f N hsf
  obtain ⟨bs, k, -, hC, hI, hv⟩ := hR
  have hlen : (s.sval (.row b) f).length = k.toNat := by
    rw [← hv, Smallstr.absRpascal_length hI]
  exact ⟨by rw [hlen]; simpa using hC, by have := hI.count; omega⟩

/-- Reading byte `i` of a tracked `Smallstr` field when `i < |s.sval (.row b) f|`. -/
theorem str_byte_read {m : Mem} {s : State V.np V.ni} (hA : V.Abs m s)
    {t : Fin V.np} {b : Nat} {f : Ident} {N : Nat}
    (hb : b ∈ V.allLive s t) (hsf : (f, N) ∈ V.strFlds t)
    {i : Nat} (hi : i < (s.sval (.row b) f).length) :
    ∃ bs : Templates.Smallstr.Str,
      rdP m (rowP b) f = some (.arr (bs.map .u8)) ∧
      i < bs.length ∧
      bs[i]? = some ((s.sval (.row b) f).getD i 0) := by
  obtain ⟨F, hAF⟩ := hA
  obtain ⟨bs, k, hArr, -, hI, hv⟩ := hAF.sval t b hb f N hsf
  have hlen : (s.sval (.row b) f).length = k.toNat := by
    rw [← hv, Smallstr.absRpascal_length hI]
  have hik : i < k.toNat := by omega
  have hlt : i < bs.length := by have := hI.size; have := hI.count; omega
  refine ⟨bs, hArr, hlt, ?_⟩
  rw [List.getD_eq_getElem?_getD, ← hv]
  simp only [Templates.Smallstr.absRpascal, List.getElem?_take_of_lt hik, List.getElem?_eq_getElem hlt,
    Option.getD_some]

/-! ## 5. Unique string-keyed `Thash.Find` lifted to `V.Abs` -/

private theorem find?_map_rowP_strGet {m : Mem} {s : State V.np V.ni} {F : Fin V.np → Obj → List Nat}
    (hAF : V.AbsF m s F) {t : Fin V.np} {kf : Ident} {N : Nat}
    (hsf : (kf, N) ∈ V.strFlds t) {rs : List Nat} (hlive : ∀ r ∈ rs, r ∈ V.allLive s t)
    (kstr : List UInt8) :
    (rs.map rowP).find? (fun r => decide (ThashStr.strGet kf m r = some kstr)) =
      (rs.find? (fun r => s.sval (.row r) kf == kstr)).map rowP := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
    have hrLive : r ∈ V.allLive s t := hlive r (List.mem_cons_self ..)
    have hsg : ThashStr.strGet kf m (rowP r) = some (s.sval (.row r) kf) :=
      strGet_of_smallstr_rep (hAF.sval t r hrLive kf N hsf)
    simp only [List.map_cons, List.find?_cons, hsg, Option.some.injEq]
    by_cases heq : s.sval (.row r) kf = kstr
    · simp [heq]
    · have hne : (s.sval (.row r) kf == kstr) = false := beq_false_of_ne heq
      simp [heq, hne, ih (fun r' hr' => hlive r' (List.mem_cons_of_mem _ hr'))]

/-- **Unique string-keyed `Thash.Find(o, span)` on the view**: for any span `kv` holding bytes
`kstr` (`ThashStr.KA m kv kstr`), returns the matching row in `s.ix k o` (or `NULL`). -/
theorem thashStr_find_span_abs (hN : V.NamesOk) {m : Mem} {s : State V.np V.ni} (hA : V.Abs m s)
    {k : Fin V.ni} {c : FieldCtx} {kf : Ident} {N : Nat} {o : Obj}
    (hc : V.ixc k = c) (hown : V.Owner s k o) (hsf : (kf, N) ∈ V.strFlds (V.elem k))
    (hrepOf : ∀ m' o' v', ((V.ix k).S (V.key s k)).Rep m' o' ((V.ix k).tv (V.key s k) v') →
      (ThashStr.strG c kf).Rep m' o' v')
    (hlkF : lookupFun p (c.fn "Find") = .ok (Thash.findStrDef c kf))
    (hlkH : lookupFun p (c.fn "Hash") = .ok (Thash.hashStrDef c))
    (hlkE : lookupFun p "span_eq" = .ok SpanLib.eqDef)
    {kv : Value} {kstr : List UInt8} (hka : ThashStr.KA m kv kstr) (d : Nat) :
    callAt p (d + 1) m (c.fn "Find") (argsV c o.path ++ [kv]) =
      .ok (m, some (encR ((s.ix k o).find? (fun r => s.sval (.row r) kf == kstr)))) := by
  obtain ⟨F, hAF⟩ := hA
  have hownAt : OwnerAt c o.path := hc ▸ V.ownerAt hN hown
  have hrep : (ThashStr.strG c kf).Rep m o.path ((s.ix k o).map rowP) :=
    hrepOf m o.path ((s.ix k o).map rowP) (hAF.rep k o hown)
  have hspec := ThashStr.find_spec hlkF hlkH hlkE hownAt hrep hka d
  rw [find?_map_rowP_strGet hAF hsf (fun r hr => hAF.live k o r hr) kstr] at hspec
  cases hfd : (s.ix k o).find? (fun r => s.sval (.row r) kf == kstr) <;>
    simpa [hfd, encR, RbtreeC.encPtr] using hspec

/-- A live row's tracked `Smallstr` field provides a valid `ThashStr.KA` span argument. -/
theorem str_ka_of_live {m : Mem} {s : State V.np V.ni} (hA : V.Abs m s)
    {t : Fin V.np} {b : Nat} {f : Ident} {N : Nat}
    (hb : b ∈ V.allLive s t) (hsf : (f, N) ∈ V.strFlds t) :
    ThashStr.KA m (.span (fldPath (rowP b) f) 0 (s.sval (.row b) f).length) (s.sval (.row b) f) := by
  obtain ⟨F, hAF⟩ := hA
  obtain ⟨bs, k, hArr, _, hI, hv⟩ := hAF.sval t b hb f N hsf
  have hlen : (s.sval (.row b) f).length = k.toNat := by
    rw [← hv, Smallstr.absRpascal_length hI]
  refine ⟨fldPath (rowP b) f, bs, 0, (s.sval (.row b) f).length, rfl, hArr, ?_, ?_, ?_⟩
  · have := hI.size; have := hI.count; omega
  · have := k.toNat_lt; omega
  · rw [hlen, ← hv]; rfl

end Amcc.View
