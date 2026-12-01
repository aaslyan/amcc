import Amcc.View.Footprint
import Amcc.CSubset.Wf

/-!
# Start State for CSubset Programs and the Generic Verified Store (`Amcc.View.Start`)

Closes the base case of the store contract: proves that the zero-initialised start
memory of a well-formed program `p` (all globals zeroed by `initGlobals p`, empty
heap, `next = 0`, empty allocation history, caller-supplied allocator `al` and host
`host`, and initial read-only environment `ro`) represents the empty database
`V.empty (V.rootFieldZero)` under `GAbs V`.

## Key definitions and theorems

* `startMem? p al host ro : Option Mem` and total `startMem p al host ro : Mem` —
  the CSubset start memory built from `initGlobals p`. When `p.ro = []` (true for
  every schema emitted by `genSchema`), `ro = []`; when `p.ro ≠ []`, `ro` is passed
  explicitly (note `GAbs V` depends only on mutable globals `m.glb`, while C17
  memory typing in `Amcc/Codegen/CStart.lean` constrains `ro` against `p.ro`).
* `initGlobals_of_wf` / `initRo_of_wf` — every well-formed program (`p.wf = true`)
  has defined `initGlobals p` and `initRo p`.
* `tyAtPath` / `getPath_zeroOfTy` — structural path-reading lemma on `zeroTable`
  and `zeroOfTy` that never materialises array replicates (`List.replicate`), so
  the decidable start-state check `V.startOkB` runs in O(1) per inline array
  regardless of array length.
* `startState V al : GState V` — the empty database `V.empty V.rootFieldZero` with
  allocator `al`, `ah = []`, `next = 0`.
* `V.startOkB : Bool` — decidable schema check (discharged by `decide` in every
  generated `<Stem>Store.lean`) verifying that every root-anchored pool, root value
  field, root-anchored index, and root-anchored `Tary` zero-initialises to the exact
  values expected by `abs_init`, and that every growing index has `roomZ = 0`.
* `gAbs_startMem` / `gAbs_startMem_ext` — `GAbs V (startMem q al host ro) (startState V al)`.
* `wfStartState` — `WfState V` built from `gAbs_startMem` and `gAbs_gWf`.
* `startState_empty` — every pool has empty live and free lists, every index is
  empty with no backing block and capacity `roomZ` (`0` for every growing index),
  and every `Tary` is empty with `ablk = none` and `amax = 0`.
-/

namespace Amcc.View

open CSubset Amcc.Logic Amcc.Gen

/-! ## 1. Structural zero-value lookups on `StructDef` layouts -/

/-- Follow a sequence of field and array-element steps inside a `CSubset.Ty`,
checking array bounds `i < n` without expanding `List.replicate`. -/
def tyAtPath (structs : List StructDef) : Ty → List PathStep → Option Ty
  | t, [] => some t
  | .strct sn, .fld f :: rest =>
    (structs.find? (·.name == sn)).bind fun sd =>
      (sd.fields.find? (·.1 == f)).bind fun fv =>
        tyAtPath structs fv.2 rest
  | .arr elem n, .idx i :: rest =>
    if i < n then tyAtPath structs elem rest else none
  | _, _ => none

/-- The zero `Value` of a scalar type. -/
def scalarZero : ScalarTy → Value
  | .u8   => .u8 0
  | .u32  => .u32 0
  | .u64  => .u64 0
  | .bool => .bool false

/-- The zero `Value` of a leaf storage type (scalar or pointer). -/
def leafZeroOfTy : Ty → Option Value
  | .scalar s => some (scalarZero s)
  | .ptr _    => some .null
  | _         => none

private theorem tyAtPath_append (structs : List StructDef) :
    ∀ (s₁ s₂ : List PathStep) {t t₁ t₂ : Ty},
      tyAtPath structs t s₁ = some t₁ →
      tyAtPath structs t₁ s₂ = some t₂ →
      tyAtPath structs t (s₁ ++ s₂) = some t₂
  | [], _, _, _, _, h₁, h₂ => by
    simp only [tyAtPath, Option.some.injEq] at h₁
    subst h₁; exact h₂
  | .fld f :: rest, s₂, t, t₁, t₂, h₁, h₂ => by
    cases t with
    | strct sn =>
      simp only [tyAtPath, List.cons_append] at h₁ ⊢
      cases hs : structs.find? (·.name == sn) with
      | none => simp [hs] at h₁
      | some sd =>
        simp only [hs, Option.bind_some] at h₁ ⊢
        cases hf : sd.fields.find? (·.1 == f) with
        | none => simp [hf] at h₁
        | some fv =>
          simp only [hf, Option.bind_some] at h₁ ⊢
          exact tyAtPath_append structs rest s₂ h₁ h₂
    | scalar _ | arr _ _ | ptr _ | span => simp [tyAtPath] at h₁
  | .idx i :: rest, s₂, t, t₁, t₂, h₁, h₂ => by
    cases t with
    | arr elem n =>
      simp only [tyAtPath, List.cons_append] at h₁ ⊢
      split at h₁
      · rename_i hi
        rw [if_pos hi]
        exact tyAtPath_append structs rest s₂ h₁ h₂
      · cases h₁
    | scalar _ | strct _ | ptr _ | span => simp [tyAtPath] at h₁

private theorem leafZeroOfTy_eq {tbl : Env} :
    ∀ {t : Ty} {zv v : Value},
      leafZeroOfTy t = some zv → zeroOfTy tbl t = some v → v = zv
  | .scalar s, _, _, hl, hz => by
    cases s <;> simp only [leafZeroOfTy, scalarZero, zeroOfTy, Option.some.injEq] at hl hz <;>
      exact hz.symm.trans hl
  | .ptr _, _, _, hl, hz => by
    simp only [leafZeroOfTy, zeroOfTy, Option.some.injEq] at hl hz
    exact hz.symm.trans hl
  | .strct _, _, _, hl, _ | .arr _ _, _, _, hl, _ | .span, _, _, hl, _ => by
    simp [leafZeroOfTy] at hl

/-! ## 2. Completeness of `zeroTable`, `initGlobals`, and `initRo` under `p.wf = true` -/

private theorem env_get?_append_some :
    ∀ {e ext : Env} {x : Ident} {v : Value},
      Env.get? e x = some v → Env.get? (e ++ ext) x = some v
  | [], _, _, _, h => by cases h
  | (k, w) :: rest, ext, x, v, h => by
    simp only [List.cons_append, Env.get?] at h ⊢
    by_cases hk : k = x
    · simp only [hk, ↓reduceIte] at h ⊢; exact h
    · simp only [hk, ↓reduceIte] at h ⊢; exact env_get?_append_some h

private theorem env_get?_append_none :
    ∀ {e ext : Env} {x : Ident},
      Env.get? e x = none → Env.get? (e ++ ext) x = Env.get? ext x
  | [], _, _, _ => rfl
  | (k, w) :: rest, ext, x, h => by
    simp only [List.cons_append, Env.get?] at h ⊢
    by_cases hk : k = x
    · simp only [hk, ↓reduceIte] at h; cases h
    · simp only [hk, ↓reduceIte] at h ⊢; exact env_get?_append_none h

private theorem env_get?_isSome_of_mem_fst :
    ∀ {e : Env} {x : Ident}, x ∈ e.map Prod.fst → (Env.get? e x).isSome = true
  | [], _, h => by cases h
  | (k, w) :: rest, x, h => by
    simp only [List.map_cons, List.mem_cons] at h
    simp only [Env.get?]
    by_cases hk : k = x
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      rcases h with rfl | hrest
      · exact absurd rfl hk
      · exact env_get?_isSome_of_mem_fst hrest

private theorem env_get?_none_of_not_mem_fst :
    ∀ {e : Env} {x : Ident}, x ∉ e.map Prod.fst → Env.get? e x = none
  | [], _, _ => rfl
  | (k, w) :: rest, x, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hne : k ≠ x := Ne.symm h.1
    simp only [Env.get?, hne, ↓reduceIte]
    exact env_get?_none_of_not_mem_fst h.2

private theorem zeroOfTy_append {tbl ext : Env} :
    ∀ {t : Ty} {v : Value}, zeroOfTy tbl t = some v → zeroOfTy (tbl ++ ext) t = some v
  | .scalar s, _, h => by cases s <;> exact h
  | .ptr _, _, h => h
  | .span, _, h => by cases h
  | .strct n, _, h => env_get?_append_some h
  | .arr a n, _, h => by
    simp only [zeroOfTy] at h ⊢
    cases ha : zeroOfTy tbl a with
    | none => simp [ha] at h
    | some va =>
      simp only [ha, Option.map_some] at h
      rw [zeroOfTy_append ha]
      exact h

private theorem mapM_fields_append {tbl ext : Env} :
    ∀ {fs : List (Ident × Ty)} {fvs : Env},
      fs.mapM (fun fv => (zeroOfTy tbl fv.2).map (fun v => (fv.1, v))) = some fvs →
      fs.mapM (fun fv => (zeroOfTy (tbl ++ ext) fv.2).map (fun v => (fv.1, v))) = some fvs
  | [], _, h => h
  | (f, t) :: rest, _, h => by
    simp only [List.mapM_cons, bind, Option.bind, Option.pure_def] at h ⊢
    cases hz : zeroOfTy tbl t with
    | none => simp [hz] at h
    | some v =>
      simp only [hz, Option.map_some] at h
      cases hr : rest.mapM (fun fv => (zeroOfTy tbl fv.2).map (fun v => (fv.1, v))) with
      | none => simp [hr] at h
      | some tl =>
        simp only [hr] at h
        rw [zeroOfTy_append hz, mapM_fields_append hr]
        exact h

private theorem zeroOfTy_isSome_of_deps {tbl : Env} :
    ∀ (t : Ty), Wf.Ty.sizesOk t = true →
      (∀ n ∈ Wf.Ty.layoutDeps t, (Env.get? tbl n).isSome = true) →
      ∃ v, zeroOfTy tbl t = some v
  | .scalar s, _, _ => by cases s <;> exact ⟨_, rfl⟩
  | .ptr _, _, _ => ⟨.null, rfl⟩
  | .span, hsz, _ => by simp [Wf.Ty.sizesOk] at hsz
  | .strct n, _, hdeps =>
    Option.isSome_iff_exists.mp (hdeps n (List.mem_cons_self ..))
  | .arr a m, hsz, hdeps => by
    simp only [Wf.Ty.sizesOk, Bool.and_eq_true] at hsz
    obtain ⟨v, hv⟩ := zeroOfTy_isSome_of_deps a hsz.2 hdeps
    exact ⟨.arr (List.replicate m v), by simp [zeroOfTy, hv]⟩

private theorem mapM_fields_isSome {tbl : Env} :
    ∀ (fs : List (Ident × Ty)),
      (∀ fv ∈ fs, ∃ v, zeroOfTy tbl fv.2 = some v) →
      ∃ fvs, fs.mapM (fun fv => (zeroOfTy tbl fv.2).map (fun v => (fv.1, v))) = some fvs
  | [], _ => ⟨[], rfl⟩
  | (f, t) :: rest, h => by
    obtain ⟨v, hv⟩ := h (f, t) (List.mem_cons_self ..)
    obtain ⟨tl, htl⟩ := mapM_fields_isSome rest (fun fv hfv => h fv (List.mem_cons_of_mem _ hfv))
    exact ⟨(f, v) :: tl, by simp [List.mapM_cons, bind, Option.bind, hv, htl]⟩

private theorem mapM_globals_isSome {tbl : Env} :
    ∀ (gs : List GlobalDef),
      (∀ g ∈ gs, ∃ v, zeroOfTy tbl g.ty = some v) →
      ∃ env, gs.mapM (fun g => (zeroOfTy tbl g.ty).map (fun v => (g.name, v))) = some env
  | [], _ => ⟨[], rfl⟩
  | g :: rest, h => by
    obtain ⟨v, hv⟩ := h g (List.mem_cons_self ..)
    obtain ⟨tl, htl⟩ := mapM_globals_isSome rest (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))
    exact ⟨(g.name, v) :: tl, by simp [List.mapM_cons, bind, Option.bind, hv, htl]⟩

private theorem layoutDeps_subset_allStructs :
    ∀ (t : Ty) {n : Ident}, n ∈ Wf.Ty.layoutDeps t → n ∈ Wf.Ty.allStructs t
  | .scalar _, _, h => by cases h
  | .ptr _, _, h => by cases h
  | .span, _, h => by cases h
  | .strct _, _, h => h
  | .arr a _, _, h => layoutDeps_subset_allStructs a h

private theorem flatMap_eq_nil_iff' {α β : Type} {xs : List α} {f : α → List β} :
    xs.flatMap f = [] ↔ ∀ x ∈ xs, f x = [] := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.append_eq_nil_iff, ih, List.mem_cons, forall_eq_or_imp]

private theorem distinct_pairwise' {what : String} {xs : List Ident}
    (h : Wf.distinct what xs = []) : xs.Pairwise (· ≠ ·) := by
  unfold Wf.distinct at h
  have hd : Wf.dups xs = [] := by
    cases h1 : Wf.dups xs with
    | nil => rfl
    | cons _ _ => rw [h1] at h; cases h
  exact dups_eq_nil_iff.mp hd

private theorem wf_check_structs_globals {p : Program} (hwf : p.wf = true) :
    Wf.checkStructs p.structs = [] ∧ Wf.checkGlobals p.structs p.globals p.ro = [] := by
  have hchk : Wf.check p = [] := List.isEmpty_iff.mp hwf
  unfold Wf.check at hchk
  simp only [List.append_eq_nil_iff] at hchk
  exact ⟨hchk.1.1.1, hchk.1.1.2⟩

private theorem checkStructs_props {ss : List StructDef} (h : Wf.checkStructs ss = []) :
    (ss.map StructDef.name).Pairwise (· ≠ ·) ∧
    ∀ {i : Nat} {sd : StructDef}, ss[i]? = some sd →
      ∀ fv ∈ sd.fields,
        Wf.Ty.sizesOk fv.2 = true ∧
        ∀ n ∈ Wf.Ty.layoutDeps fv.2, n ∈ (ss.take i).map StructDef.name := by
  unfold Wf.checkStructs at h
  obtain ⟨hdist, hrest⟩ := List.append_eq_nil_iff.mp h
  refine ⟨distinct_pairwise' hdist, ?_⟩
  intro i sd hget fv hfv
  have hmem : (sd, i) ∈ ss.zipIdx := by
    have hzg : ss.zipIdx[i]? = some (sd, i) := by simp [List.getElem?_zipIdx, hget]
    exact List.mem_of_getElem? hzg
  have hsd := (flatMap_eq_nil_iff'.mp hrest) (sd, i) hmem
  have hfields := (List.append_eq_nil_iff.mp hsd).2
  have hfv0 := (flatMap_eq_nil_iff'.mp hfields) fv hfv
  simp only [List.append_eq_nil_iff] at hfv0
  obtain ⟨⟨hsz, _⟩, hdep⟩ := hfv0
  refine ⟨?_, ?_⟩
  · cases hs : Wf.Ty.sizesOk fv.2 <;> simp [hs] at hsz; rfl
  · intro n hn
    have hn0 := (flatMap_eq_nil_iff'.mp hdep) n hn
    cases hc : ((ss.take i).map StructDef.name).contains n
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hn0; cases hn0
    · obtain ⟨m, hm, hbeq⟩ := List.contains_iff_exists_mem_beq.mp hc
      exact (eq_of_beq hbeq) ▸ hm

private theorem checkGlobals_props {ss : List StructDef} {gs ros : List GlobalDef}
    (h : Wf.checkGlobals ss gs ros = []) :
    ∀ g ∈ Wf.allGlobals gs ros,
      Wf.Ty.sizesOk g.ty = true ∧
      ∀ n ∈ Wf.Ty.allStructs g.ty, n ∈ ss.map StructDef.name := by
  unfold Wf.checkGlobals at h
  have hall := (List.append_eq_nil_iff.mp h).2
  intro g hg
  have hg0 := (flatMap_eq_nil_iff'.mp hall) g hg
  obtain ⟨hsz, hallS⟩ := List.append_eq_nil_iff.mp hg0
  refine ⟨?_, ?_⟩
  · cases hs : Wf.Ty.sizesOk g.ty <;> simp [hs] at hsz; rfl
  · intro n hn
    have hn0 := (flatMap_eq_nil_iff'.mp hallS) n hn
    cases hc : (ss.map StructDef.name).contains n
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hn0; cases hn0
    · obtain ⟨m, hm, hbeq⟩ := List.contains_iff_exists_mem_beq.mp hc
      exact (eq_of_beq hbeq) ▸ hm

private theorem pairwise_not_mem_take {α : Type} {xs : List α} (hpw : xs.Pairwise (· ≠ ·))
    {k : Nat} (hk : k < xs.length) : xs[k] ∉ xs.take k := by
  intro hmem
  obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
  have hil : i < k := by rw [List.length_take] at hi; omega
  have hget : xs[i] = xs[k] := by
    have h1 : (xs.take k)[i] = xs[i] := List.getElem_take
    exact h1.symm.trans heq
  have hne : xs[i] ≠ xs[k] := (List.pairwise_iff_getElem.mp hpw) i k (by omega) hk hil
  exact hne hget

private theorem zeroTable_prefix {ss : List StructDef} (hchkS : Wf.checkStructs ss = []) :
    ∀ k, k ≤ ss.length →
      (zeroTable (ss.take k)).map Prod.fst = (ss.take k).map StructDef.name ∧
      ∀ sd ∈ ss.take k, ∃ fvs,
        Env.get? (zeroTable (ss.take k)) sd.name = some (.strct fvs) ∧
        sd.fields.mapM (fun fv => (zeroOfTy (zeroTable (ss.take k)) fv.2).map (fun v => (fv.1, v))) = some fvs := by
  obtain ⟨hpw, hfields⟩ := checkStructs_props hchkS
  intro k
  induction k with
  | zero => intro _; exact ⟨rfl, fun _ h => by cases h⟩
  | succ k ih =>
    intro hle
    have hlt : k < ss.length := Nat.lt_of_succ_le hle
    obtain ⟨hnames, hrecs⟩ := ih (Nat.le_of_lt hlt)
    let sd := ss[k]
    have hget : ss[k]? = some sd := List.getElem?_eq_getElem hlt
    have htake : ss.take (k + 1) = ss.take k ++ [sd] := List.take_add_one (l := ss) (i := k) ▸ by
      simp [hget, sd]
    have hstep : zeroTable (ss.take (k + 1)) =
        match sd.fields.mapM (fun fv => (zeroOfTy (zeroTable (ss.take k)) fv.2).map (fun v => (fv.1, v))) with
        | some fvs => zeroTable (ss.take k) ++ [(sd.name, .strct fvs)]
        | none     => zeroTable (ss.take k) := by
      unfold zeroTable
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rfl
    have hfield_some : ∀ fv ∈ sd.fields, ∃ v, zeroOfTy (zeroTable (ss.take k)) fv.2 = some v := by
      intro fv hfv
      obtain ⟨hsz, hdep⟩ := hfields hget fv hfv
      exact zeroOfTy_isSome_of_deps fv.2 hsz fun n hn =>
        env_get?_isSome_of_mem_fst (hnames.symm ▸ hdep n hn)
    obtain ⟨fvs, hfvs⟩ := mapM_fields_isSome sd.fields hfield_some
    have htbl : zeroTable (ss.take (k + 1)) = zeroTable (ss.take k) ++ [(sd.name, .strct fvs)] := by
      rw [hstep, hfvs]
    have hnotmem : sd.name ∉ (zeroTable (ss.take k)).map Prod.fst := by
      rw [hnames]
      have h1 := pairwise_not_mem_take hpw (k := k) (by simpa using hlt)
      simpa [sd, List.map_take] using h1
    refine ⟨?_, ?_⟩
    · rw [htbl, htake, List.map_append, List.map_append, hnames]; rfl
    · intro sd' hsd'
      rw [htake, List.mem_append, List.mem_singleton] at hsd'
      rcases hsd' with hprev | rfl
      · obtain ⟨fvs', hget', hmap'⟩ := hrecs sd' hprev
        exact ⟨fvs', htbl ▸ env_get?_append_some hget', htbl ▸ mapM_fields_append hmap'⟩
      · refine ⟨fvs, ?_, htbl ▸ mapM_fields_append hfvs⟩
        rw [htbl, env_get?_append_none (env_get?_none_of_not_mem_fst hnotmem)]
        simp [Env.get?]

/-- Every struct in a well-formed struct list is present in `zeroTable ss` with its
fieldwise zero values. -/
theorem zeroTable_complete {ss : List StructDef} (hchkS : Wf.checkStructs ss = []) :
    (zeroTable ss).map Prod.fst = ss.map StructDef.name ∧
    ∀ sd ∈ ss, ∃ fvs,
      Env.get? (zeroTable ss) sd.name = some (.strct fvs) ∧
      sd.fields.mapM (fun fv => (zeroOfTy (zeroTable ss) fv.2).map (fun v => (fv.1, v))) = some fvs := by
  have h := zeroTable_prefix hchkS ss.length (Nat.le_refl _)
  simpa [List.take_length] using h

private theorem getStep_mapM_fields {tbl : Env} :
    ∀ {fs : List (Ident × Ty)} {fvs : Env} {f : Ident} {ft : Ty},
      fs.mapM (fun fv => (zeroOfTy tbl fv.2).map (fun v => (fv.1, v))) = some fvs →
      fs.find? (·.1 == f) = some (f, ft) →
      ∃ v, Env.get? fvs f = some v ∧ zeroOfTy tbl ft = some v
  | [], _, _, _, _, hf => by simp at hf
  | (k, t) :: rest, _, f, ft, hm, hf => by
    simp only [List.mapM_cons, bind, Option.bind, Option.pure_def] at hm
    cases hz : zeroOfTy tbl t with
    | none => simp [hz] at hm
    | some v =>
      simp only [hz, Option.map_some] at hm
      cases hr : rest.mapM (fun fv => (zeroOfTy tbl fv.2).map (fun v => (fv.1, v))) with
      | none => simp [hr] at hm
      | some tl =>
        simp only [hr, Option.some.injEq] at hm
        subst hm
        simp only [List.find?] at hf
        by_cases hk : k = f
        · subst hk
          simp only [beq_self_eq_true, Option.some.injEq, Prod.mk.injEq, true_and] at hf
          subst hf
          exact ⟨v, by simp [Env.get?], hz⟩
        · have hne : (k == f) = false := beq_false_of_ne hk
          simp only [hne] at hf
          simp only [Env.get?, hk, ↓reduceIte]
          exact getStep_mapM_fields hr hf

private theorem get?_mapM_globals {tbl : Env} :
    ∀ {gs : List GlobalDef} {env : Env} {g : Ident} {gd : GlobalDef},
      gs.mapM (fun d => (zeroOfTy tbl d.ty).map (fun v => (d.name, v))) = some env →
      gs.find? (·.name == g) = some gd →
      ∃ v, Env.get? env g = some v ∧ zeroOfTy tbl gd.ty = some v
  | [], _, _, _, _, hf => by simp at hf
  | d :: rest, _, g, gd, hm, hf => by
    simp only [List.mapM_cons, bind, Option.bind, Option.pure_def] at hm
    cases hz : zeroOfTy tbl d.ty with
    | none => simp [hz] at hm
    | some v =>
      simp only [hz, Option.map_some] at hm
      cases hr : rest.mapM (fun d => (zeroOfTy tbl d.ty).map (fun v => (d.name, v))) with
      | none => simp [hr] at hm
      | some tl =>
        simp only [hr, Option.some.injEq] at hm
        subst hm
        simp only [List.find?] at hf
        by_cases hk : d.name = g
        · subst hk
          simp only [beq_self_eq_true, Option.some.injEq] at hf
          subst hf
          exact ⟨v, by simp [Env.get?], hz⟩
        · have hne : (d.name == g) = false := beq_false_of_ne hk
          simp only [hne] at hf
          simp only [Env.get?, hk, ↓reduceIte]
          exact get?_mapM_globals hr hf

/-- Reading any valid structural path `steps` out of a zero-initialised value of
type `t` yields the zero-initialised value of the target type `t'`. -/
theorem getPath_zeroOfTy {ss : List StructDef} (hchkS : Wf.checkStructs ss = []) :
    ∀ (steps : List PathStep) {t t' : Ty} {v : Value},
      zeroOfTy (zeroTable ss) t = some v →
      tyAtPath ss t steps = some t' →
      ∃ v', v.getPath steps = some v' ∧ zeroOfTy (zeroTable ss) t' = some v'
  | [], _, _, v, hz, ht => by
    simp only [tyAtPath, Option.some.injEq] at ht
    subst ht
    exact ⟨v, rfl, hz⟩
  | .fld f :: rest, t, t', v, hz, ht => by
    cases t with
    | strct sn =>
      simp only [tyAtPath] at ht
      cases hs : ss.find? (·.name == sn) with
      | none => simp [hs] at ht
      | some sd =>
        simp only [hs, Option.bind_some] at ht
        cases hf : sd.fields.find? (·.1 == f) with
        | none => simp [hf] at ht
        | some fv =>
          simp only [hf, Option.bind_some] at ht
          have hsn : sd.name = sn := by
            have hbeq := List.find?_some hs; simp only at hbeq; exact eq_of_beq hbeq
          have hfn : fv.1 = f := by
            have hbeq := List.find?_some hf; simp only at hbeq; exact eq_of_beq hbeq
          obtain ⟨fvs, hget, hmap⟩ := (zeroTable_complete hchkS).2 sd (List.mem_of_find?_eq_some hs)
          rw [hsn] at hget
          simp only [zeroOfTy] at hz
          rw [hget] at hz
          cases hz
          have hf' : sd.fields.find? (·.1 == f) = some (f, fv.2) := by
            rcases fv with ⟨k, ft⟩; dsimp only at hfn; subst hfn; exact hf
          obtain ⟨vf, hvf, hzf⟩ := getStep_mapM_fields hmap hf'
          obtain ⟨v', hv', hzv'⟩ := getPath_zeroOfTy hchkS rest hzf ht
          exact ⟨v', by simp only [Value.getPath, Value.getStep, hvf]; exact hv', hzv'⟩
    | scalar _ | arr _ _ | ptr _ | span => simp [tyAtPath] at ht
  | .idx i :: rest, t, t', v, hz, ht => by
    cases t with
    | arr elem n =>
      simp only [tyAtPath] at ht
      split at ht
      · rename_i hi
        simp only [zeroOfTy] at hz
        cases he : zeroOfTy (zeroTable ss) elem with
        | none => simp [he] at hz
        | some ve =>
          simp only [he, Option.map_some, Option.some.injEq] at hz
          subst hz
          obtain ⟨v', hv', hzv'⟩ := getPath_zeroOfTy hchkS rest he ht
          refine ⟨v', ?_, hzv'⟩
          simp only [Value.getPath, Value.getStep, List.getElem?_replicate, hi, ↓reduceIte]
          exact hv'
      · cases ht
    | scalar _ | strct _ | ptr _ | span => simp [tyAtPath] at ht

/-- Every well-formed program has defined `initGlobals p`. -/
theorem initGlobals_of_wf {p : Program} (hwf : p.wf = true) :
    ∃ glb, initGlobals p = some glb := by
  obtain ⟨hchkS, hchkG⟩ := wf_check_structs_globals hwf
  have hnames := (zeroTable_complete hchkS).1
  have hgProps := checkGlobals_props hchkG
  unfold initGlobals
  apply mapM_globals_isSome
  intro g hg
  have hmem : g ∈ Wf.allGlobals p.globals p.ro := by
    cases hro : p.ro with
    | nil => simpa [Wf.allGlobals, hro] using hg
    | cons _ _ => exact List.mem_append_left _ hg
  obtain ⟨hsz, hallS⟩ := hgProps g hmem
  exact zeroOfTy_isSome_of_deps g.ty hsz fun n hn =>
    env_get?_isSome_of_mem_fst (hnames.symm ▸ hallS n (layoutDeps_subset_allStructs g.ty hn))

/-- Every well-formed program has defined `initRo p`. -/
theorem initRo_of_wf {p : Program} (hwf : p.wf = true) :
    ∃ ro, initRo p = some ro := by
  obtain ⟨hchkS, hchkG⟩ := wf_check_structs_globals hwf
  have hnames := (zeroTable_complete hchkS).1
  have hgProps := checkGlobals_props hchkG
  unfold initRo
  apply mapM_globals_isSome
  intro g hg
  have hmem : g ∈ Wf.allGlobals p.globals p.ro := by
    cases hro : p.ro with
    | nil => rw [hro] at hg; cases hg
    | cons _ _ => rw [hro] at hg; exact List.mem_append_right _ hg
  obtain ⟨hsz, hallS⟩ := hgProps g hmem
  exact zeroOfTy_isSome_of_deps g.ty hsz fun n hn =>
    env_get?_isSome_of_mem_fst (hnames.symm ▸ hallS n (layoutDeps_subset_allStructs g.ty hn))

end Amcc.View

namespace Amcc.View.GStore

open CSubset Amcc.Logic Amcc.Gen Amcc.View

/-! ## 3. Start memory and start store state -/

/-- Start memory of a CSubset program `p` (partial when `initGlobals p` fails;
always `some` when `p.wf = true`).

Read-only globals `ro` default to `[]`, which is exact whenever `p.ro = []`
(true for every schema generated by `genSchema`). If a program declares read-only
globals (`p.ro ≠ []`), pass the kernel-populated environment `ro` explicitly. -/
def startMem? (p : Program) (al : Alloc := Alloc.always)
    (host : Host := Host.none) (ro : Env := []) : Option Mem :=
  (initGlobals p).map fun glb =>
    { glb := glb, hp := [], next := 0, tr := [], host := host, ah := [], al := al, ro := ro }

/-- Total start memory of a CSubset program `p`: globals zero-initialised by
`initGlobals p`, empty heap, `next = 0`, empty trace and allocation history,
with allocator `al`, host `host`, and initial read-only environment `ro`. -/
def startMem (p : Program) (al : Alloc := Alloc.always)
    (host : Host := Host.none) (ro : Env := []) : Mem :=
  { glb  := (initGlobals p).getD []
  , hp   := []
  , next := 0
  , tr   := []
  , host := host
  , ah   := []
  , al   := al
  , ro   := ro }

theorem startMem?_eq_some_of_wf {p : Program} (hwf : p.wf = true)
    (al : Alloc := Alloc.always) (host : Host := Host.none) (ro : Env := []) :
    startMem? p al host ro = some (startMem p al host ro) := by
  obtain ⟨glb, hglb⟩ := initGlobals_of_wf hwf
  simp [startMem?, startMem, hglb]

theorem initGlobals_eq_startMem_glb {p : Program} (hwf : p.wf = true)
    (al : Alloc := Alloc.always) (host : Host := Host.none) (ro : Env := []) :
    initGlobals p = some (startMem p al host ro).glb := by
  obtain ⟨glb, hglb⟩ := initGlobals_of_wf hwf
  simp [startMem, hglb]

theorem startMem_fresh (p : Program) (al : Alloc := Alloc.always)
    (host : Host := Host.none) (ro : Env := []) :
    (startMem p al host ro).Fresh :=
  fun _ _ => rfl

theorem startMem_eq_of_layout {p q : Program}
    (hs : q.structs = p.structs) (hg : q.globals = p.globals)
    (al : Alloc := Alloc.always) (host : Host := Host.none) (ro : Env := []) :
    startMem q al host ro = startMem p al host ro := by
  simp [startMem, initGlobals, hs, hg]

theorem startMem?_eq_of_layout {p q : Program}
    (hs : q.structs = p.structs) (hg : q.globals = p.globals)
    (al : Alloc := Alloc.always) (host : Host := Host.none) (ro : Env := []) :
    startMem? q al host ro = startMem? p al host ro := by
  simp [startMem?, initGlobals, hs, hg]

/-- The zero value of a root global field `f` of `V`, computed structurally from
the declared type of global `V.g` in `p`. -/
def _root_.Amcc.View.VSch.rootFieldZero {p : Program} (V : VSch p) (f : Ident) : Value :=
  match (p.globals.find? (·.name == V.g)).bind fun gd =>
          (tyAtPath p.structs gd.ty [.fld f]).bind leafZeroOfTy with
  | some v => v
  | none   => .null

/-- The zero value of any root-anchored object's field `f` of `V` (the root global,
an element of a root inline array, or a root embedded struct), computed structurally
from `p.globals` and `p.structs`. -/
def _root_.Amcc.View.VSch.rootFieldZeroAt {p : Program} (V : VSch p) (y : Obj) (f : Ident) : Value :=
  match y with
  | .glob g =>
    if g == V.g then V.rootFieldZero f else .null
  | .inl (.glob g) a i =>
    if g == V.g then
      match (p.globals.find? (·.name == V.g)).bind fun gd =>
              (tyAtPath p.structs gd.ty [.fld a, .idx i, .fld f]).bind leafZeroOfTy with
      | some v => v
      | none   => .null
    else .null
  | .sub (.glob g) f1 fs =>
    if g == V.g then
      match (p.globals.find? (·.name == V.g)).bind fun gd =>
              (tyAtPath p.structs gd.ty (.fld f1 :: fs.map .fld ++ [.fld f])).bind leafZeroOfTy with
      | some v => v
      | none   => .null
    else .null
  | _ => .null

/-- Start generic-store state: empty database with the root's zero values
(including root inline-array and root embedded-struct fields), allocator `al`,
empty allocation history, and `next = 0`. -/
def startState {p : Program} (V : VSch p) (al : Alloc := Alloc.always) : GState V where
  db   := V.emptyAt V.rootFieldZeroAt
  al   := al
  ah   := []
  next := 0

/-! ## 4. Decidable start-state check (`V.startOkB`) -/

/-- Type of a root-anchored owner object inside the root global of type `gty`
(for `rootInl f n`, returns the element type once `n ≤ m`, O(1) in `n`). -/
def rootOwnerTy {np : Nat} (structs : List StructDef) (gty : Ty) : Own np → Option Ty
  | .root         => some gty
  | .rootInl f n  =>
    match tyAtPath structs gty [.fld f] with
    | some (.arr elem m) => if n ≤ m then some elem else none
    | _                  => none
  | .rootSub f fs => tyAtPath structs gty (.fld f :: fs.map .fld)
  | .rows _ | .inl _ _ _ | .sub _ _ _ => none

/-- Check that field `f` of an owner of type `oty` has leaf zero value `v`. -/
def fieldZeroMatches (structs : List StructDef) (oty : Ty) (f : Ident) (v : Value) : Bool :=
  match (tyAtPath structs oty [.fld f]).bind leafZeroOfTy with
  | some zv => valEqB zv v
  | none    => false

/-- Check a list of expected `(field, zeroValue)` pairs on every root-anchored
owner kind `w` (vacuously `true` for row-owned kinds, which have no owners at start). -/
def rootOwnFieldsOk {np : Nat} (structs : List StructDef) (gty : Ty) (w : Own np)
    (reqs : List (Ident × Value)) : Bool :=
  match w with
  | .root | .rootInl _ _ | .rootSub _ _ =>
    match rootOwnerTy structs gty w with
    | some oty => reqs.all fun x => fieldZeroMatches structs oty x.1 x.2
    | none     => false
  | .rows _ | .inl _ _ _ | .sub _ _ _ => true

/-- **Decidable start-state check** on a schema view `V : VSch p`, discharged by
`decide` in every generated `<Stem>Store.lean`. Checks:
1. the root global `V.g` is declared in `p.globals`;
2. every root-anchored pool's free-list head zero-initialises to `.null`;
3. every declared root value field `f ∈ V.rootVals` has a leaf zero value;
4. every root-anchored index's owner zero fields match `(V.ix k).oz`;
5. every root-anchored `Tary`'s owner zero fields match `Empty.taryZ c`;
6. every growing index (`noGrow = false`) starts with `roomZ = 0`. -/
def _root_.Amcc.View.VSch.startOkB {p : Program} (V : VSch p) : Bool :=
  match p.globals.find? (·.name == V.g) with
  | none => false
  | some gd =>
    let gty := gd.ty
    (List.finRange V.np).all (fun t =>
      rootOwnFieldsOk p.structs gty (V.poolOwn t) [(Tpool.freeF (V.pool t), .null)]) &&
    V.rootVals.all (fun f =>
      ((tyAtPath p.structs gty [.fld f]).bind leafZeroOfTy).isSome) &&
    V.rootInls.all (fun an =>
      match rootOwnerTy (np := V.np) p.structs gty (.rootInl an.1 an.2) with
      | some ety => (V.rootInlVals an.1).all fun f =>
          ((tyAtPath p.structs ety [.fld f]).bind leafZeroOfTy).isSome
      | none => (V.rootInlVals an.1).isEmpty) &&
    V.rootSubs.all (fun ch =>
      match ch with
      | f1 :: fs =>
        match rootOwnerTy (np := V.np) p.structs gty (.rootSub f1 fs) with
        | some sty => (V.rootSubVals ch).all fun f =>
            ((tyAtPath p.structs sty [.fld f]).bind leafZeroOfTy).isSome
        | none => (V.rootSubVals ch).isEmpty
      | [] => true) &&
    (List.finRange V.ni).all (fun k =>
      rootOwnFieldsOk p.structs gty (V.own k) (V.ix k).oz) &&
    V.tarys.all (fun cw =>
      rootOwnFieldsOk p.structs gty cw.2 ((Empty.taryZ cw.1).map fun x => (x.1, x.2.val))) &&
    (List.finRange V.ni).all (fun k =>
      (V.ix k).noGrow || (V.ix k).roomZ == 0)

/-! ## 5. Soundness: `startOkB = true` implies `GAbs` at start -/

private theorem rdP_startMem_of_tyAtPath {p : Program} {V : VSch p}
    (hwf : p.wf = true) {gd : GlobalDef} (hgd : p.globals.find? (·.name == V.g) = some gd)
    {steps : List PathStep} {f : Ident} {t' : Ty} {zv : Value}
    (hty : tyAtPath p.structs gd.ty (steps ++ [.fld f]) = some t')
    (hlz : leafZeroOfTy t' = some zv)
    (al : Alloc) (host : Host) (ro : Env) :
    rdP (startMem p al host ro) ⟨.glob V.g, steps⟩ f = some zv := by
  obtain ⟨hchkS, _⟩ := wf_check_structs_globals hwf
  obtain ⟨glb, hglb⟩ := initGlobals_of_wf hwf
  obtain ⟨gv, hgv, hzgv⟩ := get?_mapM_globals hglb hgd
  obtain ⟨v', hv', hzv'⟩ := getPath_zeroOfTy hchkS (steps ++ [.fld f]) hzgv hty
  have hveq : v' = zv := leafZeroOfTy_eq hlz hzv'
  subst hveq
  simp only [rdP, readMem, fldPath, Root.isRo, Bool.false_eq_true, ↓reduceIte,
    Store.readPath, Store.rootVal, Mem.toStore, startMem, hglb, Option.getD_some, hgv, hv']

private theorem rdP_of_rootOwnFieldsOk {p : Program} {V : VSch p}
    (hwf : p.wf = true) {gd : GlobalDef} (hgd : p.globals.find? (·.name == V.g) = some gd)
    {w : Own V.np} {reqs : List (Ident × Value)}
    (hok : rootOwnFieldsOk p.structs gd.ty w reqs = true)
    {o : Obj} (ho : V.OwnerK (V.emptyAt V.rootFieldZeroAt) w o)
    {x : Ident × Value} (hx : x ∈ reqs)
    (al : Alloc) (host : Host) (ro : Env) :
    rdP (startMem p al host ro) o.path x.1 = some x.2 := by
  have hcheck : ∀ {oty : Ty} {steps : List PathStep},
      o.path = ⟨.glob V.g, steps⟩ →
      tyAtPath p.structs gd.ty steps = some oty →
      fieldZeroMatches p.structs oty x.1 x.2 = true →
      rdP (startMem p al host ro) o.path x.1 = some x.2 := by
    intro oty steps hpath htyo hfm
    unfold fieldZeroMatches at hfm
    cases htf : tyAtPath p.structs oty [.fld x.1] with
    | none => simp [htf] at hfm
    | some ft =>
      simp only [htf, Option.bind_some] at hfm
      cases hlz : leafZeroOfTy ft with
      | none => simp [hlz] at hfm
      | some zv =>
        simp only [hlz] at hfm
        have hzv : zv = x.2 := valEqB_eq hfm
        subst hzv
        rw [hpath]
        exact rdP_startMem_of_tyAtPath hwf hgd (tyAtPath_append p.structs steps [.fld x.1] htyo htf) hlz al host ro
  cases w with
  | root =>
    simp only [VSch.OwnerK] at ho
    subst ho
    simp only [rootOwnFieldsOk, rootOwnerTy, List.all_eq_true] at hok
    exact hcheck rfl rfl (hok x hx)
  | rootInl a n =>
    obtain ⟨i, hi, rfl⟩ := ho
    simp only [rootOwnFieldsOk, rootOwnerTy] at hok
    cases hta : tyAtPath p.structs gd.ty [.fld a] with
    | none => simp [hta] at hok
    | some aty =>
      rw [hta] at hok
      cases aty with
      | arr elem m =>
        simp only at hok
        by_cases hle : n ≤ m
        · rw [if_pos hle] at hok
          have hfm := List.all_eq_true.mp hok x hx
          have htyo : tyAtPath p.structs gd.ty [.fld a, .idx i] = some elem :=
            tyAtPath_append p.structs [.fld a] [.idx i] hta (by simp [tyAtPath, Nat.lt_of_lt_of_le hi hle])
          exact hcheck rfl htyo hfm
        · rw [if_neg hle] at hok; simp at hok
      | scalar _ | strct _ | ptr _ | span => simp at hok
  | rootSub a as =>
    simp only [VSch.OwnerK] at ho
    subst ho
    simp only [rootOwnFieldsOk, rootOwnerTy] at hok
    cases hts : tyAtPath p.structs gd.ty (.fld a :: as.map .fld) with
    | none => simp [hts] at hok
    | some sty =>
      rw [hts] at hok
      exact hcheck rfl hts (List.all_eq_true.mp hok x hx)
  | rows t =>
    obtain ⟨b, hb, _⟩ := ho
    simp at hb
  | inl t _ _ =>
    obtain ⟨b, hb, _⟩ := ho
    simp at hb
  | sub t _ _ =>
    obtain ⟨b, hb, _⟩ := ho
    simp at hb

/-- **CSubset start-state theorem (base case of the store contract)**:
for any well-formed program `p` and view `V : VSch p` passing the decidable check
`V.startOkB = true`, the zero-initialised start memory `startMem p al host ro`
represents `startState V al` under `GAbs V`. -/
theorem gAbs_startMem {p : Program} (V : VSch p)
    (hwf : p.wf = true) (hok : V.startOkB = true)
    (al : Alloc := Alloc.always) (host : Host := Host.none) (ro : Env := []) :
    GAbs V (startMem p al host ro) (startState V al) := by
  unfold VSch.startOkB at hok
  cases hgd : p.globals.find? (·.name == V.g) with
  | none => simp [hgd] at hok
  | some gd =>
    simp only [hgd, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_const] at hok
    obtain ⟨⟨⟨⟨⟨⟨hpools, hroots⟩, hrinls⟩, hrsubs⟩, hixs⟩, htarys⟩, _⟩ := hok
    refine ⟨?_, rfl, rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
    refine abs_initAt (startMem p al host ro) (startMem_fresh p al host ro) V.rootFieldZeroAt ?_ ?_ ?_ ?_
    · intro t o ho
      exact rdP_of_rootOwnFieldsOk hwf hgd (hpools t) ho (List.mem_cons_self ..) al host ro
    · intro y f hy
      match y, hy with
      | .glob _, ⟨rfl, hf⟩ =>
        have his := hroots f hf
        cases htf : tyAtPath p.structs gd.ty [.fld f] with
        | none => simp [htf] at his
        | some ft =>
          simp only [htf, Option.bind_some] at his
          cases hlz : leafZeroOfTy ft with
          | none => simp [hlz] at his
          | some zv =>
            have hrz : V.rootFieldZeroAt (.glob V.g) f = zv := by
              simp [VSch.rootFieldZeroAt, VSch.rootFieldZero, hgd, htf, hlz]
            rw [hrz]
            exact rdP_startMem_of_tyAtPath hwf hgd (steps := []) htf hlz al host ro
      | .inl (.glob _) a i, ⟨rfl, n, hn, hi, hf⟩ =>
        have his := hrinls (a, n) hn
        cases hty : rootOwnerTy (np := V.np) p.structs gd.ty (.rootInl a n) with
        | none =>
          rw [hty] at his
          have hne : V.rootInlVals a ≠ [] := List.ne_nil_of_mem hf
          simp [hne] at his
        | some ety =>
          rw [hty] at his
          have hisf := List.all_eq_true.mp his f hf
          simp only [rootOwnerTy] at hty
          cases hta : tyAtPath p.structs gd.ty [.fld a] with
          | none => simp [hta] at hty
          | some aty =>
            rw [hta] at hty
            cases aty with
            | arr elem m =>
              simp only at hty
              split at hty
              · rename_i hnm
                cases hty
                cases htf : tyAtPath p.structs ety [.fld f] with
                | none => simp [htf] at hisf
                | some ft =>
                  simp only [htf, Option.bind_some] at hisf
                  cases hlz : leafZeroOfTy ft with
                  | none => simp [hlz] at hisf
                  | some zv =>
                    have hstep : tyAtPath p.structs gd.ty ([.fld a, .idx i] ++ [.fld f]) = some ft :=
                      tyAtPath_append p.structs [.fld a, .idx i] [.fld f]
                        (tyAtPath_append p.structs [.fld a] [.idx i] hta
                          (by simp [tyAtPath, Nat.lt_of_lt_of_le hi hnm]))
                        htf
                    have hrz : V.rootFieldZeroAt (.inl (.glob V.g) a i) f = zv := by
                      have hstep' : tyAtPath p.structs gd.ty [PathStep.fld a, .idx i, .fld f] = some ft := hstep
                      simp [VSch.rootFieldZeroAt, hgd, hstep', hlz]
                    rw [hrz]
                    exact rdP_startMem_of_tyAtPath hwf hgd (steps := [.fld a, .idx i]) hstep hlz al host ro
              · cases hty
            | scalar _ | strct _ | ptr _ | span => simp at hty
      | .sub (.glob _) f1 fs, ⟨rfl, hp, hf⟩ =>
        have his := hrsubs (f1 :: fs) hp
        simp only at his
        cases hty : rootOwnerTy (np := V.np) p.structs gd.ty (.rootSub f1 fs) with
        | none =>
          rw [hty] at his
          have hne : V.rootSubVals (f1 :: fs) ≠ [] := List.ne_nil_of_mem hf
          simp [hne] at his
        | some sty =>
          rw [hty] at his
          have hisf := List.all_eq_true.mp his f hf
          simp only [rootOwnerTy] at hty
          cases htf : tyAtPath p.structs sty [.fld f] with
          | none => simp [htf] at hisf
          | some ft =>
            simp only [htf, Option.bind_some] at hisf
            cases hlz : leafZeroOfTy ft with
            | none => simp [hlz] at hisf
            | some zv =>
              have hstep : tyAtPath p.structs gd.ty ((.fld f1 :: fs.map .fld) ++ [.fld f]) = some ft :=
                tyAtPath_append p.structs (.fld f1 :: fs.map .fld) [.fld f] hty htf
              have hrz : V.rootFieldZeroAt (.sub (.glob V.g) f1 fs) f = zv := by
                simp only [VSch.rootFieldZeroAt, beq_self_eq_true, ↓reduceIte, hgd, Option.bind_some]
                have hstep' : tyAtPath p.structs gd.ty (.fld f1 :: fs.map .fld ++ [.fld f]) = some ft := hstep
                rw [hstep', Option.bind_some, hlz]
              rw [hrz]
              exact rdP_startMem_of_tyAtPath hwf hgd (steps := .fld f1 :: fs.map .fld) hstep hlz al host ro
      | .row _, ⟨_, h, _⟩ => simp at h
      | .inl (.blk _) _ _, ⟨_, h, _⟩ => simp at h
      | .sub (.blk _) _ _, ⟨_, h, _⟩ => simp at h
    · intro k o ho x hx
      exact rdP_of_rootOwnFieldsOk hwf hgd (hixs k) ho hx al host ro
    · intro c w hcw o ho x hx
      have hx' : (x.1, x.2.val) ∈ (Empty.taryZ c).map (fun y => (y.1, y.2.val)) :=
        List.mem_map_of_mem hx
      exact rdP_of_rootOwnFieldsOk hwf hgd (htarys (c, w) hcw) ho hx' al host ro

/-- Start-state coupling lifted to any program `q` sharing `p`'s structs and globals
(such as `storeProg V cfg` or a linked VLang program `linkProg (storeProg V cfg) funs`). -/
theorem gAbs_startMem_ext {p q : Program} (V : VSch p)
    (hs : q.structs = p.structs) (hg : q.globals = p.globals)
    (hwf : p.wf = true) (hok : V.startOkB = true)
    (al : Alloc := Alloc.always) (host : Host := Host.none) (ro : Env := []) :
    GAbs V (startMem q al host ro) (startState V al) := by
  rw [startMem_eq_of_layout hs hg al host ro]
  exact gAbs_startMem V hwf hok al host ro

/-- Well-formed start store state `WfState V`, inhabited by the real start state
via `gAbs_startMem` and `gAbs_gWf`. -/
def wfStartState {p : Program} (V : VSch p) (hord : V.PoolOrd)
    (hwf : p.wf = true) (hok : V.startOkB = true)
    (al : Alloc := Alloc.always) : WfState V :=
  ⟨startState V al, gAbs_gWf hord (gAbs_startMem V hwf hok al)⟩

theorem wfStartState_val {p : Program} (V : VSch p) (hord : V.PoolOrd)
    (hwf : p.wf = true) (hok : V.startOkB = true)
    (al : Alloc := Alloc.always) :
    (wfStartState V hord hwf hok al).1 = startState V al :=
  rfl

theorem wfStartState_view {p : Program} (V : VSch p) (hord : V.PoolOrd)
    (hwf : p.wf = true) (hok : V.startOkB = true)
    (al : Alloc := Alloc.always) :
    (wfStartState V hord hwf hok al).view = V.emptyAt V.rootFieldZeroAt :=
  rfl

/-- Every component of `startState V al`'s view is empty: no live or free rows
in any pool, every index empty with no backing block and capacity `roomZ` (`0`
for every growing index), and every array empty with `ablk = none` and `amax = 0`. -/
theorem startState_empty {p : Program} (V : VSch p) (hok : V.startOkB = true)
    (al : Alloc := Alloc.always) :
    (startState V al).db = V.emptyAt V.rootFieldZeroAt ∧
    (∀ t o, (startState V al).db.live t o = [] ∧ (startState V al).db.free t o = []) ∧
    (∀ t, V.allLive (startState V al).db t = []) ∧
    (∀ k o, (startState V al).db.ix k o = [] ∧
      (startState V al).db.cap k o = (V.ix k).roomZ ∧
      ((V.ix k).noGrow = false → (startState V al).db.cap k o = 0) ∧
      (startState V al).db.iblk k o = none) ∧
    (∀ c o, (startState V al).db.ary c o = [] ∧
      (startState V al).db.ablk c o = none ∧
      (startState V al).db.amax c o = 0) := by
  have hroom0 : ∀ k : Fin V.ni, (V.ix k).noGrow = false → (V.ix k).roomZ = 0 := by
    unfold VSch.startOkB at hok
    cases hgd : p.globals.find? (·.name == V.g) with
    | none => simp [hgd] at hok
    | some gd =>
      simp only [hgd, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_const,
        Bool.or_eq_true, beq_iff_eq] at hok
      intro k hng
      rcases hok.2 k with h1 | h2
      · rw [hng] at h1; cases h1
      · exact h2
  refine ⟨rfl, fun _ _ => ⟨rfl, rfl⟩, fun t => V.allLive_emptyAt V.rootFieldZeroAt t,
    fun k _ => ⟨rfl, rfl, fun hng => hroom0 k hng, rfl⟩,
    fun _ _ => ⟨rfl, rfl, rfl⟩⟩

end Amcc.View.GStore
