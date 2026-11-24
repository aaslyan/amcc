import Amcc.Gen.Wheel
import Amcc.Gen.InlaryProof
import Amcc.Gen.LlistProof

/-!
# `amcc.wheel`: call specifications (card `wheel`, Stage A)

Proved once for any valid Stage-A `Wheel.Cfg` (`c`, `lc`, `slots`, `duefld`, `nowfld`, `cntfld`):

* `WRep cfg m o due now v`: `nowfld` holds `now`, `cntfld` holds `v.length`, every `q ∈ v`
  satisfies `now ≤ due q < now + slots` with `duefld` holding `due q`, slot `j < slots` holds
  `v.filter (due · % slots = j)`, and `v` is duplicate-free and separate from `o` and pairwise.
* `add_ok`: `now ≤ due q < now + slots` → returns `true`, `WRep cfg m' o due now (v ++ [q])`.
* `add_refused`: outside `[now, now + slots)` → returns `false`, memory unchanged.
* `cancel_spec`: `q ∈ v` → `WRep cfg m' o due now (v.erase q)`.
* `popDue_some`: first timer `q` with `due q = now` → returns `q`, `WRep cfg m' o due now (v.erase q)`.
* `popDue_none`: no timer with `due q = now` → returns `NULL`, memory unchanged.
* `tick_ok`: no timer with `due q = now` and `now + 1 < 2^64` → returns `true`,
  `WRep cfg m' o due (now + 1) v`.
* `tick_refused`: some timer has `due q = now` → returns `false`, memory unchanged.
* `nextDue_spec`: returns `minDue due v` (or `2^64 - 1` when `v = []`), memory unchanged.
* `n_spec`: returns `v.length`, memory unchanged.
* `wrep_reads`: `WRep` depends only on `wfpRead cfg o (· ∈ v)` (frame law).
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.Wheel

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen Amcc.Containers

/-! ## Helpers -/

private theorem gss {e : Env} {x : Ident} {v : Value} (h : (e.get? x).isSome) :
    (e.set x v).get? x = some v := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  rw [Env.get?_set_self, hw]; rfl

private theorem prevB_mem_aux {α : Type} [DecidableEq α] :
    ∀ (p : Option α) (xs : List α) (q x : α),
      prevB p xs q = some x → p = some x ∨ x ∈ xs
  | _, [], _, _, h => by cases h
  | p, a :: rest, q, x, h => by
    simp only [prevB] at h
    by_cases he : a = q
    · rw [if_pos he] at h; exact Or.inl h
    · rw [if_neg he] at h
      rcases prevB_mem_aux (some a) rest q x h with h1 | h2
      · cases h1; exact Or.inr List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem _ h2)

private theorem prevB_mem {α : Type} [DecidableEq α] {xs : List α} {q x : α}
    (h : prevB none xs q = some x) : x ∈ xs :=
  (prevB_mem_aux none xs q x h).resolve_left (by simp)

private theorem prefix_of_append_either {α : Type} :
    ∀ {a b c : List α}, a <+: b ++ c → a <+: b ∨ b <+: a
  | [], _, _, _ => Or.inl List.nil_prefix
  | _, [], _, _ => Or.inr List.nil_prefix
  | x :: xs, y :: ys, c, h => by
    obtain ⟨t, ht⟩ := h
    simp only [List.cons_append, List.cons.injEq] at ht
    obtain ⟨rfl, htail⟩ := ht
    rcases prefix_of_append_either (a := xs) (b := ys) (c := c) ⟨t, htail⟩ with h1 | h2
    · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl, h1⟩)
    · exact Or.inr (List.cons_prefix_cons.mpr ⟨rfl, h2⟩)

private theorem overlaps_app_of_false {x o : Path} {s : List PathStep}
    (h : x.overlaps o = false) : x.overlaps (pathApp o s) = false := by
  cases ho : x.overlaps (pathApp o s) with
  | false => rfl
  | true =>
    simp only [Path.overlaps, pathApp, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      List.isPrefixOf_iff_prefix] at ho
    obtain ⟨hr, hpre | hpre⟩ := ho
    · have hrel : x.steps <+: o.steps ∨ o.steps <+: x.steps := prefix_of_append_either hpre
      have ht : x.overlaps o = true := by
        simp only [Path.overlaps, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
          List.isPrefixOf_iff_prefix]
        exact ⟨hr, hrel⟩
      rw [h] at ht; cases ht
    · have hrel : o.steps <+: x.steps := List.IsPrefix.trans (List.prefix_append o.steps s) hpre
      have ht : x.overlaps o = true := by
        simp only [Path.overlaps, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
          List.isPrefixOf_iff_prefix]
        exact ⟨hr, Or.inr hrel⟩
      rw [h] at ht; cases ht

private theorem fld_disj_of_overlaps_false {x y : Path} (h : x.overlaps y = false)
    (s t : List PathStep) : (pathApp x s).overlaps (pathApp y t) = false := by
  have h1 : x.overlaps (pathApp y t) = false := overlaps_app_of_false h
  rw [overlaps_symm] at h1 ⊢
  exact overlaps_app_of_false h1

private theorem fld_slot_eq_pathApp (o : Path) (arrf : Ident) (j : Nat) (lf : Ident) :
    fldPath (Inlary.elemP o arrf j) lf = pathApp o [.fld arrf, .idx j, .fld lf] := by
  simp [fldPath, Inlary.elemP, pathApp, List.append_assoc]

private theorem slot_fld_disj_owner_fld {o : Path} {arrf ofld lf : Ident} {j : Nat}
    (hne : arrf ≠ ofld) :
    (fldPath (Inlary.elemP o arrf j) lf).overlaps (fldPath o ofld) = false := by
  rw [fld_slot_eq_pathApp]
  show (pathApp o ([] ++ [.fld arrf, .idx j, .fld lf])).overlaps (pathApp o ([] ++ [.fld ofld])) = false
  refine overlaps_pathApp ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨u, hu⟩ := h; simp at hu
  · obtain ⟨u, hu⟩ := h; simp at hu; exact hne hu.1.symm

private theorem filter_erase_nodup {α : Type} [BEq α] [LawfulBEq α] (p : α → Bool) :
    ∀ {v : List α} {q : α}, v.Nodup → (v.filter p).erase q = (v.erase q).filter p
  | [], _, _ => rfl
  | a :: xs, q, hnd => by
    have ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    by_cases heq : a = q
    · subst heq
      have hbeq : (a == a) = true := beq_self_eq_true a
      simp only [List.erase_cons, hbeq, ↓reduceIte, List.filter_cons]
      cases hpa : p a
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hnot : a ∉ xs.filter p := fun hm => hna (List.mem_filter.mp hm).1
        rw [List.erase_of_not_mem hnot]
      · simp only [↓reduceIte, List.erase_cons, hbeq]
    · have hbeq : (a == q) = false := beq_eq_false_iff_ne.mpr heq
      simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
      cases hpa : p a
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact filter_erase_nodup p hnd'
      · simp only [↓reduceIte, List.erase_cons, hbeq, Bool.false_eq_true]
        exact congrArg (a :: ·) (filter_erase_nodup p hnd')

private theorem filter_erase_of_false {α : Type} [BEq α] [LawfulBEq α] {p : α → Bool} {q : α}
    (hp : p q = false) : ∀ (v : List α), (v.erase q).filter p = v.filter p
  | [] => rfl
  | a :: xs => by
    simp only [List.erase_cons]
    by_cases hbeq : (a == q) = true
    · have haq : a = q := eq_of_beq hbeq
      subst haq
      simp [hp]
    · have hbeqF : (a == q) = false := Bool.eq_false_iff.mpr hbeq
      simp only [hbeqF, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
      cases hpa : p a
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact filter_erase_of_false hp xs
      · simp only [↓reduceIte]
        exact congrArg (a :: ·) (filter_erase_of_false hp xs)

private theorem length_erase_of_mem {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {v : List α} {q : α}, q ∈ v → (v.erase q).length + 1 = v.length
  | [], _, h => by cases h
  | a :: xs, q, h => by
    simp only [List.erase_cons]
    by_cases hbeq : (a == q) = true
    · simp [hbeq]
    · have hbeqF : (a == q) = false := Bool.eq_false_iff.mpr hbeq
      have hne : a ≠ q := fun e => hbeq (e ▸ beq_self_eq_true a)
      have hmem : q ∈ xs := (List.mem_cons.mp h).resolve_left (Ne.symm hne)
      simp only [hbeqF, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have ih := length_erase_of_mem hmem
      omega

private theorem ui32_add_one (n : Nat) :
    UInt32.ofNat n + (1 : Nat).toUInt32 = UInt32.ofNat (n + 1) := by
  apply UInt32.toNat_inj.mp
  simp [UInt32.toNat_add]

private theorem ui32_sub_one (k : Nat) :
    UInt32.ofNat (k + 1) - (1 : Nat).toUInt32 = UInt32.ofNat k := by
  apply UInt32.toBitVec_inj.mp
  have h1 : UInt32.ofNat (k + 1) = UInt32.ofNat k + (1 : Nat).toUInt32 := (ui32_add_one k).symm
  rw [h1]
  exact BitVec.add_sub_cancel (UInt32.ofNat k).toBitVec ((1 : Nat).toUInt32).toBitVec

private theorem ui64_add_one (n : Nat) :
    UInt64.ofNat n + (1 : Nat).toUInt64 = UInt64.ofNat (n + 1) := by
  apply UInt64.toNat_inj.mp
  simp [UInt64.toNat_add]

private theorem mod_add_mod_eq (now S i : Nat) :
    (now % S + i) % S = (now + i) % S := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem llist_removeFirst_nil {c : FieldCtx} {p : Program}
    (hlk : lookupFun p (c.fn "RemoveFirst") = .ok (Llist.removeFirstDef c))
    {m : Mem} {o : Path} (hown : OwnerAt c o) (hr : Llist.Rep c m o []) (d : Nat) :
    callAt p (d + 1) m (c.fn "RemoveFirst") (argsV c o) = .ok (m, some .null) := by
  obtain ⟨s, hc, he, -⟩ := hr
  have hfr := frame_fnP (ps := []) (vs := []) (ls := [ptrL "_row" c.elem]) (op := "RemoveFirst")
    (r := some c.eT) (body := [set (lv "_row") (c.rpf "head"),
      when (notNull "_row" c.elem) [call (c.fn "Remove") (c.args ++ [rv "_row"])], ret (rv "_row")])
    hown (he.glob hown) rfl (by simp [ptrL, nul]) rfl
  rw [List.append_nil] at hfr
  generalize hloc : frameOf c o [] [] [ptrL "_row" c.elem] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have hrow : loc.get? "_row" = some .null := by rw [← hloc]; frame_get hown
  have hh : rdP m o (c.pfN "head") = some .null := by
    have := hc.head; rw [he.1.1, ← Llist.vlens_par, this]; rfl
  let loc1 := loc.set "_row" .null
  have hrow1 : loc1.get? "_row" = some .null := by
    simp only [loc1]; rw [Env.get?_set_self, hrow]; rfl
  have h1 : execAt p (execStmt p d) (set (lv "_row") (c.rpf "head")) (m.toStore loc) =
      .ok (m.toStore loc1, .normal) := x_set_var hrow (ev_pq hpar hh)
  refine callAt_ret (σ := m.toStore loc1) hlk hfr ?_
  show execAt p (execStmt p d) (Llist.removeFirstDef c).body (m.toStore loc) = _
  rw [Llist.removeFirstDef_body, x_block_cons h1]
  simp only [when]
  rw [x_block_cons (x_when_false (e := notNull "_row" c.elem)
    (by simp only [notNull, rv, nul, ne]; rw [ev_ne_null hrow1]; rfl))]
  exact x_ret_some (ev_var hrow1)

/-! ## Validity, representation, and footprints -/

/-- Structural validity of a Stage-A `Wheel.Cfg` (decidable per field). -/
def Cfg.Valid (cfg : Cfg) : Prop :=
  0 < cfg.slots ∧ cfg.slots < 2 ^ 32 ∧
  cfg.lc.glob = none ∧ cfg.lc.owner = cfg.c.elem ∧
  cfg.nowfld ≠ cfg.cntfld ∧ cfg.nowfld ≠ cfg.c.fld ∧ cfg.cntfld ≠ cfg.c.fld ∧
  cfg.duefld ∉ Llist.rowNames cfg.lc

instance (cfg : Cfg) : Decidable cfg.Valid := by unfold Cfg.Valid; infer_instance

/-- Path to slot `j` of the wheel's `Inlary` on owner `o`. -/
def slotP (cfg : Cfg) (o : Path) (j : Nat) : Path :=
  Inlary.elemP o cfg.c.fld j

/-- The timers in `v` belonging to slot `j`. -/
def slotList (due : Path → Nat) (slots : Nat) (v : List Path) (j : Nat) : List Path :=
  v.filter (fun q => decide (due q % slots = j))

/-- Separation for a wheel at owner `o`: every row in `S` is separate from `o` (hence from
every slot `slotP cfg o j`), and any two distinct rows in `S` are separate. -/
def SepW (o : Path) (S : Path → Prop) : Prop :=
  (∀ x, S x → x.overlaps o = false) ∧
  (∀ x y, S x → S y → x = y ∨ x.overlaps y = false)

theorem SepW.mono {o : Path} {S T : Path → Prop} (h : SepW o T) (hsub : ∀ x, S x → T x) :
    SepW o S :=
  ⟨fun x hx => h.1 x (hsub x hx), fun x y hx hy => h.2 x y (hsub x hx) (hsub y hy)⟩

theorem SepW.toLlistSep {cfg : Cfg} {o : Path} {S : Path → Prop} (h : SepW o S) (j : Nat) :
    Llist.SepOn (slotP cfg o j) S := by
  intro x y hx hy
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact Or.inl rfl
  · refine Or.inr ?_
    rw [overlaps_symm]
    exact overlaps_app_of_false (s := [.fld cfg.c.fld, .idx j]) (h.1 y hy)
  · exact Or.inr (overlaps_app_of_false (s := [.fld cfg.c.fld, .idx j]) (h.1 x hx))
  · exact h.2 x y hx hy

/-- The representation invariant of a Stage-A timing wheel at owner `o`:
current tick `now`, pending timers `v` (in insertion order), due times `due`. -/
structure WRep (cfg : Cfg) (m : Mem) (o : Path) (due : Path → Nat) (now : Nat) (v : List Path) : Prop where
  nowLt : now < 2 ^ 64
  nowV  : rdP m o cfg.nowfld = some (.u64 (UInt64.ofNat now))
  cntV  : rdP m o cfg.cntfld = some (.u32 (UInt32.ofNat v.length))
  slots : ∀ j < cfg.slots, Llist.Rep cfg.lc m (slotP cfg o j) (slotList due cfg.slots v j)
  dues  : ∀ q ∈ v, now ≤ due q ∧ due q < now + cfg.slots ∧ due q < 2 ^ 64 ∧
            rdP m q cfg.duefld = some (.u64 (UInt64.ofNat (due q)))
  nodup : v.Nodup
  sep   : SepW o (· ∈ v)

/-- Paths written by wheel operations: `nowfld`, `cntfld`, and all slot `Llist` footprints. -/
def wfp (cfg : Cfg) (o : Path) (rows : Path → Prop) : Path → Prop :=
  fun w => w = fldPath o cfg.nowfld ∨ w = fldPath o cfg.cntfld ∨
    ∃ j < cfg.slots, Llist.fp cfg.lc (slotP cfg o j) rows w

/-- Paths read by `WRep`: `wfp` plus `duefld` on `rows`. -/
def wfpRead (cfg : Cfg) (o : Path) (rows : Path → Prop) : Path → Prop :=
  fun w => wfp cfg o rows w ∨ ∃ x, rows x ∧ w = fldPath x cfg.duefld

/-- **Frame law for `WRep`**: `WRep` depends only on `wfpRead cfg o (· ∈ v)`. -/
theorem wrep_reads (cfg : Cfg) (o : Path) (due : Path → Nat) (now : Nat) (v : List Path) :
    PReads (wfpRead cfg o (· ∈ v)) (fun m => WRep cfg m o due now v) := by
  intro m m' hag hr
  refine ⟨hr.nowLt, ?_, ?_, ?_, ?_, hr.nodup, hr.sep⟩
  · show readMem m' (fldPath o cfg.nowfld) = _
    rw [hag _ (Or.inl (Or.inl rfl))]; exact hr.nowV
  · show readMem m' (fldPath o cfg.cntfld) = _
    rw [hag _ (Or.inl (Or.inr (Or.inl rfl)))]; exact hr.cntV
  · intro j hj
    exact Llist.rep_reads (slotP cfg o j) (slotList due cfg.slots v j) m m'
      (fun w hw => hag w (Or.inl (Or.inr (Or.inr ⟨j, hj,
        Llist.fp_mono (fun _ hx => (List.mem_filter.mp hx).1) w hw⟩))))
      (hr.slots j hj)
  · intro q hq
    obtain ⟨h1, h2, h3, h4⟩ := hr.dues q hq
    refine ⟨h1, h2, h3, ?_⟩
    show readMem m' (fldPath q cfg.duefld) = _
    rw [hag _ (Or.inr ⟨q, hq, rfl⟩)]; exact h4

/-! ## Extracting the inline array from `WRep` and framing slot operations -/

private theorem readMem_app (m : Mem) (P : Path) (rest : List PathStep) :
    readMem m ⟨P.root, P.steps ++ rest⟩ = (readMem m P).bind (fun v => v.getPath rest) := by
  simp only [readMem, Store.readPath]
  split
  · rfl
  · cases (m.toStore []).rootVal P.root with
    | none => rfl
    | some v => simp only; rw [Amcc.Gen.getPath_append]

private theorem arr_of_slot_rdP {m : Mem} {o : Path} {f g : Ident} {j : Nat} {w : Value}
    (hr : rdP m (Inlary.elemP o f j) g = some w) :
    ∃ vs, rdP m o f = some (.arr vs) ∧ j < vs.length := by
  have h1 : readMem m ⟨(fldPath o f).root, (fldPath o f).steps ++ [.idx j, .fld g]⟩ = some w := by
    simpa [rdP, fldPath, Inlary.elemP, List.append_assoc] using hr
  rw [readMem_app] at h1
  cases hf : readMem m (fldPath o f) with
  | none => rw [hf] at h1; cases h1
  | some av =>
    rw [hf] at h1
    simp only [Option.bind_some] at h1
    cases av with
    | arr vs =>
      simp only [Value.getPath, Value.getStep] at h1
      cases hj : vs[j]? with
      | none => rw [hj] at h1; cases h1
      | some ev =>
        have hlt : j < vs.length := by
          by_cases hlt : j < vs.length
          · exact hlt
          · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hj; cases hj
        exact ⟨vs, hf, hlt⟩
    | _ => simp [Value.getPath, Value.getStep] at h1

private theorem WRep.arr {cfg : Cfg} {m : Mem} {o : Path} {due : Path → Nat} {now : Nat} {v : List Path}
    (hv : cfg.Valid) (hr : WRep cfg m o due now v) :
    ∃ vs, rdP m o cfg.c.fld = some (.arr vs) ∧ cfg.slots ≤ vs.length := by
  obtain ⟨_, _, he, _⟩ := hr.slots (cfg.slots - 1) (by have := hv.1; omega)
  obtain ⟨vs, hA, hlt⟩ := arr_of_slot_rdP he.1.1
  exact ⟨vs, hA, by have := hv.1; omega⟩

private theorem WRep.glob {cfg : Cfg} {m : Mem} {o : Path} {due : Path → Nat} {now : Nat} {v : List Path}
    (hown : OwnerAt cfg.c o) (hr : WRep cfg m o due now v) :
    ∀ g, cfg.c.glob = some g → ∃ val, Env.get? m.glb g = some val := by
  intro g hg
  have h := hown; unfold OwnerAt at h; rw [hg] at h; subst h
  exact glob_of_rdP hr.nowV

private theorem rep_readable {c : FieldCtx} {m : Mem} {o : Path} {qs : List Path}
    (hr : Llist.Rep c m o qs) : ∀ r, Llist.fp c o (· ∈ qs) r → (readMem m r).isSome := by
  obtain ⟨_, _, he, _⟩ := hr
  rintro r (⟨f, hf, rfl⟩ | ⟨x, f, hx, hf, rfl⟩)
  · simp only [Llist.ownerNames, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · show (rdP m o (c.pfN "head")).isSome; rw [he.1.1]; rfl
    · show (rdP m o (c.pfN "tail")).isSome; rw [he.1.2.1]; rfl
    · show (rdP m o (c.pfN "n")).isSome; rw [he.1.2.2]; rfl
  · simp only [Llist.rowNames, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · show (rdP m x (Llist.nextF c)).isSome; rw [(he.2 x hx).1]; rfl
    · show (rdP m x (Llist.prevF c)).isSome; rw [(he.2 x hx).2.1]; rfl
    · show (rdP m x (Llist.inF c)).isSome; rw [(he.2 x hx).2.2]; rfl

private theorem slot_fp_disj_owner_fld {cfg : Cfg} {o : Path} {S : Path → Prop} {j : Nat} {ofld : Ident}
    (hne : cfg.c.fld ≠ ofld) (hsep : SepW o S) :
    ∀ w, Llist.fp cfg.lc (slotP cfg o j) S w → w.overlaps (fldPath o ofld) = false := by
  rintro w (⟨f, _, rfl⟩ | ⟨x, f, hx, _, rfl⟩)
  · exact slot_fld_disj_owner_fld hne
  · exact fld_disj_of_overlaps_false (hsep.1 x hx) [.fld f] [.fld ofld]

private theorem slot_fp_disj_duefld {cfg : Cfg} {o y : Path} {S : Path → Prop} {j : Nat}
    (hdue : cfg.duefld ∉ Llist.rowNames cfg.lc) (hsep : SepW o S) (hy : S y) :
    ∀ w, Llist.fp cfg.lc (slotP cfg o j) S w → w.overlaps (fldPath y cfg.duefld) = false := by
  rintro w (⟨f, _, rfl⟩ | ⟨x, f, hx, hf, rfl⟩)
  · rw [overlaps_symm, slotP, fld_slot_eq_pathApp]
    exact fld_disj_of_overlaps_false (hsep.1 y hy) [.fld cfg.duefld] [.fld cfg.c.fld, .idx j, .fld f]
  · by_cases e : x = y
    · subst e; exact fldPath_ne_disjoint (fun he => hdue (he ▸ hf))
    · exact fldPath_disjoint ((hsep.2 x y hx hy).resolve_left e)

private theorem slot_fp_disj_other_slot {cfg : Cfg} {o : Path} {Si Sj : Path → Prop} {i j : Nat}
    (hij : i ≠ j) (hsep : SepW o (fun x => Si x ∨ Sj x))
    (hdisj : ∀ x, Si x → Sj x → False) :
    ∀ w r, Llist.fp cfg.lc (slotP cfg o i) Si w → Llist.fp cfg.lc (slotP cfg o j) Sj r →
      w.overlaps r = false := by
  rintro w r (⟨f, _, rfl⟩ | ⟨x, f, hx, _, rfl⟩) (⟨g, _, rfl⟩ | ⟨y, g, hy, _, rfl⟩)
  · exact Inlary.elem_fld_disj hij
  · rw [overlaps_symm, slotP, fld_slot_eq_pathApp]
    exact fld_disj_of_overlaps_false (hsep.1 y (Or.inr hy)) [.fld g] [.fld cfg.c.fld, .idx i, .fld f]
  · rw [slotP, fld_slot_eq_pathApp]
    exact fld_disj_of_overlaps_false (hsep.1 x (Or.inl hx)) [.fld f] [.fld cfg.c.fld, .idx j, .fld g]
  · have hne : x ≠ y := fun e => hdisj x hx (e ▸ hy)
    exact fldPath_disjoint ((hsep.2 x y (Or.inl hx) (Or.inr hy)).resolve_left hne)

private theorem owner_fld_keep_slot {cfg : Cfg} {o : Path} {ofld : Ident} {j : Nat} {qs : List Path}
    {m1 m2 : Mem} (hne : cfg.c.fld ≠ ofld) (hsep : SepW o (· ∈ qs))
    (hw : PWrites (fun w => w = fldPath o ofld) m1 m2)
    (hr : Llist.Rep cfg.lc m1 (slotP cfg o j) qs) :
    Llist.Rep cfg.lc m2 (slotP cfg o j) qs :=
  Llist.rep_reads (slotP cfg o j) qs m1 m2 (fun r hrf =>
    hw.2 r (fun w hww => by
      subst hww; rw [overlaps_symm]; exact slot_fp_disj_owner_fld hne hsep r hrf)
      (rep_readable hr r hrf)) hr

private theorem qfind_args_eval {c : FieldCtx} {m : Mem} {loc : Env} {o : Path} {x : Ident} {k : UInt32}
    (hpar : loc.get? "parent" = some (.ptr o)) (hx : loc.get? x = some (.u32 k)) :
    (c.args ++ [rv x]).mapM (evalExpr (m.toStore loc)) = .ok (argsV c o ++ [.u32 k]) := by
  unfold FieldCtx.args argsV
  cases hc : c.glob with
  | none =>
    simp only [List.cons_append, List.nil_append]
    exact mapM_evalExpr_cons (ev_var hpar) (mapM_evalExpr_cons (ev_var hx) rfl)
  | some _ =>
    simp only [List.nil_append]
    exact mapM_evalExpr_cons (ev_var hx) rfl

private theorem ownerAt_slot {cfg : Cfg} (hv : cfg.Valid) {o : Path} (j : Nat) :
    OwnerAt cfg.lc (slotP cfg o j) := by
  unfold OwnerAt; rw [hv.2.2.1]; trivial

private theorem argsV_slot {cfg : Cfg} (hv : cfg.Valid) {o : Path} (j : Nat) :
    argsV cfg.lc (slotP cfg o j) = [.ptr (slotP cfg o j)] := by
  unfold argsV; rw [hv.2.2.1]

private theorem ev_u64_mod_cast {m : Mem} {loc : Env} {e : Expr} {x : UInt64} {S : Nat}
    (hS0 : 0 < S) (hS : S < 2 ^ 32)
    (he : evalExpr (m.toStore loc) e = .ok (.u64 x)) :
    evalExpr (m.toStore loc) (.cast .u32 (.bin .mod e (u64l S))) =
      .ok (.u32 (UInt32.ofNat (x.toNat % S))) := by
  have hS64 : (UInt64.ofNat S).toNat = S :=
    UInt64.toNat_ofNat_of_lt' (by change S < 2 ^ 64; omega)
  have hnz : UInt64.ofNat S ≠ 0 := fun h => by
    have := congrArg UInt64.toNat h
    rw [hS64, show (0 : UInt64).toNat = 0 from rfl] at this; omega
  have hmod : evalBin .mod (.u64 x) (.u64 (UInt64.ofNat S)) = .ok (.u64 (x % UInt64.ofNat S)) := by
    simp [evalBin, evalDivMod, hnz]
  have hbin : evalExpr (m.toStore loc) (.bin .mod e (u64l S)) = .ok (.u64 (x % UInt64.ofNat S)) :=
    ev_bin_ok (by decide) (by decide) he rfl hmod
  show (evalExpr (m.toStore loc) (.bin .mod e (u64l S))).bind (evalCast .u32) = _
  rw [hbin]
  simp only [Except.bind, evalCast]
  congr 2
  apply UInt32.toNat_inj.mp
  have hlt : x.toNat % S < S := Nat.mod_lt x.toNat hS0
  rw [UInt64.toNat_toUInt32, UInt64.toNat_mod, hS64,
      Nat.mod_eq_of_lt (by change x.toNat % S < 2 ^ 32; omega),
      UInt32.toNat_ofNat_of_lt' (by change x.toNat % S < 2 ^ 32; omega)]

private theorem slotList_now_eq {cfg : Cfg} {m : Mem} {o : Path} {due : Path → Nat} {now : Nat}
    {v : List Path} (hv : cfg.Valid) (hr : WRep cfg m o due now v) (i : Nat) (hi : i < cfg.slots) :
    slotList due cfg.slots v ((now + i) % cfg.slots) = v.filter (fun q => decide (due q = now + i)) :=
  filter_slot_eq_due hv.1 hi (fun q hq => ⟨(hr.dues q hq).1, (hr.dues q hq).2.1⟩)

/-! ## `N` -/

/-- **`PendingN()`**: returns the pending timer count `v.length`, memory unchanged. -/
theorem n_spec {cfg : Cfg} {p : Program}
    (hlk : lookupFun p (cfg.c.fn "PendingN") = .ok (nDef cfg))
    {m : Mem} {o : Path} {due : Path → Nat} {now : Nat} {v : List Path}
    (hown : OwnerAt cfg.c o) (hr : WRep cfg m o due now v) (d : Nat) :
    callAt p d m (cfg.c.fn "PendingN") (argsV cfg.c o) = .ok (m, some (.u32 (UInt32.ofNat v.length))) := by
  have hfr := frame_fnPV (c := cfg.c) (m := m) hown (hr.glob hown) (op := "PendingN")
    (ps := []) (r := some (.scalar .u32)) (ls := [])
    (body := [ret (rf "parent" cfg.cntfld)])
    rfl (by intro _ h; cases h) (vs := []) rfl
  rw [List.append_nil] at hfr
  have hpar : (frameOfV cfg.c o [] [] []).get? "parent" = some (.ptr o) := by frame_get hown
  exact callAt_ret_read hlk hfr rfl (ev_pq hpar hr.cntV) d

/-! ## `Add` -/

/-- **`Add(row)`** when `now ≤ due q < now + slots`: inserts `q` into slot `due q % slots`,
increments `cntfld`, returns `true`, establishes `WRep` on `v ++ [q]`, and writes only
`wfp cfg o (· ∈ q :: v)`. -/
theorem add_ok {cfg : Cfg} {p : Program} (hv : cfg.Valid)
    (hlk : lookupFun p (cfg.c.fn "Add") = .ok (addDef cfg))
    (hlkQ : lookupFun p (cfg.c.fn "qFind") = .ok (Inlary.qFindDef cfg.c))
    (hlkI : lookupFun p (cfg.lc.fn "Insert") = .ok (Llist.insertDef cfg.lc))
    {m : Mem} {o q : Path} {due : Path → Nat} {now : Nat} {v : List Path} {k : Llist.Link Path}
    (hown : OwnerAt cfg.c o) (hr : WRep cfg m o due now v)
    (hq : q ∉ v) (hk : Llist.EncE cfg.lc m q k) (hkf : k.inl = false)
    (hdueQ : rdP m q cfg.duefld = some (.u64 (UInt64.ofNat (due q))))
    (hwinQ : now ≤ due q ∧ due q < now + cfg.slots ∧ due q < 2 ^ 64)
    (hsep : SepW o (· ∈ q :: v)) (d : Nat) :
    ∃ m', callAt p (d + 1) m (cfg.c.fn "Add") (argsV cfg.c o ++ [.ptr q]) = .ok (m', some (.bool true)) ∧
      WRep cfg m' o due now (v ++ [q]) ∧ PWrites (wfp cfg o (· ∈ q :: v)) m m' := by
  have hfr := frame_fnPV (c := cfg.c) (m := m) hown (hr.glob hown) (op := "Add")
    (ps := [("row", ptrT cfg.lc.elem)]) (r := some (.scalar .bool))
    (ls := [u64L "_now", u64L "_due", u64L "_diff", u32L "_idx", ptrL "_s" cfg.c.elem])
    (body := [ set (lv "_now") (rf "parent" cfg.nowfld)
             , set (lv "_due") (rf "row" cfg.duefld)
             , when (lt (rv "_due") (rv "_now")) [ret (bl false)]
             , set (lv "_diff") (sub (rv "_due") (rv "_now"))
             , when (le (u64l cfg.slots) (rv "_diff")) [ret (bl false)]
             , set (lv "_idx") (.cast .u32 (.bin .mod (rv "_due") (u64l cfg.slots)))
             , callTo "_s" (cfg.c.fn "qFind") (cfg.c.args ++ [rv "_idx"])
             , call (cfg.lc.fn "Insert") [rv "_s", rv "row"]
             , set (fx "parent" cfg.cntfld) (add (rf "parent" cfg.cntfld) (u32l 1))
             , ret (bl true) ])
    rfl
    (by intro ld hld
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hld
        rcases hld with rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := [.ptr q]) rfl
  generalize hloc : frameOfV cfg.c o [("row", ptrT cfg.lc.elem)] [.ptr q]
    [u64L "_now", u64L "_due", u64L "_diff", u32L "_idx", ptrL "_s" cfg.c.elem] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have hrow : loc.get? "row" = some (.ptr q) := by rw [← hloc]; frame_get hown
  have hnow0 : (loc.get? "_now").isSome := by rw [← hloc]; frame_get hown
  have hdue0 : (loc.get? "_due").isSome := by rw [← hloc]; frame_get hown
  have hdiff0 : (loc.get? "_diff").isSome := by rw [← hloc]; frame_get hown
  have hidx0 : (loc.get? "_idx").isSome := by rw [← hloc]; frame_get hown
  have hs0 : (loc.get? "_s").isSome := by rw [← hloc]; frame_get hown
  have hbody : (addDef cfg).body = Stmt.block
      [ set (lv "_now") (rf "parent" cfg.nowfld)
      , set (lv "_due") (rf "row" cfg.duefld)
      , when (lt (rv "_due") (rv "_now")) [ret (bl false)]
      , set (lv "_diff") (sub (rv "_due") (rv "_now"))
      , when (le (u64l cfg.slots) (rv "_diff")) [ret (bl false)]
      , set (lv "_idx") (.cast .u32 (.bin .mod (rv "_due") (u64l cfg.slots)))
      , callTo "_s" (cfg.c.fn "qFind") (cfg.c.args ++ [rv "_idx"])
      , call (cfg.lc.fn "Insert") [rv "_s", rv "row"]
      , set (fx "parent" cfg.cntfld) (add (rf "parent" cfg.cntfld) (u32l 1))
      , ret (bl true) ] := rfl
  let uNow := UInt64.ofNat now
  let uDue := UInt64.ofNat (due q)
  have huNow : uNow.toNat = now := UInt64.toNat_ofNat_of_lt' (by change now < 2 ^ 64; exact hr.nowLt)
  have huDue : uDue.toNat = due q := UInt64.toNat_ofNat_of_lt' (by change due q < 2 ^ 64; exact hwinQ.2.2)
  have hS64 : (cfg.slots.toUInt64).toNat = cfg.slots := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by have := hv.2.1; omega)
  let j := due q % cfg.slots
  have hj : j < cfg.slots := Nat.mod_lt (due q) hv.1
  have hj32 : (UInt32.ofNat j).toNat = j :=
    UInt32.toNat_ofNat_of_lt' (by change j < 2 ^ 32; have := hv.2.1; omega)
  obtain ⟨vs, hArr, hvsLen⟩ := hr.arr hv
  have hqfind := Inlary.qFind_spec hlkQ hown hArr (UInt32.ofNat j) (by omega) d
  rw [hj32] at hqfind
  have hqnot : q ∉ slotList due cfg.slots v j := fun hm => hq (List.mem_filter.mp hm).1
  have hsepj : Llist.SepOn (slotP cfg o j) (· ∈ q :: slotList due cfg.slots v j) :=
    (hsep.mono (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_filter.mp hm).1)).toLlistSep j
  obtain ⟨m1, hcI, hrj1, hwI⟩ :=
    Llist.rep_insert (Llist.valid cfg.lc) hlkI (ownerAt_slot hv j) (hr.slots j hj) hqnot hk hkf hsepj d
  rw [argsV_slot hv j] at hcI
  let Sj : Path → Prop := fun x => x ∈ q :: v ∧ due x % cfg.slots = j
  have hwI_Sj : PWrites (Llist.fp cfg.lc (slotP cfg o j) Sj) m m1 :=
    hwI.mono (Llist.fp_mono (fun x hx => by
      rcases hx with rfl | hx
      · exact ⟨List.mem_cons_self, rfl⟩
      · have hxm := List.mem_filter.mp (List.mem_of_getLast? hx)
        exact ⟨List.mem_cons_of_mem _ hxm.1, of_decide_eq_true hxm.2⟩))
  have hwI' : PWrites (Llist.fp cfg.lc (slotP cfg o j) (· ∈ q :: v)) m m1 :=
    hwI_Sj.mono (Llist.fp_mono (fun _ h => h.1))
  have hcnt1 : rdP m1 o cfg.cntfld = some (.u32 (UInt32.ofNat v.length)) := by
    show readMem m1 (fldPath o cfg.cntfld) = _
    rw [hwI'.2 (fldPath o cfg.cntfld)
      (slot_fp_disj_owner_fld hv.2.2.2.2.2.2.1.symm hsep)
      (by show (rdP m o cfg.cntfld).isSome; rw [hr.cntV]; rfl)]
    exact hr.cntV
  let m2 := wrP m1 o cfg.cntfld (.u32 (UInt32.ofNat (v.length + 1)))
  have hwC : PWrites (fun w => w = fldPath o cfg.cntfld) m1 m2 :=
    (PWrites.refl (fun w => w = fldPath o cfg.cntfld) m1).wrP rfl _
  have hwAll : PWrites (wfp cfg o (· ∈ q :: v)) m m2 :=
    (hwI'.mono (fun _ h => Or.inr (Or.inr ⟨j, hj, h⟩))).trans
      (hwC.mono (fun _ h => Or.inr (Or.inl h)))
  have hnow1 : rdP m1 o cfg.nowfld = some (.u64 uNow) := by
    show readMem m1 (fldPath o cfg.nowfld) = _
    rw [hwI'.2 (fldPath o cfg.nowfld)
      (slot_fp_disj_owner_fld hv.2.2.2.2.2.1.symm hsep)
      (by show (rdP m o cfg.nowfld).isSome; rw [hr.nowV]; rfl)]
    exact hr.nowV
  have hW2 : WRep cfg m2 o due now (v ++ [q]) := by
    have hsepApp : SepW o (· ∈ v ++ [q]) := hsep.mono (fun x hx => by
      rcases List.mem_append.mp hx with h1 | h1
      · exact List.mem_cons_of_mem _ h1
      · simp at h1; subst h1; exact List.mem_cons_self)
    refine ⟨hr.nowLt, ?_, ?_, ?_, ?_, ?_, hsepApp⟩
    · show readMem m2 (fldPath o cfg.nowfld) = _
      rw [hwC.2 (fldPath o cfg.nowfld) (fun w hww => by
        subst hww; exact fldPath_ne_disjoint hv.2.2.2.2.1.symm)
        (by show (rdP m1 o cfg.nowfld).isSome; rw [hnow1]; rfl)]
      exact hnow1
    · simp only [m2, List.length_append, List.length_singleton]
      rw [rdP_wrP (Sep.refl o)]
      have hsome : (rdP m1 o cfg.cntfld).isSome = true := by rw [hcnt1]; rfl
      simp [hsome]
    · intro j' hj'
      by_cases he : j' = j
      · subst he
        have hlist : slotList due cfg.slots (v ++ [q]) j = slotList due cfg.slots v j ++ [q] := by
          simp [slotList, List.filter_append, j]
        rw [hlist]
        refine owner_fld_keep_slot hv.2.2.2.2.2.2.1.symm
          (hsepApp.mono (fun _ hx => (List.mem_filter.mp (hlist ▸ hx)).1)) hwC hrj1
      · have hlist : slotList due cfg.slots (v ++ [q]) j' = slotList due cfg.slots v j' := by
          have hne : due q % cfg.slots ≠ j' := fun h => he h.symm
          simp [slotList, List.filter_append, hne]
        rw [hlist]
        have hr1 : Llist.Rep cfg.lc m1 (slotP cfg o j') (slotList due cfg.slots v j') :=
          Llist.rep_reads (slotP cfg o j') (slotList due cfg.slots v j') m m1 (fun r hrf =>
            hwI_Sj.2 r (fun w hww =>
              slot_fp_disj_other_slot (Ne.symm he)
                (hsep.mono (fun x hx => hx.elim (fun h => h.1) (fun h => List.mem_cons_of_mem _ (List.mem_filter.mp h).1)))
                (fun x hx1 hx2 => he ((of_decide_eq_true (List.mem_filter.mp hx2).2).symm.trans hx1.2))
                w r hww hrf)
              (rep_readable (hr.slots j' hj') r hrf)) (hr.slots j' hj')
        exact owner_fld_keep_slot hv.2.2.2.2.2.2.1.symm
          (hr.sep.mono (fun _ hx => (List.mem_filter.mp hx).1)) hwC hr1
    · intro x hx
      have hxm : x ∈ q :: v := by
        rcases List.mem_append.mp hx with h1 | h1
        · exact List.mem_cons_of_mem _ h1
        · simp at h1; subst h1; exact List.mem_cons_self
      have hbase : now ≤ due x ∧ due x < now + cfg.slots ∧ due x < 2 ^ 64 ∧
          rdP m x cfg.duefld = some (.u64 (UInt64.ofNat (due x))) := by
        rcases List.mem_cons.mp hxm with rfl | hvx
        · exact ⟨hwinQ.1, hwinQ.2.1, hwinQ.2.2, hdueQ⟩
        · exact hr.dues x hvx
      refine ⟨hbase.1, hbase.2.1, hbase.2.2.1, ?_⟩
      have hd1 : rdP m1 x cfg.duefld = some (.u64 (UInt64.ofNat (due x))) := by
        show readMem m1 (fldPath x cfg.duefld) = _
        rw [hwI'.2 (fldPath x cfg.duefld) (slot_fp_disj_duefld hv.2.2.2.2.2.2.2 hsep hxm)
          (by show (rdP m x cfg.duefld).isSome; rw [hbase.2.2.2]; rfl)]
        exact hbase.2.2.2
      show readMem m2 (fldPath x cfg.duefld) = _
      rw [hwC.2 (fldPath x cfg.duefld) (fun w hww => by
        subst hww; rw [overlaps_symm]
        exact fld_disj_of_overlaps_false (hsep.1 x hxm) [.fld cfg.duefld] [.fld cfg.cntfld])
        (by show (rdP m1 x cfg.duefld).isSome; rw [hd1]; rfl)]
      exact hd1
    · rw [List.nodup_append]
      exact ⟨hr.nodup, by simp, fun a ha b hb e => by simp at hb; subst hb; subst e; exact hq ha⟩
  -- Execute `addDef`
  let l1 := loc.set "_now" (.u64 uNow)
  let l2 := l1.set "_due" (.u64 uDue)
  let l3 := l2.set "_diff" (.u64 (uDue - uNow))
  let l4 := l3.set "_idx" (.u32 (UInt32.ofNat j))
  let l5 := l4.set "_s" (.ptr (slotP cfg o j))
  have h1p : l1.get? "parent" = some (.ptr o) := by simp only [l1]; rw [Env.get?_set_ne _ (by decide)]; exact hpar
  have h1r : l1.get? "row" = some (.ptr q) := by simp only [l1]; rw [Env.get?_set_ne _ (by decide)]; exact hrow
  have h1n : l1.get? "_now" = some (.u64 uNow) := gss hnow0
  have h2p : l2.get? "parent" = some (.ptr o) := by simp only [l2]; rw [Env.get?_set_ne _ (by decide)]; exact h1p
  have h2r : l2.get? "row" = some (.ptr q) := by simp only [l2]; rw [Env.get?_set_ne _ (by decide)]; exact h1r
  have h2n : l2.get? "_now" = some (.u64 uNow) := by simp only [l2]; rw [Env.get?_set_ne _ (by decide)]; exact h1n
  have h2d : l2.get? "_due" = some (.u64 uDue) := gss (get?_set_isSome hdue0)
  have h3p : l3.get? "parent" = some (.ptr o) := by simp only [l3]; rw [Env.get?_set_ne _ (by decide)]; exact h2p
  have h3r : l3.get? "row" = some (.ptr q) := by simp only [l3]; rw [Env.get?_set_ne _ (by decide)]; exact h2r
  have h3d : l3.get? "_due" = some (.u64 uDue) := by simp only [l3]; rw [Env.get?_set_ne _ (by decide)]; exact h2d
  have h3df : l3.get? "_diff" = some (.u64 (uDue - uNow)) := gss (get?_set_isSome (get?_set_isSome hdiff0))
  have h4p : l4.get? "parent" = some (.ptr o) := by simp only [l4]; rw [Env.get?_set_ne _ (by decide)]; exact h3p
  have h4r : l4.get? "row" = some (.ptr q) := by simp only [l4]; rw [Env.get?_set_ne _ (by decide)]; exact h3r
  have h4i : l4.get? "_idx" = some (.u32 (UInt32.ofNat j)) := gss (get?_set_isSome (get?_set_isSome (get?_set_isSome hidx0)))
  have h5p : l5.get? "parent" = some (.ptr o) := by simp only [l5]; rw [Env.get?_set_ne _ (by decide)]; exact h4p
  have h5r : l5.get? "row" = some (.ptr q) := by simp only [l5]; rw [Env.get?_set_ne _ (by decide)]; exact h4r
  have h5s : l5.get? "_s" = some (.ptr (slotP cfg o j)) := gss (get?_set_isSome (get?_set_isSome (get?_set_isSome (get?_set_isSome hs0))))
  have hlt_ev : evalExpr (m.toStore l2) (lt (rv "_due") (rv "_now")) = .ok (.bool false) := by
    refine (ev_bin_ok (by decide) (by decide) (ev_var h2d) (ev_var h2n) rfl).trans ?_
    simp [UInt64.lt_iff_toNat_lt, huDue, huNow]; omega
  have hdiff_nat : (uDue - uNow).toNat = due q - now := by
    rw [UInt64.toNat_sub_of_le uDue uNow (UInt64.le_iff_toNat_le.mpr (by rw [huNow, huDue]; exact hwinQ.1)),
        huDue, huNow]
  have hle_ev : evalExpr (m.toStore l3) (le (u64l cfg.slots) (rv "_diff")) = .ok (.bool false) := by
    refine (ev_bin_ok (by decide) (by decide) rfl (ev_var h3df) rfl).trans ?_
    simp [UInt64.le_iff_toNat_le, hS64, hdiff_nat]; omega
  have hsub_ev : evalExpr (m.toStore l2) (sub (rv "_due") (rv "_now")) = .ok (.u64 (uDue - uNow)) :=
    ev_bin_ok (by decide) (by decide) (ev_var h2d) (ev_var h2n) rfl
  have hmod_ev : evalExpr (m.toStore l3) (.cast .u32 (.bin .mod (rv "_due") (u64l cfg.slots))) =
      .ok (.u32 (UInt32.ofNat j)) := by
    have h := ev_u64_mod_cast hv.1 hv.2.1 (ev_var h3d (m := m))
    rwa [huDue] at h
  have hinc_ev : evalExpr (m1.toStore l5) (add (rf "parent" cfg.cntfld) (u32l 1)) =
      .ok (.u32 (UInt32.ofNat (v.length + 1))) := by
    refine (ev_bin_ok (by decide) (by decide) (ev_pq h5p hcnt1) rfl rfl).trans ?_
    congr 2; exact ui32_add_one v.length
  obtain ⟨m', _, hcall, rfl, hW', hw'⟩ :=
    callAt_some (P := fun m' val => val = .bool true ∧ WRep cfg m' o due now (v ++ [q]) ∧
      PWrites (wfp cfg o (· ∈ q :: v)) m m') hlk hfr hbody (by
      refine s_var hnow0 (ev_pq hpar hr.nowV) ?_
      refine s_var (get?_set_isSome hdue0) (ev_pq h1r hdueQ) ?_
      refine ex_when hlt_ev ?_
      simp only [Bool.false_eq_true, if_false, List.nil_append]
      refine s_var (get?_set_isSome (get?_set_isSome hdiff0)) hsub_ev ?_
      refine ex_when hle_ev ?_
      simp only [Bool.false_eq_true, if_false, List.nil_append]
      refine s_var (get?_set_isSome (get?_set_isSome (get?_set_isSome hidx0))) hmod_ev ?_
      refine ex_call_to (get?_set_isSome (get?_set_isSome (get?_set_isSome (get?_set_isSome hs0))))
        (qfind_args_eval h4p h4i) hqfind ?_
      refine ex_call (mapM_evalExpr_cons (ev_var h5s) (mapM_evalExpr_cons (ev_var h5r) rfl)) hcI ?_
      refine ex_cons (x_set_pq h5p hcnt1 hinc_ev) ?_
      exact ex_ret (x_ret_some rfl) ⟨.bool true, rfl, rfl, hW2, hwAll⟩)
  exact ⟨m', hcall, hW', hw'⟩

/-- **`Add(row)`** outside `[now, now + slots)`: returns `false`, memory unchanged. -/
theorem add_refused {cfg : Cfg} {p : Program} (hv : cfg.Valid)
    (hlk : lookupFun p (cfg.c.fn "Add") = .ok (addDef cfg))
    {m : Mem} {o q : Path} {due : Path → Nat} {now : Nat} {v : List Path} {uDue : UInt64}
    (hown : OwnerAt cfg.c o) (hr : WRep cfg m o due now v)
    (hdueQ : rdP m q cfg.duefld = some (.u64 uDue))
    (hout : uDue.toNat < now ∨ now + cfg.slots ≤ uDue.toNat) (d : Nat) :
    callAt p (d + 1) m (cfg.c.fn "Add") (argsV cfg.c o ++ [.ptr q]) = .ok (m, some (.bool false)) := by
  have hfr := frame_fnPV (c := cfg.c) (m := m) hown (hr.glob hown) (op := "Add")
    (ps := [("row", ptrT cfg.lc.elem)]) (r := some (.scalar .bool))
    (ls := [u64L "_now", u64L "_due", u64L "_diff", u32L "_idx", ptrL "_s" cfg.c.elem])
    (body := [ set (lv "_now") (rf "parent" cfg.nowfld)
             , set (lv "_due") (rf "row" cfg.duefld)
             , when (lt (rv "_due") (rv "_now")) [ret (bl false)]
             , set (lv "_diff") (sub (rv "_due") (rv "_now"))
             , when (le (u64l cfg.slots) (rv "_diff")) [ret (bl false)]
             , set (lv "_idx") (.cast .u32 (.bin .mod (rv "_due") (u64l cfg.slots)))
             , callTo "_s" (cfg.c.fn "qFind") (cfg.c.args ++ [rv "_idx"])
             , call (cfg.lc.fn "Insert") [rv "_s", rv "row"]
             , set (fx "parent" cfg.cntfld) (add (rf "parent" cfg.cntfld) (u32l 1))
             , ret (bl true) ])
    rfl
    (by intro ld hld
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hld
        rcases hld with rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := [.ptr q]) rfl
  generalize hloc : frameOfV cfg.c o [("row", ptrT cfg.lc.elem)] [.ptr q]
    [u64L "_now", u64L "_due", u64L "_diff", u32L "_idx", ptrL "_s" cfg.c.elem] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have hrow : loc.get? "row" = some (.ptr q) := by rw [← hloc]; frame_get hown
  have hnow0 : (loc.get? "_now").isSome := by rw [← hloc]; frame_get hown
  have hdue0 : (loc.get? "_due").isSome := by rw [← hloc]; frame_get hown
  have hdiff0 : (loc.get? "_diff").isSome := by rw [← hloc]; frame_get hown
  have hbody : (addDef cfg).body = Stmt.block
      [ set (lv "_now") (rf "parent" cfg.nowfld)
      , set (lv "_due") (rf "row" cfg.duefld)
      , when (lt (rv "_due") (rv "_now")) [ret (bl false)]
      , set (lv "_diff") (sub (rv "_due") (rv "_now"))
      , when (le (u64l cfg.slots) (rv "_diff")) [ret (bl false)]
      , set (lv "_idx") (.cast .u32 (.bin .mod (rv "_due") (u64l cfg.slots)))
      , callTo "_s" (cfg.c.fn "qFind") (cfg.c.args ++ [rv "_idx"])
      , call (cfg.lc.fn "Insert") [rv "_s", rv "row"]
      , set (fx "parent" cfg.cntfld) (add (rf "parent" cfg.cntfld) (u32l 1))
      , ret (bl true) ] := rfl
  let uNow := UInt64.ofNat now
  have huNow : uNow.toNat = now := UInt64.toNat_ofNat_of_lt' (by change now < 2 ^ 64; exact hr.nowLt)
  have hS64 : (cfg.slots.toUInt64).toNat = cfg.slots := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by have := hv.2.1; omega)
  let l1 := loc.set "_now" (.u64 uNow)
  let l2 := l1.set "_due" (.u64 uDue)
  have h1r : l1.get? "row" = some (.ptr q) := by simp only [l1]; rw [Env.get?_set_ne _ (by decide)]; exact hrow
  have h1n : l1.get? "_now" = some (.u64 uNow) := gss hnow0
  have h2n : l2.get? "_now" = some (.u64 uNow) := by simp only [l2]; rw [Env.get?_set_ne _ (by decide)]; exact h1n
  have h2d : l2.get? "_due" = some (.u64 uDue) := gss (get?_set_isSome hdue0)
  refine callAt_val hlk hfr hbody ?_
  refine s_var hnow0 (ev_pq hpar hr.nowV) ?_
  refine s_var (get?_set_isSome hdue0) (ev_pq h1r hdueQ) ?_
  rcases hout with hlt | hge
  · have hlt_ev : evalExpr (m.toStore l2) (lt (rv "_due") (rv "_now")) = .ok (.bool true) := by
      refine (ev_bin_ok (by decide) (by decide) (ev_var h2d) (ev_var h2n) rfl).trans ?_
      simp [UInt64.lt_iff_toNat_lt, huNow, hlt]
    refine ex_when hlt_ev ?_
    simp only [if_true, List.cons_append, List.nil_append]
    exact ex_ret (x_ret_some rfl) ⟨rfl, rfl⟩
  · have hlt_ev : evalExpr (m.toStore l2) (lt (rv "_due") (rv "_now")) = .ok (.bool false) := by
      refine (ev_bin_ok (by decide) (by decide) (ev_var h2d) (ev_var h2n) rfl).trans ?_
      simp [UInt64.lt_iff_toNat_lt, huNow]; omega
    refine ex_when hlt_ev ?_
    simp only [Bool.false_eq_true, if_false, List.nil_append]
    have hsub_ev : evalExpr (m.toStore l2) (sub (rv "_due") (rv "_now")) = .ok (.u64 (uDue - uNow)) :=
      ev_bin_ok (by decide) (by decide) (ev_var h2d) (ev_var h2n) rfl
    refine s_var (get?_set_isSome (get?_set_isSome hdiff0)) hsub_ev ?_
    let l3 := l2.set "_diff" (.u64 (uDue - uNow))
    have h3df : l3.get? "_diff" = some (.u64 (uDue - uNow)) := gss (get?_set_isSome (get?_set_isSome hdiff0))
    have hdiff_nat : (uDue - uNow).toNat = uDue.toNat - now := by
      rw [UInt64.toNat_sub_of_le uDue uNow (UInt64.le_iff_toNat_le.mpr (by rw [huNow]; omega)), huNow]
    have hle_ev : evalExpr (m.toStore l3) (le (u64l cfg.slots) (rv "_diff")) = .ok (.bool true) := by
      refine (ev_bin_ok (by decide) (by decide) rfl (ev_var h3df) rfl).trans ?_
      simp [UInt64.le_iff_toNat_le, hS64, hdiff_nat]; omega
    refine ex_when hle_ev ?_
    simp only [if_true, List.cons_append, List.nil_append]
    exact ex_ret (x_ret_some rfl) ⟨rfl, rfl⟩

/-! ## `Cancel` -/

/-- **`Cancel(row)`**: removes pending `q ∈ v` from slot `due q % slots`, decrements `cntfld`,
establishes `WRep` on `v.erase q` and clear `Llist.EncE` on `q`, writing only `wfp cfg o (· ∈ v)`. -/
theorem cancel_spec {cfg : Cfg} {p : Program} (hv : cfg.Valid)
    (hlk : lookupFun p (cfg.c.fn "Cancel") = .ok (cancelDef cfg))
    (hlkQ : lookupFun p (cfg.c.fn "qFind") = .ok (Inlary.qFindDef cfg.c))
    (hlkR : lookupFun p (cfg.lc.fn "Remove") = .ok (Llist.removeDef cfg.lc))
    {m : Mem} {o q : Path} {due : Path → Nat} {now : Nat} {v : List Path}
    (hown : OwnerAt cfg.c o) (hr : WRep cfg m o due now v) (hq : q ∈ v) (d : Nat) :
    ∃ m', callAt p (d + 1) m (cfg.c.fn "Cancel") (argsV cfg.c o ++ [.ptr q]) = .ok (m', none) ∧
      WRep cfg m' o due now (v.erase q) ∧ Llist.EncE cfg.lc m' q ⟨none, none, false⟩ ∧
      PWrites (wfp cfg o (· ∈ v)) m m' := by
  have hfr := frame_fnPV (c := cfg.c) (m := m) hown (hr.glob hown) (op := "Cancel")
    (ps := [("row", ptrT cfg.lc.elem)]) (r := none)
    (ls := [u32L "_idx", ptrL "_s" cfg.c.elem])
    (body := [ set (lv "_idx") (.cast .u32 (.bin .mod (rf "row" cfg.duefld) (u64l cfg.slots)))
             , callTo "_s" (cfg.c.fn "qFind") (cfg.c.args ++ [rv "_idx"])
             , call (cfg.lc.fn "Remove") [rv "_s", rv "row"]
             , set (fx "parent" cfg.cntfld) (sub (rf "parent" cfg.cntfld) (u32l 1)) ])
    (by simp [blk, Stmt.block, stmtMentions, lvalMentions, exprMentions, set, fx])
    (by intro ld hld
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hld
        rcases hld with rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := [.ptr q]) rfl
  generalize hloc : frameOfV cfg.c o [("row", ptrT cfg.lc.elem)] [.ptr q]
    [u32L "_idx", ptrL "_s" cfg.c.elem] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have hrow : loc.get? "row" = some (.ptr q) := by rw [← hloc]; frame_get hown
  have hidx0 : (loc.get? "_idx").isSome := by rw [← hloc]; frame_get hown
  have hs0 : (loc.get? "_s").isSome := by rw [← hloc]; frame_get hown
  have hbody : (cancelDef cfg).body = Stmt.block
      [ set (lv "_idx") (.cast .u32 (.bin .mod (rf "row" cfg.duefld) (u64l cfg.slots)))
      , callTo "_s" (cfg.c.fn "qFind") (cfg.c.args ++ [rv "_idx"])
      , call (cfg.lc.fn "Remove") [rv "_s", rv "row"]
      , set (fx "parent" cfg.cntfld) (sub (rf "parent" cfg.cntfld) (u32l 1)) ] := rfl
  have hqD := hr.dues q hq
  let uDue := UInt64.ofNat (due q)
  have huDue : uDue.toNat = due q := UInt64.toNat_ofNat_of_lt' (by change due q < 2 ^ 64; exact hqD.2.2.1)
  let j := due q % cfg.slots
  have hj : j < cfg.slots := Nat.mod_lt (due q) hv.1
  have hj32 : (UInt32.ofNat j).toNat = j :=
    UInt32.toNat_ofNat_of_lt' (by change j < 2 ^ 32; have := hv.2.1; omega)
  obtain ⟨vs, hArr, hvsLen⟩ := hr.arr hv
  have hqfind := Inlary.qFind_spec hlkQ hown hArr (UInt32.ofNat j) (by omega) d
  rw [hj32] at hqfind
  have hq_slot : q ∈ slotList due cfg.slots v j :=
    List.mem_filter.mpr ⟨hq, decide_eq_true rfl⟩
  obtain ⟨m1, hcR, hrj1, hek1, hwR⟩ :=
    Llist.rep_remove (Llist.valid cfg.lc) hlkR (ownerAt_slot hv j) (hr.slots j hj) hq_slot d
  rw [argsV_slot hv j] at hcR
  have hwR_slot : PWrites (Llist.fp cfg.lc (slotP cfg o j) (· ∈ slotList due cfg.slots v j)) m m1 :=
    hwR.mono (Llist.fp_mono (fun x hx => by
      rcases hx with rfl | hx | hx
      · exact hq_slot
      · exact prevB_mem hx
      · exact nextAfter_mem hx))
  have hwR' : PWrites (Llist.fp cfg.lc (slotP cfg o j) (· ∈ v)) m m1 :=
    hwR_slot.mono (Llist.fp_mono (fun _ hx => (List.mem_filter.mp hx).1))
  have hcnt1 : rdP m1 o cfg.cntfld = some (.u32 (UInt32.ofNat v.length)) := by
    show readMem m1 (fldPath o cfg.cntfld) = _
    rw [hwR'.2 (fldPath o cfg.cntfld)
      (slot_fp_disj_owner_fld hv.2.2.2.2.2.2.1.symm hr.sep)
      (by show (rdP m o cfg.cntfld).isSome; rw [hr.cntV]; rfl)]
    exact hr.cntV
  have hlenE : (v.erase q).length + 1 = v.length := length_erase_of_mem hq
  let m2 := wrP m1 o cfg.cntfld (.u32 (UInt32.ofNat (v.erase q).length))
  have hwC : PWrites (fun w => w = fldPath o cfg.cntfld) m1 m2 :=
    (PWrites.refl (fun w => w = fldPath o cfg.cntfld) m1).wrP rfl _
  have hwAll : PWrites (wfp cfg o (· ∈ v)) m m2 :=
    (hwR'.mono (fun _ h => Or.inr (Or.inr ⟨j, hj, h⟩))).trans
      (hwC.mono (fun _ h => Or.inr (Or.inl h)))
  have hnow1 : rdP m1 o cfg.nowfld = some (.u64 (UInt64.ofNat now)) := by
    show readMem m1 (fldPath o cfg.nowfld) = _
    rw [hwR'.2 (fldPath o cfg.nowfld)
      (slot_fp_disj_owner_fld hv.2.2.2.2.2.1.symm hr.sep)
      (by show (rdP m o cfg.nowfld).isSome; rw [hr.nowV]; rfl)]
    exact hr.nowV
  have hW2 : WRep cfg m2 o due now (v.erase q) := by
    have hsepE : SepW o (· ∈ v.erase q) := hr.sep.mono (fun _ hx => List.mem_of_mem_erase hx)
    refine ⟨hr.nowLt, ?_, ?_, ?_, ?_, hr.nodup.erase q, hsepE⟩
    · show readMem m2 (fldPath o cfg.nowfld) = _
      rw [hwC.2 (fldPath o cfg.nowfld) (fun w hww => by
        subst hww; exact fldPath_ne_disjoint hv.2.2.2.2.1.symm)
        (by show (rdP m1 o cfg.nowfld).isSome; rw [hnow1]; rfl)]
      exact hnow1
    · simp only [m2]
      rw [rdP_wrP (Sep.refl o)]
      have hsome : (rdP m1 o cfg.cntfld).isSome = true := by rw [hcnt1]; rfl
      simp [hsome]
    · intro j' hj'
      by_cases he : j' = j
      · subst he
        have hlist : slotList due cfg.slots (v.erase q) j = (slotList due cfg.slots v j).erase q :=
          (filter_erase_nodup _ hr.nodup).symm
        rw [hlist]
        exact owner_fld_keep_slot hv.2.2.2.2.2.2.1.symm
          (hr.sep.mono (fun _ hx => (List.mem_filter.mp (List.mem_of_mem_erase hx)).1)) hwC hrj1
      · have hlist : slotList due cfg.slots (v.erase q) j' = slotList due cfg.slots v j' :=
          filter_erase_of_false (p := fun x => decide (due x % cfg.slots = j'))
            (decide_eq_false (fun (h : due q % cfg.slots = j') => he h.symm)) v
        rw [hlist]
        have hr1 : Llist.Rep cfg.lc m1 (slotP cfg o j') (slotList due cfg.slots v j') :=
          Llist.rep_reads (slotP cfg o j') (slotList due cfg.slots v j') m m1 (fun r hrf =>
            hwR_slot.2 r (fun w hww =>
              slot_fp_disj_other_slot (Ne.symm he)
                (hr.sep.mono (fun _ hx => hx.elim (fun h => (List.mem_filter.mp h).1) (fun h => (List.mem_filter.mp h).1)))
                (fun x hx1 hx2 => he ((of_decide_eq_true (List.mem_filter.mp hx2).2).symm.trans
                  (of_decide_eq_true (List.mem_filter.mp hx1).2)))
                w r hww hrf)
              (rep_readable (hr.slots j' hj') r hrf)) (hr.slots j' hj')
        exact owner_fld_keep_slot hv.2.2.2.2.2.2.1.symm
          (hr.sep.mono (fun _ hx => (List.mem_filter.mp hx).1)) hwC hr1
    · intro x hx
      have hxm : x ∈ v := List.mem_of_mem_erase hx
      obtain ⟨h1, h2, h3, h4⟩ := hr.dues x hxm
      refine ⟨h1, h2, h3, ?_⟩
      have hd1 : rdP m1 x cfg.duefld = some (.u64 (UInt64.ofNat (due x))) := by
        show readMem m1 (fldPath x cfg.duefld) = _
        rw [hwR'.2 (fldPath x cfg.duefld) (slot_fp_disj_duefld hv.2.2.2.2.2.2.2 hr.sep hxm)
          (by show (rdP m x cfg.duefld).isSome; rw [h4]; rfl)]
        exact h4
      show readMem m2 (fldPath x cfg.duefld) = _
      rw [hwC.2 (fldPath x cfg.duefld) (fun w hww => by
        subst hww; rw [overlaps_symm]
        exact fld_disj_of_overlaps_false (hr.sep.1 x hxm) [.fld cfg.duefld] [.fld cfg.cntfld])
        (by show (rdP m1 x cfg.duefld).isSome; rw [hd1]; rfl)]
      exact hd1
  have hek2 : Llist.EncE cfg.lc m2 q ⟨none, none, false⟩ := by
    have keepF : ∀ f val, rdP m1 q f = some val → rdP m2 q f = some val := fun f val hrv => by
      show readMem m2 (fldPath q f) = some val
      rw [hwC.2 (fldPath q f) (fun w hww => by
        subst hww; rw [overlaps_symm]
        exact fld_disj_of_overlaps_false (hr.sep.1 q hq) [.fld f] [.fld cfg.cntfld])
        (by show (rdP m1 q f).isSome; rw [hrv]; rfl)]
      exact hrv
    exact ⟨keepF _ _ hek1.1, keepF _ _ hek1.2.1, keepF _ _ hek1.2.2⟩
  -- Execute `cancelDef`
  let l1 := loc.set "_idx" (.u32 (UInt32.ofNat j))
  let l2 := l1.set "_s" (.ptr (slotP cfg o j))
  have h1p : l1.get? "parent" = some (.ptr o) := by simp only [l1]; rw [Env.get?_set_ne _ (by decide)]; exact hpar
  have h1r : l1.get? "row" = some (.ptr q) := by simp only [l1]; rw [Env.get?_set_ne _ (by decide)]; exact hrow
  have h1i : l1.get? "_idx" = some (.u32 (UInt32.ofNat j)) := gss hidx0
  have h2p : l2.get? "parent" = some (.ptr o) := by simp only [l2]; rw [Env.get?_set_ne _ (by decide)]; exact h1p
  have h2r : l2.get? "row" = some (.ptr q) := by simp only [l2]; rw [Env.get?_set_ne _ (by decide)]; exact h1r
  have h2s : l2.get? "_s" = some (.ptr (slotP cfg o j)) := gss (get?_set_isSome hs0)
  have hmod_ev : evalExpr (m.toStore loc) (.cast .u32 (.bin .mod (rf "row" cfg.duefld) (u64l cfg.slots))) =
      .ok (.u32 (UInt32.ofNat j)) := by
    have h := ev_u64_mod_cast hv.1 hv.2.1 (ev_pq hrow hqD.2.2.2)
    rwa [huDue] at h
  have hdec_ev : evalExpr (m1.toStore l2) (sub (rf "parent" cfg.cntfld) (u32l 1)) =
      .ok (.u32 (UInt32.ofNat (v.erase q).length)) := by
    refine (ev_bin_ok (by decide) (by decide) (ev_pq h2p hcnt1) rfl rfl).trans ?_
    congr 2
    rw [← hlenE]; exact ui32_sub_one (v.erase q).length
  refine callAt_none (P := fun m' => WRep cfg m' o due now (v.erase q) ∧
      Llist.EncE cfg.lc m' q ⟨none, none, false⟩ ∧ PWrites (wfp cfg o (· ∈ v)) m m')
    hlk hfr hbody ?_
  refine s_var hidx0 hmod_ev ?_
  refine ex_call_to (get?_set_isSome hs0) (qfind_args_eval h1p h1i) hqfind ?_
  refine ex_call (mapM_evalExpr_cons (ev_var h2s) (mapM_evalExpr_cons (ev_var h2r) rfl)) hcR ?_
  refine ex_cons (x_set_pq h2p hcnt1 hdec_ev) ?_
  exact ex_nil ⟨rfl, hW2, hek2, hwAll⟩

/-! ## `PopDue` -/

/-- **`PopDue()`** when `v.filter (due · = now) = q :: rest`: removes and returns `q`,
decrements `cntfld`, establishes `WRep` on `v.erase q`, and writes only `wfp cfg o (· ∈ v)`. -/
theorem popDue_some {cfg : Cfg} {p : Program} (hv : cfg.Valid)
    (hlk : lookupFun p (cfg.c.fn "PopDue") = .ok (popDueDef cfg))
    (hlkQ : lookupFun p (cfg.c.fn "qFind") = .ok (Inlary.qFindDef cfg.c))
    (hlkR : lookupFun p (cfg.lc.fn "Remove") = .ok (Llist.removeDef cfg.lc))
    (hlkRF : lookupFun p (cfg.lc.fn "RemoveFirst") = .ok (Llist.removeFirstDef cfg.lc))
    {m : Mem} {o q : Path} {due : Path → Nat} {now : Nat} {v rest : List Path}
    (hown : OwnerAt cfg.c o) (hr : WRep cfg m o due now v)
    (hfil : v.filter (fun r => decide (due r = now)) = q :: rest) (d : Nat) :
    ∃ m', callAt p (d + 2) m (cfg.c.fn "PopDue") (argsV cfg.c o) = .ok (m', some (.ptr q)) ∧
      WRep cfg m' o due now (v.erase q) ∧ Llist.EncE cfg.lc m' q ⟨none, none, false⟩ ∧
      PWrites (wfp cfg o (· ∈ v)) m m' := by
  have hfr := frame_fnPV (c := cfg.c) (m := m) hown (hr.glob hown) (op := "PopDue")
    (ps := []) (r := some (ptrT cfg.lc.elem))
    (ls := [u32L "_idx", ptrL "_s" cfg.c.elem, ptrL "_r" cfg.lc.elem])
    (body := [ set (lv "_idx") (.cast .u32 (.bin .mod (rf "parent" cfg.nowfld) (u64l cfg.slots)))
             , callTo "_s" (cfg.c.fn "qFind") (cfg.c.args ++ [rv "_idx"])
             , callTo "_r" (cfg.lc.fn "RemoveFirst") [rv "_s"]
             , when (notNull "_r" cfg.lc.elem)
                 [ set (fx "parent" cfg.cntfld) (sub (rf "parent" cfg.cntfld) (u32l 1)) ]
             , ret (rv "_r") ])
    rfl
    (by intro ld hld
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hld
        rcases hld with rfl | rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := []) rfl
  rw [List.append_nil] at hfr
  generalize hloc : frameOfV cfg.c o [] [] [u32L "_idx", ptrL "_s" cfg.c.elem, ptrL "_r" cfg.lc.elem] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have hidx0 : (loc.get? "_idx").isSome := by rw [← hloc]; frame_get hown
  have hs0 : (loc.get? "_s").isSome := by rw [← hloc]; frame_get hown
  have hr0 : (loc.get? "_r").isSome := by rw [← hloc]; frame_get hown
  have hbody : (popDueDef cfg).body = Stmt.block
      [ set (lv "_idx") (.cast .u32 (.bin .mod (rf "parent" cfg.nowfld) (u64l cfg.slots)))
      , callTo "_s" (cfg.c.fn "qFind") (cfg.c.args ++ [rv "_idx"])
      , callTo "_r" (cfg.lc.fn "RemoveFirst") [rv "_s"]
      , when (notNull "_r" cfg.lc.elem)
          [ set (fx "parent" cfg.cntfld) (sub (rf "parent" cfg.cntfld) (u32l 1)) ]
      , ret (rv "_r") ] := rfl
  have huNow : (UInt64.ofNat now).toNat = now :=
    UInt64.toNat_ofNat_of_lt' (by change now < 2 ^ 64; exact hr.nowLt)
  let j := now % cfg.slots
  have hj : j < cfg.slots := Nat.mod_lt now hv.1
  have hj32 : (UInt32.ofNat j).toNat = j :=
    UInt32.toNat_ofNat_of_lt' (by change j < 2 ^ 32; have := hv.2.1; omega)
  have hslot_eq : slotList due cfg.slots v j = q :: rest := by
    have h := slotList_now_eq hv hr 0 hv.1
    simpa [j, hfil] using h
  have hq_fil : q ∈ v.filter (fun r => decide (due r = now)) := by rw [hfil]; exact List.mem_cons_self
  have hq : q ∈ v := (List.mem_filter.mp hq_fil).1
  have hdueq : due q = now := of_decide_eq_true (List.mem_filter.mp hq_fil).2
  obtain ⟨vs, hArr, hvsLen⟩ := hr.arr hv
  have hqfind := Inlary.qFind_spec hlkQ hown hArr (UInt32.ofNat j) (by omega) (d + 1)
  rw [hj32] at hqfind
  have hrj0 : Llist.Rep cfg.lc m (slotP cfg o j) (q :: rest) := hslot_eq ▸ hr.slots j hj
  obtain ⟨m1, hcRF, hrj1, hwRF, hek1_fn⟩ :=
    Llist.rep_removeFirst (Llist.valid cfg.lc) hlkR hlkRF (ownerAt_slot hv j) hrj0 d
  rw [argsV_slot hv j, List.head?_cons] at hcRF
  rw [List.tail_cons] at hrj1
  have hek1 : Llist.EncE cfg.lc m1 q ⟨none, none, false⟩ := hek1_fn q rfl
  have hwRF_slot : PWrites (Llist.fp cfg.lc (slotP cfg o j) (· ∈ slotList due cfg.slots v j)) m m1 :=
    hwRF.mono (Llist.fp_mono (fun _ hx => by rw [hslot_eq]; exact hx))
  have hwRF' : PWrites (Llist.fp cfg.lc (slotP cfg o j) (· ∈ v)) m m1 :=
    hwRF_slot.mono (Llist.fp_mono (fun _ hx => (List.mem_filter.mp hx).1))
  have hcnt1 : rdP m1 o cfg.cntfld = some (.u32 (UInt32.ofNat v.length)) := by
    show readMem m1 (fldPath o cfg.cntfld) = _
    rw [hwRF'.2 (fldPath o cfg.cntfld)
      (slot_fp_disj_owner_fld hv.2.2.2.2.2.2.1.symm hr.sep)
      (by show (rdP m o cfg.cntfld).isSome; rw [hr.cntV]; rfl)]
    exact hr.cntV
  have hlenE : (v.erase q).length + 1 = v.length := length_erase_of_mem hq
  let m2 := wrP m1 o cfg.cntfld (.u32 (UInt32.ofNat (v.erase q).length))
  have hwC : PWrites (fun w => w = fldPath o cfg.cntfld) m1 m2 :=
    (PWrites.refl (fun w => w = fldPath o cfg.cntfld) m1).wrP rfl _
  have hwAll : PWrites (wfp cfg o (· ∈ v)) m m2 :=
    (hwRF'.mono (fun _ h => Or.inr (Or.inr ⟨j, hj, h⟩))).trans
      (hwC.mono (fun _ h => Or.inr (Or.inl h)))
  have hnow1 : rdP m1 o cfg.nowfld = some (.u64 (UInt64.ofNat now)) := by
    show readMem m1 (fldPath o cfg.nowfld) = _
    rw [hwRF'.2 (fldPath o cfg.nowfld)
      (slot_fp_disj_owner_fld hv.2.2.2.2.2.1.symm hr.sep)
      (by show (rdP m o cfg.nowfld).isSome; rw [hr.nowV]; rfl)]
    exact hr.nowV
  have hW2 : WRep cfg m2 o due now (v.erase q) := by
    have hsepE : SepW o (· ∈ v.erase q) := hr.sep.mono (fun _ hx => List.mem_of_mem_erase hx)
    refine ⟨hr.nowLt, ?_, ?_, ?_, ?_, hr.nodup.erase q, hsepE⟩
    · show readMem m2 (fldPath o cfg.nowfld) = _
      rw [hwC.2 (fldPath o cfg.nowfld) (fun w hww => by
        subst hww; exact fldPath_ne_disjoint hv.2.2.2.2.1.symm)
        (by show (rdP m1 o cfg.nowfld).isSome; rw [hnow1]; rfl)]
      exact hnow1
    · simp only [m2]
      rw [rdP_wrP (Sep.refl o)]
      have hsome : (rdP m1 o cfg.cntfld).isSome = true := by rw [hcnt1]; rfl
      simp [hsome]
    · intro j' hj'
      by_cases he : j' = j
      · subst he
        have hlist : slotList due cfg.slots (v.erase q) j = rest := by
          have h1 := (filter_erase_nodup (fun x => decide (due x % cfg.slots = j)) (q := q) hr.nodup).symm
          show (v.erase q).filter (fun x => decide (due x % cfg.slots = j)) = rest
          rw [h1]
          have h2 : v.filter (fun x => decide (due x % cfg.slots = j)) = q :: rest := hslot_eq
          rw [h2]; simp
        rw [hlist]
        exact owner_fld_keep_slot hv.2.2.2.2.2.2.1.symm
          (hr.sep.mono (fun x hx => by
            have hm : x ∈ slotList due cfg.slots v j := by rw [hslot_eq]; exact List.mem_cons_of_mem _ hx
            exact (List.mem_filter.mp hm).1))
          hwC hrj1
      · have hlist : slotList due cfg.slots (v.erase q) j' = slotList due cfg.slots v j' :=
          filter_erase_of_false (p := fun x => decide (due x % cfg.slots = j'))
            (decide_eq_false (fun (h : due q % cfg.slots = j') => he (by rw [← h, hdueq]))) v
        rw [hlist]
        have hr1 : Llist.Rep cfg.lc m1 (slotP cfg o j') (slotList due cfg.slots v j') :=
          Llist.rep_reads (slotP cfg o j') (slotList due cfg.slots v j') m m1 (fun r hrf =>
            hwRF_slot.2 r (fun w hww =>
              slot_fp_disj_other_slot (Ne.symm he)
                (hr.sep.mono (fun _ hx => hx.elim (fun h => (List.mem_filter.mp h).1) (fun h => (List.mem_filter.mp h).1)))
                (fun x hx1 hx2 => he ((of_decide_eq_true (List.mem_filter.mp hx2).2).symm.trans
                  (of_decide_eq_true (List.mem_filter.mp hx1).2)))
                w r hww hrf)
              (rep_readable (hr.slots j' hj') r hrf)) (hr.slots j' hj')
        exact owner_fld_keep_slot hv.2.2.2.2.2.2.1.symm
          (hr.sep.mono (fun _ hx => (List.mem_filter.mp hx).1)) hwC hr1
    · intro x hx
      have hxm : x ∈ v := List.mem_of_mem_erase hx
      obtain ⟨h1, h2, h3, h4⟩ := hr.dues x hxm
      refine ⟨h1, h2, h3, ?_⟩
      have hd1 : rdP m1 x cfg.duefld = some (.u64 (UInt64.ofNat (due x))) := by
        show readMem m1 (fldPath x cfg.duefld) = _
        rw [hwRF'.2 (fldPath x cfg.duefld) (slot_fp_disj_duefld hv.2.2.2.2.2.2.2 hr.sep hxm)
          (by show (rdP m x cfg.duefld).isSome; rw [h4]; rfl)]
        exact h4
      show readMem m2 (fldPath x cfg.duefld) = _
      rw [hwC.2 (fldPath x cfg.duefld) (fun w hww => by
        subst hww; rw [overlaps_symm]
        exact fld_disj_of_overlaps_false (hr.sep.1 x hxm) [.fld cfg.duefld] [.fld cfg.cntfld])
        (by show (rdP m1 x cfg.duefld).isSome; rw [hd1]; rfl)]
      exact hd1
  have hek2 : Llist.EncE cfg.lc m2 q ⟨none, none, false⟩ := by
    have keepF : ∀ f val, rdP m1 q f = some val → rdP m2 q f = some val := fun f val hrv => by
      show readMem m2 (fldPath q f) = some val
      rw [hwC.2 (fldPath q f) (fun w hww => by
        subst hww; rw [overlaps_symm]
        exact fld_disj_of_overlaps_false (hr.sep.1 q hq) [.fld f] [.fld cfg.cntfld])
        (by show (rdP m1 q f).isSome; rw [hrv]; rfl)]
      exact hrv
    exact ⟨keepF _ _ hek1.1, keepF _ _ hek1.2.1, keepF _ _ hek1.2.2⟩
  -- Execute `popDueDef`
  let l1 := loc.set "_idx" (.u32 (UInt32.ofNat j))
  let l2 := l1.set "_s" (.ptr (slotP cfg o j))
  let l3 := l2.set "_r" (Llist.encP (some q))
  have h1p : l1.get? "parent" = some (.ptr o) := by simp only [l1]; rw [Env.get?_set_ne _ (by decide)]; exact hpar
  have h1i : l1.get? "_idx" = some (.u32 (UInt32.ofNat j)) := gss hidx0
  have h2p : l2.get? "parent" = some (.ptr o) := by simp only [l2]; rw [Env.get?_set_ne _ (by decide)]; exact h1p
  have h2s : l2.get? "_s" = some (.ptr (slotP cfg o j)) := gss (get?_set_isSome hs0)
  have h3p : l3.get? "parent" = some (.ptr o) := by simp only [l3]; rw [Env.get?_set_ne _ (by decide)]; exact h2p
  have h3r : l3.get? "_r" = some (.ptr q) := gss (get?_set_isSome (get?_set_isSome hr0))
  have hmod_ev : evalExpr (m.toStore loc) (.cast .u32 (.bin .mod (rf "parent" cfg.nowfld) (u64l cfg.slots))) =
      .ok (.u32 (UInt32.ofNat j)) := by
    have h := ev_u64_mod_cast hv.1 hv.2.1 (ev_pq hpar hr.nowV)
    rwa [huNow] at h
  have hnn : evalExpr (m1.toStore l3) (notNull "_r" cfg.lc.elem) = .ok (.bool true) := by
    simp only [notNull, rv, nul, ne]; rw [ev_ne_null h3r]; rfl
  have hdec_ev : evalExpr (m1.toStore l3) (sub (rf "parent" cfg.cntfld) (u32l 1)) =
      .ok (.u32 (UInt32.ofNat (v.erase q).length)) := by
    refine (ev_bin_ok (by decide) (by decide) (ev_pq h3p hcnt1) rfl rfl).trans ?_
    congr 2
    rw [← hlenE]; exact ui32_sub_one (v.erase q).length
  obtain ⟨m', _, hcall, rfl, hW', hek', hw'⟩ :=
    callAt_some (P := fun m' val => val = .ptr q ∧ WRep cfg m' o due now (v.erase q) ∧
      Llist.EncE cfg.lc m' q ⟨none, none, false⟩ ∧ PWrites (wfp cfg o (· ∈ v)) m m')
    hlk hfr hbody (by
      refine s_var hidx0 hmod_ev ?_
      refine ex_call_to (get?_set_isSome hs0) (qfind_args_eval h1p h1i) hqfind ?_
      refine ex_call_to (get?_set_isSome (get?_set_isSome hr0)) (args1 (ev_var h2s)) hcRF ?_
      refine ex_when hnn ?_
      simp only [if_true, List.cons_append, List.nil_append]
      refine ex_cons (x_set_pq h3p hcnt1 hdec_ev) ?_
      exact ex_ret (x_ret_some (ev_var h3r)) ⟨.ptr q, rfl, rfl, hW2, hek2, hwAll⟩)
  exact ⟨m', hcall, hW', hek', hw'⟩

/-- **`PopDue()`** when no timer has `due q = now`: returns `NULL`, memory unchanged. -/
theorem popDue_none {cfg : Cfg} {p : Program} (hv : cfg.Valid)
    (hlk : lookupFun p (cfg.c.fn "PopDue") = .ok (popDueDef cfg))
    (hlkQ : lookupFun p (cfg.c.fn "qFind") = .ok (Inlary.qFindDef cfg.c))
    (hlkRF : lookupFun p (cfg.lc.fn "RemoveFirst") = .ok (Llist.removeFirstDef cfg.lc))
    {m : Mem} {o : Path} {due : Path → Nat} {now : Nat} {v : List Path}
    (hown : OwnerAt cfg.c o) (hr : WRep cfg m o due now v)
    (hfil : v.filter (fun r => decide (due r = now)) = []) (d : Nat) :
    callAt p (d + 2) m (cfg.c.fn "PopDue") (argsV cfg.c o) = .ok (m, some .null) := by
  have hfr := frame_fnPV (c := cfg.c) (m := m) hown (hr.glob hown) (op := "PopDue")
    (ps := []) (r := some (ptrT cfg.lc.elem))
    (ls := [u32L "_idx", ptrL "_s" cfg.c.elem, ptrL "_r" cfg.lc.elem])
    (body := [ set (lv "_idx") (.cast .u32 (.bin .mod (rf "parent" cfg.nowfld) (u64l cfg.slots)))
             , callTo "_s" (cfg.c.fn "qFind") (cfg.c.args ++ [rv "_idx"])
             , callTo "_r" (cfg.lc.fn "RemoveFirst") [rv "_s"]
             , when (notNull "_r" cfg.lc.elem)
                 [ set (fx "parent" cfg.cntfld) (sub (rf "parent" cfg.cntfld) (u32l 1)) ]
             , ret (rv "_r") ])
    rfl
    (by intro ld hld
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hld
        rcases hld with rfl | rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := []) rfl
  rw [List.append_nil] at hfr
  generalize hloc : frameOfV cfg.c o [] [] [u32L "_idx", ptrL "_s" cfg.c.elem, ptrL "_r" cfg.lc.elem] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have hidx0 : (loc.get? "_idx").isSome := by rw [← hloc]; frame_get hown
  have hs0 : (loc.get? "_s").isSome := by rw [← hloc]; frame_get hown
  have hr0 : (loc.get? "_r").isSome := by rw [← hloc]; frame_get hown
  have hbody : (popDueDef cfg).body = Stmt.block
      [ set (lv "_idx") (.cast .u32 (.bin .mod (rf "parent" cfg.nowfld) (u64l cfg.slots)))
      , callTo "_s" (cfg.c.fn "qFind") (cfg.c.args ++ [rv "_idx"])
      , callTo "_r" (cfg.lc.fn "RemoveFirst") [rv "_s"]
      , when (notNull "_r" cfg.lc.elem)
          [ set (fx "parent" cfg.cntfld) (sub (rf "parent" cfg.cntfld) (u32l 1)) ]
      , ret (rv "_r") ] := rfl
  have huNow : (UInt64.ofNat now).toNat = now :=
    UInt64.toNat_ofNat_of_lt' (by change now < 2 ^ 64; exact hr.nowLt)
  let j := now % cfg.slots
  have hj : j < cfg.slots := Nat.mod_lt now hv.1
  have hj32 : (UInt32.ofNat j).toNat = j :=
    UInt32.toNat_ofNat_of_lt' (by change j < 2 ^ 32; have := hv.2.1; omega)
  have hslot_eq : slotList due cfg.slots v j = [] := by
    have h := slotList_now_eq hv hr 0 hv.1
    simpa [j, hfil] using h
  obtain ⟨vs, hArr, hvsLen⟩ := hr.arr hv
  have hqfind := Inlary.qFind_spec hlkQ hown hArr (UInt32.ofNat j) (by omega) (d + 1)
  rw [hj32] at hqfind
  have hcRF := llist_removeFirst_nil hlkRF (ownerAt_slot hv j) (hslot_eq ▸ hr.slots j hj) d
  rw [argsV_slot hv j] at hcRF
  let l1 := loc.set "_idx" (.u32 (UInt32.ofNat j))
  let l2 := l1.set "_s" (.ptr (slotP cfg o j))
  let l3 := l2.set "_r" .null
  have h1p : l1.get? "parent" = some (.ptr o) := by simp only [l1]; rw [Env.get?_set_ne _ (by decide)]; exact hpar
  have h1i : l1.get? "_idx" = some (.u32 (UInt32.ofNat j)) := gss hidx0
  have h2s : l2.get? "_s" = some (.ptr (slotP cfg o j)) := gss (get?_set_isSome hs0)
  have h3r : l3.get? "_r" = some .null := gss (get?_set_isSome (get?_set_isSome hr0))
  have hmod_ev : evalExpr (m.toStore loc) (.cast .u32 (.bin .mod (rf "parent" cfg.nowfld) (u64l cfg.slots))) =
      .ok (.u32 (UInt32.ofNat j)) := by
    have h := ev_u64_mod_cast hv.1 hv.2.1 (ev_pq hpar hr.nowV)
    rwa [huNow] at h
  have hnn : evalExpr (m.toStore l3) (notNull "_r" cfg.lc.elem) = .ok (.bool false) := by
    simp only [notNull, rv, nul, ne]; rw [ev_ne_null h3r]; rfl
  refine callAt_val hlk hfr hbody ?_
  refine s_var hidx0 hmod_ev ?_
  refine ex_call_to (get?_set_isSome hs0) (qfind_args_eval h1p h1i) hqfind ?_
  refine ex_call_to (get?_set_isSome (get?_set_isSome hr0)) (args1 (ev_var h2s)) hcRF ?_
  refine ex_when hnn ?_
  simp only [Bool.false_eq_true, if_false, List.nil_append]
  exact ex_ret (x_ret_some (ev_var h3r)) ⟨rfl, rfl⟩

/-! ## `Tick` -/

/-- **`Tick()`** when no timer has `due q = now` (and `now + 1 < 2^64`): advances `nowfld` by 1,
returns `true`, establishes `WRep` at `now + 1`, and writes only `fldPath o cfg.nowfld`. -/
theorem tick_ok {cfg : Cfg} {p : Program} (hv : cfg.Valid)
    (hlk : lookupFun p (cfg.c.fn "Tick") = .ok (tickDef cfg))
    (hlkQ : lookupFun p (cfg.c.fn "qFind") = .ok (Inlary.qFindDef cfg.c))
    (hlkE : lookupFun p (cfg.lc.fn "EmptyQ") = .ok (Llist.emptyQDef cfg.lc))
    {m : Mem} {o : Path} {due : Path → Nat} {now : Nat} {v : List Path}
    (hown : OwnerAt cfg.c o) (hr : WRep cfg m o due now v)
    (hfil : v.filter (fun r => decide (due r = now)) = [])
    (hnow1 : now + 1 < 2 ^ 64) (d : Nat) :
    ∃ m', callAt p (d + 1) m (cfg.c.fn "Tick") (argsV cfg.c o) = .ok (m', some (.bool true)) ∧
      WRep cfg m' o due (now + 1) v ∧ PWrites (fun w => w = fldPath o cfg.nowfld) m m' := by
  have hfr := frame_fnPV (c := cfg.c) (m := m) hown (hr.glob hown) (op := "Tick")
    (ps := []) (r := some (.scalar .bool))
    (ls := [u32L "_idx", ptrL "_s" cfg.c.elem, boolL "_em"])
    (body := [ set (lv "_idx") (.cast .u32 (.bin .mod (rf "parent" cfg.nowfld) (u64l cfg.slots)))
             , callTo "_s" (cfg.c.fn "qFind") (cfg.c.args ++ [rv "_idx"])
             , callTo "_em" (cfg.lc.fn "EmptyQ") [rv "_s"]
             , when (lnot (rv "_em")) [ret (bl false)]
             , set (fx "parent" cfg.nowfld) (add (rf "parent" cfg.nowfld) (u64l 1))
             , ret (bl true) ])
    rfl
    (by intro ld hld
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hld
        rcases hld with rfl | rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := []) rfl
  rw [List.append_nil] at hfr
  generalize hloc : frameOfV cfg.c o [] [] [u32L "_idx", ptrL "_s" cfg.c.elem, boolL "_em"] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have hidx0 : (loc.get? "_idx").isSome := by rw [← hloc]; frame_get hown
  have hs0 : (loc.get? "_s").isSome := by rw [← hloc]; frame_get hown
  have hem0 : (loc.get? "_em").isSome := by rw [← hloc]; frame_get hown
  have hbody : (tickDef cfg).body = Stmt.block
      [ set (lv "_idx") (.cast .u32 (.bin .mod (rf "parent" cfg.nowfld) (u64l cfg.slots)))
      , callTo "_s" (cfg.c.fn "qFind") (cfg.c.args ++ [rv "_idx"])
      , callTo "_em" (cfg.lc.fn "EmptyQ") [rv "_s"]
      , when (lnot (rv "_em")) [ret (bl false)]
      , set (fx "parent" cfg.nowfld) (add (rf "parent" cfg.nowfld) (u64l 1))
      , ret (bl true) ] := rfl
  have huNow : (UInt64.ofNat now).toNat = now :=
    UInt64.toNat_ofNat_of_lt' (by change now < 2 ^ 64; exact hr.nowLt)
  let j := now % cfg.slots
  have hj : j < cfg.slots := Nat.mod_lt now hv.1
  have hj32 : (UInt32.ofNat j).toNat = j :=
    UInt32.toNat_ofNat_of_lt' (by change j < 2 ^ 32; have := hv.2.1; omega)
  have hslot_eq : slotList due cfg.slots v j = [] := by
    have h := slotList_now_eq hv hr 0 hv.1
    simpa [j, hfil] using h
  obtain ⟨vs, hArr, hvsLen⟩ := hr.arr hv
  have hqfind := Inlary.qFind_spec hlkQ hown hArr (UInt32.ofNat j) (by omega) d
  rw [hj32] at hqfind
  have hEm := Llist.rep_emptyQ hlkE (ownerAt_slot hv j) (hslot_eq ▸ hr.slots j hj) d
  rw [argsV_slot hv j] at hEm
  simp only [List.isEmpty_nil] at hEm
  let m1 := wrP m o cfg.nowfld (.u64 (UInt64.ofNat (now + 1)))
  have hwN : PWrites (fun w => w = fldPath o cfg.nowfld) m m1 :=
    (PWrites.refl (fun w => w = fldPath o cfg.nowfld) m).wrP rfl _
  have hW1 : WRep cfg m1 o due (now + 1) v := by
    refine ⟨hnow1, ?_, ?_, ?_, ?_, hr.nodup, hr.sep⟩
    · simp only [m1]
      rw [rdP_wrP (Sep.refl o)]
      have hsome : (rdP m o cfg.nowfld).isSome = true := by rw [hr.nowV]; rfl
      simp [hsome]
    · show readMem m1 (fldPath o cfg.cntfld) = _
      rw [hwN.2 (fldPath o cfg.cntfld) (fun w hww => by
        subst hww; exact fldPath_ne_disjoint hv.2.2.2.2.1)
        (by show (rdP m o cfg.cntfld).isSome; rw [hr.cntV]; rfl)]
      exact hr.cntV
    · intro j' hj'
      exact owner_fld_keep_slot hv.2.2.2.2.2.1.symm
        (hr.sep.mono (fun _ hx => (List.mem_filter.mp hx).1)) hwN (hr.slots j' hj')
    · intro q hq
      obtain ⟨h1, h2, h3, h4⟩ := hr.dues q hq
      have hne : due q ≠ now := by
        intro heq
        have hmem : q ∈ v.filter (fun r => decide (due r = now)) :=
          List.mem_filter.mpr ⟨hq, decide_eq_true heq⟩
        rw [hfil] at hmem; cases hmem
      refine ⟨by omega, by omega, h3, ?_⟩
      show readMem m1 (fldPath q cfg.duefld) = _
      rw [hwN.2 (fldPath q cfg.duefld) (fun w hww => by
        subst hww; rw [overlaps_symm]
        exact fld_disj_of_overlaps_false (hr.sep.1 q hq) [.fld cfg.duefld] [.fld cfg.nowfld])
        (by show (rdP m q cfg.duefld).isSome; rw [h4]; rfl)]
      exact h4
  let l1 := loc.set "_idx" (.u32 (UInt32.ofNat j))
  let l2 := l1.set "_s" (.ptr (slotP cfg o j))
  let l3 := l2.set "_em" (.bool true)
  have h1p : l1.get? "parent" = some (.ptr o) := by simp only [l1]; rw [Env.get?_set_ne _ (by decide)]; exact hpar
  have h1i : l1.get? "_idx" = some (.u32 (UInt32.ofNat j)) := gss hidx0
  have h2p : l2.get? "parent" = some (.ptr o) := by simp only [l2]; rw [Env.get?_set_ne _ (by decide)]; exact h1p
  have h2s : l2.get? "_s" = some (.ptr (slotP cfg o j)) := gss (get?_set_isSome hs0)
  have h3p : l3.get? "parent" = some (.ptr o) := by simp only [l3]; rw [Env.get?_set_ne _ (by decide)]; exact h2p
  have h3e : l3.get? "_em" = some (.bool true) := gss (get?_set_isSome (get?_set_isSome hem0))
  have hmod_ev : evalExpr (m.toStore loc) (.cast .u32 (.bin .mod (rf "parent" cfg.nowfld) (u64l cfg.slots))) =
      .ok (.u32 (UInt32.ofNat j)) := by
    have h := ev_u64_mod_cast hv.1 hv.2.1 (ev_pq hpar hr.nowV)
    rwa [huNow] at h
  have hnot_ev : evalExpr (m.toStore l3) (lnot (rv "_em")) = .ok (.bool false) := by
    show (evalExpr (m.toStore l3) (rv "_em")).bind (evalUn .lnot) = .ok (.bool false)
    simp only [rv]; rw [ev_var h3e]; rfl
  have hinc_ev : evalExpr (m.toStore l3) (add (rf "parent" cfg.nowfld) (u64l 1)) =
      .ok (.u64 (UInt64.ofNat (now + 1))) := by
    refine (ev_bin_ok (by decide) (by decide) (ev_pq h3p hr.nowV) rfl rfl).trans ?_
    congr 2; exact ui64_add_one now
  obtain ⟨m', _, hcall, rfl, hW', hw'⟩ :=
    callAt_some (P := fun m' val => val = .bool true ∧ WRep cfg m' o due (now + 1) v ∧
      PWrites (fun w => w = fldPath o cfg.nowfld) m m')
    hlk hfr hbody (by
      refine s_var hidx0 hmod_ev ?_
      refine ex_call_to (get?_set_isSome hs0) (qfind_args_eval h1p h1i) hqfind ?_
      refine ex_call_to (get?_set_isSome (get?_set_isSome hem0)) (args1 (ev_var h2s)) hEm ?_
      refine ex_when hnot_ev ?_
      simp only [Bool.false_eq_true, if_false, List.nil_append]
      refine ex_cons (x_set_pq h3p hr.nowV hinc_ev) ?_
      exact ex_ret (x_ret_some rfl) ⟨.bool true, rfl, rfl, hW1, hwN⟩)
  exact ⟨m', hcall, hW', hw'⟩

/-- **`Tick()`** when some timer has `due q = now`: returns `false`, memory unchanged. -/
theorem tick_refused {cfg : Cfg} {p : Program} (hv : cfg.Valid)
    (hlk : lookupFun p (cfg.c.fn "Tick") = .ok (tickDef cfg))
    (hlkQ : lookupFun p (cfg.c.fn "qFind") = .ok (Inlary.qFindDef cfg.c))
    (hlkE : lookupFun p (cfg.lc.fn "EmptyQ") = .ok (Llist.emptyQDef cfg.lc))
    {m : Mem} {o : Path} {due : Path → Nat} {now : Nat} {v : List Path}
    (hown : OwnerAt cfg.c o) (hr : WRep cfg m o due now v)
    (hne : v.filter (fun r => decide (due r = now)) ≠ []) (d : Nat) :
    callAt p (d + 1) m (cfg.c.fn "Tick") (argsV cfg.c o) = .ok (m, some (.bool false)) := by
  have hfr := frame_fnPV (c := cfg.c) (m := m) hown (hr.glob hown) (op := "Tick")
    (ps := []) (r := some (.scalar .bool))
    (ls := [u32L "_idx", ptrL "_s" cfg.c.elem, boolL "_em"])
    (body := [ set (lv "_idx") (.cast .u32 (.bin .mod (rf "parent" cfg.nowfld) (u64l cfg.slots)))
             , callTo "_s" (cfg.c.fn "qFind") (cfg.c.args ++ [rv "_idx"])
             , callTo "_em" (cfg.lc.fn "EmptyQ") [rv "_s"]
             , when (lnot (rv "_em")) [ret (bl false)]
             , set (fx "parent" cfg.nowfld) (add (rf "parent" cfg.nowfld) (u64l 1))
             , ret (bl true) ])
    rfl
    (by intro ld hld
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hld
        rcases hld with rfl | rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := []) rfl
  rw [List.append_nil] at hfr
  generalize hloc : frameOfV cfg.c o [] [] [u32L "_idx", ptrL "_s" cfg.c.elem, boolL "_em"] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have hidx0 : (loc.get? "_idx").isSome := by rw [← hloc]; frame_get hown
  have hs0 : (loc.get? "_s").isSome := by rw [← hloc]; frame_get hown
  have hem0 : (loc.get? "_em").isSome := by rw [← hloc]; frame_get hown
  have hbody : (tickDef cfg).body = Stmt.block
      [ set (lv "_idx") (.cast .u32 (.bin .mod (rf "parent" cfg.nowfld) (u64l cfg.slots)))
      , callTo "_s" (cfg.c.fn "qFind") (cfg.c.args ++ [rv "_idx"])
      , callTo "_em" (cfg.lc.fn "EmptyQ") [rv "_s"]
      , when (lnot (rv "_em")) [ret (bl false)]
      , set (fx "parent" cfg.nowfld) (add (rf "parent" cfg.nowfld) (u64l 1))
      , ret (bl true) ] := rfl
  have huNow : (UInt64.ofNat now).toNat = now :=
    UInt64.toNat_ofNat_of_lt' (by change now < 2 ^ 64; exact hr.nowLt)
  let j := now % cfg.slots
  have hj : j < cfg.slots := Nat.mod_lt now hv.1
  have hj32 : (UInt32.ofNat j).toNat = j :=
    UInt32.toNat_ofNat_of_lt' (by change j < 2 ^ 32; have := hv.2.1; omega)
  have hslot_ne : slotList due cfg.slots v j ≠ [] := by
    have h := slotList_now_eq hv hr 0 hv.1
    simpa [j] using h ▸ hne
  have hem_false : (slotList due cfg.slots v j).isEmpty = false := by
    cases h : slotList due cfg.slots v j
    · exact absurd h hslot_ne
    · rfl
  obtain ⟨vs, hArr, hvsLen⟩ := hr.arr hv
  have hqfind := Inlary.qFind_spec hlkQ hown hArr (UInt32.ofNat j) (by omega) d
  rw [hj32] at hqfind
  have hEm := Llist.rep_emptyQ hlkE (ownerAt_slot hv j) (hr.slots j hj) d
  rw [argsV_slot hv j, hem_false] at hEm
  let l1 := loc.set "_idx" (.u32 (UInt32.ofNat j))
  let l2 := l1.set "_s" (.ptr (slotP cfg o j))
  let l3 := l2.set "_em" (.bool false)
  have h1p : l1.get? "parent" = some (.ptr o) := by simp only [l1]; rw [Env.get?_set_ne _ (by decide)]; exact hpar
  have h1i : l1.get? "_idx" = some (.u32 (UInt32.ofNat j)) := gss hidx0
  have h2s : l2.get? "_s" = some (.ptr (slotP cfg o j)) := gss (get?_set_isSome hs0)
  have h3e : l3.get? "_em" = some (.bool false) := gss (get?_set_isSome (get?_set_isSome hem0))
  have hmod_ev : evalExpr (m.toStore loc) (.cast .u32 (.bin .mod (rf "parent" cfg.nowfld) (u64l cfg.slots))) =
      .ok (.u32 (UInt32.ofNat j)) := by
    have h := ev_u64_mod_cast hv.1 hv.2.1 (ev_pq hpar hr.nowV)
    rwa [huNow] at h
  have hnot_ev : evalExpr (m.toStore l3) (lnot (rv "_em")) = .ok (.bool true) := by
    show (evalExpr (m.toStore l3) (rv "_em")).bind (evalUn .lnot) = .ok (.bool true)
    simp only [rv]; rw [ev_var h3e]; rfl
  refine callAt_val hlk hfr hbody ?_
  refine s_var hidx0 hmod_ev ?_
  refine ex_call_to (get?_set_isSome hs0) (qfind_args_eval h1p h1i) hqfind ?_
  refine ex_call_to (get?_set_isSome (get?_set_isSome hem0)) (args1 (ev_var h2s)) hEm ?_
  refine ex_when hnot_ev ?_
  simp only [if_true, List.cons_append, List.nil_append]
  exact ex_ret (x_ret_some rfl) ⟨rfl, rfl⟩

/-! ## `NextDue` -/

/-- **`NextDue()`**: returns `minDue due v` (the least due time among pending timers, or
`2^64 - 1` when `v = []`), memory unchanged. -/
theorem nextDue_spec {cfg : Cfg} {p : Program} (hv : cfg.Valid)
    (hlk : lookupFun p (cfg.c.fn "NextDue") = .ok (nextDueDef cfg))
    (hlkQ : lookupFun p (cfg.c.fn "qFind") = .ok (Inlary.qFindDef cfg.c))
    (hlkF : lookupFun p (cfg.lc.fn "First") = .ok (Llist.firstDef cfg.lc))
    {m : Mem} {o : Path} {due : Path → Nat} {now : Nat} {v : List Path}
    (hown : OwnerAt cfg.c o) (hr : WRep cfg m o due now v) (d : Nat) :
    callAt p (d + 1) m (cfg.c.fn "NextDue") (argsV cfg.c o) =
      .ok (m, some (.u64 (UInt64.ofNat (minDue due v)))) := by
  have hfr := frame_fnPV (c := cfg.c) (m := m) hown (hr.glob hown) (op := "NextDue")
    (ps := []) (r := some (.scalar .u64))
    (ls := [u64L "_base", u32L "_i", u32L "_idx", ptrL "_s" cfg.c.elem, ptrL "_r" cfg.lc.elem])
    (body := [ set (lv "_base") (.bin .mod (rf "parent" cfg.nowfld) (u64l cfg.slots))
             , .forN "_i" (.lit cfg.slots) (blk
                 [ set (lv "_idx") (.cast .u32 (.bin .mod (add (rv "_base") (.cast .u64 (rv "_i"))) (u64l cfg.slots)))
                 , callTo "_s" (cfg.c.fn "qFind") (cfg.c.args ++ [rv "_idx"])
                 , callTo "_r" (cfg.lc.fn "First") [rv "_s"]
                 , when (notNull "_r" cfg.lc.elem) [ret (rf "_r" cfg.duefld)] ])
             , ret (.lit (.u64 0xFFFFFFFFFFFFFFFF)) ])
    rfl
    (by intro ld hld
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hld
        rcases hld with rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := []) rfl
  rw [List.append_nil] at hfr
  generalize hloc : frameOfV cfg.c o [] []
    [u64L "_base", u32L "_i", u32L "_idx", ptrL "_s" cfg.c.elem, ptrL "_r" cfg.lc.elem] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have hbase0 : (loc.get? "_base").isSome := by rw [← hloc]; frame_get hown
  have hi0 : (loc.get? "_i").isSome := by rw [← hloc]; frame_get hown
  have hidx0 : (loc.get? "_idx").isSome := by rw [← hloc]; frame_get hown
  have hs0 : (loc.get? "_s").isSome := by rw [← hloc]; frame_get hown
  have hr0 : (loc.get? "_r").isSome := by rw [← hloc]; frame_get hown
  have hbody : (nextDueDef cfg).body = Stmt.block
      [ set (lv "_base") (.bin .mod (rf "parent" cfg.nowfld) (u64l cfg.slots))
      , .forN "_i" (.lit cfg.slots) (blk
          [ set (lv "_idx") (.cast .u32 (.bin .mod (add (rv "_base") (.cast .u64 (rv "_i"))) (u64l cfg.slots)))
          , callTo "_s" (cfg.c.fn "qFind") (cfg.c.args ++ [rv "_idx"])
          , callTo "_r" (cfg.lc.fn "First") [rv "_s"]
          , when (notNull "_r" cfg.lc.elem) [ret (rf "_r" cfg.duefld)] ])
      , ret (.lit (.u64 0xFFFFFFFFFFFFFFFF)) ] := rfl
  have huNow : (UInt64.ofNat now).toNat = now :=
    UInt64.toNat_ofNat_of_lt' (by change now < 2 ^ 64; exact hr.nowLt)
  have hS64 : (UInt64.ofNat cfg.slots).toNat = cfg.slots :=
    UInt64.toNat_ofNat_of_lt' (by have := hv.2.1; change cfg.slots < 2 ^ 64; omega)
  have hSnz : UInt64.ofNat cfg.slots ≠ 0 := fun h => by
    have := congrArg UInt64.toNat h
    rw [hS64, show (0 : UInt64).toNat = 0 from rfl] at this; have := hv.1; omega
  have hbase_eq : UInt64.ofNat now % UInt64.ofNat cfg.slots = UInt64.ofNat (now % cfg.slots) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_mod, huNow, hS64, UInt64.toNat_ofNat_of_lt' (by
      have h1 := Nat.mod_lt now hv.1; have h2 := hv.2.1; change now % cfg.slots < 2 ^ 64; omega)]
  have hbase_ev : evalExpr (m.toStore loc) (.bin .mod (rf "parent" cfg.nowfld) (u64l cfg.slots)) =
      .ok (.u64 (UInt64.ofNat (now % cfg.slots))) := by
    have hmod : evalBin .mod (.u64 (UInt64.ofNat now)) (.u64 (UInt64.ofNat cfg.slots)) =
        .ok (.u64 (UInt64.ofNat now % UInt64.ofNat cfg.slots)) := by
      simp [evalBin, evalDivMod, hSnz]
    refine (ev_bin_ok (by decide) (by decide) (ev_pq hpar hr.nowV) rfl hmod).trans ?_
    rw [hbase_eq]
  obtain ⟨vs, hArr, hvsLen⟩ := hr.arr hv
  let l1 := loc.set "_base" (.u64 (UInt64.ofNat (now % cfg.slots)))
  have h1p : l1.get? "parent" = some (.ptr o) := by simp only [l1]; rw [Env.get?_set_ne _ (by decide)]; exact hpar
  have h1b : l1.get? "_base" = some (.u64 (UInt64.ofNat (now % cfg.slots))) := gss hbase0
  have h1ii : (l1.get? "_i").isSome := get?_set_isSome hi0
  have h1i : (l1.get? "_idx").isSome := get?_set_isSome hidx0
  have h1s : (l1.get? "_s").isSome := get?_set_isSome hs0
  have h1r : (l1.get? "_r").isSome := get?_set_isSome hr0
  let I : Nat → CSubset.Store → Prop := fun i σ => ∃ l, σ = m.toStore l ∧
    l.get? "parent" = some (.ptr o) ∧
    l.get? "_base" = some (.u64 (UInt64.ofNat (now % cfg.slots))) ∧
    (l.get? "_i").isSome ∧ (l.get? "_idx").isSome ∧ (l.get? "_s").isSome ∧ (l.get? "_r").isSome ∧
    ∀ q ∈ v, now + i ≤ due q
  refine callAt_val hlk hfr hbody ?_
  refine s_var hbase0 hbase_ev ?_
  change Ex p (cl p (d + 1)) _ (m.toStore l1) _
  refine ex_forN_early (n := cfg.slots) rfl I (fun i σ hi hI => ?_)
    ⟨l1, rfl, h1p, h1b, h1ii, h1i, h1s, h1r, fun q hq => by simpa using (hr.dues q hq).1⟩
    (fun σ' hI => ?_)
  · obtain ⟨l, rfl, hlp, hlb, hlii0, hli0, hls0, hlr0, hlbnd⟩ := hI
    rw [toStore_setLocal]
    let li := l.set "_i" (.u32 (UInt32.ofNat i))
    have hli : ∀ y, y ≠ "_i" → li.get? y = l.get? y := fun y hy => by simp only [li]; rw [Env.get?_set_ne _ hy]
    have hlp' : li.get? "parent" = some (.ptr o) := by rw [hli _ (by decide)]; exact hlp
    have hlb' : li.get? "_base" = some (.u64 (UInt64.ofNat (now % cfg.slots))) := by rw [hli _ (by decide)]; exact hlb
    have h_iv : li.get? "_i" = some (.u32 (UInt32.ofNat i)) := gss hlii0
    have hli' : (li.get? "_idx").isSome := by rw [hli _ (by decide)]; exact hli0
    have hls' : (li.get? "_s").isSome := by rw [hli _ (by decide)]; exact hls0
    have hlr' : (li.get? "_r").isSome := by rw [hli _ (by decide)]; exact hlr0
    let j := (now + i) % cfg.slots
    have hj : j < cfg.slots := Nat.mod_lt (now + i) hv.1
    have hj32 : (UInt32.ofNat j).toNat = j :=
      UInt32.toNat_ofNat_of_lt' (by change j < 2 ^ 32; have := hv.2.1; omega)
    have hcast_i : evalExpr (m.toStore li) (.cast .u64 (rv "_i")) = .ok (.u64 (UInt64.ofNat i)) := by
      simp only [evalExpr, rv, resolve, Store.getLocal, Mem.toStore, h_iv, readLoc, bind, Except.bind, evalCast]
      congr 2
      apply UInt64.toNat_inj.mp
      have hi32 : i < 2 ^ 32 := by have := hv.2.1; omega
      rw [UInt32.toNat_toUInt64, UInt32.toNat_ofNat_of_lt' (by change i < 2 ^ 32; exact hi32),
          UInt64.toNat_ofNat_of_lt' (by change i < 2 ^ 64; omega)]
    have hadd_ev : evalExpr (m.toStore li) (add (rv "_base") (.cast .u64 (rv "_i"))) =
        .ok (.u64 (UInt64.ofNat (now % cfg.slots + i))) := by
      refine (ev_bin_ok (by decide) (by decide) (ev_var hlb') hcast_i rfl).trans ?_
      congr 2
      apply UInt64.toNat_inj.mp
      have h1 : now % cfg.slots < cfg.slots := Nat.mod_lt now hv.1
      have h2 : cfg.slots < 2 ^ 32 := hv.2.1
      rw [UInt64.toNat_add,
          UInt64.toNat_ofNat_of_lt' (by change now % cfg.slots < 2 ^ 64; omega),
          UInt64.toNat_ofNat_of_lt' (by change i < 2 ^ 64; omega),
          Nat.mod_eq_of_lt (by change now % cfg.slots + i < 2 ^ 64; omega),
          UInt64.toNat_ofNat_of_lt' (by change now % cfg.slots + i < 2 ^ 64; omega)]
    have hmod_ev : evalExpr (m.toStore li) (.cast .u32 (.bin .mod (add (rv "_base") (.cast .u64 (rv "_i"))) (u64l cfg.slots))) =
        .ok (.u32 (UInt32.ofNat j)) := by
      have h := ev_u64_mod_cast hv.1 hv.2.1 hadd_ev
      have h1 : now % cfg.slots < cfg.slots := Nat.mod_lt now hv.1
      have h2 : cfg.slots < 2 ^ 32 := hv.2.1
      rw [UInt64.toNat_ofNat_of_lt' (by change now % cfg.slots + i < 2 ^ 64; omega),
          mod_add_mod_eq] at h
      exact h
    have hqfind := Inlary.qFind_spec hlkQ hown hArr (UInt32.ofNat j) (by omega) d
    rw [hj32] at hqfind
    have hslot_eq : slotList due cfg.slots v j = v.filter (fun q => decide (due q = now + i)) :=
      slotList_now_eq hv hr i hi
    have hFirst := Llist.rep_first hlkF (ownerAt_slot hv j) (hslot_eq ▸ hr.slots j hj) d
    rw [argsV_slot hv j] at hFirst
    let a1 := li.set "_idx" (.u32 (UInt32.ofNat j))
    let a2 := a1.set "_s" (.ptr (slotP cfg o j))
    let a3 := a2.set "_r" (Llist.encP (v.filter (fun q => decide (due q = now + i))).head?)
    have ha1p : a1.get? "parent" = some (.ptr o) := by simp only [a1]; rw [Env.get?_set_ne _ (by decide)]; exact hlp'
    have ha1i : a1.get? "_idx" = some (.u32 (UInt32.ofNat j)) := gss hli'
    have ha2s : a2.get? "_s" = some (.ptr (slotP cfg o j)) := gss (get?_set_isSome hls')
    have ha3p : a3.get? "parent" = some (.ptr o) := by
      simp only [a3, a2, a1]
      rw [Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide)]
      exact hlp'
    have ha3b : a3.get? "_base" = some (.u64 (UInt64.ofNat (now % cfg.slots))) := by
      simp only [a3, a2, a1]
      rw [Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide)]
      exact hlb'
    have ha3ii : (a3.get? "_i").isSome :=
      get?_set_isSome (get?_set_isSome (get?_set_isSome (by rw [h_iv]; rfl)))
    have ha3i : (a3.get? "_idx").isSome := get?_set_isSome (get?_set_isSome (by rw [ha1i]; rfl))
    have ha3s : (a3.get? "_s").isSome := get?_set_isSome (by rw [ha2s]; rfl)
    have ha3r : a3.get? "_r" = some (Llist.encP (v.filter (fun q => decide (due q = now + i))).head?) :=
      gss (get?_set_isSome (get?_set_isSome hlr'))
    refine ex_blk ?_
    refine s_var hli' hmod_ev ?_
    refine ex_call_to (get?_set_isSome hls') (qfind_args_eval ha1p ha1i) hqfind ?_
    refine ex_call_to (get?_set_isSome (get?_set_isSome hlr')) (args1 (ev_var ha2s)) hFirst ?_
    change Ex p (cl p (d + 1)) _ (m.toStore a3) _
    cases hhd : (v.filter (fun q => decide (due q = now + i))).head? with
    | none =>
      rw [hhd] at ha3r
      have hnn : evalExpr (m.toStore a3) (notNull "_r" cfg.lc.elem) = .ok (.bool false) := by
        simp only [notNull, rv, nul, ne]; rw [ev_ne_null ha3r]; rfl
      refine ex_when hnn ?_
      simp only [Bool.false_eq_true, if_false, List.nil_append]
      refine ex_nil ⟨a3, rfl, ha3p, ha3b, ha3ii, ha3i, ha3s, by rw [ha3r]; rfl, fun q hq => ?_⟩
      have hge := hlbnd q hq
      have hne : due q ≠ now + i := by
        intro heq
        have hmem : q ∈ v.filter (fun r => decide (due r = now + i)) :=
          List.mem_filter.mpr ⟨hq, decide_eq_true heq⟩
        cases hfl : v.filter (fun r => decide (due r = now + i)) with
        | nil => rw [hfl] at hmem; cases hmem
        | cons x _ => rw [hfl, List.head?_cons] at hhd; cases hhd
      omega
    | some r =>
      rw [hhd] at ha3r
      have hnn : evalExpr (m.toStore a3) (notNull "_r" cfg.lc.elem) = .ok (.bool true) := by
        simp only [notNull, rv, nul, ne]; rw [ev_ne_null ha3r]; rfl
      have hrf := List.mem_filter.mp (List.mem_of_head? hhd)
      have hrmem : r ∈ v := hrf.1
      have hrdue : due r = now + i := of_decide_eq_true hrf.2
      have hmin_eq : due r = minDue due v := by
        have h1 : minDue due v ≤ due r := minDue_le hrmem
        obtain ⟨y, hy, hyeq⟩ := minDue_mem (due := due) (v := v) (fun hnil => by rw [hnil] at hrmem; cases hrmem)
        have h2 : now + i ≤ due y := hlbnd y hy
        omega
      refine ex_when hnn ?_
      simp only [if_true, List.cons_append, List.nil_append]
      exact ex_ret (x_ret_some (ev_pq ha3r (hr.dues r hrmem).2.2.2)) ⟨rfl, by rw [hmin_eq]; rfl⟩
  · obtain ⟨l, rfl, -, -, -, -, -, -, hlbnd⟩ := hI
    have hv_nil : v = [] := by
      cases hv0 : v with
      | nil => rfl
      | cons a rest =>
        have h1 := (hr.dues a (by rw [hv0]; exact List.mem_cons_self)).2.1
        have h2 := hlbnd a (by rw [hv0]; exact List.mem_cons_self)
        omega
    rw [hv_nil]
    exact ex_ret (x_ret_some rfl) ⟨rfl, rfl⟩

end Amcc.Gen.Wheel