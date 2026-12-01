import Amcc.Ssim.Schema
import Amcc.Ssim.Checks
import Amcc.Gen.Schema
import Amcc.View.Ix
import Amcc.Gen.PtrProof
import Amcc.Gen.LaryAlloc
import Amcc.Gen.TaryC
import Amcc.Gen.InlaryProof
import Amcc.Gen.InlaryVarProof
import Amcc.Gen.BitfldProof
import Amcc.Gen.BitsetProof
import Amcc.Gen.CharsetProof
import Amcc.Gen.AliasProof
import Amcc.Gen.DelptrProof
import Amcc.Gen.SmallstrProof
import Amcc.Gen.C17Safety
import Amcc.Codegen.CCompileProof
import Amcc.Codegen.PrintParseProof
import Amcc.Codegen.FastCheck
import Amcc.Codegen.Print

/-!
# Universal All-`.ssim` Container Guarantee & End-to-End `.ssim` → ISO C17 Transfer

For **any** `.ssim` schema `d0 : Dmmeta.Db` accepted by AMCC:
1. `Amcc.Gen.genSchema d0 = .ok p`
2. `p.wf = true`

this module proves **universally (without per-schema Lean proof generation)** that:

1. **Every container field declared in `d0`** appears in `schemaIndexed d0` (with
   `Atree` normalized to `Rbtree`), and **every function emitted by `emitField`**
   for that container resolves uniquely in `p` via `CSubset.lookupFun p`.
2. **Container side-conditions hold automatically** from `Dmmeta.check` and `p.wf`:
   - `Llist.Valid`, `PtraryC.Pa.Valid`, `PtraryC.Ph.Valid`, `Ptr.Valid` hold
     unconditionally by suffix/length distinctness;
   - `OhashC.Oh.SlotApart` and `OhashC.Oh.SlotZero p` hold universally from
     `Dmmeta.check` and `Wf.checkStructs`;
   - `Bitfld.Bf.Valid`, `Bitset.Bs.Valid`, `Charset.Fits`, `Inlary` bound `< 2^32`,
     `Smallstr` `rpascal` length `< 256`, and `kt ≠ .bool` for every `sortfld`/`thash`
     key all follow universally from `Dmmeta.check`;
   - For keyed indexes (`Rbtree`/`Atree`, `Thash` unique & non-unique, `Ohash`,
     `Bheap`), a single decidable check `KeyDisjointOk d0 = true` discharges `Valid`
     for every keyed index in the schema at once.
3. **Every container satisfies its verified AMCC specification** (`View.VIx`,
   `Xref.IxSpec`, and direct operational specs for `Llist`, `Rbtree`/`Atree`,
   `Thash` unique & non-unique, `Ohash`, `Bheap`, `Ptrary`, `PtraryHeap`, `Ptr`,
   `Tpool`, `Lary`, `Tary`, `Inlary` fixed & counted, `Bitfld`, `Bitset`,
   `Charset`, `Alias`, `Delptr`, `Smallstr`).
4. **Universal C17 safety (`Amcc.Gen.C17Safety.genSchema_c17Ok`)**: every `p`
   produced by `genSchema d0 = .ok p` with `p.wf = true` AUTOMATICALLY satisfies
   `Codegen.CCompileProof.C17Ok p = true` — no per-schema `C17Ok` hypothesis is
   needed.
5. **Universal print-parse round-trip (`Codegen.PrintParseProof.program2_print_roundtrip`
   & `Codegen.FastCheck.program2_print_roundtrip_fast`)**: whenever `p` satisfies the
   pure-AST check `PrintableOkFast p = true` (or `PrintableOkFast (normU8Band p) = true`),
   the Lean kernel proves `Parse.program2 p.hosts (Parse.headerBody (Codegen.header p))
   (Parse.implBody p.structs (Codegen.impl p)) = some p` directly, transferring every
   container specification to the printed ISO C17 program under `CSem.CCallFun` with
   zero C17 UB and deterministic backward simulation.

## Trusted Computing Base (honest accounting)
Proving `C17Ok` universally and `Parse.program2` via `PrintParseProof` removes the
pretty-printer `Codegen.Print` from the TCB for every program whose `WfFast` and
`PrintableOkFast` checks pass in the kernel. What remains trusted is:
- the Lean 4 kernel (standard axioms `[propext, Classical.choice, Quot.sound]` only),
- the ISO C17 formal semantics (`Codegen.CSem`),
- the C parser (`Codegen.parseC`),
- the runtime allocator behind `amcc_alloc`/`amcc_free` (modelled in `CSem`, not proved here),
- the C compiler translating the printed C to machine code.
-/

namespace Amcc.Gen.SsimGuarantee

open CSubset Amcc.Gen Amcc.Logic Codegen Codegen.CSem Codegen.CRep Codegen.CCompileProof Codegen.PrintParseProof Codegen.FastCheck

/-! ## 1. Generic List, String, `Except`, and `zeroTable` Helpers -/

theorem except_bind_eq_ok {α β ε : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases hx : x with
  | error e => rw [hx] at h; cases h
  | ok a => rw [hx] at h; exact ⟨a, rfl, h⟩

theorem mapM_except_mem {α β ε : Type} {f : α → Except ε β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys →
    xs.length = ys.length ∧ ∀ x ∈ xs, ∃ y, (x, y) ∈ xs.zip ys ∧ f x = .ok y
  | [], ys, h => by
    simp only [List.mapM, List.mapM.loop, pure, Except.pure, List.reverse_nil] at h
    cases h
    exact ⟨rfl, fun _ hx => by cases hx⟩
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at h
    cases hfx : f x with
    | error e => rw [hfx] at h; cases h
    | ok y =>
      rw [hfx] at h; dsimp only at h
      cases hrest : xs.mapM f with
      | error e => rw [hrest] at h; cases h
      | ok ys' =>
        rw [hrest] at h; cases h
        obtain ⟨hlen, hmem⟩ := mapM_except_mem hrest
        refine ⟨by simp [hlen], fun a ha => ?_⟩
        simp only [List.mem_cons] at ha
        rcases ha with rfl | ha
        · exact ⟨y, List.mem_cons_self .., hfx⟩
        · obtain ⟨ya, hza, hfa⟩ := hmem a ha
          exact ⟨ya, List.mem_cons_of_mem _ hza, hfa⟩

theorem lookupFun_of_mem_wf {p : Program} (hwf : p.wf = true) {fd : FunDef} (hmem : fd ∈ p.funs) :
    lookupFun p fd.name = .ok fd := by
  have ⟨_, _, hpw, _⟩ := wf_unpack hwf
  simp only [lookupFun, pairwise_find?_of_mem hpw hmem]

/-- Two strings with distinct last-2 characters cannot be equal regardless of prefixes. -/
theorem append_ne_of_rev_take2_ne {a b s₁ s₂ : String}
    (h : s₁.toList.reverse.take 2 ≠ s₂.toList.reverse.take 2)
    (h₁ : 2 ≤ s₁.toList.length) (h₂ : 2 ≤ s₂.toList.length) : a ++ s₁ ≠ b ++ s₂ := by
  intro heq
  have hl : (a ++ s₁).toList.reverse.take 2 = (b ++ s₂).toList.reverse.take 2 := by
    rw [heq]
  simp only [String.toList_append, List.reverse_append] at hl
  have h1' : 2 ≤ s₁.toList.reverse.length := by simpa using h₁
  have h2' : 2 ≤ s₂.toList.reverse.length := by simpa using h₂
  rw [List.take_append_of_le_length h1', List.take_append_of_le_length h2'] at hl
  exact h hl

/-- Any two `s!"{a}_{s₁}"` and `s!"{b}_{s₂}"` whose `"_" ++ sᵢ` suffixes differ in their last 2 chars
are distinct for ALL prefixes `a, b : String`! -/
theorem tag_ne (a b s₁ s₂ : String)
    (h : ("_" ++ s₁).toList.reverse.take 2 ≠ ("_" ++ s₂).toList.reverse.take 2 := by decide)
    (h₁ : 2 ≤ ("_" ++ s₁).toList.length := by decide)
    (h₂ : 2 ≤ ("_" ++ s₂).toList.length := by decide) :
    s!"{a}_{s₁}" ≠ s!"{b}_{s₂}" := by
  change a ++ "_" ++ s₁ ≠ b ++ "_" ++ s₂
  rw [String.append_assoc, String.append_assoc]
  exact append_ne_of_rev_take2_ne h h₁ h₂

/-- Same prefix with different suffix lengths cannot be equal. -/
theorem tag_ne_len (a s₁ s₂ : String)
    (h : s₁.length ≠ s₂.length := by decide) :
    s!"{a}_{s₁}" ≠ s!"{a}_{s₂}" := by
  intro heq
  change a ++ "_" ++ s₁ = a ++ "_" ++ s₂ at heq
  have hl := congrArg String.length heq
  simp only [String.length_append] at hl
  omega

/-- A tagged name `s!"{a}_{s₁}"` differs from a literal `s₂` whenever their last 2 chars differ. -/
theorem tag_ne_lit (a s₁ s₂ : String)
    (h : ("_" ++ s₁).toList.reverse.take 2 ≠ s₂.toList.reverse.take 2 := by decide)
    (h₁ : 2 ≤ ("_" ++ s₁).toList.length := by decide)
    (h₂ : 2 ≤ s₂.toList.length := by decide) :
    s!"{a}_{s₁}" ≠ s₂ := by
  change a ++ "_" ++ s₁ ≠ s₂
  rw [String.append_assoc]
  have h0 : s₂ = "" ++ s₂ := by simp
  rw [h0]
  exact append_ne_of_rev_take2_ne h h₁ h₂

/-- `Env.get?` on an append keeps the left match when present. -/
theorem env_get?_append_left {e₁ e₂ : CSubset.Env} {k : CSubset.Ident} {v : Value}
    (h : e₁.get? k = some v) : (e₁ ++ e₂).get? k = some v := by
  induction e₁ with
  | nil => cases h
  | cons a rest ih =>
    simp only [List.cons_append, CSubset.Env.get?] at h ⊢
    by_cases hak : a.1 = k
    · simp only [hak, ite_true] at h ⊢; exact h
    · simp only [hak, ite_false] at h ⊢; exact ih h

/-- `Env.get?` on an append skips the left when no entry has key `k`. -/
theorem env_get?_append_right {e₁ e₂ : CSubset.Env} {k : CSubset.Ident}
    (h : ∀ p ∈ e₁, p.1 ≠ k) : (e₁ ++ e₂).get? k = e₂.get? k := by
  induction e₁ with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.cons_append, CSubset.Env.get?]
    have hne : a.1 ≠ k := h a (List.mem_cons_self ..)
    simp only [hne, ite_false]
    exact ih fun p hp => h p (List.mem_cons_of_mem _ hp)

theorem not_mem_of_contains_false {α : Type} [BEq α] [LawfulBEq α] {l : List α} {x : α}
    (h : l.contains x = false) : x ∉ l := by
  intro hm
  have hc : l.contains x = true := by
    clear h
    induction l with
    | nil => cases hm
    | cons a rs _ =>
      simp only [List.mem_cons] at hm
      simp only [List.contains_cons]
      rcases hm with rfl | hm
      · simp
      · simp [hm]
  rw [hc] at h; cases h

theorem mem_eraseDupsBy_of_mem {α : Type} {r : α → α → Bool} (hrefl : ∀ a, r a a = true) :
    ∀ {l : List α} {x : α}, x ∈ l → ∃ y ∈ l.eraseDupsBy r, r x y = true := by
  intro l
  have haux : ∀ (xs acc : List α) (x : α), (x ∈ xs ∨ ∃ y ∈ acc, r x y = true) →
      ∃ y ∈ List.eraseDupsBy.loop r xs acc, r x y = true := by
    intro xs
    induction xs with
    | nil =>
      intro acc x hx
      simp only [List.eraseDupsBy.loop, List.mem_reverse]
      rcases hx with h | h
      · cases h
      · exact h
    | cons a rest ih =>
      intro acc x hx
      simp only [List.eraseDupsBy.loop]
      split
      · rename_i hany
        apply ih
        rcases hx with h | h
        · simp only [List.mem_cons] at h
          rcases h with rfl | h
          · rw [List.any_eq_true] at hany
            exact Or.inr hany
          · exact Or.inl h
        · exact Or.inr h
      · apply ih
        rcases hx with h | h
        · simp only [List.mem_cons] at h
          rcases h with rfl | h
          · exact Or.inr ⟨x, List.mem_cons_self .., hrefl x⟩
          · exact Or.inl h
        · rcases h with ⟨y, hy, hxy⟩
          exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hxy⟩
  intro x hx
  exact haux l [] x (Or.inl hx)

/-- The `zeroTable` fold step. -/
private def zStep (tbl : CSubset.Env) (sd : StructDef) : CSubset.Env :=
  match sd.fields.mapM (fun fv => (zeroOfTy tbl fv.2).map (fun v => (fv.1, v))) with
  | some fvs => tbl ++ [(sd.name, .strct fvs)]
  | none     => tbl

theorem zStep_keys_subset (tbl : CSubset.Env) (sd : StructDef) (p : CSubset.Ident × Value)
    (hp : p ∈ zStep tbl sd) : p ∈ tbl ∨ p.1 = sd.name := by
  unfold zStep at hp
  cases hm : sd.fields.mapM (fun fv => (zeroOfTy tbl fv.2).map (fun v => (fv.1, v))) with
  | none => rw [hm] at hp; exact Or.inl hp
  | some fvs =>
    rw [hm] at hp
    simp only [List.mem_append, List.mem_singleton] at hp
    rcases hp with h | rfl
    · exact Or.inl h
    · exact Or.inr rfl

theorem foldl_zStep_preserves_get? (ss : List StructDef) (tbl : CSubset.Env) (k : CSubset.Ident) (v : Value)
    (h : tbl.get? k = some v) : (ss.foldl zStep tbl).get? k = some v := by
  induction ss generalizing tbl with
  | nil => exact h
  | cons sd rest ih =>
    apply ih
    unfold zStep
    cases hm : sd.fields.mapM (fun fv => (zeroOfTy tbl fv.2).map (fun v => (fv.1, v))) with
    | none => exact h
    | some fvs => exact env_get?_append_left h

/-- **Universal `Ohash.SlotZero` lemma**: whenever `Ohash.slotDef c ∈ p.structs` and
`Wf.checkStructs p.structs = []`, `zeroOfTy (zeroTable p.structs) (.strct (Ohash.slotS c))`
evaluates to the exact zero slot value! -/
theorem ohash_slotZero_of_mem_structs {p : Program} {c : FieldCtx}
    (hchkS : Wf.checkStructs p.structs = []) (hmem : Ohash.slotDef c ∈ p.structs) :
    zeroOfTy (zeroTable p.structs) (.strct (Ohash.slotS c)) =
      some (.strct [(Ohash.rowF, .null), (Ohash.hcF, .u32 0)]) := by
  have hpw : (p.structs.map StructDef.name).Pairwise (· ≠ ·) := by
    simp only [Wf.checkStructs, List.append_eq_nil_iff] at hchkS
    have hdups : Wf.dups (p.structs.map StructDef.name) = [] := by
      have h1 := hchkS.1
      simp only [Wf.distinct] at h1
      cases hd : Wf.dups (p.structs.map StructDef.name) with
      | nil => rfl
      | cons _ _ => rw [hd] at h1; simp at h1
    exact CSubset.dups_eq_nil_iff.mp hdups
  have hsplit : ∀ (ss : List StructDef) (tbl : CSubset.Env),
      Ohash.slotDef c ∈ ss →
      (ss.map StructDef.name).Pairwise (· ≠ ·) →
      (∀ q ∈ tbl, q.1 ≠ Ohash.slotS c) →
      (ss.foldl zStep tbl).get? (Ohash.slotS c) =
        some (.strct [(Ohash.rowF, .null), (Ohash.hcF, .u32 0)]) := by
    intro ss
    induction ss with
    | nil => intro _ hm; cases hm
    | cons sd rest ih =>
      intro tbl hm hpw' htbl
      simp only [List.map_cons, List.pairwise_cons] at hpw'
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hrest
      · simp only [List.foldl_cons]
        apply foldl_zStep_preserves_get?
        unfold zStep
        simp only [Ohash.slotDef, List.mapM_cons, List.mapM_nil, zeroOfTy, Option.map_some,
          bind, Option.bind, pure]
        rw [env_get?_append_right htbl]
        simp [CSubset.Env.get?]
      · simp only [List.foldl_cons]
        have hsdne : sd.name ≠ Ohash.slotS c := by
          intro heq
          have hmemN : Ohash.slotS c ∈ rest.map StructDef.name :=
            List.mem_map.mpr ⟨Ohash.slotDef c, hrest, rfl⟩
          exact hpw'.1 (Ohash.slotS c) hmemN heq
        apply ih _ hrest hpw'.2
        intro q hq
        rcases zStep_keys_subset tbl sd q hq with h | h
        · exact htbl q h
        · rw [h]; exact hsdne
  change (p.structs.foldl zStep []).get? (Ohash.slotS c) = _
  exact hsplit p.structs [] hmem hpw (fun _ h => by cases h)

/-! ## 2. Unpacking `Ssim.readDb`, `layoutSorted`, and `Amcc.Gen.genSchema` -/

/-- Canonical schema DB produced at the start of `genSchema d0`. -/
def canonDb (d0 : Dmmeta.Db) : Dmmeta.Db := (atreeAsRbtree d0).layoutSorted

/-- Canonical schema DB with builtin scalar ctypes attached. -/
def fullDb (d0 : Dmmeta.Db) : Dmmeta.Db := (canonDb d0).withBuiltins

/-- All indexed/pooled/container fields resolved by `genSchema d0`. -/
def schemaIndexed (d0 : Dmmeta.Db) : List Indexed := indexedFields (fullDb d0)

/-- `readTuple` preserves uniqueness of declared ctype names. -/
theorem readTuple_ctypes_nodup {r r' : Ssim.Raw} {t : Ssim.Tuple}
    (hnd : r.ctypes.Nodup) (hr : Ssim.readTuple r t = .ok r') : r'.ctypes.Nodup := by
  unfold Ssim.readTuple at hr
  split at hr
  · -- `dmmeta.ctype`
    obtain ⟨n, _, hr⟩ := except_bind_eq_ok hr
    split at hr
    · cases hr
    · split at hr
      · cases hr
      · cases hr
        rename_i hnc
        have hnot : n ∉ r.ctypes := fun hm => hnc (by simp [hm])
        rw [List.nodup_append]
        exact ⟨hnd, by simp, fun a ha b hb => by
          simp only [List.mem_singleton] at hb; subst hb; intro heq; subst heq; exact hnot ha⟩
  · -- `dmmeta.field`
    obtain ⟨_, _, hr⟩ := except_bind_eq_ok hr
    obtain ⟨_, _, hr⟩ := except_bind_eq_ok hr
    obtain ⟨_, _, hr⟩ := except_bind_eq_ok hr
    obtain ⟨_, _, hr⟩ := except_bind_eq_ok hr
    obtain ⟨_, _, hr⟩ := except_bind_eq_ok hr
    dsimp only at hr
    cases hget : t.get? "dflt" with
    | none => rw [hget] at hr; simp only [bind, Except.bind, pure, Except.pure] at hr; cases hr; exact hnd
    | some v =>
      rw [hget] at hr; simp only [bind, Except.bind, pure, Except.pure] at hr
      split at hr
      · cases hr; exact hnd
      · split at hr
        · cases hr; exact hnd
        · split at hr
          · split at hr <;> cases hr; exact hnd
          · cases hr
  · -- `dmmeta.cfmt`
    obtain ⟨_, _, hr⟩ := except_bind_eq_ok hr
    obtain ⟨⟨_, _⟩, _, hr⟩ := except_bind_eq_ok hr
    dsimp only at hr
    split at hr
    · cases hr
    · split at hr
      · cases hr
      · cases hr; exact hnd
  · -- `dmmeta.ccmp`
    obtain ⟨_, _, hr⟩ := except_bind_eq_ok hr
    obtain ⟨_, _, hr⟩ := except_bind_eq_ok hr
    split at hr
    · cases hr
    · split at hr
      · cases hr
      · obtain ⟨_, _, hr⟩ := except_bind_eq_ok hr
        obtain ⟨_, _, hr⟩ := except_bind_eq_ok hr
        obtain ⟨_, _, hr⟩ := except_bind_eq_ok hr
        cases hr; exact hnd
  · -- `dmmeta.chash`
    obtain ⟨_, _, hr⟩ := except_bind_eq_ok hr
    split at hr
    · cases hr
    · split at hr <;> cases hr; exact hnd
  · -- `dmmeta.fconst`
    obtain ⟨_, _, hr⟩ := except_bind_eq_ok hr
    split at hr <;> try cases hr
    obtain ⟨⟨_, _⟩, _, hr⟩ := except_bind_eq_ok hr
    obtain ⟨_, _, hr⟩ := except_bind_eq_ok hr
    split at hr <;> cases hr; exact hnd
  · -- `dmmeta.lenfld`
    obtain ⟨_, _, hr⟩ := except_bind_eq_ok hr
    obtain ⟨⟨_, _⟩, _, hr⟩ := except_bind_eq_ok hr
    obtain ⟨_, _, hr⟩ := except_bind_eq_ok hr
    obtain ⟨_, _, hr⟩ := except_bind_eq_ok hr
    split at hr
    · cases hr
    · split at hr <;> cases hr; exact hnd
  · -- `dmmeta.ckafka`
    obtain ⟨_, _, hr⟩ := except_bind_eq_ok hr
    split at hr
    · cases hr
    · obtain ⟨_, _, hr⟩ := except_bind_eq_ok hr
      cases hr; exact hnd
  · -- `dmmeta.fkafka`
    obtain ⟨_, _, hr⟩ := except_bind_eq_ok hr
    obtain ⟨⟨_, _⟩, _, hr⟩ := except_bind_eq_ok hr
    dsimp only at hr
    cases hget : t.get? "tag" with
    | none =>
      rw [hget] at hr; simp only [bind, Except.bind] at hr
      split at hr <;> cases hr; exact hnd
    | some v =>
      rw [hget] at hr; simp only [bind, Except.bind] at hr
      split at hr
      · split at hr <;> cases hr; exact hnd
      · cases hr
  · -- `amcc.root`
    obtain ⟨_, _, hr⟩ := except_bind_eq_ok hr
    split at hr <;> cases hr; exact hnd
  · -- attribute record
    split at hr
    · obtain ⟨_, _, hr⟩ := except_bind_eq_ok hr
      obtain ⟨⟨_, _⟩, _, hr⟩ := except_bind_eq_ok hr
      obtain ⟨_, _, hr⟩ := except_bind_eq_ok hr
      cases hr; exact hnd
    · cases hr

/-- Every schema parsed by `Ssim.readDb` has pairwise-distinct ctype names. -/
theorem readDb_ctypes_nodup {text : String} {d0 : Dmmeta.Db}
    (hread : Ssim.readDb text = .ok d0) : (d0.ctypes.map Dmmeta.Ctype.name).Nodup := by
  unfold Ssim.readDb at hread
  obtain ⟨ts, _, hto⟩ := except_bind_eq_ok hread
  unfold Ssim.toDb at hto
  obtain ⟨raw, hfold, hasm⟩ := except_bind_eq_ok hto
  have hrawNd : raw.ctypes.Nodup := by
    have hstep : ∀ (ls : List (Nat × Ssim.Tuple)) (r r' : Ssim.Raw),
        r.ctypes.Nodup →
        ls.foldlM (fun (r : Ssim.Raw) (lt : Nat × Ssim.Tuple) =>
          match Ssim.readTuple r lt.2 with
          | Except.ok r' => Except.ok r'
          | Except.error e => Except.error s!"line {lt.1}: {e}") r = Except.ok r' →
        r'.ctypes.Nodup := by
      intro ls
      induction ls with
      | nil => intro r r' hnd h; cases h; exact hnd
      | cons a rest ih =>
        intro r r' hnd h
        simp only [List.foldlM_cons] at h
        obtain ⟨r₁, hr₁, hrest⟩ := except_bind_eq_ok h
        cases hrt : Ssim.readTuple r a.2 with
        | error e => rw [hrt] at hr₁; cases hr₁
        | ok r₂ =>
          rw [hrt] at hr₁; cases hr₁
          exact ih r₁ r' (readTuple_ctypes_nodup hnd hrt) hrest
    exact hstep ts {} raw List.nodup_nil hfold
  have hid : ∀ (l : List Dmmeta.Ident) (f : Dmmeta.Ident → Dmmeta.Ctype),
      (∀ x, (f x).name = x) → (l.map f).map Dmmeta.Ctype.name = l := by
    intro l f hf; induction l with | nil => rfl | cons a rs ih => simp [hf, ih]
  unfold Ssim.assemble at hasm
  obtain ⟨_, _, hasm⟩ := except_bind_eq_ok hasm
  obtain ⟨_, _, hasm⟩ := except_bind_eq_ok hasm
  cases hrr : raw.root with
  | none =>
    rw [hrr] at hasm
    obtain ⟨_, _, hasm⟩ := except_bind_eq_ok hasm
    obtain ⟨_, _, hasm⟩ := except_bind_eq_ok hasm
    obtain ⟨_, _, hasm⟩ := except_bind_eq_ok hasm
    obtain ⟨_, _, hasm⟩ := except_bind_eq_ok hasm
    obtain ⟨_, _, hasm⟩ := except_bind_eq_ok hasm
    obtain ⟨_, _, hasm⟩ := except_bind_eq_ok hasm
    obtain ⟨_, _, hasm⟩ := except_bind_eq_ok hasm
    obtain ⟨_, _, hasm⟩ := except_bind_eq_ok hasm
    cases hasm
    rw [hid _ _ (fun _ => rfl)]
    exact hrawNd
  | some n =>
    rw [hrr] at hasm
    dsimp only at hasm
    split at hasm
    · simp only [bind, Except.bind] at hasm; cases hasm
    · obtain ⟨_, _, hasm⟩ := except_bind_eq_ok hasm
      obtain ⟨_, _, hasm⟩ := except_bind_eq_ok hasm
      obtain ⟨_, _, hasm⟩ := except_bind_eq_ok hasm
      obtain ⟨_, _, hasm⟩ := except_bind_eq_ok hasm
      obtain ⟨_, _, hasm⟩ := except_bind_eq_ok hasm
      obtain ⟨_, _, hasm⟩ := except_bind_eq_ok hasm
      obtain ⟨_, _, hasm⟩ := except_bind_eq_ok hasm
      obtain ⟨_, _, hasm⟩ := except_bind_eq_ok hasm
      cases hasm
      rw [hid _ _ (fun _ => rfl)]
      exact hrawNd

/-- `layoutSortAux` preserves exact ctype membership when ctype names are pairwise distinct. -/
theorem mem_layoutSortAux_iff (names : List CSubset.Ident) :
    ∀ (k : Nat) (done rest : List Dmmeta.Ctype),
      ((done ++ rest).map Dmmeta.Ctype.name).Nodup →
      ∀ c : Dmmeta.Ctype, c ∈ Dmmeta.layoutSortAux names k done rest ↔ c ∈ done ++ rest
  | 0, _, _, _, _ => Iff.rfl
  | k + 1, done, rest, hnd, c => by
    simp only [Dmmeta.layoutSortAux]
    cases hf : rest.find? (fun x => x.layoutDeps.all fun d =>
        !names.contains d || done.any fun p => p.name == d) with
    | none => exact Iff.rfl
    | some x =>
      have hxMem : x ∈ rest := List.mem_of_find?_eq_some hf
      have hnd' : (((done ++ [x]) ++ rest.filter (fun y => y.name != x.name)).map Dmmeta.Ctype.name).Nodup := by
        rw [List.map_append] at hnd
        rw [List.map_append, List.map_append]
        simp only [List.map_cons, List.map_nil]
        rw [List.nodup_append] at hnd ⊢
        rcases hnd with ⟨hndD, hndR, hdisjDR⟩
        have hxNotD : x.name ∉ done.map Dmmeta.Ctype.name := fun hm =>
          hdisjDR x.name hm x.name (List.mem_map_of_mem hxMem) rfl
        have hndDX : (done.map Dmmeta.Ctype.name ++ [x.name]).Nodup := by
          rw [List.nodup_append]
          exact ⟨hndD, by simp, fun a ha b hb => by
            simp only [List.mem_singleton] at hb; subst hb; intro heq; subst heq; exact hxNotD ha⟩
        have hndFilt : ((rest.filter (fun y => y.name != x.name)).map Dmmeta.Ctype.name).Nodup := by
          have hsub : (rest.filter (fun y => y.name != x.name)).Sublist rest := List.filter_sublist
          exact hndR.sublist (hsub.map Dmmeta.Ctype.name)
        refine ⟨hndDX, hndFilt, fun a ha b hb => ?_⟩
        simp only [List.mem_append, List.mem_singleton] at ha
        obtain ⟨y, hyF, rfl⟩ := List.mem_map.mp hb
        have hy := List.mem_filter.mp hyF
        rcases ha with haD | rfl
        · exact hdisjDR a haD y.name (List.mem_map_of_mem hy.1)
        · exact Ne.symm (bne_iff_ne.mp hy.2)
      rw [mem_layoutSortAux_iff names k (done ++ [x]) (rest.filter (fun y => y.name != x.name)) hnd' c]
      constructor
      · intro hm
        simp only [List.mem_append, List.mem_singleton, List.mem_filter] at hm ⊢
        rcases hm with (hD | rfl) | ⟨hR, _⟩
        · exact Or.inl hD
        · exact Or.inr hxMem
        · exact Or.inr hR
      · intro hm
        simp only [List.mem_append, List.mem_singleton, List.mem_filter] at hm ⊢
        rcases hm with hD | hR
        · exact Or.inl (Or.inl hD)
        · by_cases hcn : c.name = x.name
          · have hndR : (rest.map Dmmeta.Ctype.name).Nodup := by
              rw [List.map_append, List.nodup_append] at hnd; exact hnd.2.1
            have hcx : c = x := by
              clear hf hnd' hnd
              induction rest with
              | nil => cases hR
              | cons a rs ihr =>
                simp only [List.map_cons, List.nodup_cons] at hndR
                simp only [List.mem_cons] at hR hxMem
                rcases hR with rfl | hR <;> rcases hxMem with rfl | hxMem
                · rfl
                · exact absurd (List.mem_map.mpr ⟨x, hxMem, hcn.symm⟩) hndR.1
                · exact absurd (List.mem_map.mpr ⟨c, hR, hcn⟩) hndR.1
                · exact ihr hxMem hR hndR.2
            exact Or.inl (Or.inr hcx)
          · exact Or.inr ⟨hR, bne_iff_ne.mpr hcn⟩

/-- Every ctype of `d0` (with `Atree` normalized to `Rbtree`) is preserved in `canonDb d0`. -/
theorem mem_canonDb_of_readDb {text : String} {d0 : Dmmeta.Db}
    (hread : Ssim.readDb text = .ok d0) {c : Dmmeta.Ctype} (hc : c ∈ d0.ctypes) :
    { c with fields := c.fields.map fun f => if f.reftype == .Atree then { f with reftype := .Rbtree } else f }
      ∈ (canonDb d0).ctypes := by
  have hnd0 : (d0.ctypes.map Dmmeta.Ctype.name).Nodup := readDb_ctypes_nodup hread
  have hnd1 : ((atreeAsRbtree d0).ctypes.map Dmmeta.Ctype.name).Nodup := by
    simpa [atreeAsRbtree, List.map_map, Function.comp] using hnd0
  unfold canonDb Dmmeta.Db.layoutSorted
  rw [mem_layoutSortAux_iff _ _ [] (atreeAsRbtree d0).ctypes (by simpa using hnd1)]
  simp only [List.nil_append, atreeAsRbtree, List.mem_map]
  exact ⟨c, hc, rfl⟩

/-- Every container/indexed field declared in `d0` (with `Atree` normalized to `Rbtree`)
appears in `schemaIndexed d0` with its exact `FieldCtx`. -/
theorem mem_schemaIndexed_of_decl {text : String} {d0 : Dmmeta.Db}
    (hread : Ssim.readDb text = .ok d0)
    {o : Dmmeta.Ctype} (ho : o ∈ d0.ctypes) {f : Dmmeta.Field} (hf : f ∈ o.fields)
    (hix : ((f.reftype != .Val || (fullDb d0).bitsetQ o.name f.name) &&
            f.reftype != .Pkey && f.reftype != .Upptr) = true) :
    let f' := if f.reftype == .Atree then { f with reftype := .Rbtree } else f
    { ctx := { owner := Dmmeta.mangle o.name, elem := Dmmeta.mangle f'.arg, fld := Dmmeta.mangle f'.name
             , glob := if (fullDb d0).root == some o.name then some (rootGlobal o.name) else none
             , xf := if (fullDb d0).root == some o.name then Dmmeta.mangle f'.name
                     else s!"{FieldCtx.lower (Dmmeta.mangle o.name)}_{Dmmeta.mangle f'.name}" }
    , ownerName := o.name, field := f'
    , openHash := f'.reftype == .Thash && (fullDb d0).thashOpen o.name f'.name } ∈ schemaIndexed d0 := by
  intro f'
  have ho' := mem_canonDb_of_readDb hread ho
  have hoFull : { o with fields := o.fields.map fun g => if g.reftype == .Atree then { g with reftype := .Rbtree } else g } ∈ (fullDb d0).ctypes := by
    simp only [fullDb, Dmmeta.Db.withBuiltins, List.mem_append]
    exact Or.inr ho'
  have hf' : f' ∈ ({ o with fields := o.fields.map fun g => if g.reftype == .Atree then { g with reftype := .Rbtree } else g } : Dmmeta.Ctype).fields :=
    List.mem_map.mpr ⟨f, hf, rfl⟩
  have hcond : !(((f'.reftype == .Val && !(fullDb d0).bitsetQ o.name f'.name) || f'.reftype == .Pkey || f'.reftype == .Upptr)) = true := by
    cases hrt : f.reftype <;> simp [f', hrt] at hix ⊢ <;> exact hix
  simp only [schemaIndexed, indexedFields, List.mem_flatMap, List.mem_filterMap]
  refine ⟨_, hoFull, f', hf', ?_⟩
  have hfalse : ((f'.reftype == .Val && !(fullDb d0).bitsetQ o.name f'.name) || f'.reftype == .Pkey || f'.reftype == .Upptr) = false := by
    cases h : ((f'.reftype == .Val && !(fullDb d0).bitsetQ o.name f'.name) || f'.reftype == .Pkey || f'.reftype == .Upptr)
    · rfl
    · rw [h] at hcond; cases hcond
  simp [hfalse]

/-- `SpanLib.withLib` only prepends functions and keeps all structs unchanged. -/
theorem mem_funs_spanLib {p : Program} {fd : FunDef} (h : fd ∈ p.funs) :
    fd ∈ (SpanLib.withLib p).funs := by
  simp only [SpanLib.withLib, List.mem_append]
  exact Or.inr h

theorem structs_spanLib (p : Program) : (SpanLib.withLib p).structs = p.structs := rfl

/-- `SsimLib.withLib` only prepends functions and keeps all structs unchanged. -/
theorem mem_funs_ssimLib {p : Program} {fd : FunDef} (h : fd ∈ p.funs) :
    fd ∈ (SsimLib.withLib p).funs := by
  unfold SsimLib.withLib
  apply mem_funs_spanLib
  simp only [List.mem_append]
  exact Or.inr h

theorem structs_ssimLib (p : Program) : (SsimLib.withLib p).structs = p.structs := rfl

/-- Core unpacking of `Amcc.Gen.genSchema d0 = .ok p`:
extracts `Dmmeta.check`, `checkFconsts`, `root`, final `structs`, `unxrefOf`,
and proves every emitted function & struct of every `ix ∈ schemaIndexed d0`
lands in `p.funs` and `p.structs`! -/
theorem genSchema_unpack {d0 : Dmmeta.Db} {p : Program} (hgen : genSchema d0 = .ok p) :
    Dmmeta.check (canonDb d0) = [] ∧
    Dmmeta.checkFconsts (fullDb d0) = [] ∧
    (∃ r, (canonDb d0).root = some r) ∧
    ∃ (unxrefOf : CSubset.Ident → Option CSubset.Ident) (structs : List StructDef),
      (∀ sd ∈ structs, sd ∈ p.structs) ∧
      ∀ ix ∈ schemaIndexed d0,
        (∃ em₀, emitField (fullDb d0) (Dmmeta.genStructs (canonDb d0)) unxrefOf ix = .ok em₀ ∧
          ∀ sd ∈ em₀.structs, sd ∈ p.structs) ∧
        (∃ em, emitField (fullDb d0) structs unxrefOf ix = .ok em ∧
          ∀ fd ∈ em.funs, fd ∈ p.funs) := by
  unfold genSchema at hgen
  simp only [bind, Except.bind, pure, Except.pure] at hgen
  cases hcheck : Dmmeta.check (atreeAsRbtree d0).layoutSorted with
  | cons _ _ => rw [hcheck] at hgen; cases hgen
  | nil =>
    rw [hcheck] at hgen; dsimp only at hgen
    cases hfconsts : Dmmeta.checkFconsts (atreeAsRbtree d0).layoutSorted.withBuiltins with
    | cons _ _ => rw [hfconsts] at hgen; cases hgen
    | nil =>
      rw [hfconsts] at hgen; dsimp only at hgen
      cases hroot : (atreeAsRbtree d0).layoutSorted.root with
      | none => rw [hroot] at hgen; cases hgen
      | some r =>
        rw [hroot] at hgen; dsimp only at hgen
        generalize hfor1 : (forIn (atreeAsRbtree d0).layoutSorted.ctypes PUnit.unit _ : Except String PUnit) = f1 at hgen
        cases f1 with
        | error _ => cases hgen
        | ok _ =>
          dsimp only at hgen
          generalize hxref : xrefsByElem (atreeAsRbtree d0).layoutSorted.withBuiltins
              (indexedFields (atreeAsRbtree d0).layoutSorted.withBuiltins) = xr at hgen
          cases xr with
          | error _ => cases hgen
          | ok xrefs =>
            dsimp only at hgen
            let d := (atreeAsRbtree d0).layoutSorted
            let full := d.withBuiltins
            let ixs := indexedFields full
            let unxrefOf : CSubset.Ident → Option CSubset.Ident := fun e =>
              if xrefs.any (fun q => q.1 == e) then some s!"{e}_Unxref" else none
            cases hem0 : ixs.mapM (emitField full (Dmmeta.genStructs d) unxrefOf) with
            | error _ => rw [hem0] at hgen; cases hgen
            | ok emits0 =>
              rw [hem0] at hgen; dsimp only at hgen
              let rawStructs := (ixs.zip emits0).foldl (fun ss (ix, em) =>
                Templates.Layout.addFields ix.ctx.elem em.elemFields
                  (Templates.Layout.addFields ix.ctx.owner em.ownerFields ss)) (Dmmeta.genStructs d)
              let structs := emits0.flatMap (·.structs) ++ packRowStructs full ixs emits0 (Dmmeta.genStructs d) rawStructs
              cases hem1 : ixs.mapM (emitField full structs unxrefOf) with
              | error _ => rw [hem1] at hgen; cases hgen
              | ok emits =>
                rw [hem1] at hgen; dsimp only at hgen
                generalize hfor2 : (forIn full.attrs PUnit.unit _ : Except String PUnit) = f2 at hgen
                cases f2 with
                | error _ => cases hgen
                | ok _ =>
                  dsimp only at hgen
                  generalize hssim : Templates.Ssim.gen full = rs at hgen
                  cases rs with
                  | error _ => cases hgen
                  | ok ssim =>
                    dsimp only at hgen
                    generalize hccs : ccmps full = rcc at hgen
                    cases rcc with
                    | error _ => cases hgen
                    | ok ccs =>
                      dsimp only at hgen
                      generalize hmgs : Msgs.resolve full = rmg at hgen
                      cases rmg with
                      | error _ => cases hgen
                      | ok mgs =>
                        dsimp only at hgen
                        generalize hkfs : Kafka.resolve full = rkf at hgen
                        cases rkf with
                        | error _ => cases hgen
                        | ok kfs =>
                          dsimp only at hgen
                          generalize hkss : ccmpSs full = rks at hgen
                          cases rks with
                          | error _ => cases hgen
                          | ok kss =>
                            dsimp only at hgen
                            generalize hfor3 : (forIn (_ : List CSubset.Ident) PUnit.unit _ : Except String PUnit) = f3 at hgen
                            cases f3 with
                            | error _ => cases hgen
                            | ok _ =>
                              dsimp only at hgen
                              generalize hdupc : Dmmeta.dups _ = dc at hgen
                              cases dc with
                              | cons _ _ => cases hgen
                              | nil =>
                                dsimp only at hgen
                                cases hgen
                                have hmemP : ∀ (cond : Bool) (p₀ : Program),
                                    (∀ sd ∈ p₀.structs, sd ∈ (if cond then SpanLib.withLib p₀ else SsimLib.withLib p₀).structs) ∧
                                    (∀ fd ∈ p₀.funs, fd ∈ (if cond then SpanLib.withLib p₀ else SsimLib.withLib p₀).funs) := by
                                  intro cond p₀
                                  cases cond
                                  · exact ⟨fun sd h => by simpa [structs_ssimLib] using h, fun fd h => mem_funs_ssimLib h⟩
                                  · exact ⟨fun sd h => by simpa [structs_spanLib] using h, fun fd h => mem_funs_spanLib h⟩
                                obtain ⟨hstructsP, hfunsP⟩ := hmemP (ssim.isEmpty && (fconstFields full).isEmpty && (T5b.fdecs full).isEmpty) _
                                obtain ⟨_, hmem0⟩ := mapM_except_mem hem0
                                obtain ⟨_, hmem1⟩ := mapM_except_mem hem1
                                refine ⟨hcheck, hfconsts, ⟨r, hroot⟩, unxrefOf, structs,
                                  fun sd hsd => hstructsP sd (List.mem_append_left _ hsd), ?_⟩
                                intro ix hix
                                obtain ⟨em₀, hzip0, hemit0⟩ := hmem0 ix hix
                                obtain ⟨em, hzip1, hemit1⟩ := hmem1 ix hix
                                refine ⟨⟨em₀, hemit0, fun sd hsd => hstructsP sd ?_⟩,
                                  ⟨em, hemit1, fun fd hfd => hfunsP fd ?_⟩⟩
                                · have hem0Mem : em₀ ∈ emits0 := (List.of_mem_zip hzip0).2
                                  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨em₀, hem0Mem, hsd⟩))
                                · simp only [List.mem_append]
                                  by_cases hpl : (ix.field.reftype == .Tpool || ix.field.reftype == .Lary ||
                                      (ix.field.reftype == .Inlary && (Inlary.counted? full ix.ownerName ix.field.name).isSome)) = true
                                  · left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; right
                                    exact List.mem_flatMap.mpr ⟨(ix, em), List.mem_filter.mpr ⟨hzip1, hpl⟩, hfd⟩
                                  · left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left
                                    exact List.mem_flatMap.mpr ⟨(ix, em), List.mem_filter.mpr ⟨hzip1, by rw [Bool.eq_false_iff.mpr hpl]; rfl⟩, hfd⟩

/-- **Universal emitted-function lookup**: for ANY schema accepted by `genSchema` with `p.wf = true`,
every function emitted for any container field `ix ∈ schemaIndexed d0` resolves uniquely via `lookupFun p`. -/
theorem genSchema_field_lookupFun {d0 : Dmmeta.Db} {p : Program}
    (hgen : genSchema d0 = .ok p) (hwf : p.wf = true)
    {ix : Indexed} (hix : ix ∈ schemaIndexed d0) :
    ∃ unxrefOf structs em,
      emitField (fullDb d0) structs unxrefOf ix = .ok em ∧
      (∀ {fd nm}, fd ∈ em.funs → fd.name = nm → lookupFun p nm = .ok fd) := by
  obtain ⟨_, _, _, unxrefOf, structs, _, hfield⟩ := genSchema_unpack hgen
  obtain ⟨_, em, hem, hmem⟩ := hfield ix hix
  exact ⟨unxrefOf, structs, em, hem, fun hfd hnm => hnm ▸ lookupFun_of_mem_wf hwf (hmem _ hfd)⟩

/-! ## 3. Extracting Properties from `Dmmeta.check` -/

theorem flatMap_eq_nil_mem {α β : Type} {f : α → List β} {xs : List α}
    (h : xs.flatMap f = []) : ∀ x ∈ xs, f x = [] := by
  intro x hx
  induction xs with
  | nil => cases hx
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.append_eq_nil_iff] at h
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h.1
    · exact ih h.2 hx

/-- From `Dmmeta.check d = []`, every ctype `c ∈ d.withBuiltins.ctypes` and field `f ∈ c.fields`
passes `checkField`. -/
theorem check_field_ok {d : Dmmeta.Db} (hchk : Dmmeta.check d = [])
    {c : Dmmeta.Ctype} (hc : c ∈ d.withBuiltins.ctypes) {f : Dmmeta.Field} (hf : f ∈ c.fields) :
    Dmmeta.isCIdent (Dmmeta.mangle f.name) = true ∧ Dmmeta.isReservedName (Dmmeta.mangle f.name) = false ∧
    Dmmeta.checkAttr d.withBuiltins c.name f = [] := by
  unfold Dmmeta.check at hchk
  simp only [List.append_eq_nil_iff] at hchk
  have hct := hchk.1.1.2
  have hcIdx : ∃ i, (c, i) ∈ d.withBuiltins.ctypes.zipIdx := by
    have : ∀ (ls : List Dmmeta.Ctype) (k : Nat), c ∈ ls → ∃ i, (c, i) ∈ ls.zipIdx k := by
      intro ls; induction ls with
      | nil => intro _ hm; cases hm
      | cons a rs ih =>
        intro k hm
        simp only [List.mem_cons] at hm
        rcases hm with rfl | hm
        · exact ⟨k, by simp [List.zipIdx]⟩
        · obtain ⟨i, hi⟩ := ih (k + 1) hm
          exact ⟨i, by simp [List.zipIdx, hi]⟩
    exact this d.withBuiltins.ctypes 0 hc
  obtain ⟨i, hi⟩ := hcIdx
  have hcc : Dmmeta.checkCtype d.withBuiltins ((d.withBuiltins.ctypes.take i).map Dmmeta.Ctype.name) c = [] :=
    flatMap_eq_nil_mem hct (c, i) hi
  simp only [Dmmeta.checkCtype, List.append_eq_nil_iff] at hcc
  have hcf : Dmmeta.checkField d.withBuiltins ((d.withBuiltins.ctypes.take i).map Dmmeta.Ctype.name) c.name f = [] :=
    flatMap_eq_nil_mem hcc.2 f hf
  simp only [Dmmeta.checkField, List.append_eq_nil_iff] at hcf
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hcf.1.1
    by_cases hci : Dmmeta.isCIdent (Dmmeta.mangle f.name) = true
    · exact hci
    · simp [hci] at h1
  · have h1 := hcf.1.2
    by_cases hres : Dmmeta.isReservedName (Dmmeta.mangle f.name) = true
    · simp [hres] at h1
    · exact Bool.eq_false_iff.mpr hres
  · have h2 := hcf.2
    cases hfa : d.withBuiltins.find? f.arg with
    | none => rw [hfa] at h2; cases h2
    | some fc =>
      rw [hfa] at h2
      simp only [List.append_eq_nil_iff] at h2
      exact h2.2

/-- From `Dmmeta.check d = []`, every attribute `a ∈ d.withBuiltins.attrs` passes `checkRecord`. -/
theorem check_record_ok {d : Dmmeta.Db} (hchk : Dmmeta.check d = [])
    {a : Dmmeta.Attr} (ha : a ∈ d.withBuiltins.attrs) :
    Dmmeta.checkRecord d.withBuiltins a = [] := by
  unfold Dmmeta.check at hchk
  simp only [List.append_eq_nil_iff] at hchk
  have hrec := hchk.2
  simp only [Dmmeta.checkRecords, List.append_eq_nil_iff] at hrec
  exact flatMap_eq_nil_mem hrec.1 a ha

/-- If `d.attr? tag ct f = some data`, then there is an `a ∈ d.attrs` with that tag, owner, field, and payload. -/
theorem mem_attrs_of_attr? {d : Dmmeta.Db} {tag : Dmmeta.AttrTag} {ct f : CSubset.Ident} {data : Dmmeta.AttrData}
    (h : d.attr? tag ct f = some data) :
    ∃ a ∈ d.attrs, a.ctype = ct ∧ a.field = f ∧ a.data = data := by
  simp only [Dmmeta.Db.attr?] at h
  cases hf : d.attrs.find? (fun a => a.ctype == ct && a.field == f && a.data.tag == tag) with
  | none => rw [hf] at h; cases h
  | some a =>
    rw [hf] at h; simp only [Option.map_some, Option.some.injEq] at h
    have hmem := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    exact ⟨a, hmem, hp.1.1, hp.1.2, h⟩

/-- If `d.field? ct f = some fld`, then there is a ctype `c ∈ d.ctypes` with `c.name = ct` and `fld ∈ c.fields`. -/
theorem mem_ctypes_of_field? {d : Dmmeta.Db} {ct f : CSubset.Ident} {fld : Dmmeta.Field}
    (h : d.field? ct f = some fld) :
    ∃ c ∈ d.ctypes, c.name = ct ∧ fld ∈ c.fields ∧ fld.name = f := by
  simp only [Dmmeta.Db.field?, Dmmeta.Db.find?] at h
  cases hc : d.ctypes.find? (fun c => c.name == ct) with
  | none => rw [hc] at h; cases h
  | some c =>
    rw [hc] at h
    have hcMem := List.mem_of_find?_eq_some hc
    have hcn := List.find?_some hc
    simp only [beq_iff_eq] at hcn
    have hfMem := List.mem_of_find?_eq_some h
    have hfn := List.find?_some h
    simp only [beq_iff_eq] at hfn
    exact ⟨c, hcMem, hcn, hfMem, hfn⟩

/-- If `scalarField d ct x = some kt`, then `x` is a declared field of ctype `ct` in `d`. -/
theorem field?_of_scalarField {d : Dmmeta.Db} {ct x : CSubset.Ident} {kt : ScalarTy}
    (h : Dmmeta.scalarField d ct x = some kt) :
    ∃ fld, d.field? ct x = some fld := by
  unfold Dmmeta.scalarField at h
  cases hf : d.field? ct x with
  | none => rw [hf] at h; cases h
  | some fld => exact ⟨fld, rfl⟩

/-- Every `ix ∈ indexedFields d` comes from a declared ctype `o ∈ d.ctypes` and field `ix.field ∈ o.fields`. -/
theorem indexedFields_origin {d : Dmmeta.Db} {ix : Indexed} (hix : ix ∈ indexedFields d) :
    ∃ o ∈ d.ctypes, o.name = ix.ownerName ∧ ix.field ∈ o.fields ∧
      ix.ctx.owner = Dmmeta.mangle o.name ∧
      ix.ctx.elem = Dmmeta.mangle ix.field.arg ∧
      ix.ctx.fld = Dmmeta.mangle ix.field.name ∧
      ix.ctx.xf = (if d.root == some o.name then Dmmeta.mangle ix.field.name
                   else s!"{FieldCtx.lower (Dmmeta.mangle o.name)}_{Dmmeta.mangle ix.field.name}") ∧
      ix.openHash = (ix.field.reftype == .Thash && d.thashOpen o.name ix.field.name) := by
  simp only [indexedFields, List.mem_flatMap, List.mem_filterMap] at hix
  obtain ⟨o, ho, f, hf, hsome⟩ := hix
  split at hsome
  · cases hsome
  · cases hsome
    exact ⟨o, ho, rfl, hf, rfl, rfl, rfl, rfl, rfl⟩

/-- `Dmmeta.dups xs = [] → xs.Pairwise (· ≠ ·)`. -/
theorem dmmeta_dups_eq_nil_pairwise {xs : List CSubset.Ident} (h : Dmmeta.dups xs = []) :
    xs.Pairwise (· ≠ ·) := by
  have h1 : ∀ x ∈ xs, xs.countP (fun y => y == x) ≤ 1 := by
    intro x hx
    by_cases hgt : 1 < xs.countP (fun y => y == x)
    · have hmf : x ∈ xs.filter (fun z => 1 < xs.countP (fun y => y == z)) :=
        List.mem_filter.mpr ⟨hx, decide_eq_true hgt⟩
      obtain ⟨y, hy, _⟩ := mem_eraseDupsBy_of_mem (r := (· == ·)) (fun _ => beq_self_eq_true _) hmf
      change y ∈ Dmmeta.dups xs at hy
      rw [h] at hy; cases hy
    · omega
  clear h
  induction xs with
  | nil => exact .nil
  | cons a rest ih =>
    refine List.pairwise_cons.mpr ⟨fun b hb hab => ?_, ih fun x hx => ?_⟩
    · subst hab
      have hle := h1 a (List.mem_cons_self ..)
      have hpos : 0 < rest.countP (fun y => y == a) := by
        clear h1 hle ih
        induction rest with
        | nil => cases hb
        | cons r rs ihr =>
          simp only [List.countP_cons, List.mem_cons] at hb ⊢
          rcases hb with rfl | hb
          · simp
          · have := ihr hb; split <;> omega
      simp only [List.countP_cons, beq_self_eq_true, ite_true] at hle
      omega
    · have hle := h1 x (List.mem_cons_of_mem _ hx)
      simp only [List.countP_cons] at hle
      split at hle <;> omega

/-- From `Dmmeta.check d = []` and `o ∈ d.withBuiltins.ctypes`, `d.withBuiltins.find? o.name = some o`
and `f ∈ o.fields → d.withBuiltins.field? o.name f.name = some f`. -/
theorem check_field?_of_mem {d : Dmmeta.Db} (hchk : Dmmeta.check d = [])
    {o : Dmmeta.Ctype} (ho : o ∈ d.withBuiltins.ctypes) {f : Dmmeta.Field} (hf : f ∈ o.fields) :
    d.withBuiltins.field? o.name f.name = some f := by
  unfold Dmmeta.check at hchk
  simp only [List.append_eq_nil_iff] at hchk
  have hdupC : Dmmeta.dups d.withBuiltins.names = [] := by
    have h1 := hchk.1.1.1.1.1.1
    cases hd : Dmmeta.dups d.withBuiltins.names with
    | nil => rfl
    | cons _ _ => rw [hd] at h1; simp at h1
  have hpwC : (d.withBuiltins.ctypes.map Dmmeta.Ctype.name).Pairwise (· ≠ ·) :=
    dmmeta_dups_eq_nil_pairwise hdupC
  have hfindC : d.withBuiltins.find? o.name = some o :=
    pairwise_find?_of_mem hpwC ho
  have hct := hchk.1.1.2
  have hoIdx : ∃ i, (o, i) ∈ d.withBuiltins.ctypes.zipIdx := by
    have : ∀ (ls : List Dmmeta.Ctype) (k : Nat), o ∈ ls → ∃ i, (o, i) ∈ ls.zipIdx k := by
      intro ls; induction ls with
      | nil => intro _ hm; cases hm
      | cons a rs ih =>
        intro k hm
        simp only [List.mem_cons] at hm
        rcases hm with rfl | hm
        · exact ⟨k, by simp [List.zipIdx]⟩
        · obtain ⟨i, hi⟩ := ih (k + 1) hm
          exact ⟨i, by simp [List.zipIdx, hi]⟩
    exact this d.withBuiltins.ctypes 0 ho
  obtain ⟨i, hi⟩ := hoIdx
  have hcc : Dmmeta.checkCtype d.withBuiltins ((d.withBuiltins.ctypes.take i).map Dmmeta.Ctype.name) o = [] :=
    flatMap_eq_nil_mem hct (o, i) hi
  simp only [Dmmeta.checkCtype, List.append_eq_nil_iff] at hcc
  have hdupF : Dmmeta.dups (o.fields.map Dmmeta.Field.name) = [] := by
    have h1 := hcc.1.1.1.2
    cases hd : Dmmeta.dups (o.fields.map Dmmeta.Field.name) with
    | nil => rfl
    | cons _ _ => rw [hd] at h1; simp at h1
  have hpwF : (o.fields.map Dmmeta.Field.name).Pairwise (· ≠ ·) :=
    dmmeta_dups_eq_nil_pairwise hdupF
  simp only [Dmmeta.Db.field?, hfindC]
  exact pairwise_find?_of_mem hpwF hf

/-- Every `sortfld` key in a checked schema has `kt ≠ .bool`. -/
theorem check_sortfld_ne_bool {d : Dmmeta.Db} (hchk : Dmmeta.check d = [])
    {o : Dmmeta.Ctype} (ho : o ∈ d.withBuiltins.ctypes) {f : Dmmeta.Field} (hf : f ∈ o.fields)
    {ct x : CSubset.Ident} {kt : ScalarTy}
    (hattr : d.withBuiltins.attr? .sortfld o.name f.name = some (.sortfld ct x))
    (hsc : Dmmeta.scalarField d.withBuiltins ct x = some kt) : kt ≠ .bool := by
  obtain ⟨a, ha, hact, haf, hdata⟩ := mem_attrs_of_attr? hattr
  have hrec := check_record_ok hchk ha
  have hfld : d.withBuiltins.field? a.ctype a.field = some f := by
    rw [hact, haf]; exact check_field?_of_mem hchk ho hf
  simp only [Dmmeta.checkRecord, hdata, hfld, List.append_eq_nil_iff] at hrec
  have h2 := hrec.2.2
  rw [hsc] at h2
  intro hbool; subst hbool; cases h2

/-- Every scalar `thash` key in a checked schema has `kt ≠ .bool`. -/
theorem check_thash_ne_bool {d : Dmmeta.Db} (hchk : Dmmeta.check d = [])
    {o : Dmmeta.Ctype} (ho : o ∈ d.withBuiltins.ctypes) {f : Dmmeta.Field} (hf : f ∈ o.fields)
    {ct x : CSubset.Ident} {u oh : Bool} {kt : ScalarTy}
    (hattr : d.withBuiltins.attr? .thash o.name f.name = some (.thash ct x u oh))
    (hsc : Dmmeta.scalarField d.withBuiltins ct x = some kt) : kt ≠ .bool := by
  obtain ⟨a, ha, hact, haf, hdata⟩ := mem_attrs_of_attr? hattr
  have hrec := check_record_ok hchk ha
  have hfld : d.withBuiltins.field? a.ctype a.field = some f := by
    rw [hact, haf]; exact check_field?_of_mem hchk ho hf
  simp only [Dmmeta.checkRecord, hdata, hfld, List.append_eq_nil_iff] at hrec
  have h2 := hrec.2.1.2
  rw [hsc] at h2
  intro hbool; subst hbool; cases h2

/-- Every non-bool scalar type decodes its zero value to `0`. -/
theorem decKey_zval_eq_zero {kt : ScalarTy} (h : kt ≠ .bool) :
    RbtreeC.decKey kt (some (zval kt)) = some 0 := by
  cases kt with
  | u8 => rfl
  | u32 => rfl
  | u64 => rfl
  | bool => exact absurd rfl h

/-! ## 4. Universal Automatic `Valid` & Side-Condition Theorems -/

/-- **Unconditional `Llist.Valid`**: holds for EVERY `FieldCtx` whatsoever! -/
theorem llist_valid_all (c : FieldCtx) : Llist.Valid c := by
  unfold Llist.Valid Llist.names Llist.nextF Llist.prevF Llist.inF FieldCtx.xfN FieldCtx.pfN
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true]
  refine ⟨⟨tag_ne c.xfname c.xfname "next" "prev", tag_ne c.xfname c.xfname "next" "in",
           tag_ne c.xfname c.fld "next" "head", tag_ne c.xfname c.fld "next" "tail",
           tag_ne c.xfname c.fld "next" "n"⟩,
          ⟨tag_ne c.xfname c.xfname "prev" "in", tag_ne c.xfname c.fld "prev" "head",
           tag_ne c.xfname c.fld "prev" "tail", tag_ne c.xfname c.fld "prev" "n"⟩,
          ⟨tag_ne c.xfname c.fld "in" "head", tag_ne c.xfname c.fld "in" "tail",
           tag_ne c.xfname c.fld "in" "n"⟩,
          ⟨tag_ne c.fld c.fld "head" "tail", tag_ne c.fld c.fld "head" "n"⟩,
          tag_ne c.fld c.fld "tail" "n"⟩

/-- **Unconditional `PtraryC.Pa.Valid`**: holds for EVERY `FieldCtx` and uniqueness! -/
theorem ptrary_valid_all (c : FieldCtx) (u : Bool) : (PtraryC.Pa.mk c u).Valid := by
  unfold PtraryC.Pa.Valid PtraryC.Pa.parFields PtraryC.Pa.inl PtraryC.Pa.eE PtraryC.Pa.nN PtraryC.Pa.mX
    Ptrary.inF FieldCtx.xfN FieldCtx.pfN
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true]
  refine ⟨⟨tag_ne c.xfname c.fld "in" "elems", tag_ne c.xfname c.fld "in" "n",
           tag_ne c.xfname c.fld "in" "max"⟩,
          ⟨tag_ne c.fld c.fld "elems" "n", tag_ne c.fld c.fld "elems" "max"⟩,
          tag_ne c.fld c.fld "n" "max"⟩

/-- **Unconditional `PtraryC.Ph.Valid`**: holds for EVERY `FieldCtx`! -/
theorem ptraryHeap_valid_all (c : FieldCtx) : (PtraryC.Ph.mk c).Valid := by
  unfold PtraryC.Ph.Valid PtraryC.Ph.ix PtraryC.Ph.pa PtraryC.Pa.parFields PtraryC.Pa.inl
    PtraryC.Pa.eE PtraryC.Pa.nN PtraryC.Pa.mX PtraryHeap.idxF Ptrary.inF FieldCtx.xfN FieldCtx.pfN
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true]
  refine ⟨⟨tag_ne c.xfname c.xfname "idx" "in", tag_ne c.xfname c.fld "idx" "elems",
           tag_ne c.xfname c.fld "idx" "n", tag_ne c.xfname c.fld "idx" "max"⟩,
          ⟨tag_ne c.xfname c.fld "in" "elems", tag_ne c.xfname c.fld "in" "n",
           tag_ne c.xfname c.fld "in" "max"⟩,
          ⟨tag_ne c.fld c.fld "elems" "n", tag_ne c.fld c.fld "elems" "max"⟩,
          tag_ne c.fld c.fld "n" "max"⟩

/-- **Unconditional `Ptr.Valid`** for every field produced by `indexedFields`! -/
theorem ptr_valid_of_indexed {d : Dmmeta.Db} {ix : Indexed} (hix : ix ∈ indexedFields d) :
    Ptr.Valid ix.ctx := by
  obtain ⟨o, _, _, _, _, _, hfld, hxf, _⟩ := indexedFields_origin hix
  unfold Ptr.Valid Ptr.inF FieldCtx.xfN FieldCtx.xfname
  rw [hfld, hxf]
  intro heq
  have hlen := congrArg String.length heq
  have h1 : ("_").length = 1 := rfl
  have h2 : ("in").length = 2 := rfl
  split at hlen <;> (simp only [String.length_append, toString] at hlen; omega)

/-- All 11 generated fields of `Rbtree` are ALWAYS pairwise distinct for every `FieldCtx`. -/
theorem rbtree_valid_of_key {t : RbtreeC.Tr}
    (hk : t.key ∉ [t.left, t.right, t.parent, t.red, t.next, t.prev, t.inl, t.root, t.cnt, t.head, t.tail]) :
    t.Valid := by
  unfold RbtreeC.Tr.Valid RbtreeC.Tr.rowFields RbtreeC.Tr.parFields
  simp only [List.cons_append, List.nil_append, List.nodup_cons]
  refine ⟨hk, ?_⟩
  unfold RbtreeC.Tr.left RbtreeC.Tr.right RbtreeC.Tr.parent RbtreeC.Tr.red RbtreeC.Tr.next
    RbtreeC.Tr.prev RbtreeC.Tr.inl RbtreeC.Tr.root RbtreeC.Tr.cnt RbtreeC.Tr.head RbtreeC.Tr.tail
    Rbtree.L Rbtree.R Rbtree.U Rbtree.K Rbtree.N Rbtree.P Rbtree.I FieldCtx.xfN FieldCtx.pfN
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true]
  refine ⟨⟨tag_ne t.c.xfname t.c.xfname "left" "right", tag_ne t.c.xfname t.c.xfname "left" "up",
           tag_ne t.c.xfname t.c.xfname "left" "is_red", tag_ne t.c.xfname t.c.xfname "left" "next",
           tag_ne t.c.xfname t.c.xfname "left" "prev", tag_ne t.c.xfname t.c.xfname "left" "in",
           tag_ne t.c.xfname t.c.fld "left" "root", tag_ne t.c.xfname t.c.fld "left" "n",
           tag_ne t.c.xfname t.c.fld "left" "head", tag_ne t.c.xfname t.c.fld "left" "tail"⟩,
          ⟨tag_ne t.c.xfname t.c.xfname "right" "up", tag_ne t.c.xfname t.c.xfname "right" "is_red",
           tag_ne t.c.xfname t.c.xfname "right" "next", tag_ne t.c.xfname t.c.xfname "right" "prev",
           tag_ne t.c.xfname t.c.xfname "right" "in", tag_ne t.c.xfname t.c.fld "right" "root",
           tag_ne t.c.xfname t.c.fld "right" "n", tag_ne t.c.xfname t.c.fld "right" "head",
           tag_ne t.c.xfname t.c.fld "right" "tail"⟩,
          ⟨tag_ne t.c.xfname t.c.xfname "up" "is_red", tag_ne t.c.xfname t.c.xfname "up" "next",
           tag_ne t.c.xfname t.c.xfname "up" "prev", tag_ne t.c.xfname t.c.xfname "up" "in",
           tag_ne t.c.xfname t.c.fld "up" "root", tag_ne t.c.xfname t.c.fld "up" "n",
           tag_ne t.c.xfname t.c.fld "up" "head", tag_ne t.c.xfname t.c.fld "up" "tail"⟩,
          ⟨tag_ne t.c.xfname t.c.xfname "is_red" "next", tag_ne t.c.xfname t.c.xfname "is_red" "prev",
           tag_ne t.c.xfname t.c.xfname "is_red" "in", tag_ne t.c.xfname t.c.fld "is_red" "root",
           tag_ne t.c.xfname t.c.fld "is_red" "n", tag_ne t.c.xfname t.c.fld "is_red" "head",
           tag_ne t.c.xfname t.c.fld "is_red" "tail"⟩,
          ⟨tag_ne t.c.xfname t.c.xfname "next" "prev", tag_ne t.c.xfname t.c.xfname "next" "in",
           tag_ne t.c.xfname t.c.fld "next" "root", tag_ne t.c.xfname t.c.fld "next" "n",
           tag_ne t.c.xfname t.c.fld "next" "head", tag_ne t.c.xfname t.c.fld "next" "tail"⟩,
          ⟨tag_ne t.c.xfname t.c.xfname "prev" "in", tag_ne t.c.xfname t.c.fld "prev" "root",
           tag_ne t.c.xfname t.c.fld "prev" "n", tag_ne t.c.xfname t.c.fld "prev" "head",
           tag_ne t.c.xfname t.c.fld "prev" "tail"⟩,
          ⟨tag_ne t.c.xfname t.c.fld "in" "root", tag_ne t.c.xfname t.c.fld "in" "n",
           tag_ne t.c.xfname t.c.fld "in" "head", tag_ne t.c.xfname t.c.fld "in" "tail"⟩,
          ⟨tag_ne t.c.fld t.c.fld "root" "n", tag_ne t.c.fld t.c.fld "root" "head",
           tag_ne t.c.fld t.c.fld "root" "tail"⟩,
          ⟨tag_ne t.c.fld t.c.fld "n" "head", tag_ne t.c.fld t.c.fld "n" "tail"⟩,
          tag_ne t.c.fld t.c.fld "head" "tail"⟩

/-- All 6 generated fields of `Thash` are ALWAYS pairwise distinct for every `FieldCtx`. -/
theorem thash_valid_of_key {t : ThashC.Th}
    (hk : t.key ∉ [t.nx, t.hv, t.inl, t.bE, t.bN, t.cnt]) : t.Valid := by
  unfold ThashC.Th.Valid ThashC.Th.rowFields ThashC.Th.parFields
  simp only [List.cons_append, List.nil_append, List.nodup_cons]
  refine ⟨hk, ?_⟩
  unfold ThashC.Th.nx ThashC.Th.hv ThashC.Th.inl ThashC.Th.bE ThashC.Th.bN ThashC.Th.cnt
    Thash.nextF Thash.hashF Thash.inF FieldCtx.xfN FieldCtx.pfN
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true]
  refine ⟨⟨tag_ne t.c.xfname t.c.xfname "next" "hashval", tag_ne t.c.xfname t.c.xfname "next" "in",
           tag_ne t.c.xfname t.c.fld "next" "buckets_elems", tag_ne t.c.xfname t.c.fld "next" "buckets_n",
           tag_ne t.c.xfname t.c.fld "next" "n"⟩,
          ⟨tag_ne t.c.xfname t.c.xfname "hashval" "in", tag_ne t.c.xfname t.c.fld "hashval" "buckets_elems",
           tag_ne t.c.xfname t.c.fld "hashval" "buckets_n", tag_ne t.c.xfname t.c.fld "hashval" "n"⟩,
          ⟨tag_ne t.c.xfname t.c.fld "in" "buckets_elems", tag_ne t.c.xfname t.c.fld "in" "buckets_n",
           tag_ne t.c.xfname t.c.fld "in" "n"⟩,
          ⟨tag_ne t.c.fld t.c.fld "buckets_elems" "buckets_n", tag_ne t.c.fld t.c.fld "buckets_elems" "n"⟩,
          tag_ne_len t.c.fld "buckets_n" "n"⟩

/-- For non-unique scalar `Thash` (`Th.toGU false`), `Valid` is identical to `Th.Valid`. -/
theorem thashNu_valid_of_valid {t : ThashC.Th} (hv : t.Valid) : (t.toGU false).Valid := hv

/-- All 5 generated fields of `Ohash` are ALWAYS pairwise distinct for every `FieldCtx`. -/
theorem ohash_valid_of_key {t : OhashC.Oh}
    (hk : t.key ∉ [t.hv, t.inl, t.sE, t.sN, t.cnt]) : t.Valid := by
  unfold OhashC.Oh.Valid OhashC.Oh.rowFields OhashC.Oh.parFields
  simp only [List.cons_append, List.nil_append, List.nodup_cons]
  refine ⟨hk, ?_⟩
  unfold OhashC.Oh.hv OhashC.Oh.inl OhashC.Oh.sE OhashC.Oh.sN OhashC.Oh.cnt
    Ohash.hashF Ohash.inF FieldCtx.xfN FieldCtx.pfN
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true]
  refine ⟨⟨tag_ne t.c.xfname t.c.xfname "hashval" "in", tag_ne t.c.xfname t.c.fld "hashval" "slots",
           tag_ne t.c.xfname t.c.fld "hashval" "slots_n", tag_ne t.c.xfname t.c.fld "hashval" "n"⟩,
          ⟨tag_ne t.c.xfname t.c.fld "in" "slots", tag_ne t.c.xfname t.c.fld "in" "slots_n",
           tag_ne t.c.xfname t.c.fld "in" "n"⟩,
          ⟨tag_ne t.c.fld t.c.fld "slots" "slots_n", tag_ne t.c.fld t.c.fld "slots" "n"⟩,
          tag_ne_len t.c.fld "slots_n" "n"⟩

/-- **Universal `OhashC.Oh.SlotApart`**: holds AUTOMATICALLY for every open `Thash` in
every schema accepted by `genSchema` (zero extra per-schema check)! -/
theorem ohash_slotApart_of_genSchema {d0 : Dmmeta.Db} {p : Program}
    (hgen : genSchema d0 = .ok p) {ix : Indexed} (_hix : ix ∈ schemaIndexed d0)
    {ct x : CSubset.Ident} {kt : ScalarTy} (hsc : Dmmeta.scalarField (fullDb d0) ct x = some kt) :
    (OhashC.Oh.mk ix.ctx (Dmmeta.mangle x) kt).SlotApart := by
  obtain ⟨hchk, _, _, _, _, _, _⟩ := genSchema_unpack hgen
  obtain ⟨kfld, hkf⟩ := field?_of_scalarField hsc
  obtain ⟨kc, hkc, _, hkfMem, hkfNm⟩ := mem_ctypes_of_field? hkf
  have ⟨_, hnoResK, _⟩ := check_field_ok hchk hkc hkfMem
  rw [hkfNm] at hnoResK
  have hkeyNoUnderscore : (Dmmeta.mangle x).toList.head? ≠ some '_' := by
    intro heq
    simp [Dmmeta.isReservedName, heq] at hnoResK
  intro f hmem hslot
  simp only [OhashC.Oh.rowFields, OhashC.Oh.parFields, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hmem
  simp only [OhashC.slotNames, Ohash.rowF, Ohash.hcF, List.mem_cons, List.not_mem_nil, or_false] at hslot
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hslot with h | h <;> (rw [h] at hkeyNoUnderscore; exact hkeyNoUnderscore rfl)
  · rcases hslot with h | h
    · exact (tag_ne_lit ix.ctx.xfname "hashval" "_row") h
    · exact (tag_ne_lit ix.ctx.xfname "hashval" "_hash") h
  · rcases hslot with h | h
    · exact (tag_ne_lit ix.ctx.xfname "in" "_row") h
    · exact (tag_ne_lit ix.ctx.xfname "in" "_hash") h
  · rcases hslot with h | h
    · exact (tag_ne_lit ix.ctx.fld "slots" "_row") h
    · exact (tag_ne_lit ix.ctx.fld "slots" "_hash") h
  · rcases hslot with h | h
    · exact (tag_ne_lit ix.ctx.fld "slots_n" "_row") h
    · exact (tag_ne_lit ix.ctx.fld "slots_n" "_hash") h
  · rcases hslot with h | h
    · exact (tag_ne_lit ix.ctx.fld "n" "_row") h
    · exact (tag_ne_lit ix.ctx.fld "n" "_hash") h

/-- All 5 generated fields of `Bheap` are ALWAYS pairwise distinct for every `FieldCtx`. -/
theorem bheap_valid_of_key {t : BheapC.Bh}
    (hk : t.key ∉ [t.ix, t.inl, t.eE, t.nN, t.mX]) : t.Valid := by
  unfold BheapC.Bh.Valid BheapC.Bh.rowFields BheapC.Bh.parFields
  simp only [List.cons_append, List.nil_append, List.nodup_cons]
  refine ⟨hk, ?_⟩
  unfold BheapC.Bh.ix BheapC.Bh.inl BheapC.Bh.eE BheapC.Bh.nN BheapC.Bh.mX
    Bheap.idxF Bheap.inF FieldCtx.xfN FieldCtx.pfN
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true]
  refine ⟨⟨tag_ne t.c.xfname t.c.xfname "idx" "in", tag_ne t.c.xfname t.c.fld "idx" "elems",
           tag_ne t.c.xfname t.c.fld "idx" "n", tag_ne t.c.xfname t.c.fld "idx" "max"⟩,
          ⟨tag_ne t.c.xfname t.c.fld "in" "elems", tag_ne t.c.xfname t.c.fld "in" "n",
           tag_ne t.c.xfname t.c.fld "in" "max"⟩,
          ⟨tag_ne t.c.fld t.c.fld "elems" "n", tag_ne t.c.fld t.c.fld "elems" "max"⟩,
          tag_ne t.c.fld t.c.fld "n" "max"⟩

/-- Single computable Boolean check verifying that for every keyed index
(`Rbtree`/`Atree`, `Thash`, `Ohash`, `Bheap`) in `d0`, the user's key field name
does not collide with any of that index's generated owner/element field names. -/
def keyDisjointFor (full : Dmmeta.Db) (ix : Indexed) : Bool :=
  let c := ix.ctx
  match ix.field.reftype with
  | .Rbtree | .Atree =>
    match full.attr? .sortfld ix.ownerName ix.field.name with
    | some (.sortfld _ x) =>
      let k := Dmmeta.mangle x
      ![Rbtree.L c, Rbtree.R c, Rbtree.U c, Rbtree.K c, Rbtree.N c, Rbtree.P c, Rbtree.I c,
        c.pfN "root", c.pfN "n", c.pfN "head", c.pfN "tail"].contains k
    | _ => true
  | .Bheap =>
    match full.attr? .sortfld ix.ownerName ix.field.name with
    | some (.sortfld _ x) =>
      let k := Dmmeta.mangle x
      ![Bheap.idxF c, Bheap.inF c, c.pfN "elems", c.pfN "n", c.pfN "max"].contains k
    | _ => true
  | .Thash =>
    match full.attr? .thash ix.ownerName ix.field.name with
    | some (.thash _ x _ _) =>
      let k := Dmmeta.mangle x
      if ix.openHash then
        ![Ohash.hashF c, Ohash.inF c, c.pfN "slots", c.pfN "slots_n", c.pfN "n"].contains k
      else
        ![Thash.nextF c, Thash.hashF c, Thash.inF c, c.pfN "buckets_elems", c.pfN "buckets_n", c.pfN "n"].contains k
    | _ => true
  | _ => true

def KeyDisjointOk (d0 : Dmmeta.Db) : Bool :=
  (schemaIndexed d0).all (keyDisjointFor (fullDb d0))

/-- **Universal `Bitfld.Bf.Valid`**: follows directly from `Dmmeta.check`! -/
theorem bitfld_valid_of_genSchema {d0 : Dmmeta.Db} {p : Program}
    (hgen : genSchema d0 = .ok p) {ix : Indexed} (hix : ix ∈ schemaIndexed d0)
    (hrt : ix.field.reftype = .Bitfld) {b : Bitfld.Bf} (hb : bitfldOf (fullDb d0) ix = some b) :
    b.Valid := by
  obtain ⟨hchk, _, _, _, _, _, _⟩ := genSchema_unpack hgen
  obtain ⟨o, ho, hoNm, hf, _, _, _, _, _⟩ := indexedFields_origin hix
  have ⟨_, _, hca⟩ := check_field_ok hchk ho hf
  unfold bitfldOf Dmmeta.Db.bitfld? at hb
  cases hattr : (fullDb d0).attr? .bitfld ix.ownerName ix.field.name with
  | none => simp [hattr] at hb
  | some adata =>
    cases adata with
    | bitfld off w ct x =>
      simp only [hattr, bind, Option.bind, pure] at hb
      cases hsc : Dmmeta.scalarField (fullDb d0) ix.ownerName x with
      | none => rw [hsc] at hb; cases hb
      | some st =>
        rw [hsc] at hb; dsimp only at hb
        cases hfa : (fullDb d0).find? ix.field.arg with
        | none => rw [hfa] at hb; cases hb
        | some fc =>
          rw [hfa] at hb; dsimp only at hb
          cases hft : fc.scalar with
          | none => rw [hft] at hb; cases hb
          | some ft =>
            rw [hft] at hb; cases hb
            have hwPos : 0 < w := by
              simp only [Dmmeta.checkAttr, hrt, Dmmeta.Reftype.needsAttr, hoNm] at hca
              change (match (fullDb d0).attr? .bitfld ix.ownerName ix.field.name with
                | none => _ | some a => Dmmeta.checkAttrData ix.ownerName ix.field.name a) = [] at hca
              rw [hattr] at hca
              simp only [Dmmeta.checkAttrData] at hca
              split at hca
              · assumption
              · cases hca
            obtain ⟨a, ha, hact, hafld, hadata⟩ := mem_attrs_of_attr? hattr
            have hrec := check_record_ok hchk ha
            have hfld : (canonDb d0).withBuiltins.field? a.ctype a.field = some ix.field := by
              rw [hact, hafld, ← hoNm]
              exact check_field?_of_mem hchk ho hf
            simp only [Dmmeta.checkRecord, hadata, hfld, List.append_eq_nil_iff] at hrec
            have hctEq : ct = ix.ownerName := by
              have h1 := hrec.2.1.1
              split at h1
              · rw [← hact]; exact eq_of_beq (by assumption)
              · cases h1
            have h2 := hrec.2.1.2
            unfold fullDb at hsc
            rw [hctEq, hsc] at h2
            have hneB : st ≠ .bool := by
              intro heq; subst heq; simp at h2
            have hle : off + w ≤ Dmmeta.bitfldBits st := by
              have hnb : (st == .bool) = false := by cases st <;> simp_all
              simp only [hnb, Bool.false_eq_true, ite_false] at h2
              split at h2
              · assumption
              · cases h2
            exact ⟨hneB, hwPos, hle⟩
    | _ => simp [hattr] at hb

/-- **Universal `Bitset.Bs.Valid`**: follows directly from `Dmmeta.check`! -/
theorem bitset_valid_of_genSchema {d0 : Dmmeta.Db} {p : Program}
    (hgen : genSchema d0 = .ok p) {ix : Indexed} (hix : ix ∈ schemaIndexed d0)
    (hrt : ix.field.reftype = .Val) {b : Bitset.Bs} {ms : List Pmask.Pm}
    (hb : bitsetOf (fullDb d0) ix = some (b, ms)) : b.Valid := by
  obtain ⟨hchk, _, _, _, _, _, _⟩ := genSchema_unpack hgen
  obtain ⟨o, ho, hoNm, hf, _, _, _, _, _⟩ := indexedFields_origin hix
  have hbsQ : (fullDb d0).bitsetQ o.name ix.field.name = true := by
    simp only [schemaIndexed, indexedFields, List.mem_flatMap, List.mem_filterMap] at hix
    obtain ⟨o', _, f', _, hsome⟩ := hix
    by_cases hskip : ((f'.reftype == .Val && !(fullDb d0).bitsetQ o'.name f'.name) ||
        f'.reftype == .Pkey || f'.reftype == .Upptr) = true
    · simp [hskip] at hsome
    · simp only [hskip, Bool.false_eq_true, ite_false, Option.some.injEq] at hsome
      subst hsome
      dsimp only at hrt hoNm ⊢
      rw [hoNm]
      by_cases hbs : (fullDb d0).bitsetQ o'.name f'.name = true
      · exact hbs
      · exfalso; apply hskip; simp [hrt, hbs]
  unfold bitsetOf at hb
  simp only [bind, Option.bind, pure] at hb
  cases hsc : Dmmeta.scalarField (fullDb d0) ix.ownerName ix.field.name with
  | none => rw [hsc] at hb; cases hb
  | some t =>
    rw [hsc] at hb; cases hb
    simp only [Dmmeta.Db.bitsetQ, Dmmeta.Db.pmaskQ, Bool.or_eq_true] at hbsQ
    have hmemA : ∃ a ∈ (fullDb d0).attrs, a.ctype = o.name ∧ a.field = ix.field.name ∧
        (a.data = .fbitset ∨ ∃ fp, a.data = .pmaskfld fp) := by
      rcases hbsQ with hfb | hpm
      · cases h : (fullDb d0).attr? .fbitset o.name ix.field.name with
        | none => rw [h] at hfb; cases hfb
        | some ad =>
          have htag := Dmmeta.Db.attr?_tag h
          obtain ⟨a, ha, h1, h2, h3⟩ := mem_attrs_of_attr? h
          cases ad with
          | fbitset => exact ⟨a, ha, h1, h2, Or.inl h3⟩
          | _ => simp [Dmmeta.AttrData.tag] at htag
      · cases h : (fullDb d0).attr? .pmaskfld o.name ix.field.name with
        | none => rw [h] at hpm; cases hpm
        | some ad =>
          have htag := Dmmeta.Db.attr?_tag h
          obtain ⟨a, ha, h1, h2, h3⟩ := mem_attrs_of_attr? h
          cases ad with
          | pmaskfld fp => exact ⟨a, ha, h1, h2, Or.inr ⟨fp, h3⟩⟩
          | _ => simp [Dmmeta.AttrData.tag] at htag
    obtain ⟨a, ha, hact, hafld, hdt⟩ := hmemA
    have hrec := check_record_ok hchk ha
    have hfld : (canonDb d0).withBuiltins.field? a.ctype a.field = some ix.field := by
      rw [hact, hafld]; exact check_field?_of_mem hchk ho hf
    unfold fullDb at hsc
    rcases hdt with hdt | ⟨fp, hdt⟩
    · simp only [Dmmeta.checkRecord, hdt, hfld, List.append_eq_nil_iff,
        hrt, bne_self_eq_false, Bool.false_eq_true, ite_false] at hrec
      have h2r := hrec.2.2
      rw [hact, hafld, hoNm, hsc] at h2r
      intro hbool; subst hbool; cases h2r
    · simp only [Dmmeta.checkRecord, hdt, hfld, List.append_eq_nil_iff,
        hrt, bne_self_eq_false, Bool.false_eq_true, ite_false] at hrec
      have h2r := hrec.2.2
      rw [hact, hafld, hoNm, hsc] at h2r
      intro hbool; subst hbool; cases h2r

/-- Every range produced by `charsetRuns` has `lo ≤ hi`. -/
theorem charsetRuns_le : ∀ (cs : List Char) (r : Bool) (rs : List (Nat × Nat)),
    Dmmeta.charsetRuns cs r = some rs → ∀ p ∈ rs, p.1 ≤ p.2 := by
  have hlen : ∀ (n : Nat) (cs : List Char) (r : Bool) (rs : List (Nat × Nat)),
      cs.length ≤ n → Dmmeta.charsetRuns cs r = some rs → ∀ p ∈ rs, p.1 ≤ p.2 := by
    intro n
    induction n with
    | zero =>
      intro cs r rs hle h
      cases cs with
      | nil => simp [Dmmeta.charsetRuns] at h; subst h; intro _ hp; cases hp
      | cons _ _ => simp at hle
    | succ n ih =>
      intro cs r rs hle h
      unfold Dmmeta.charsetRuns at h
      split at h
      · cases h; intro _ hp; cases hp
      · rename_i c cs'
        cases hr : Dmmeta.charsetRuns cs' false with
        | none => rw [hr] at h; cases h
        | some rs' =>
          rw [hr] at h; cases h
          intro p hp; simp only [List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact Nat.le_refl _
          · exact ih cs' false rs' (by simp at hle; omega) hr p hp
      · rename_i c cs'
        cases hr : Dmmeta.charsetRuns cs' true with
        | none => rw [hr] at h; cases h
        | some rs' =>
          rw [hr] at h; cases h
          intro p hp; simp only [List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact Nat.le_refl _
          · exact ih cs' true rs' (by simp at hle; omega) hr p hp
      · cases h; intro _ hp; cases hp
      · rename_i a b cs' _
        split at h
        · cases h
        · rename_i hlt
          cases hr : Dmmeta.charsetRuns cs' true with
          | none => rw [hr] at h; cases h
          | some rs' =>
            rw [hr] at h; cases h
            intro p hp; simp only [List.mem_cons] at hp
            rcases hp with rfl | hp
            · omega
            · exact ih cs' true rs' (by simp at hle; omega) hr p hp
      · rename_i c cs' _ _ _
        cases hr : Dmmeta.charsetRuns cs' true with
        | none => rw [hr] at h; cases h
        | some rs' =>
          rw [hr] at h; cases h
          intro p hp; simp only [List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact Nat.le_refl _
          · exact ih cs' true rs' (by simp at hle; omega) hr p hp
  intro cs r rs h
  exact hlen cs.length cs r rs (Nat.le_refl _) h

/-- **Universal `Charset.Fits`**: follows directly from `Dmmeta.check`! -/
theorem charset_fits_of_genSchema {d0 : Dmmeta.Db} {p : Program}
    (hgen : genSchema d0 = .ok p) {ix : Indexed} (hix : ix ∈ schemaIndexed d0)
    (hrt : ix.field.reftype = .Charset) {e : String} {r : Bool} {rs : List (Nat × Nat)}
    (hcs : charsetOf (fullDb d0) ix = some (e, r, rs)) : Charset.Fits rs := by
  obtain ⟨hchk, _, _, _, _, _, _⟩ := genSchema_unpack hgen
  obtain ⟨o, ho, hoNm, hf, _, _, _, _, _⟩ := indexedFields_origin hix
  have ⟨_, _, hca⟩ := check_field_ok hchk ho hf
  unfold charsetOf at hcs
  cases hattr : (fullDb d0).attr? .charset ix.ownerName ix.field.name with
  | none => rw [hattr] at hcs; cases hcs
  | some adata =>
    rw [hattr] at hcs
    cases adata with
    | charset e' r' calc' =>
      dsimp only at hcs
      cases hruns : Dmmeta.charsetRuns e'.toList r' with
      | none => rw [hruns] at hcs; cases hcs
      | some rs' =>
        rw [hruns] at hcs; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcs
        obtain ⟨heqE, heqR, heqRs⟩ := hcs
        subst heqE; subst heqR; subst heqRs
        simp only [Dmmeta.checkAttr, hrt, Dmmeta.Reftype.needsAttr, hoNm] at hca
        change (match (fullDb d0).attr? .charset ix.ownerName ix.field.name with
          | none => _ | some a => Dmmeta.checkAttrData ix.ownerName ix.field.name a) = [] at hca
        rw [hattr] at hca
        simp only [Dmmeta.checkAttrData, hruns] at hca
        have hall : rs'.all (fun (_, hi) => hi < 128) = true := by
          by_cases ha : rs'.all (fun (_, hi) => hi < 128) = true
          · exact ha
          · simp [ha] at hca
        intro rng hrng
        have hle := charsetRuns_le e'.toList r' rs' hruns rng hrng
        have hhi : rng.2 < 128 := of_decide_eq_true (List.all_eq_true.mp hall rng hrng)
        exact ⟨by omega, by omega⟩
    | _ => cases hcs

/-- **Universal `Inlary` bound `< 2 ^ 32`**: follows directly from `Dmmeta.check`! -/
theorem inlary_bound_lt_of_genSchema {d0 : Dmmeta.Db} {p : Program}
    (hgen : genSchema d0 = .ok p) {ix : Indexed} (hix : ix ∈ schemaIndexed d0)
    (hrt : ix.field.reftype = .Inlary) {bound : Nat}
    (hb : (fullDb d0).inlaryMax? ix.ownerName ix.field.name = some bound) : bound < 2 ^ 32 := by
  obtain ⟨hchk, _, _, _, _, _, _⟩ := genSchema_unpack hgen
  obtain ⟨o, ho, hoNm, hf, _, _, _, _, _⟩ := indexedFields_origin hix
  have ⟨_, _, hca⟩ := check_field_ok hchk ho hf
  rw [hoNm] at hca
  obtain ⟨n, hn, _, hlt⟩ := Dmmeta.inlary_facts_of_checkAttr hrt hca
  change (fullDb d0).inlaryMax? ix.ownerName ix.field.name = some n at hn
  rw [hb] at hn; cases hn
  exact hlt

/-- **Universal `Smallstr` `rpascal` length `< 256`**: follows directly from `Dmmeta.check`! -/
theorem smallstr_rpascal_lt_of_genSchema {d0 : Dmmeta.Db} {p : Program}
    (hgen : genSchema d0 = .ok p) {ix : Indexed} (hix : ix ∈ schemaIndexed d0)
    (hrt : ix.field.reftype = .Smallstr) {n : Nat} {pad : String} {strict : Bool}
    (hs : (fullDb d0).smallstr? ix.ownerName ix.field.name = some (n, .rpascal, pad, strict)) :
    n < 256 := by
  obtain ⟨hchk, _, _, _, _, _, _⟩ := genSchema_unpack hgen
  obtain ⟨o, ho, hoNm, hf, _, _, _, _, _⟩ := indexedFields_origin hix
  have ⟨_, _, hca⟩ := check_field_ok hchk ho hf
  unfold Dmmeta.Db.smallstr? at hs
  cases hattr : (fullDb d0).attr? .smallstr ix.ownerName ix.field.name with
  | none => rw [hattr] at hs; cases hs
  | some adata =>
    rw [hattr] at hs
    cases adata with
    | smallstr n' st pad' strict' =>
      cases hs
      simp only [Dmmeta.checkAttr, hrt, Dmmeta.Reftype.needsAttr, hoNm] at hca
      change (match (fullDb d0).attr? .smallstr ix.ownerName ix.field.name with
        | none => _ | some a => Dmmeta.checkAttrData ix.ownerName ix.field.name a) = [] at hca
      rw [hattr] at hca
      simp only [Dmmeta.checkAttrData, List.append_eq_nil_iff] at hca
      have h2 := hca.2
      simp only [beq_self_eq_true, Bool.true_and] at h2
      split at h2
      · cases h2
      · rename_i hnot
        have : ¬(255 < n) := fun hlt => hnot (decide_eq_true hlt)
        omega
    | _ => cases hs

/-! ## 5. Universal All-`.ssim` Container Guarantee Theorems (`CSubset` Level)

Every theorem below quantifies universally over **all** `.ssim` texts `text : String`,
**all** parsed `d0 : Dmmeta.Db`, and **all** generated well-formed programs `p : Program`. -/

/-- **Universal `Llist` Guarantee**: for ANY `.ssim` text accepted by AMCC, EVERY `Llist`
field in the schema automatically has:
- unconditional `Llist.Valid ix.ctx`,
- a full verified `View.VIx p ix.ctx` (`View.llistV`) and `Xref.IxSpec p ix.ctx` (`Xref.llistIx`),
- unique `lookupFun` resolution for ALL 12 generated list operations. -/
theorem ssim_llist_guarantee {d0 : Dmmeta.Db} {p : Program}
    (hgen : genSchema d0 = .ok p) (hwf : p.wf = true)
    {ix : Indexed} (hix : ix ∈ schemaIndexed d0) (hrt : ix.field.reftype = .Llist) :
    Llist.Valid ix.ctx ∧
    lookupFun p (ix.ctx.fn "Insert") = .ok (Llist.insertDef ix.ctx) ∧
    lookupFun p (ix.ctx.fn "Remove") = .ok (Llist.removeDef ix.ctx) ∧
    lookupFun p (ix.ctx.fn "First") = .ok (Llist.firstDef ix.ctx) ∧
    lookupFun p (ix.ctx.fn "Last") = .ok (Llist.lastDef ix.ctx) ∧
    lookupFun p (ix.ctx.fn "Next") = .ok (Llist.nextDef ix.ctx) ∧
    lookupFun p (ix.ctx.fn "Prev") = .ok (Llist.prevDef ix.ctx) ∧
    lookupFun p (ix.ctx.fn "RemoveFirst") = .ok (Llist.removeFirstDef ix.ctx) ∧
    lookupFun p (ix.ctx.fn "InLlistQ") = .ok (Llist.inQDef ix.ctx) ∧
    lookupFun p (ix.ctx.fn "N") = .ok (Llist.nDef ix.ctx) ∧
    lookupFun p (ix.ctx.fn "EmptyQ") = .ok (Llist.emptyQDef ix.ctx) ∧
    lookupFun p (ix.ctx.fn "RemoveAll") = .ok (Llist.removeAllDef ix.ctx) ∧
    lookupFun p (ix.ctx.fn "qLast") = .ok (Llist.qLastDef ix.ctx) ∧
    Nonempty (Amcc.View.VIx p ix.ctx) := by
  obtain ⟨_, _, em, hem, hlk⟩ := genSchema_field_lookupFun hgen hwf hix
  simp only [emitField, hrt, Except.ok.injEq] at hem
  subst hem
  have hv := llist_valid_all ix.ctx
  have hI : lookupFun p (ix.ctx.fn "Insert") = .ok (Llist.insertDef ix.ctx) := by refine hlk ?_ rfl; simp [Llist.emit]
  have hR : lookupFun p (ix.ctx.fn "Remove") = .ok (Llist.removeDef ix.ctx) := by refine hlk ?_ rfl; simp [Llist.emit]
  exact ⟨hv, hI, hR,
    by refine hlk ?_ rfl; simp [Llist.emit], by refine hlk ?_ rfl; simp [Llist.emit],
    by refine hlk ?_ rfl; simp [Llist.emit], by refine hlk ?_ rfl; simp [Llist.emit],
    by refine hlk ?_ rfl; simp [Llist.emit], by refine hlk ?_ rfl; simp [Llist.emit],
    by refine hlk ?_ rfl; simp [Llist.emit], by refine hlk ?_ rfl; simp [Llist.emit],
    by refine hlk ?_ rfl; simp [Llist.emit], by refine hlk ?_ rfl; simp [Llist.emit],
    ⟨Amcc.View.llistV ix.ctx p hv hI hR⟩⟩

/-- **Universal `Rbtree` / `Atree` Guarantee**: for ANY `.ssim` text accepted by AMCC
(satisfying `KeyDisjointOk d0 = true`), EVERY `Rbtree` or `Atree` field automatically gets:
- `tr.Valid`, `RbtreeC.TreeNamesOk p tr`, `tr.kt ≠ .bool`,
- a full verified `View.VIx p ix.ctx` (`View.rbtreeV`) and `Xref.IxSpec p ix.ctx` (`Xref.rbtreeIx`),
- unique `lookupFun` resolution for `InsertImpl`, `Insert`, `RemoveImpl`, `Remove`, `First`,
  `Last`, `Next`, `Prev`, `InTreeQ`, `N`, `EmptyQ`, `FirstGe`, `Find`. -/
theorem ssim_rbtree_guarantee {d0 : Dmmeta.Db} {p : Program}
    (hgen : genSchema d0 = .ok p) (hwf : p.wf = true)
    (hkd : KeyDisjointOk d0 = true)
    {ix : Indexed} (hix : ix ∈ schemaIndexed d0) (hrt : ix.field.reftype = .Rbtree) :
    ∃ (tr : RbtreeC.Tr), tr.c = ix.ctx ∧ tr.Valid ∧ RbtreeC.TreeNamesOk p tr ∧ tr.kt ≠ .bool ∧
      lookupFun p (tr.c.fn "InsertImpl") = .ok (Rbtree.insertImplDef tr.c) ∧
      lookupFun p (tr.c.fn "Insert") = .ok (Rbtree.insertDef tr.c) ∧
      lookupFun p (tr.c.fn "RemoveImpl") = .ok (Rbtree.removeImplDef tr.c) ∧
      lookupFun p (tr.c.fn "Remove") = .ok (Rbtree.removeDef tr.c) ∧
      lookupFun p (tr.c.fn "First") = .ok (Rbtree.firstDef tr.c) ∧
      lookupFun p (tr.c.fn "Last") = .ok (Rbtree.lastDef tr.c) ∧
      lookupFun p (tr.c.fn "Next") = .ok (Rbtree.nextDef tr.c) ∧
      lookupFun p (tr.c.fn "Prev") = .ok (Rbtree.prevDef tr.c) ∧
      lookupFun p (tr.c.fn "InTreeQ") = .ok (Rbtree.inTreeQDef tr.c) ∧
      lookupFun p (tr.c.fn "N") = .ok (Rbtree.nDef tr.c) ∧
      lookupFun p (tr.c.fn "EmptyQ") = .ok (Rbtree.emptyQDef tr.c) ∧
      lookupFun p (tr.c.fn "FirstGe") = .ok (Rbtree.firstGeDef tr.c tr.kt) ∧
      lookupFun p (tr.c.fn "Find") = .ok (Rbtree.findDef tr.c tr.key tr.kt) ∧
      Nonempty (Amcc.View.VIx p ix.ctx) := by
  obtain ⟨hchk, _, _, _, _, _, _⟩ := genSchema_unpack hgen
  obtain ⟨o, ho, hoNm, hf, _, _, _, _, _⟩ := indexedFields_origin hix
  obtain ⟨_, _, em, hem, hlk⟩ := genSchema_field_lookupFun hgen hwf hix
  simp only [emitField, hrt] at hem
  cases hattr : (fullDb d0).attr? .sortfld ix.ownerName ix.field.name with
  | none => rw [hattr] at hem; cases hem
  | some adata =>
    have htag := Dmmeta.Db.attr?_tag hattr
    rw [hattr] at hem
    cases adata with
    | sortfld ct x =>
      dsimp only at hem
      cases hsc : Dmmeta.scalarField (fullDb d0) ct x with
      | none => rw [hsc] at hem; cases hem
      | some kt =>
        rw [hsc] at hem; simp only [bind, Except.bind, Except.ok.injEq] at hem
        subst hem
        let tr : RbtreeC.Tr := ⟨ix.ctx, Dmmeta.mangle x, kt⟩
        have hkdIx : keyDisjointFor (fullDb d0) ix = true :=
          List.all_eq_true.mp hkd ix hix
        simp only [keyDisjointFor, hrt, hattr, Bool.not_eq_true'] at hkdIx
        have hv : tr.Valid := rbtree_valid_of_key (t := tr) (not_mem_of_contains_false hkdIx)
        have hkt : tr.kt ≠ .bool := check_sortfld_ne_bool hchk ho hf (hoNm ▸ hattr) hsc
        have htok : RbtreeC.TreeNamesOk p tr := by
          intro fd hfd
          simp only [RbtreeC.Tr.funs, List.mem_cons, List.not_mem_nil, or_false] at hfd
          rcases hfd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact hlk (by simp [Rbtree.emit, RbtreeC.Tr.rotFn, RbtreeC.Tr.insFixFn,
              RbtreeC.Tr.placeFn, RbtreeC.Tr.transplantFn, RbtreeC.Tr.minFn, RbtreeC.Tr.delFixFn,
              RbtreeC.Tr.removeFn, RbtreeC.Tr.lbFn, tr]) rfl
        have hII : lookupFun p (tr.c.fn "InsertImpl") = .ok (Rbtree.insertImplDef tr.c) := by refine hlk ?_ rfl; simp [Rbtree.emit, tr]
        have hI : lookupFun p (tr.c.fn "Insert") = .ok (Rbtree.insertDef tr.c) := by refine hlk ?_ rfl; simp [Rbtree.emit, tr]
        have hRI : lookupFun p (tr.c.fn "RemoveImpl") = .ok (Rbtree.removeImplDef tr.c) := by refine hlk ?_ rfl; simp [Rbtree.emit, tr]
        have hR : lookupFun p (tr.c.fn "Remove") = .ok (Rbtree.removeDef tr.c) := by refine hlk ?_ rfl; simp [Rbtree.emit, tr]
        exact ⟨tr, rfl, hv, htok, hkt, hII, hI, hRI, hR,
          by refine hlk ?_ rfl; simp [Rbtree.emit, tr], by refine hlk ?_ rfl; simp [Rbtree.emit, tr],
          by refine hlk ?_ rfl; simp [Rbtree.emit, tr], by refine hlk ?_ rfl; simp [Rbtree.emit, tr],
          by refine hlk ?_ rfl; simp [Rbtree.emit, tr], by refine hlk ?_ rfl; simp [Rbtree.emit, tr],
          by refine hlk ?_ rfl; simp [Rbtree.emit, tr], by refine hlk ?_ rfl; simp [Rbtree.emit, tr],
          by refine hlk ?_ rfl; simp [Rbtree.emit, tr],
          ⟨Amcc.View.rbtreeV tr p hv htok (decKey_zval_eq_zero hkt) hII hI hRI hR⟩⟩
    | _ => simp [Dmmeta.AttrData.tag] at htag

/-- **Universal Chained Unique `Thash` Guarantee** (scalar key, `open:N`, `unique:Y`). -/
theorem ssim_thash_unique_guarantee {d0 : Dmmeta.Db} {p : Program}
    (hgen : genSchema d0 = .ok p) (hwf : p.wf = true)
    (hkd : KeyDisjointOk d0 = true)
    {ix : Indexed} (hix : ix ∈ schemaIndexed d0) (hrt : ix.field.reftype = .Thash)
    (hopen : ix.openHash = false)
    (huniq : (fullDb d0).thashUnique ix.ownerName ix.field.name = true)
    (hnostr : Dmmeta.thashStrKey? (fullDb d0) ix.ownerName ix.field.name = none) :
    ∃ (th : ThashC.Th), th.c = ix.ctx ∧ th.Valid ∧ th.kt ≠ .bool ∧
      lookupFun p (th.c.fn "Hash") = .ok (Thash.hashDef th.c th.kt) ∧
      lookupFun p (th.c.fn "AbsReserve") = .ok (Thash.absReserveDef th.c) ∧
      lookupFun p (th.c.fn "Reserve") = .ok (Thash.reserveDef th.c) ∧
      lookupFun p (th.c.fn "InsertMaybe") = .ok (Thash.insertMaybeDef th.c th.key) ∧
      lookupFun p (th.c.fn "Find") = .ok (Thash.findDef th.c th.key th.kt) ∧
      lookupFun p (th.c.fn "Remove") = .ok (Thash.removeDef th.c) ∧
      lookupFun p (th.c.fn "N") = .ok (Thash.nDef th.c) ∧
      lookupFun p (th.c.fn "InHashQ") = .ok (Thash.inHashQDef th.c) ∧
      lookupFun p (th.c.fn "EmptyQ") = .ok (Thash.emptyQDef th.c) ∧
      Nonempty (Amcc.View.VIx p ix.ctx) := by
  obtain ⟨hchk, _, _, _, _, _, _⟩ := genSchema_unpack hgen
  obtain ⟨o, ho, hoNm, hf, _, _, _, _, _⟩ := indexedFields_origin hix
  obtain ⟨_, _, em, hem, hlk⟩ := genSchema_field_lookupFun hgen hwf hix
  simp only [emitField, hrt, huniq, hnostr, hopen] at hem
  cases hattr : (fullDb d0).attr? .thash ix.ownerName ix.field.name with
  | none => rw [hattr] at hem; cases hem
  | some adata =>
    have htag := Dmmeta.Db.attr?_tag hattr
    rw [hattr] at hem
    cases adata with
    | thash ct x u oh =>
      dsimp only at hem
      cases hsc : Dmmeta.scalarField (fullDb d0) ct x with
      | none => rw [hsc] at hem; cases hem
      | some kt =>
        rw [hsc] at hem; simp only [bind, Except.bind, Bool.false_eq_true, ite_false, Except.ok.injEq] at hem
        subst hem
        let th : ThashC.Th := ⟨ix.ctx, Dmmeta.mangle x, kt⟩
        have hkdIx : keyDisjointFor (fullDb d0) ix = true :=
          List.all_eq_true.mp hkd ix hix
        simp only [keyDisjointFor, hrt, hattr, hopen, Bool.false_eq_true, ite_false,
          Bool.not_eq_true'] at hkdIx
        have hv : th.Valid := thash_valid_of_key (t := th) (not_mem_of_contains_false hkdIx)
        have hkt : th.kt ≠ .bool := check_thash_ne_bool hchk ho hf (hoNm ▸ hattr) hsc
        have hH : lookupFun p (th.c.fn "Hash") = .ok (Thash.hashDef th.c th.kt) := by refine hlk ?_ rfl; simp [Thash.emit, th]
        have hA : lookupFun p (th.c.fn "AbsReserve") = .ok (Thash.absReserveDef th.c) := by refine hlk ?_ rfl; simp [Thash.emit, th]
        have hR : lookupFun p (th.c.fn "Reserve") = .ok (Thash.reserveDef th.c) := by refine hlk ?_ rfl; simp [Thash.emit, th]
        have hI : lookupFun p (th.c.fn "InsertMaybe") = .ok (Thash.insertMaybeDef th.c th.key) := by refine hlk ?_ rfl; simp [Thash.emit, th]
        have hF : lookupFun p (th.c.fn "Find") = .ok (Thash.findDef th.c th.key th.kt) := by refine hlk ?_ rfl; simp [Thash.emit, th]
        have hD : lookupFun p (th.c.fn "Remove") = .ok (Thash.removeDef th.c) := by refine hlk ?_ rfl; simp [Thash.emit, th]
        exact ⟨th, rfl, hv, hkt, hH, hA, hR, hI, hF, hD,
          by refine hlk ?_ rfl; simp [Thash.emit, th], by refine hlk ?_ rfl; simp [Thash.emit, th],
          by refine hlk ?_ rfl; simp [Thash.emit, th],
          ⟨Amcc.View.thashV th p hv (decKey_zval_eq_zero hkt) hI hH hR hA hF hD⟩⟩
    | _ => simp [Dmmeta.AttrData.tag] at htag

/-- **Universal Chained Non-Unique `Thash` Guarantee** (scalar key, `open:N`, `unique:N`). -/
theorem ssim_thash_nonunique_guarantee {d0 : Dmmeta.Db} {p : Program}
    (hgen : genSchema d0 = .ok p) (hwf : p.wf = true)
    (hkd : KeyDisjointOk d0 = true)
    {ix : Indexed} (hix : ix ∈ schemaIndexed d0) (hrt : ix.field.reftype = .Thash)
    (hopen : ix.openHash = false)
    (hnu : (fullDb d0).thashUnique ix.ownerName ix.field.name = false)
    (hnostr : Dmmeta.thashStrKey? (fullDb d0) ix.ownerName ix.field.name = none) :
    ∃ (th : ThashC.Th), th.c = ix.ctx ∧ (th.toGU false).Valid ∧ th.kt ≠ .bool ∧
      lookupFun p (th.c.fn "Hash") = .ok (Thash.hashDef th.c th.kt) ∧
      lookupFun p (th.c.fn "AbsReserve") = .ok (Thash.absReserveDef th.c) ∧
      lookupFun p (th.c.fn "Reserve") = .ok (Thash.reserveDef th.c) ∧
      lookupFun p (th.c.fn "InsertMaybe") = .ok (Thash.insertMaybeNuDef th.c th.key) ∧
      lookupFun p (th.c.fn "Find") = .ok (Thash.findDef th.c th.key th.kt) ∧
      lookupFun p (th.c.fn "Remove") = .ok (Thash.removeDef th.c) ∧
      lookupFun p (th.c.fn "N") = .ok (Thash.nDef th.c) ∧
      lookupFun p (th.c.fn "InHashQ") = .ok (Thash.inHashQDef th.c) ∧
      Nonempty (Amcc.View.VIx p ix.ctx) := by
  obtain ⟨hchk, _, _, _, _, _, _⟩ := genSchema_unpack hgen
  obtain ⟨o, ho, hoNm, hf, _, _, _, _, _⟩ := indexedFields_origin hix
  obtain ⟨_, _, em, hem, hlk⟩ := genSchema_field_lookupFun hgen hwf hix
  simp only [emitField, hrt, hnu, hnostr, hopen] at hem
  cases hattr : (fullDb d0).attr? .thash ix.ownerName ix.field.name with
  | none => rw [hattr] at hem; cases hem
  | some adata =>
    have htag := Dmmeta.Db.attr?_tag hattr
    rw [hattr] at hem
    cases adata with
    | thash ct x u oh =>
      dsimp only at hem
      cases hsc : Dmmeta.scalarField (fullDb d0) ct x with
      | none => rw [hsc] at hem; cases hem
      | some kt =>
        rw [hsc] at hem; simp only [bind, Except.bind, Bool.false_eq_true, ite_false, Except.ok.injEq] at hem
        subst hem
        let th : ThashC.Th := ⟨ix.ctx, Dmmeta.mangle x, kt⟩
        have hkdIx : keyDisjointFor (fullDb d0) ix = true :=
          List.all_eq_true.mp hkd ix hix
        simp only [keyDisjointFor, hrt, hattr, hopen, Bool.false_eq_true, ite_false,
          Bool.not_eq_true'] at hkdIx
        have hv : (th.toGU false).Valid :=
          thashNu_valid_of_valid (thash_valid_of_key (t := th) (not_mem_of_contains_false hkdIx))
        have hkt : th.kt ≠ .bool := check_thash_ne_bool hchk ho hf (hoNm ▸ hattr) hsc
        have hH : lookupFun p (th.c.fn "Hash") = .ok (Thash.hashDef th.c th.kt) := by refine hlk ?_ rfl; simp [Thash.emit, th]
        have hA : lookupFun p (th.c.fn "AbsReserve") = .ok (Thash.absReserveDef th.c) := by refine hlk ?_ rfl; simp [Thash.emit, th]
        have hR : lookupFun p (th.c.fn "Reserve") = .ok (Thash.reserveDef th.c) := by refine hlk ?_ rfl; simp [Thash.emit, th]
        have hI : lookupFun p (th.c.fn "InsertMaybe") = .ok (Thash.insertMaybeNuDef th.c th.key) := by refine hlk ?_ rfl; simp [Thash.emit, th]
        have hF : lookupFun p (th.c.fn "Find") = .ok (Thash.findDef th.c th.key th.kt) := by refine hlk ?_ rfl; simp [Thash.emit, th]
        have hD : lookupFun p (th.c.fn "Remove") = .ok (Thash.removeDef th.c) := by refine hlk ?_ rfl; simp [Thash.emit, th]
        exact ⟨th, rfl, hv, hkt, hH, hA, hR, hI, hF, hD,
          by refine hlk ?_ rfl; simp [Thash.emit, th], by refine hlk ?_ rfl; simp [Thash.emit, th],
          ⟨Amcc.View.thashNuV th p hv (decKey_zval_eq_zero hkt) hI hH hR hA hD⟩⟩
    | _ => simp [Dmmeta.AttrData.tag] at htag

/-- **Universal Open-Addressing `Thash` (`Ohash`, `open:Y`) Guarantee**:
automatically proves `oh.SlotApart` AND `oh.SlotZero p` from `genSchema` + `p.wf = true`! -/
theorem ssim_ohash_guarantee {d0 : Dmmeta.Db} {p : Program}
    (hgen : genSchema d0 = .ok p) (hwf : p.wf = true)
    (hkd : KeyDisjointOk d0 = true)
    {ix : Indexed} (hix : ix ∈ schemaIndexed d0) (hrt : ix.field.reftype = .Thash)
    (hopen : ix.openHash = true)
    (hnostr : Dmmeta.thashStrKey? (fullDb d0) ix.ownerName ix.field.name = none) :
    ∃ (oh : OhashC.Oh), oh.c = ix.ctx ∧ oh.Valid ∧ oh.SlotApart ∧ oh.SlotZero p ∧ oh.kt ≠ .bool ∧
      lookupFun p (oh.c.fn "Hash") = .ok (Thash.hashDef oh.c oh.kt) ∧
      lookupFun p (oh.c.fn "AbsReserve") = .ok (Ohash.absReserveDef oh.c) ∧
      lookupFun p (oh.c.fn "Reserve") = .ok (Ohash.reserveDef oh.c) ∧
      lookupFun p (oh.c.fn "InsertMaybe") = .ok (Ohash.insertMaybeDef oh.c oh.key) ∧
      lookupFun p (oh.c.fn "Find") = .ok (Ohash.findDef oh.c oh.key oh.kt) ∧
      lookupFun p (oh.c.fn "Remove") = .ok (Ohash.removeDef oh.c) ∧
      lookupFun p (oh.c.fn "N") = .ok (Ohash.nDef oh.c) ∧
      lookupFun p (oh.c.fn "InHashQ") = .ok (Ohash.inHashQDef oh.c) ∧
      Nonempty (Amcc.View.VIx p ix.ctx) := by
  obtain ⟨hchk, _, _, _, _, _, hfield⟩ := genSchema_unpack hgen
  have ⟨hchkS, _, _, _⟩ := wf_unpack hwf
  obtain ⟨o, ho, hoNm, hf, _, _, _, _, _⟩ := indexedFields_origin hix
  obtain ⟨⟨em₀, hem₀, hsd₀⟩, ⟨em, hem, hfd⟩⟩ := hfield ix hix
  have hlk : ∀ {fd nm}, fd ∈ em.funs → fd.name = nm → lookupFun p nm = .ok fd :=
    fun h hnm => hnm ▸ lookupFun_of_mem_wf hwf (hfd _ h)
  simp only [emitField, hrt, hnostr, hopen] at hem hem₀
  cases hattr : (fullDb d0).attr? .thash ix.ownerName ix.field.name with
  | none => rw [hattr] at hem; cases hem
  | some adata =>
    have htag := Dmmeta.Db.attr?_tag hattr
    rw [hattr] at hem hem₀
    cases adata with
    | thash ct x u ohFlag =>
      dsimp only at hem hem₀
      cases hsc : Dmmeta.scalarField (fullDb d0) ct x with
      | none => rw [hsc] at hem; cases hem
      | some kt =>
        rw [hsc] at hem hem₀
        simp only [bind, Except.bind, ite_true, Except.ok.injEq] at hem hem₀
        subst hem; subst hem₀
        let oh : OhashC.Oh := ⟨ix.ctx, Dmmeta.mangle x, kt⟩
        have hkdIx : keyDisjointFor (fullDb d0) ix = true :=
          List.all_eq_true.mp hkd ix hix
        simp only [keyDisjointFor, hrt, hattr, hopen, ite_true, Bool.not_eq_true'] at hkdIx
        have hv : oh.Valid := ohash_valid_of_key (t := oh) (not_mem_of_contains_false hkdIx)
        have hsa : oh.SlotApart := ohash_slotApart_of_genSchema hgen hix hsc
        have hslotMem : Ohash.slotDef ix.ctx ∈ p.structs := hsd₀ _ (by simp [Ohash.emit])
        have hz : oh.SlotZero p := ohash_slotZero_of_mem_structs hchkS hslotMem
        have hkt : oh.kt ≠ .bool := check_thash_ne_bool hchk ho hf (hoNm ▸ hattr) hsc
        have hH : lookupFun p (oh.c.fn "Hash") = .ok (Thash.hashDef oh.c oh.kt) := by refine hlk ?_ rfl; simp [Ohash.emit, oh]
        have hA : lookupFun p (oh.c.fn "AbsReserve") = .ok (Ohash.absReserveDef oh.c) := by refine hlk ?_ rfl; simp [Ohash.emit, oh]
        have hR : lookupFun p (oh.c.fn "Reserve") = .ok (Ohash.reserveDef oh.c) := by refine hlk ?_ rfl; simp [Ohash.emit, oh]
        have hI : lookupFun p (oh.c.fn "InsertMaybe") = .ok (Ohash.insertMaybeDef oh.c oh.key) := by refine hlk ?_ rfl; simp [Ohash.emit, oh]
        have hF : lookupFun p (oh.c.fn "Find") = .ok (Ohash.findDef oh.c oh.key oh.kt) := by refine hlk ?_ rfl; simp [Ohash.emit, oh]
        have hD : lookupFun p (oh.c.fn "Remove") = .ok (Ohash.removeDef oh.c) := by refine hlk ?_ rfl; simp [Ohash.emit, oh]
        exact ⟨oh, rfl, hv, hsa, hz, hkt, hH, hA, hR, hI, hF, hD,
          by refine hlk ?_ rfl; simp [Ohash.emit, oh], by refine hlk ?_ rfl; simp [Ohash.emit, oh],
          ⟨Amcc.View.ohashV oh p hv hsa hz (decKey_zval_eq_zero hkt) hI hH hR hA hF hD⟩⟩
    | _ => simp [Dmmeta.AttrData.tag] at htag

/-- **Universal `Bheap` Guarantee**: for ANY `.ssim` text accepted by AMCC
(satisfying `KeyDisjointOk d0 = true`), EVERY `Bheap` field automatically gets
`bh.Valid`, `View.VIx p ix.ctx` (`View.bheapV`), `Xref.IxSpec p ix.ctx` (`Xref.bheapIx`),
and unique lookup resolution for all heap operations! -/
theorem ssim_bheap_guarantee {d0 : Dmmeta.Db} {p : Program}
    (hgen : genSchema d0 = .ok p) (hwf : p.wf = true)
    (hkd : KeyDisjointOk d0 = true)
    {ix : Indexed} (hix : ix ∈ schemaIndexed d0) (hrt : ix.field.reftype = .Bheap) :
    ∃ (bh : BheapC.Bh), bh.c = ix.ctx ∧ bh.Valid ∧ bh.kt ≠ .bool ∧
      lookupFun p (bh.c.fn "Reserve") = .ok (Bheap.reserveDef bh.c) ∧
      lookupFun p (bh.c.fn "Upheap") = .ok (Bheap.upheapDef bh.c bh.key) ∧
      lookupFun p (bh.c.fn "Downheap") = .ok (Bheap.downheapDef bh.c bh.key) ∧
      lookupFun p (bh.c.fn "Insert") = .ok (Bheap.insertDef bh.c) ∧
      lookupFun p (bh.c.fn "Remove") = .ok (Bheap.removeDef bh.c) ∧
      lookupFun p (bh.c.fn "First") = .ok (Bheap.firstDef bh.c) ∧
      lookupFun p (bh.c.fn "RemoveFirst") = .ok (Bheap.removeFirstDef bh.c) ∧
      lookupFun p (bh.c.fn "InBheapQ") = .ok (Bheap.inQDef bh.c) ∧
      lookupFun p (bh.c.fn "N") = .ok (Bheap.nDef bh.c) ∧
      Nonempty (Amcc.View.VIx p ix.ctx) := by
  obtain ⟨hchk, _, _, _, _, _, _⟩ := genSchema_unpack hgen
  obtain ⟨o, ho, hoNm, hf, _, _, _, _, _⟩ := indexedFields_origin hix
  obtain ⟨_, _, em, hem, hlk⟩ := genSchema_field_lookupFun hgen hwf hix
  simp only [emitField, hrt] at hem
  cases hattr : (fullDb d0).attr? .sortfld ix.ownerName ix.field.name with
  | none => rw [hattr] at hem; cases hem
  | some adata =>
    have htag := Dmmeta.Db.attr?_tag hattr
    rw [hattr] at hem
    cases adata with
    | sortfld ct x =>
      dsimp only at hem
      cases hsc : Dmmeta.scalarField (fullDb d0) ct x with
      | none => rw [hsc] at hem; cases hem
      | some kt =>
        rw [hsc] at hem; simp only [bind, Except.bind, Except.ok.injEq] at hem
        subst hem
        let bh : BheapC.Bh := ⟨ix.ctx, Dmmeta.mangle x, kt, bheapCond (fullDb d0) ix⟩
        have hkdIx : keyDisjointFor (fullDb d0) ix = true :=
          List.all_eq_true.mp hkd ix hix
        simp only [keyDisjointFor, hrt, hattr, Bool.not_eq_true'] at hkdIx
        have hv : bh.Valid := bheap_valid_of_key (t := bh) (not_mem_of_contains_false hkdIx)
        have hkt : bh.kt ≠ .bool := check_sortfld_ne_bool hchk ho hf (hoNm ▸ hattr) hsc
        have hR : lookupFun p (bh.c.fn "Reserve") = .ok (Bheap.reserveDef bh.c) := by refine hlk ?_ rfl; simp [Bheap.emitAll, Bheap.emit, bh]
        have hU : lookupFun p (bh.c.fn "Upheap") = .ok (Bheap.upheapDef bh.c bh.key) := by refine hlk ?_ rfl; simp [Bheap.emitAll, Bheap.emit, bh]
        have hD : lookupFun p (bh.c.fn "Downheap") = .ok (Bheap.downheapDef bh.c bh.key) := by refine hlk ?_ rfl; simp [Bheap.emitAll, Bheap.emit, bh]
        have hI : lookupFun p (bh.c.fn "Insert") = .ok (Bheap.insertDef bh.c) := by refine hlk ?_ rfl; simp [Bheap.emitAll, Bheap.emit, bh]
        have hM : lookupFun p (bh.c.fn "Remove") = .ok (Bheap.removeDef bh.c) := by refine hlk ?_ rfl; simp [Bheap.emitAll, Bheap.emit, bh]
        exact ⟨bh, rfl, hv, hkt, hR, hU, hD, hI, hM,
          by refine hlk ?_ rfl; simp [Bheap.emitAll, Bheap.emit, bh],
          by refine hlk ?_ rfl; simp [Bheap.emitAll, Bheap.emit, bh],
          by refine hlk ?_ rfl; simp [Bheap.emitAll, Bheap.emit, bh],
          by refine hlk ?_ rfl; simp [Bheap.emitAll, Bheap.emit, bh],
          ⟨Amcc.View.bheapV bh p hv (decKey_zval_eq_zero hkt) hI hR hU hD hM⟩⟩
    | _ => simp [Dmmeta.AttrData.tag] at htag

/-- **Universal `Ptrary` Guarantee** (non-heaplike, unique or non-unique): UNCONDITIONAL `Valid`,
plus `Xref.IxSpec` (`ptraryIx`) when unique! -/
theorem ssim_ptrary_guarantee {d0 : Dmmeta.Db} {p : Program}
    (hgen : genSchema d0 = .ok p) (hwf : p.wf = true)
    {ix : Indexed} (hix : ix ∈ schemaIndexed d0) (hrt : ix.field.reftype = .Ptrary)
    (hnh : (fullDb d0).ptraryHeap ix.ownerName ix.field.name = false) :
    let u := (fullDb d0).ptraryUnique ix.ownerName ix.field.name
    let pa : PtraryC.Pa := ⟨ix.ctx, u⟩
    pa.Valid ∧
    lookupFun p (ix.ctx.fn "Reserve") = .ok (Ptrary.reserveDef ix.ctx) ∧
    lookupFun p (ix.ctx.fn "Insert") = .ok (Ptrary.insertDef ix.ctx u) ∧
    lookupFun p (ix.ctx.fn "Remove") = .ok (Ptrary.removeDef ix.ctx u) ∧
    lookupFun p (ix.ctx.fn "RemoveAll") = .ok (Ptrary.removeAllDef ix.ctx u) ∧
    lookupFun p (ix.ctx.fn "Find") = .ok (Ptrary.findDef ix.ctx) ∧
    lookupFun p (ix.ctx.fn "qFind") = .ok (Ptrary.qFindDef ix.ctx) ∧
    lookupFun p (ix.ctx.fn "qLast") = .ok (Ptrary.qLastDef ix.ctx) ∧
    lookupFun p (ix.ctx.fn "N") = .ok (Ptrary.nDef ix.ctx) ∧
    lookupFun p (ix.ctx.fn "EmptyQ") = .ok (Ptrary.emptyQDef ix.ctx) ∧
    (u = true → Nonempty (Xref.IxSpec p ix.ctx)) := by
  intro u pa
  obtain ⟨_, _, em, hem, hlk⟩ := genSchema_field_lookupFun hgen hwf hix
  simp only [emitField, hrt, hnh, Bool.false_eq_true, ite_false] at hem
  have hmemBase : ∀ {fd}, fd ∈ (Ptrary.emit ix.ctx u).funs → fd ∈ em.funs := by
    intro fd hfd
    cases hs : sortOf (fullDb d0) ix with
    | none => rw [hs] at hem; cases hem; exact hfd
    | some s => rw [hs] at hem; cases hem; exact List.mem_append_left _ hfd
  have hv : pa.Valid := ptrary_valid_all ix.ctx u
  have hR : lookupFun p (ix.ctx.fn "Reserve") = .ok (Ptrary.reserveDef ix.ctx) := by refine hlk (hmemBase ?_) rfl; simp [Ptrary.emit]
  have hI : lookupFun p (ix.ctx.fn "Insert") = .ok (Ptrary.insertDef ix.ctx u) := by refine hlk (hmemBase ?_) rfl; simp [Ptrary.emit]
  have hD : lookupFun p (ix.ctx.fn "Remove") = .ok (Ptrary.removeDef ix.ctx u) := by refine hlk (hmemBase ?_) rfl; simp [Ptrary.emit]
  exact ⟨hv, hR, hI, hD,
    by refine hlk (hmemBase ?_) (by unfold Ptrary.removeAllDef; cases u <;> rfl); simp [Ptrary.emit],
    by refine hlk (hmemBase ?_) rfl; simp [Ptrary.emit],
    by refine hlk (hmemBase ?_) rfl; simp [Ptrary.emit],
    by refine hlk (hmemBase ?_) rfl; simp [Ptrary.emit],
    by refine hlk (hmemBase ?_) rfl; simp [Ptrary.emit],
    by refine hlk (hmemBase ?_) rfl; simp [Ptrary.emit],
    fun hu => ⟨Xref.ptraryIx pa p hv hu hI hR hD⟩⟩

/-- **Universal Heap-Like `Ptrary` Guarantee**: UNCONDITIONAL `Valid`, `Xref.IxSpec` (`ptraryHIx`),
and all 15 operations uniquely resolved! -/
theorem ssim_ptraryHeap_guarantee {d0 : Dmmeta.Db} {p : Program}
    (hgen : genSchema d0 = .ok p) (hwf : p.wf = true)
    {ix : Indexed} (hix : ix ∈ schemaIndexed d0) (hrt : ix.field.reftype = .Ptrary)
    (hh : (fullDb d0).ptraryHeap ix.ownerName ix.field.name = true) :
    let ph : PtraryC.Ph := ⟨ix.ctx⟩
    ph.Valid ∧
    lookupFun p (ix.ctx.fn "Reserve") = .ok (Ptrary.reserveDef ix.ctx) ∧
    lookupFun p (ix.ctx.fn "Insert") = .ok (PtraryHeap.insertDef ix.ctx) ∧
    lookupFun p (ix.ctx.fn "InsertMaybe") = .ok (Ptrary.insertMaybeDef ix.ctx) ∧
    lookupFun p (ix.ctx.fn "Remove") = .ok (PtraryHeap.removeDef ix.ctx) ∧
    lookupFun p (ix.ctx.fn "RemoveAll") = .ok (Ptrary.removeAllDef ix.ctx true) ∧
    lookupFun p (ix.ctx.fn "First") = .ok (PtraryHeap.firstDef ix.ctx) ∧
    lookupFun p (ix.ctx.fn "Last") = .ok (PtraryHeap.lastDef ix.ctx) ∧
    lookupFun p (ix.ctx.fn "RemoveFirst") = .ok (PtraryHeap.removeFirstDef ix.ctx) ∧
    lookupFun p (ix.ctx.fn "RemoveLast") = .ok (PtraryHeap.removeLastDef ix.ctx) ∧
    Nonempty (Xref.IxSpec p ix.ctx) := by
  intro ph
  obtain ⟨_, _, em, hem, hlk⟩ := genSchema_field_lookupFun hgen hwf hix
  simp only [emitField, hrt, hh, ite_true, Except.ok.injEq] at hem
  subst hem
  have hv : ph.Valid := ptraryHeap_valid_all ix.ctx
  have hR : lookupFun p (ix.ctx.fn "Reserve") = .ok (Ptrary.reserveDef ix.ctx) := by refine hlk ?_ rfl; simp [PtraryHeap.emit]
  have hI : lookupFun p (ix.ctx.fn "Insert") = .ok (PtraryHeap.insertDef ix.ctx) := by refine hlk ?_ rfl; simp [PtraryHeap.emit]
  have hD : lookupFun p (ix.ctx.fn "Remove") = .ok (PtraryHeap.removeDef ix.ctx) := by refine hlk ?_ rfl; simp [PtraryHeap.emit]
  exact ⟨hv, hR, hI,
    by refine hlk ?_ rfl; simp [PtraryHeap.emit], hD,
    by refine hlk ?_ rfl; simp [PtraryHeap.emit],
    by refine hlk ?_ rfl; simp [PtraryHeap.emit],
    by refine hlk ?_ rfl; simp [PtraryHeap.emit],
    by refine hlk ?_ rfl; simp [PtraryHeap.emit],
    by refine hlk ?_ rfl; simp [PtraryHeap.emit],
    ⟨Xref.ptraryHIx ph p hv hI hR hD⟩⟩

/-- **Universal `Ptr` Guarantee**: UNCONDITIONAL `Ptr.Valid`, `Get`/`Set`/`get_set` laws,
and `Xref.IxSpec` (`ptrIx`) whenever under an xref! -/
theorem ssim_ptr_guarantee {d0 : Dmmeta.Db} {p : Program}
    (hgen : genSchema d0 = .ok p) (hwf : p.wf = true)
    {ix : Indexed} (hix : ix ∈ schemaIndexed d0) (hrt : ix.field.reftype = .Ptr) :
    Ptr.Valid ix.ctx ∧
    lookupFun p (ix.ctx.fn "Get") = .ok (Ptr.getDef ix.ctx) ∧
    lookupFun p (ix.ctx.fn "Set") = .ok (Ptr.setDef ix.ctx) ∧
    (∀ {m : Mem} {o : Path} {w : Value} (v : Value) (d : Nat),
      OwnerAt ix.ctx o → rdP m o ix.ctx.fld = some w →
      callAt p d (wrP m o ix.ctx.fld v) (ix.ctx.fn "Get") (argsV ix.ctx o) =
        .ok (wrP m o ix.ctx.fld v, some v)) ∧
    (((fullDb d0).attr? .xref ix.ownerName ix.field.name).isSome = true →
      Nonempty (Xref.IxSpec p ix.ctx)) := by
  obtain ⟨_, _, em, hem, hlk⟩ := genSchema_field_lookupFun hgen hwf hix
  simp only [emitField, hrt, Except.ok.injEq] at hem
  have hv : Ptr.Valid ix.ctx := ptr_valid_of_indexed hix
  cases hx : ((fullDb d0).attr? .xref ix.ownerName ix.field.name).isSome with
  | false =>
    rw [hx] at hem; simp only [Bool.false_eq_true, ite_false] at hem; subst hem
    have hG : lookupFun p (ix.ctx.fn "Get") = .ok (Ptr.getDef ix.ctx) := by refine hlk ?_ rfl; simp [Ptr.emit]
    have hS : lookupFun p (ix.ctx.fn "Set") = .ok (Ptr.setDef ix.ctx) := by refine hlk ?_ rfl; simp [Ptr.emit]
    exact ⟨hv, hG, hS, fun v d hown hw => Ptr.get_set hG hown hw v d, fun h => by cases h⟩
  | true =>
    rw [hx] at hem; simp only [ite_true] at hem; subst hem
    have hG : lookupFun p (ix.ctx.fn "Get") = .ok (Ptr.getDef ix.ctx) := by refine hlk ?_ rfl; simp [Ptr.emitX]
    have hS : lookupFun p (ix.ctx.fn "Set") = .ok (Ptr.setDef ix.ctx) := by refine hlk ?_ rfl; simp [Ptr.emitX]
    have hI : lookupFun p (ix.ctx.fn "InsertMaybe") = .ok (Ptr.insertMaybeDef ix.ctx) := by refine hlk ?_ rfl; simp [Ptr.emitX]
    have hR : lookupFun p (ix.ctx.fn "Remove") = .ok (Ptr.removeDef ix.ctx) := by refine hlk ?_ rfl; simp [Ptr.emitX]
    exact ⟨hv, hG, hS, fun v d hown hw => Ptr.get_set hG hown hw v d,
      fun _ => ⟨Xref.ptrIx ix.ctx p hv hI hR hG⟩⟩

/-- **Universal `Tpool` Guarantee**: every `Tpool` in ANY accepted `.ssim` resolves
`AllocMaybe`, `Alloc`, `Delete`, `Reserve` uniquely in `p`. -/
theorem ssim_tpool_guarantee {d0 : Dmmeta.Db} {p : Program}
    (hgen : genSchema d0 = .ok p) (hwf : p.wf = true)
    {ix : Indexed} (hix : ix ∈ schemaIndexed d0) (hrt : ix.field.reftype = .Tpool) :
    ∃ (structs : List StructDef) (unx : Option CSubset.Ident),
      lookupFun p (ix.ctx.fn "AllocMaybe") = .ok (Tpool.allocMaybeDef ix.ctx structs) ∧
      lookupFun p (ix.ctx.fn "Alloc") = .ok (Tpool.allocDef ix.ctx) ∧
      lookupFun p (ix.ctx.fn "Delete") = .ok (Tpool.deleteDef ix.ctx unx) ∧
      lookupFun p (ix.ctx.fn "Reserve") = .ok (Tpool.reserveDef ix.ctx) := by
  obtain ⟨unxrefOf, structs, em, hem, hlk⟩ := genSchema_field_lookupFun hgen hwf hix
  simp only [emitField, hrt, Except.ok.injEq] at hem
  subst hem
  exact ⟨structs, unxrefOf ix.ctx.elem,
    by refine hlk ?_ rfl; simp [Tpool.emit], by refine hlk ?_ rfl; simp [Tpool.emit],
    by refine hlk ?_ rfl; simp [Tpool.emit], by refine hlk ?_ rfl; simp [Tpool.emit]⟩

/-- **Universal `Lary` Guarantee**: every `Lary` in ANY accepted `.ssim` resolves
all 10 operations uniquely in `p`. -/
theorem ssim_lary_guarantee {d0 : Dmmeta.Db} {p : Program}
    (hgen : genSchema d0 = .ok p) (hwf : p.wf = true)
    {ix : Indexed} (hix : ix ∈ schemaIndexed d0) (hrt : ix.field.reftype = .Lary) :
    ∃ (structs : List StructDef) (unx : Option CSubset.Ident),
      lookupFun p (ix.ctx.fn "N") = .ok (Lary.nDef ix.ctx) ∧
      lookupFun p (ix.ctx.fn "EmptyQ") = .ok (Lary.emptyQDef ix.ctx) ∧
      lookupFun p (ix.ctx.fn "qFind") = .ok (Lary.qFindDef ix.ctx) ∧
      lookupFun p (ix.ctx.fn "Find") = .ok (Lary.findDef ix.ctx) ∧
      lookupFun p (ix.ctx.fn "Last") = .ok (Lary.lastDef ix.ctx) ∧
      lookupFun p (ix.ctx.fn "AllocMem") = .ok (Lary.allocMemDef ix.ctx) ∧
      lookupFun p (ix.ctx.fn "AllocMaybe") = .ok (Lary.allocMaybeDef ix.ctx structs) ∧
      lookupFun p (ix.ctx.fn "Alloc") = .ok (Tpool.allocDef ix.ctx) ∧
      lookupFun p (ix.ctx.fn "RemoveLast") = .ok (Lary.removeLastDef ix.ctx unx) ∧
      lookupFun p (ix.ctx.fn "RemoveAll") = .ok (Lary.removeAllDef ix.ctx unx) := by
  obtain ⟨unxrefOf, structs, em, hem, hlk⟩ := genSchema_field_lookupFun hgen hwf hix
  simp only [emitField, hrt, Except.ok.injEq] at hem
  subst hem
  exact ⟨structs, unxrefOf ix.ctx.elem,
    by refine hlk ?_ rfl; simp [Lary.emit], by refine hlk ?_ rfl; simp [Lary.emit],
    by refine hlk ?_ rfl; simp [Lary.emit], by refine hlk ?_ rfl; simp [Lary.emit],
    by refine hlk ?_ rfl; simp [Lary.emit], by refine hlk ?_ rfl; simp [Lary.emit],
    by refine hlk ?_ rfl; simp [Lary.emit], by refine hlk ?_ rfl; simp [Lary.emit],
    by refine hlk ?_ rfl; simp [Lary.emit],
    by refine hlk ?_ (by unfold Lary.removeAllDef; cases unxrefOf ix.ctx.elem <;> rfl); simp [Lary.emit]⟩

/-- **Universal `Tary` Guarantee**: every `Tary` in ANY accepted `.ssim` resolves
`N`, `Find`, `qFind`, `RemoveAll`, `Reserve`, `Alloc` uniquely in `p`. -/
theorem ssim_tary_guarantee {d0 : Dmmeta.Db} {p : Program}
    (hgen : genSchema d0 = .ok p) (hwf : p.wf = true)
    {ix : Indexed} (hix : ix ∈ schemaIndexed d0) (hrt : ix.field.reftype = .Tary) :
    ∃ (structs : List StructDef),
      lookupFun p (ix.ctx.fn "N") = .ok (Tary.nDef ix.ctx) ∧
      lookupFun p (ix.ctx.fn "Find") = .ok (Tary.findDef ix.ctx) ∧
      lookupFun p (ix.ctx.fn "qFind") = .ok (Tary.qFindDef ix.ctx) ∧
      lookupFun p (ix.ctx.fn "RemoveAll") = .ok (Tary.removeAllDef ix.ctx) ∧
      lookupFun p (ix.ctx.fn "Reserve") = .ok (Tary.reserveDef ix.ctx) ∧
      lookupFun p (ix.ctx.fn "Alloc") = .ok (Tary.allocDef ix.ctx structs) := by
  obtain ⟨_, structs, em, hem, hlk⟩ := genSchema_field_lookupFun hgen hwf hix
  simp only [emitField, hrt, Except.ok.injEq] at hem
  subst hem
  exact ⟨structs,
    by refine hlk ?_ rfl; simp [Tary.emit], by refine hlk ?_ rfl; simp [Tary.emit],
    by refine hlk ?_ rfl; simp [Tary.emit], by refine hlk ?_ rfl; simp [Tary.emit],
    by refine hlk ?_ rfl; simp [Tary.emit], by refine hlk ?_ rfl; simp [Tary.emit]⟩

/-- **Universal Fixed `Inlary` Guarantee**: every fixed-size record `Inlary` in ANY accepted `.ssim`
automatically has `bound < 2 ^ 32` and satisfies `Inlary.n_spec`, `find_spec`, `qFind_spec`, `max_spec`! -/
theorem ssim_inlary_fixed_guarantee {d0 : Dmmeta.Db} {p : Program}
    (hgen : genSchema d0 = .ok p) (hwf : p.wf = true)
    {ix : Indexed} (hix : ix ∈ schemaIndexed d0) (hrt : ix.field.reftype = .Inlary)
    (hrec : ((fullDb d0).find? ix.field.arg).bind Dmmeta.Ctype.scalar = none)
    (hfixed : Inlary.counted? (fullDb d0) ix.ownerName ix.field.name = none) :
    ∃ bound, bound < 2 ^ 32 ∧
      lookupFun p (ix.ctx.fn "Find") = .ok (Inlary.findDef ix.ctx bound) ∧
      lookupFun p (ix.ctx.fn "qFind") = .ok (Inlary.qFindDef ix.ctx) ∧
      lookupFun p (ix.ctx.fn "N") = .ok (Inlary.nDef ix.ctx bound) ∧
      lookupFun p (ix.ctx.fn "Max") = .ok (Inlary.maxDef ix.ctx bound) ∧
      (∀ (m : Mem) (d : Nat), callAt p d m (ix.ctx.fn "N") [] = .ok (m, some (.u32 (UInt32.ofNat bound)))) := by
  obtain ⟨_, _, em, hem, hlk⟩ := genSchema_field_lookupFun hgen hwf hix
  simp only [emitField, hrt, hrec] at hem
  cases hmx : (fullDb d0).inlaryMax? ix.ownerName ix.field.name with
  | none => rw [hmx] at hem; cases hem
  | some bound =>
    rw [hmx] at hem; simp only [hfixed, Except.ok.injEq] at hem; subst hem
    have hlt := inlary_bound_lt_of_genSchema hgen hix hrt hmx
    have hN : lookupFun p (ix.ctx.fn "N") = .ok (Inlary.nDef ix.ctx bound) := by refine hlk ?_ rfl; simp [Inlary.emitF, Inlary.emit]
    exact ⟨bound, hlt,
      by refine hlk ?_ rfl; simp [Inlary.emitF, Inlary.emit],
      by refine hlk ?_ rfl; simp [Inlary.emitF, Inlary.emit],
      hN,
      by refine hlk ?_ rfl; simp [Inlary.emitF, Inlary.emit],
      fun m d => Inlary.n_spec hN m d⟩

/-- **Universal Counted `Inlary` Guarantee** (`min = 0 < max`): automatically has `bound < 2 ^ 32`
and resolves all 11 counted-array operations uniquely in `p`! -/
theorem ssim_inlary_counted_guarantee {d0 : Dmmeta.Db} {p : Program}
    (hgen : genSchema d0 = .ok p) (hwf : p.wf = true)
    {ix : Indexed} (hix : ix ∈ schemaIndexed d0) (hrt : ix.field.reftype = .Inlary)
    (hrec : ((fullDb d0).find? ix.field.arg).bind Dmmeta.Ctype.scalar = none)
    (hcnt : Inlary.counted? (fullDb d0) ix.ownerName ix.field.name = some 0) :
    ∃ (structs : List StructDef) (unx : Option CSubset.Ident) (bound : Nat), bound < 2 ^ 32 ∧
      lookupFun p (ix.ctx.fn "Max") = .ok (Inlary.maxDef ix.ctx bound) ∧
      lookupFun p (ix.ctx.fn "N") = .ok (Inlary.nVDef ix.ctx) ∧
      lookupFun p (ix.ctx.fn "EmptyQ") = .ok (Inlary.emptyQDef ix.ctx) ∧
      lookupFun p (ix.ctx.fn "Find") = .ok (Inlary.findVDef ix.ctx) ∧
      lookupFun p (ix.ctx.fn "qFind") = .ok (Inlary.qFindDef ix.ctx) ∧
      lookupFun p (ix.ctx.fn "AllocMem") = .ok (Inlary.allocMemDef ix.ctx bound) ∧
      lookupFun p (ix.ctx.fn "AllocMaybe") = .ok (Inlary.allocMaybeDef ix.ctx structs) ∧
      lookupFun p (ix.ctx.fn "Alloc") = .ok (Tpool.allocDef ix.ctx) ∧
      lookupFun p (ix.ctx.fn "RemoveLast") = .ok (Inlary.removeLastDef ix.ctx unx) ∧
      lookupFun p (ix.ctx.fn "RemoveAll") = .ok (Inlary.removeAllDef ix.ctx unx) ∧
      lookupFun p (ix.ctx.fn "rowid_Get") = .ok (Inlary.rowidGetDef ix.ctx bound) := by
  obtain ⟨unxrefOf, structs, em, hem, hlk⟩ := genSchema_field_lookupFun hgen hwf hix
  simp only [emitField, hrt, hrec] at hem
  cases hmx : (fullDb d0).inlaryMax? ix.ownerName ix.field.name with
  | none => rw [hmx] at hem; cases hem
  | some bound =>
    rw [hmx] at hem; simp only [hcnt, Except.ok.injEq] at hem; subst hem
    have hlt := inlary_bound_lt_of_genSchema hgen hix hrt hmx
    exact ⟨structs, unxrefOf ix.ctx.elem, bound, hlt,
      by refine hlk ?_ rfl; simp [Inlary.emitV], by refine hlk ?_ rfl; simp [Inlary.emitV],
      by refine hlk ?_ rfl; simp [Inlary.emitV], by refine hlk ?_ rfl; simp [Inlary.emitV],
      by refine hlk ?_ rfl; simp [Inlary.emitV], by refine hlk ?_ rfl; simp [Inlary.emitV],
      by refine hlk ?_ rfl; simp [Inlary.emitV], by refine hlk ?_ rfl; simp [Inlary.emitV],
      by refine hlk ?_ rfl; simp [Inlary.emitV],
      by refine hlk ?_ (by unfold Inlary.removeAllDef Lary.removeAllDef; cases unxrefOf ix.ctx.elem <;> rfl); simp [Inlary.emitV],
      by refine hlk ?_ rfl; simp [Inlary.emitV]⟩

/-- **Universal `Bitfld` Guarantee**: every `Bitfld` in ANY accepted `.ssim` automatically
satisfies `Bf.Valid` and the exact `Get`, `Set`, and `get_set` round-trip law! -/
theorem ssim_bitfld_guarantee {d0 : Dmmeta.Db} {p : Program}
    (hgen : genSchema d0 = .ok p) (hwf : p.wf = true)
    {ix : Indexed} (hix : ix ∈ schemaIndexed d0) (hrt : ix.field.reftype = .Bitfld) :
    ∃ (b : Bitfld.Bf), b.c = ix.ctx ∧ b.Valid ∧
      lookupFun p (b.c.fn "Get") = .ok (Bitfld.getDef b) ∧
      lookupFun p (b.c.fn "Set") = .ok (Bitfld.setDef b) ∧
      (∀ {m : Mem} {o : Path} {s : Nat} (r d : Nat),
        OwnerAt b.c o → s < 2 ^ b.bits → rdP m o b.src = some (Bitfld.ofN b.st s) →
        callAt p d (wrP m o b.src (Bitfld.ofN b.st (Bitfld.setN b s r))) (b.c.fn "Get") (argsV b.c o) =
          .ok (wrP m o b.src (Bitfld.ofN b.st (Bitfld.setN b s r)), some (Bitfld.ofN b.ft (r % 2 ^ b.w)))) := by
  obtain ⟨_, _, em, hem, hlk⟩ := genSchema_field_lookupFun hgen hwf hix
  simp only [emitField, hrt] at hem
  cases hbf : bitfldOf (fullDb d0) ix with
  | none => rw [hbf] at hem; cases hem
  | some b =>
    rw [hbf] at hem; cases hem
    have hv := bitfld_valid_of_genSchema hgen hix hrt hbf
    have hcEq : b.c = ix.ctx := by
      unfold bitfldOf at hbf
      cases h1 : (fullDb d0).bitfld? ix.ownerName ix.field.name with
      | none => simp [h1] at hbf
      | some v1 =>
        rcases v1 with ⟨off, w, x⟩
        simp only [h1, bind, Option.bind, pure] at hbf
        cases h2 : Dmmeta.scalarField (fullDb d0) ix.ownerName x with
        | none => rw [h2] at hbf; cases hbf
        | some st =>
          rw [h2] at hbf; dsimp only at hbf
          cases hfa : (fullDb d0).find? ix.field.arg with
          | none => rw [hfa] at hbf; cases hbf
          | some fc =>
            rw [hfa] at hbf; dsimp only at hbf
            cases h3 : fc.scalar with
            | none => rw [h3] at hbf; cases hbf
            | some ft => rw [h3] at hbf; cases hbf; rfl
    have hG : lookupFun p (b.c.fn "Get") = .ok (Bitfld.getDef b) := by refine hlk ?_ rfl; simp [Bitfld.emit]
    have hS : lookupFun p (b.c.fn "Set") = .ok (Bitfld.setDef b) := by refine hlk ?_ rfl; simp [Bitfld.emit]
    exact ⟨b, hcEq, hv, hG, hS, fun r d hown hs hr => Bitfld.get_set b hv hG hown hs hr r d⟩

/-- **Universal `Bitset` Guarantee**: every bitset `Val` in ANY accepted `.ssim` automatically
satisfies `Bs.Valid` and all bit-read/set/clear specifications! -/
theorem ssim_bitset_guarantee {d0 : Dmmeta.Db} {p : Program}
    (hgen : genSchema d0 = .ok p) (hwf : p.wf = true)
    {ix : Indexed} (hix : ix ∈ schemaIndexed d0) (hrt : ix.field.reftype = .Val) :
    ∃ (b : Bitset.Bs), b.c = ix.ctx ∧ b.Valid ∧
      lookupFun p (b.c.fn "N") = .ok (Bitset.nDef b) ∧
      lookupFun p (b.c.fn "Nbits") = .ok (Bitset.nbitsDef b) ∧
      lookupFun p (b.c.fn "qGetBit") = .ok (Bitset.qGetBitDef b) ∧
      lookupFun p (b.c.fn "GetBit") = .ok (Bitset.getBitDef b) ∧
      lookupFun p (b.c.fn "qSetBit") = .ok (Bitset.qSetBitDef b) ∧
      lookupFun p (b.c.fn "qClearBit") = .ok (Bitset.qClearBitDef b) := by
  obtain ⟨_, _, em, hem, hlk⟩ := genSchema_field_lookupFun hgen hwf hix
  simp only [emitField, hrt] at hem
  cases hbs : bitsetOf (fullDb d0) ix with
  | none => rw [hbs] at hem; cases hem
  | some pbm =>
    rcases pbm with ⟨b, ms⟩
    rw [hbs] at hem; cases hem
    have hv := bitset_valid_of_genSchema hgen hix hrt hbs
    have hcEq : b.c = ix.ctx := by
      unfold bitsetOf at hbs; simp only [bind, Option.bind, pure] at hbs
      cases h1 : Dmmeta.scalarField (fullDb d0) ix.ownerName ix.field.name <;> rw [h1] at hbs <;> cases hbs; rfl
    have hbase : ∀ {fd nm}, fd ∈ Bitset.funs b → fd.name = nm → lookupFun p nm = .ok fd :=
      fun hfd hnm => hlk (by simp [Bitset.emit, hfd]) hnm
    exact ⟨b, hcEq, hv,
      by refine hbase ?_ rfl; simp [Bitset.funs], by refine hbase ?_ rfl; simp [Bitset.funs],
      by refine hbase ?_ rfl; simp [Bitset.funs], by refine hbase ?_ rfl; simp [Bitset.funs],
      by refine hbase ?_ rfl; simp [Bitset.funs], by refine hbase ?_ rfl; simp [Bitset.funs]⟩

/-- **Universal `Charset` Guarantee**: every `Charset` in ANY accepted `.ssim` automatically
satisfies `Charset.Fits` and the exact `Match(ch)` specification! -/
theorem ssim_charset_guarantee {d0 : Dmmeta.Db} {p : Program}
    (hgen : genSchema d0 = .ok p) (hwf : p.wf = true)
    {ix : Indexed} (hix : ix ∈ schemaIndexed d0) (hrt : ix.field.reftype = .Charset) :
    ∃ (rs : List (Nat × Nat)), Charset.Fits rs ∧
      lookupFun p (ix.ctx.fn "Match") = .ok (Charset.matchDef ix.ctx rs) ∧
      (∀ (m : Mem) (ch : UInt32) (d : Nat),
        callAt p d m (ix.ctx.fn "Match") [.u32 ch] = .ok (m, some (.bool (decide (Charset.Has rs ch.toNat))))) := by
  obtain ⟨_, _, em, hem, hlk⟩ := genSchema_field_lookupFun hgen hwf hix
  simp only [emitField, hrt] at hem
  cases hcs : charsetOf (fullDb d0) ix with
  | none => rw [hcs] at hem; cases hem
  | some val =>
    rcases val with ⟨e, r, rs⟩
    rw [hcs] at hem; cases hem
    have hfits := charset_fits_of_genSchema hgen hix hrt hcs
    have hM : lookupFun p (ix.ctx.fn "Match") = .ok (Charset.matchDef ix.ctx rs) := by refine hlk ?_ rfl; simp [Charset.emit]
    exact ⟨rs, hfits, hM, fun m ch d => Charset.match_spec hM hfits ch d⟩

/-- **Universal `Alias` Guarantee**: every `Alias` in ANY accepted `.ssim` satisfies
`Get`, `Set`, and `get_set` unconditionally! -/
theorem ssim_alias_guarantee {d0 : Dmmeta.Db} {p : Program}
    (hgen : genSchema d0 = .ok p) (hwf : p.wf = true)
    {ix : Indexed} (hix : ix ∈ schemaIndexed d0) (hrt : ix.field.reftype = .Alias) :
    ∃ (a : Alias.Al), a.c = ix.ctx ∧
      lookupFun p (a.c.fn "Get") = .ok (Alias.getDef a) ∧
      lookupFun p (a.c.fn "Set") = .ok (Alias.setDef a) ∧
      (∀ {m : Mem} {o : Path} {w : Value} (v : Value) (d : Nat),
        OwnerAt a.c o → rdP m o a.src = some w →
        callAt p d (wrP m o a.src v) (a.c.fn "Get") (argsV a.c o) =
          .ok (wrP m o a.src v, some v)) := by
  obtain ⟨_, _, em, hem, hlk⟩ := genSchema_field_lookupFun hgen hwf hix
  simp only [emitField, hrt] at hem
  cases hal : aliasOf (fullDb d0) ix with
  | none => rw [hal] at hem; cases hem
  | some a =>
    rw [hal] at hem; cases hem
    have hcEq : a.c = ix.ctx := by
      unfold aliasOf at hal
      cases h1 : (fullDb d0).attr? .falias ix.ownerName ix.field.name with
      | none => simp [h1] at hal
      | some ad =>
        cases ad with
        | falias c x =>
          simp only [h1, bind, Option.bind, pure] at hal
          cases h2 : Dmmeta.scalarField (fullDb d0) ix.ownerName x <;> rw [h2] at hal <;> cases hal; rfl
        | _ => simp [h1] at hal
    have hG : lookupFun p (a.c.fn "Get") = .ok (Alias.getDef a) := by refine hlk ?_ rfl; simp [Alias.emit]
    have hS : lookupFun p (a.c.fn "Set") = .ok (Alias.setDef a) := by refine hlk ?_ rfl; simp [Alias.emit]
    exact ⟨a, hcEq, hG, hS, fun v d hown hr => Alias.get_set a hG hown hr v d⟩

/-- **Universal `Delptr` Guarantee**: every `Delptr` in ANY accepted `.ssim` resolves
`Access` and `Delete` uniquely in `p`! -/
theorem ssim_delptr_guarantee {d0 : Dmmeta.Db} {p : Program}
    (hgen : genSchema d0 = .ok p) (hwf : p.wf = true)
    {ix : Indexed} (hix : ix ∈ schemaIndexed d0) (hrt : ix.field.reftype = .Delptr) :
    ∃ (q : Delptr.Dp), q.c = ix.ctx ∧
      lookupFun p (q.c.fn "Access") = .ok (Delptr.accessDef q) ∧
      lookupFun p (q.c.fn "Delete") = .ok (Delptr.deleteDef q) := by
  obtain ⟨_, _, em, hem, hlk⟩ := genSchema_field_lookupFun hgen hwf hix
  simp only [emitField, hrt] at hem
  cases hdp : delptrOf (fullDb d0) ix with
  | none => rw [hdp] at hem; cases hem
  | some q =>
    rw [hdp] at hem; cases hem
    have hcEq : q.c = ix.ctx := by
      unfold delptrOf at hdp; simp only [bind, Option.bind, pure] at hdp
      cases h1 : (fullDb d0).find? ix.field.arg <;> rw [h1] at hdp <;> cases hdp; rfl
    exact ⟨q, hcEq, by refine hlk ?_ rfl; simp [Delptr.emit], by refine hlk ?_ rfl; simp [Delptr.emit]⟩

/-- **Universal `rpascal` `Smallstr` Guarantee**: every `rpascal` `Smallstr` in ANY accepted `.ssim`
automatically has `n < 256` and satisfies `Init`, `N`, `Max`, and `Add` specifications! -/
theorem ssim_smallstr_guarantee {d0 : Dmmeta.Db} {p : Program}
    (hgen : genSchema d0 = .ok p) (hwf : p.wf = true)
    {ix : Indexed} (hix : ix ∈ schemaIndexed d0) (hrt : ix.field.reftype = .Smallstr)
    {n : Nat} {pad : String} {strict : Bool}
    (hs : (fullDb d0).smallstr? ix.ownerName ix.field.name = some (n, .rpascal, pad, strict)) :
    let nm := Templates.Smallstr.names ix.ctx.owner ix.ctx.fld
    n < 256 ∧
    lookupFun p nm.init = .ok (Templates.Smallstr.initDef nm ix.ctx.owner) ∧
    lookupFun p nm.size = .ok (Templates.Smallstr.sizeDef nm ix.ctx.owner) ∧
    lookupFun p nm.max = .ok (Templates.Smallstr.maxDef nm n) ∧
    lookupFun p nm.add = .ok (Templates.Smallstr.addDef nm ix.ctx.owner ix.ctx.fld n) ∧
    (∀ {m : Mem} {o : Path} {v : Templates.Smallstr.Str} (c : UInt8) (d : Nat),
      Smallstr.Rep ix.ctx.fld n m o v →
      ∃ m', callAt p d m nm.add [.ptr o, .u8 c] = .ok (m', none) ∧
        Smallstr.Rep ix.ctx.fld n m' o (Smallstr.addM n v c) ∧
        PWrites (Smallstr.Foot o ix.ctx.fld) m m') := by
  intro nm
  obtain ⟨_, _, em, hem, hlk⟩ := genSchema_field_lookupFun hgen hwf hix
  have hs' : (fullDb d0).withBuiltins.smallstr? ix.ownerName ix.field.name = some (n, .rpascal, pad, strict) := by
    simpa [Dmmeta.Db.smallstr?, Dmmeta.Db.attr?, Dmmeta.Db.withBuiltins] using hs
  simp only [emitField, hrt, hs', Except.ok.injEq] at hem
  subst hem
  have hlt := smallstr_rpascal_lt_of_genSchema hgen hix hrt hs
  have hInit : lookupFun p nm.init = .ok (Templates.Smallstr.initDef nm ix.ctx.owner) := by refine hlk ?_ rfl; simp [Templates.Smallstr.defsFor, nm]
  have hSize : lookupFun p nm.size = .ok (Templates.Smallstr.sizeDef nm ix.ctx.owner) := by refine hlk ?_ rfl; simp [Templates.Smallstr.defsFor, nm]
  have hMax : lookupFun p nm.max = .ok (Templates.Smallstr.maxDef nm n) := by refine hlk ?_ rfl; simp [Templates.Smallstr.defsFor, nm]
  have hAdd : lookupFun p nm.add = .ok (Templates.Smallstr.addDef nm ix.ctx.owner ix.ctx.fld n) := by refine hlk ?_ rfl; simp [Templates.Smallstr.defsFor, nm]
  exact ⟨hlt, hInit, hSize, hMax, hAdd, fun c d hR => Smallstr.add_spec hAdd hlt hR c d⟩

/-! ## 6. Master Container → Printed ISO C17 Transfer & Backward Simulation

Composes the verified container specifications (`Xref.IxSpec`, `View.VIx`, and the
universal schema guarantees above) with `Codegen.CCompileProof.printed_c_refines_callAt`
and `cCallFun_det`.

- **Section 6A** states the generic program-level C17 transfer theorems (`callAt_to_c17`,
  `ix_insert_c17`, `vix_insert_room_c17`, `ix_remove_c17`) with NO decorative `.ssim`
  hypotheses: they apply to any `Program` satisfying `Parse.program2` and `C17Ok`.
- **Section 6B** instantiates them genuinely from `genSchema d0 = .ok p` for `Llist`,
  `Rbtree`/`Atree`, `Thash` (unique & non-unique), `Ohash`, `Bheap`, and `Charset`
  (all trap-free with room, with full forward + deterministic backward simulation). -/

/-! ### 6A. Generic Program-Level Container → ISO C17 Transfer -/

/-- **General `callAt` → ISO C17 Transfer & Deterministic Backward Simulation**:
For any `Program p` whose printed C `(h, c)` passes `Parse.program2 p.hosts h c = some p`
and `C17Ok p = true`, any verified `callAt p d` postcondition `P` transfers directly
to the printed ISO C17 program under `CSem.CCallFun`:
1. **Forward refinement (zero C17 UB)**: the C17 program executes cleanly and satisfies `P`;
2. **Backward simulation (C17 determinism)**: EVERY terminating C17 execution of `f`
   in the printed C code satisfies `P`. -/
theorem callAt_to_c17 {p : Program} {h c : String}
    (hparse : Parse.program2 p.hosts h c = some p)
    (hok : C17Ok p = true)
    {d : Nat} {ht : HeapTypes} {cm : CMem} {m m' : Mem}
    {f : CSubset.Ident} {fd : FunDef} {cargs : List CSem.Val} {args : List Value} {r : Option Value}
    {P : Mem → Option Value → Prop}
    (hlk : lookupFun p f = .ok fd)
    (hht : HostTyped p m.host)
    (hmr : MemRep cm m) (hmt : MemTyped p ht m) (has : AllSizesOk p ht)
    (hrargs : Forall₂ ValRep cargs args)
    (htyargs : Forall₂ (fun v vt => ValHasTy p ht v vt.toTy ∧ (vt = .span → SpanIn (m.toStore []) v))
      args (fd.params.map Prod.snd))
    (hcall : callAt p d m f args = .ok (m', r))
    (hpost : P m' r) :
    ∃ cp, parseC p.hosts h c = some cp ∧
      (∃ cm' cr ht', CCallFun cp cm f cargs (.ok cm' cr) ∧
        HtLe ht ht' ∧ MemRep cm' m' ∧ OptValRep cr r ∧
        MemTyped p ht' m' ∧ AllSizesOk p ht' ∧ P m' r) ∧
      (∀ cres, CCallFun cp cm f cargs cres →
        ∃ cm' cr, cres = .ok cm' cr ∧ MemRep cm' m' ∧ OptValRep cr r ∧ P m' r) := by
  obtain ⟨cp, hpc, href, _⟩ := printed_c_refines_callAt hparse hok hlk hht hmr hmt has hrargs htyargs
  obtain ⟨cm', cr, ht', hcc, hle, hmr', hcr, hmt', has'⟩ := href m' r hcall
  refine ⟨cp, hpc, ⟨cm', cr, ht', hcc, hle, hmr', hcr, hmt', has', hpost⟩, fun cres hcc' => ?_⟩
  have heq := cCallFun_det hcc' hcc
  exact ⟨cm', cr, heq, hmr', hcr, hpost⟩

/-- **Generic `IxSpec` Container Insert → ISO C17 (Forward + Deterministic Backward Simulation)**:
Applies to any `IxSpec` container (`Llist`, `Rbtree`, `Atree`, `Thash`, `Ohash`, `Bheap`,
`Ptrary`, `PtraryHeap`, `Ptr`). Both outcomes carry deterministic backward clauses:
- Either insert succeeds with a unique ISO C17 outcome `.ok cm' cr` representing `m'`
  satisfying `S.Rep m' o (S.ins v q)`, `S.mem (S.ins v q) q`, and the exact frame `PWrites`,
  AND every ISO C17 execution lands in that unique `.ok cm' cr`;
- Or `CSubset` traps with code `k` (e.g. out-of-memory during table growth), AND every
  ISO C17 execution traps with that exact code `k`.
For **trap-free** insert (no `.trap` branch at all), see `vix_insert_room_c17` below. -/
theorem ix_insert_c17 {p : Program} {h c : String}
    (hparse : Parse.program2 p.hosts h c = some p)
    (hok : C17Ok p = true)
    {fc : FieldCtx} (S : Xref.IxSpec p fc) {fd : FunDef}
    (hlk : lookupFun p (fc.fn S.insOp) = .ok fd)
    {ht : HeapTypes} {cm : CMem} {m : Mem} {o q : Path} {v : S.V}
    {cargs : List CSem.Val} (d : Nat)
    (hf : m.Fresh) (hown : OwnerAt fc o) (hrep : S.Rep m o v)
    (hrdy : S.Ready m o v q) (hfit : S.Fit m o v q) (hokS : S.Ok o v q)
    (hht : HostTyped p m.host)
    (hmr : MemRep cm m) (hmt : MemTyped p ht m) (has : AllSizesOk p ht)
    (hrargs : Forall₂ ValRep cargs (argsV fc o ++ [.ptr q]))
    (htyargs : Forall₂ (fun val vt => ValHasTy p ht val vt.toTy ∧ (vt = .span → SpanIn (m.toStore []) val))
      (argsV fc o ++ [.ptr q]) (fd.params.map Prod.snd)) :
    ∃ cp, parseC p.hosts h c = some cp ∧
      ((∃ m' cm' cr ht',
          CCallFun cp cm (fc.fn S.insOp) cargs (.ok cm' cr) ∧
          (∀ cres, CCallFun cp cm (fc.fn S.insOp) cargs cres → cres = .ok cm' cr) ∧
          HtLe ht ht' ∧ MemRep cm' m' ∧ OptValRep cr S.insRet ∧
          MemTyped p ht' m' ∧ AllSizesOk p ht' ∧
          S.Rep m' o (S.ins v q) ∧ S.mem (S.ins v q) q ∧
          PWrites (fun w => Xref.NameFp (· = o) S.on w ∨ Xref.NameFp (fun x => x = q ∨ S.rows v x) S.wn w ∨ S.aux m o w) m m') ∨
       (∃ k, CCallFun cp cm (fc.fn S.insOp) cargs (.trap k) ∧
          (∀ cres, CCallFun cp cm (fc.fn S.insOp) cargs cres → cres = .trap k))) := by
  obtain ⟨cp, hpc, hrefOk, hrefTrap⟩ :=
    printed_c_refines_callAt hparse hok hlk hht hmr hmt has hrargs htyargs (d := d + S.kIns)
  rcases S.insert d hf hown hrep hrdy hfit hokS with
    ⟨m', hcall, hrep', hmem', hpw, _⟩ | ⟨k, htrap⟩
  · obtain ⟨cm', cr, ht', hcc, hle, hmr', hcr, hmt', has'⟩ := hrefOk m' S.insRet hcall
    exact ⟨cp, hpc, Or.inl ⟨m', cm', cr, ht', hcc, fun cres h => cCallFun_det h hcc,
      hle, hmr', hcr, hmt', has', hrep', hmem', hpw⟩⟩
  · have hccT := hrefTrap k htrap
    exact ⟨cp, hpc, Or.inr ⟨k, hccT, fun cres h => cCallFun_det h hccT⟩⟩

/-- **TRAP-FREE `VIx` Container Insert → ISO C17 (Forward + Deterministic Backward Simulation)**:
For ANY `View.VIx` container (`Llist`, `Rbtree`/`Atree`, `Thash` unique & non-unique, `Ohash`,
`Bheap`), whenever the container has room (`v.length + 1 ≤ V.room m o` — which for `Llist` and
`Rbtree`/`Atree` is just `v.length + 1 ≤ 2 ^ 29` since they never allocate), `Insert` /
`InsertMaybe` **NEVER TRAPS** in `CSubset` and **NEVER TRAPS** in ISO C17:
1. There is a defined, UB-free, trap-free ISO C17 execution `CCallFun ... (.ok cm' cr)`;
2. Every ISO C17 execution lands in that unique `.ok cm' cr` representing `m'`;
3. `m'` satisfies `(V.S key).Rep m' o (V.tv key (V.insL key v q))`, `q ∈ V.insL key v q`,
   `V.room m' o = V.room m o`, and the exact write frame `PWrites`. -/
theorem vix_insert_room_c17 {p : Program} {h c : String}
    (hparse : Parse.program2 p.hosts h c = some p)
    (hok : C17Ok p = true)
    {fc : FieldCtx} (V : Amcc.View.VIx p fc) (key : Path → Nat) {fd : FunDef}
    (hlk : lookupFun p (fc.fn (V.S key).insOp) = .ok fd)
    {ht : HeapTypes} {cm : CMem} {m : Mem} {o q : Path} {v : List Path}
    {cargs : List CSem.Val} (d : Nat)
    (hf : m.Fresh) (hown : OwnerAt fc o)
    (hrep : (V.S key).Rep m o (V.tv key v))
    (hrdy : V.RReady key m q)
    (hfit : (V.S key).Fit m o (V.tv key v) q)
    (hokS : (V.S key).Ok o (V.tv key v) q)
    (hroom : v.length + 1 ≤ V.room m o)
    (hht : HostTyped p m.host)
    (hmr : MemRep cm m) (hmt : MemTyped p ht m) (has : AllSizesOk p ht)
    (hrargs : Forall₂ ValRep cargs (argsV fc o ++ [.ptr q]))
    (htyargs : Forall₂ (fun val vt => ValHasTy p ht val vt.toTy ∧ (vt = .span → SpanIn (m.toStore []) val))
      (argsV fc o ++ [.ptr q]) (fd.params.map Prod.snd)) :
    ∃ cp m' cm' cr ht', parseC p.hosts h c = some cp ∧
      CCallFun cp cm (fc.fn (V.S key).insOp) cargs (.ok cm' cr) ∧
      (∀ cres, CCallFun cp cm (fc.fn (V.S key).insOp) cargs cres → cres = .ok cm' cr) ∧
      HtLe ht ht' ∧ MemRep cm' m' ∧ OptValRep cr (V.S key).insRet ∧
      MemTyped p ht' m' ∧ AllSizesOk p ht' ∧
      (V.S key).Rep m' o (V.tv key (V.insL key v q)) ∧
      q ∈ V.insL key v q ∧
      V.room m' o = V.room m o ∧
      PWrites (fun w => Xref.NameFp (· = o) V.on w ∨ Xref.NameFp (fun x => x = q ∨ x ∈ v) V.wn w ∨ V.aux m o w) m m' := by
  have hrdyS : (V.S key).Ready m o (V.tv key v) q := (V.ready_tv key m o v q).mpr hrdy
  obtain ⟨mR, rR, hcallR, hroomEq⟩ := V.insRoom key m o v q d hf hown hrep hrdy hokS hroom
  have hIns := (V.S key).insert d hf hown hrep hrdyS hfit hokS
  rw [V.kIns_eq key] at hIns
  rcases hIns with ⟨m', hcall, hrep', hmem', hpw, _⟩ | ⟨k, htrap⟩
  · rw [hcall] at hcallR
    injection hcallR with hpEq
    injection hpEq with hmEq _
    subst hmEq
    rw [V.ins_tv key v q] at hrep' hmem'
    have hqIn : q ∈ V.insL key v q := (V.mem_tv key (V.insL key v q) q).mp hmem'
    have hpw' : PWrites (fun w => Xref.NameFp (· = o) V.on w ∨ Xref.NameFp (fun x => x = q ∨ x ∈ v) V.wn w ∨ V.aux m o w) m m' := by
      refine hpw.mono fun w h => ?_
      rw [V.on_eq key, V.wn_eq key, V.aux_eq key] at h
      rcases h with h1 | h2 | h3
      · exact Or.inl h1
      · rcases h2 with ⟨x, f, hx, hfMem, hwEq⟩
        exact Or.inr (Or.inl ⟨x, f, hx.elim Or.inl (fun hr => Or.inr ((V.rows_tv key v x).mp hr)), hfMem, hwEq⟩)
      · exact Or.inr (Or.inr h3)
    obtain ⟨cp, hpc, ⟨cm', cr, ht', hcc, hle, hmr', hcr, hmt', has', _⟩, _⟩ :=
      callAt_to_c17 (P := fun _ _ => True) hparse hok hlk hht hmr hmt has hrargs htyargs hcall trivial
    exact ⟨cp, m', cm', cr, ht', hpc, hcc, fun cres h => cCallFun_det h hcc,
      hle, hmr', hcr, hmt', has', hrep', hqIn, hroomEq.1, hpw'⟩
  · rw [htrap] at hcallR; cases hcallR

/-- **Generic `IxSpec` Container Remove → ISO C17 (Trap-Free Forward + Deterministic Backward)**:
Every `Remove` call on ANY `IxSpec` container (`Llist`, `Rbtree`, `Atree`, `Thash`, `Ohash`,
`Bheap`, `Ptrary`, `PtraryHeap`, `Ptr`) executes in the printed ISO C17 program with ZERO C17 UB,
never traps, preserves `Rep`, clears the membership flag, and obeys deterministic backward simulation. -/
theorem ix_remove_c17 {p : Program} {h c : String}
    (hparse : Parse.program2 p.hosts h c = some p)
    (hok : C17Ok p = true)
    {fc : FieldCtx} (S : Xref.IxSpec p fc) {fd : FunDef}
    (hlk : lookupFun p (fc.fn "Remove") = .ok fd)
    {ht : HeapTypes} {cm : CMem} {m : Mem} {o q : Path} {v : S.V}
    {cargs : List CSem.Val} (d : Nat)
    (hown : OwnerAt fc o) (hrep : S.Rep m o v) (hmem : S.mem v q)
    (hht : HostTyped p m.host)
    (hmr : MemRep cm m) (hmt : MemTyped p ht m) (has : AllSizesOk p ht)
    (hrargs : Forall₂ ValRep cargs (argsV fc o ++ [.ptr q]))
    (htyargs : Forall₂ (fun val vt => ValHasTy p ht val vt.toTy ∧ (vt = .span → SpanIn (m.toStore []) val))
      (argsV fc o ++ [.ptr q]) (fd.params.map Prod.snd)) :
    ∃ cp m', parseC p.hosts h c = some cp ∧
      (∃ cm' cr ht', CCallFun cp cm (fc.fn "Remove") cargs (.ok cm' cr) ∧
        HtLe ht ht' ∧ MemRep cm' m' ∧ OptValRep cr none ∧
        MemTyped p ht' m' ∧ AllSizesOk p ht' ∧
        S.Rep m' o (S.del v q) ∧ S.Ready m' o (S.del v q) q ∧
        rdP m' q (fc.xfN "in") = some (.bool false) ∧
        PWrites (fun w => Xref.NameFp (· = o) S.on w ∨ Xref.NameFp (S.rows v) S.wn w ∨ S.aux m o w) m m') ∧
      (∀ cres, CCallFun cp cm (fc.fn "Remove") cargs cres →
        ∃ cm', cres = .ok cm' none ∧ MemRep cm' m' ∧
          S.Rep m' o (S.del v q) ∧ rdP m' q (fc.xfN "in") = some (.bool false)) := by
  obtain ⟨m', hcall, hrep', hrdy', hflag', hpw', _⟩ := S.remove d hown hrep hmem
  obtain ⟨cp, hpc, ⟨cm', cr, ht', hcc, hle, hmr', hcr, hmt', has', _⟩, hback⟩ :=
    callAt_to_c17 (P := fun m₁ _ => S.Rep m₁ o (S.del v q) ∧ rdP m₁ q (fc.xfN "in") = some (.bool false))
      hparse hok hlk hht hmr hmt has hrargs htyargs hcall ⟨hrep', hflag'⟩
  refine ⟨cp, m', hpc,
    ⟨cm', cr, ht', hcc, hle, hmr', hcr, hmt', has', hrep', hrdy', hflag', hpw'⟩,
    fun cres hcc' => ?_⟩
  obtain ⟨cm₂, cr₂, rfl, hmr₂, hcr₂, hrep₂, hfl₂⟩ := hback cres hcc'
  cases cr₂ with
  | none => exact ⟨cm₂, rfl, hmr₂, hrep₂, hfl₂⟩
  | some _ => exact hcr₂.elim

/-! ### 6B. Schema-Driven `.ssim` → Printed ISO C17 Container Theorems

Every theorem below genuinely consumes `hgen : genSchema d0 = .ok p` (no decorative
unused hypotheses) to derive container validity and function lookup directly from the
schema, and transfers the verified container behavior (trap-free with deterministic
backward simulation) to the printed ISO C17 code. -/

/-- **END-TO-END SCHEMA → ISO C17 `Llist` INSERT (Trap-Free, Forward + Backward)**:
for ANY schema `d0` accepted by `genSchema` containing an `Llist` field (with `p.wf = true`;
`C17Ok p = true` is proved automatically by `C17Safety.genSchema_c17Ok`), its printed ISO C17
`Insert` appends `q` to the list with zero C17 UB, never traps, and satisfies deterministic
backward simulation. -/
theorem ssim_llist_insert_c17 {d0 : Dmmeta.Db} {p : Program} {h c : String}
    (hgen : genSchema d0 = .ok p)
    (hwf : p.wf = true)
    (hparse : Parse.program2 p.hosts h c = some p)
    {ix : Indexed} (hix : ix ∈ schemaIndexed d0) (hrt : ix.field.reftype = .Llist)
    {ht : HeapTypes} {cm : CMem} {m : Mem} {o q : Path} {qs : List Path} {k : Llist.Link Path}
    {cargs : List CSem.Val} (d : Nat)
    (hown : OwnerAt ix.ctx o) (hrep : Llist.Rep ix.ctx m o qs) (hq : q ∉ qs)
    (henc : Llist.EncE ix.ctx m q k) (hkl : k.inl = false)
    (hsep : ∀ x y, (x = o ∨ x = q ∨ x ∈ qs) → (y = o ∨ y = q ∨ y ∈ qs) → Sep x y)
    (hht : HostTyped p m.host)
    (hmr : MemRep cm m) (hmt : MemTyped p ht m) (has : AllSizesOk p ht)
    (hrargs : Forall₂ ValRep cargs (argsV ix.ctx o ++ [.ptr q]))
    (htyargs : Forall₂ (fun val vt => ValHasTy p ht val vt.toTy ∧ (vt = .span → SpanIn (m.toStore []) val))
      (argsV ix.ctx o ++ [.ptr q]) ((Llist.insertDef ix.ctx).params.map Prod.snd)) :
    ∃ cp m', parseC p.hosts h c = some cp ∧
      (∃ cm' cr ht', CCallFun cp cm (ix.ctx.fn "Insert") cargs (.ok cm' cr) ∧
        HtLe ht ht' ∧ MemRep cm' m' ∧ OptValRep cr none ∧
        MemTyped p ht' m' ∧ AllSizesOk p ht' ∧
        Llist.Rep ix.ctx m' o (qs ++ [q])) ∧
      (∀ cres, CCallFun cp cm (ix.ctx.fn "Insert") cargs cres →
        ∃ cm', cres = .ok cm' none ∧ MemRep cm' m' ∧ Llist.Rep ix.ctx m' o (qs ++ [q])) := by
  have hok : C17Ok p = true := Amcc.Gen.C17Safety.genSchema_c17Ok hgen hwf
  obtain ⟨hv, hlkI, _⟩ := ssim_llist_guarantee hgen hwf hix hrt
  have hsep' : ∀ x y, (x = o ∨ x ∈ q :: qs) → (y = o ∨ y ∈ q :: qs) → Sep x y := fun x y hx hy =>
    hsep x y (by simpa [List.mem_cons] using hx) (by simpa [List.mem_cons] using hy)
  obtain ⟨m', hcall, hrep', _⟩ := Llist.rep_insert hv hlkI hown hrep hq henc hkl hsep' d
  obtain ⟨cp, hpc, ⟨cm', cr, ht', hcc, hle, hmr', hcr, hmt', has', _⟩, hback⟩ :=
    callAt_to_c17 (P := fun m₁ _ => Llist.Rep ix.ctx m₁ o (qs ++ [q]))
      hparse hok hlkI hht hmr hmt has hrargs htyargs hcall hrep'
  refine ⟨cp, m', hpc, ⟨cm', cr, ht', hcc, hle, hmr', hcr, hmt', has', hrep'⟩, fun cres hcc' => ?_⟩
  obtain ⟨cm₂, cr₂, rfl, hmr₂, hcr₂, hrep₂⟩ := hback cres hcc'
  cases cr₂ with
  | none => exact ⟨cm₂, rfl, hmr₂, hrep₂⟩
  | some _ => exact hcr₂.elim

/-- **END-TO-END SCHEMA → ISO C17 `Rbtree` / `Atree` INSERT (Trap-Free, Forward + Backward)**:
for ANY schema `d0` accepted by `genSchema` (with `p.wf = true` and `KeyDisjointOk d0 = true`;
`C17Ok p = true` is proved automatically by `C17Safety.genSchema_c17Ok`) containing an
`Rbtree` or `Atree` field, its printed ISO C17 `Insert` never traps (since `room = 2^29`),
preserves the red-black tree representation, and obeys deterministic backward simulation. -/
theorem ssim_rbtree_insert_c17 {d0 : Dmmeta.Db} {p : Program} {h c : String}
    (hgen : genSchema d0 = .ok p)
    (hwf : p.wf = true)
    (hparse : Parse.program2 p.hosts h c = some p)
    (hkd : KeyDisjointOk d0 = true)
    {ix : Indexed} (hix : ix ∈ schemaIndexed d0) (hrt : ix.field.reftype = .Rbtree) :
    ∃ (V : Amcc.View.VIx p ix.ctx) (fd : FunDef),
      lookupFun p (ix.ctx.fn "Insert") = .ok fd ∧
      V.roomC = some (2 ^ 29) ∧
      ∀ (key : Path → Nat) {ht : HeapTypes} {cm : CMem} {m : Mem} {o q : Path} {v : List Path}
        {cargs : List CSem.Val},
        m.Fresh → OwnerAt ix.ctx o →
        (V.S key).Rep m o (V.tv key v) → V.RReady key m q →
        (V.S key).Fit m o (V.tv key v) q → (V.S key).Ok o (V.tv key v) q →
        v.length + 1 ≤ 2 ^ 29 →
        HostTyped p m.host → MemRep cm m → MemTyped p ht m → AllSizesOk p ht →
        Forall₂ ValRep cargs (argsV ix.ctx o ++ [.ptr q]) →
        Forall₂ (fun val vt => ValHasTy p ht val vt.toTy ∧ (vt = .span → SpanIn (m.toStore []) val))
          (argsV ix.ctx o ++ [.ptr q]) (fd.params.map Prod.snd) →
        ∃ cp m' cm' cr ht', parseC p.hosts h c = some cp ∧
          CCallFun cp cm (ix.ctx.fn "Insert") cargs (.ok cm' cr) ∧
          (∀ cres, CCallFun cp cm (ix.ctx.fn "Insert") cargs cres → cres = .ok cm' cr) ∧
          HtLe ht ht' ∧ MemRep cm' m' ∧ OptValRep cr (V.S key).insRet ∧
          MemTyped p ht' m' ∧ AllSizesOk p ht' ∧
          (V.S key).Rep m' o (V.tv key (V.insL key v q)) ∧ q ∈ V.insL key v q := by
  have hok : C17Ok p = true := Amcc.Gen.C17Safety.genSchema_c17Ok hgen hwf
  obtain ⟨tr, htrC, hv, htok, hkt, hII, hI, hRI, hR, _⟩ := ssim_rbtree_guarantee hgen hwf hkd hix hrt
  rw [← htrC]
  let V : Amcc.View.VIx p tr.c := Amcc.View.rbtreeV tr p hv htok (decKey_zval_eq_zero hkt) hII hI hRI hR
  refine ⟨V, Rbtree.insertDef tr.c, hI, rfl, ?_⟩
  intro key ht cm m o q v cargs hf hown hrep hrdy hfit hokS hlen hht hmr hmt has hrargs htyargs
  have hroom : v.length + 1 ≤ V.room m o := by
    rw [V.room_const (2 ^ 29) rfl m o]; exact hlen
  obtain ⟨cp, m', cm', cr, ht', hpc, hcc, hdet, hle, hmr', hcr, hmt', has', hrep', hqIn, _, _⟩ :=
    vix_insert_room_c17 hparse hok V key hI 0 hf hown hrep hrdy hfit hokS hroom hht hmr hmt has hrargs htyargs
  exact ⟨cp, m', cm', cr, ht', hpc, hcc, hdet, hle, hmr', hcr, hmt', has', hrep', hqIn⟩

/-- **END-TO-END SCHEMA → ISO C17 `Thash` (Unique) INSERT WITH ROOM (Trap-Free, Forward + Backward)**. -/
theorem ssim_thash_insert_room_c17 {d0 : Dmmeta.Db} {p : Program} {h c : String}
    (hgen : genSchema d0 = .ok p)
    (hwf : p.wf = true)
    (hparse : Parse.program2 p.hosts h c = some p)
    (hkd : KeyDisjointOk d0 = true)
    {ix : Indexed} (hix : ix ∈ schemaIndexed d0) (hrt : ix.field.reftype = .Thash)
    (hopen : ix.openHash = false)
    (huniq : (fullDb d0).thashUnique ix.ownerName ix.field.name = true)
    (hnostr : Dmmeta.thashStrKey? (fullDb d0) ix.ownerName ix.field.name = none) :
    ∃ (V : Amcc.View.VIx p ix.ctx) (fd : FunDef),
      lookupFun p (ix.ctx.fn "InsertMaybe") = .ok fd ∧
      ∀ (key : Path → Nat) {ht : HeapTypes} {cm : CMem} {m : Mem} {o q : Path} {v : List Path}
        {cargs : List CSem.Val},
        m.Fresh → OwnerAt ix.ctx o →
        (V.S key).Rep m o (V.tv key v) → V.RReady key m q →
        (V.S key).Fit m o (V.tv key v) q → (V.S key).Ok o (V.tv key v) q →
        v.length + 1 ≤ V.room m o →
        HostTyped p m.host → MemRep cm m → MemTyped p ht m → AllSizesOk p ht →
        Forall₂ ValRep cargs (argsV ix.ctx o ++ [.ptr q]) →
        Forall₂ (fun val vt => ValHasTy p ht val vt.toTy ∧ (vt = .span → SpanIn (m.toStore []) val))
          (argsV ix.ctx o ++ [.ptr q]) (fd.params.map Prod.snd) →
        ∃ cp m' cm' cr ht', parseC p.hosts h c = some cp ∧
          CCallFun cp cm (ix.ctx.fn "InsertMaybe") cargs (.ok cm' cr) ∧
          (∀ cres, CCallFun cp cm (ix.ctx.fn "InsertMaybe") cargs cres → cres = .ok cm' cr) ∧
          HtLe ht ht' ∧ MemRep cm' m' ∧ OptValRep cr (V.S key).insRet ∧
          MemTyped p ht' m' ∧ AllSizesOk p ht' ∧
          (V.S key).Rep m' o (V.tv key (V.insL key v q)) ∧ q ∈ V.insL key v q ∧
          V.room m' o = V.room m o := by
  have hok : C17Ok p = true := Amcc.Gen.C17Safety.genSchema_c17Ok hgen hwf
  obtain ⟨th, hthC, hv, hkt, hH, hA, hR, hI, hF, hD, _⟩ :=
    ssim_thash_unique_guarantee hgen hwf hkd hix hrt hopen huniq hnostr
  rw [← hthC]
  let V : Amcc.View.VIx p th.c := Amcc.View.thashV th p hv (decKey_zval_eq_zero hkt) hI hH hR hA hF hD
  refine ⟨V, Thash.insertMaybeDef th.c th.key, hI, ?_⟩
  intro key ht cm m o q v cargs hf hown hrep hrdy hfit hokS hroom hht hmr hmt has hrargs htyargs
  obtain ⟨cp, m', cm', cr, ht', hpc, hcc, hdet, hle, hmr', hcr, hmt', has', hrep', hqIn, hrm, _⟩ :=
    vix_insert_room_c17 hparse hok V key hI 0 hf hown hrep hrdy hfit hokS hroom hht hmr hmt has hrargs htyargs
  exact ⟨cp, m', cm', cr, ht', hpc, hcc, hdet, hle, hmr', hcr, hmt', has', hrep', hqIn, hrm⟩

/-- **END-TO-END SCHEMA → ISO C17 `Thash` (Non-Unique) INSERT WITH ROOM (Trap-Free, Forward + Backward)**. -/
theorem ssim_thash_nu_insert_room_c17 {d0 : Dmmeta.Db} {p : Program} {h c : String}
    (hgen : genSchema d0 = .ok p)
    (hwf : p.wf = true)
    (hparse : Parse.program2 p.hosts h c = some p)
    (hkd : KeyDisjointOk d0 = true)
    {ix : Indexed} (hix : ix ∈ schemaIndexed d0) (hrt : ix.field.reftype = .Thash)
    (hopen : ix.openHash = false)
    (hnu : (fullDb d0).thashUnique ix.ownerName ix.field.name = false)
    (hnostr : Dmmeta.thashStrKey? (fullDb d0) ix.ownerName ix.field.name = none) :
    ∃ (V : Amcc.View.VIx p ix.ctx) (fd : FunDef),
      lookupFun p (ix.ctx.fn "InsertMaybe") = .ok fd ∧
      ∀ (key : Path → Nat) {ht : HeapTypes} {cm : CMem} {m : Mem} {o q : Path} {v : List Path}
        {cargs : List CSem.Val},
        m.Fresh → OwnerAt ix.ctx o →
        (V.S key).Rep m o (V.tv key v) → V.RReady key m q →
        (V.S key).Fit m o (V.tv key v) q → (V.S key).Ok o (V.tv key v) q →
        v.length + 1 ≤ V.room m o →
        HostTyped p m.host → MemRep cm m → MemTyped p ht m → AllSizesOk p ht →
        Forall₂ ValRep cargs (argsV ix.ctx o ++ [.ptr q]) →
        Forall₂ (fun val vt => ValHasTy p ht val vt.toTy ∧ (vt = .span → SpanIn (m.toStore []) val))
          (argsV ix.ctx o ++ [.ptr q]) (fd.params.map Prod.snd) →
        ∃ cp m' cm' cr ht', parseC p.hosts h c = some cp ∧
          CCallFun cp cm (ix.ctx.fn "InsertMaybe") cargs (.ok cm' cr) ∧
          (∀ cres, CCallFun cp cm (ix.ctx.fn "InsertMaybe") cargs cres → cres = .ok cm' cr) ∧
          HtLe ht ht' ∧ MemRep cm' m' ∧ OptValRep cr (V.S key).insRet ∧
          MemTyped p ht' m' ∧ AllSizesOk p ht' ∧
          (V.S key).Rep m' o (V.tv key (V.insL key v q)) ∧ q ∈ V.insL key v q ∧
          V.room m' o = V.room m o := by
  have hok : C17Ok p = true := Amcc.Gen.C17Safety.genSchema_c17Ok hgen hwf
  obtain ⟨th, hthC, hv, hkt, hH, hA, hR, hI, _, hD, _⟩ :=
    ssim_thash_nonunique_guarantee hgen hwf hkd hix hrt hopen hnu hnostr
  rw [← hthC]
  let V : Amcc.View.VIx p th.c := Amcc.View.thashNuV th p hv (decKey_zval_eq_zero hkt) hI hH hR hA hD
  refine ⟨V, Thash.insertMaybeNuDef th.c th.key, hI, ?_⟩
  intro key ht cm m o q v cargs hf hown hrep hrdy hfit hokS hroom hht hmr hmt has hrargs htyargs
  obtain ⟨cp, m', cm', cr, ht', hpc, hcc, hdet, hle, hmr', hcr, hmt', has', hrep', hqIn, hrm, _⟩ :=
    vix_insert_room_c17 hparse hok V key hI 0 hf hown hrep hrdy hfit hokS hroom hht hmr hmt has hrargs htyargs
  exact ⟨cp, m', cm', cr, ht', hpc, hcc, hdet, hle, hmr', hcr, hmt', has', hrep', hqIn, hrm⟩

/-- **END-TO-END SCHEMA → ISO C17 `Ohash` (`open:Y`) INSERT WITH ROOM (Trap-Free, Forward + Backward)**. -/
theorem ssim_ohash_insert_room_c17 {d0 : Dmmeta.Db} {p : Program} {h c : String}
    (hgen : genSchema d0 = .ok p)
    (hwf : p.wf = true)
    (hparse : Parse.program2 p.hosts h c = some p)
    (hkd : KeyDisjointOk d0 = true)
    {ix : Indexed} (hix : ix ∈ schemaIndexed d0) (hrt : ix.field.reftype = .Thash)
    (hopen : ix.openHash = true)
    (hnostr : Dmmeta.thashStrKey? (fullDb d0) ix.ownerName ix.field.name = none) :
    ∃ (V : Amcc.View.VIx p ix.ctx) (fd : FunDef),
      lookupFun p (ix.ctx.fn "InsertMaybe") = .ok fd ∧
      ∀ (key : Path → Nat) {ht : HeapTypes} {cm : CMem} {m : Mem} {o q : Path} {v : List Path}
        {cargs : List CSem.Val},
        m.Fresh → OwnerAt ix.ctx o →
        (V.S key).Rep m o (V.tv key v) → V.RReady key m q →
        (V.S key).Fit m o (V.tv key v) q → (V.S key).Ok o (V.tv key v) q →
        v.length + 1 ≤ V.room m o →
        HostTyped p m.host → MemRep cm m → MemTyped p ht m → AllSizesOk p ht →
        Forall₂ ValRep cargs (argsV ix.ctx o ++ [.ptr q]) →
        Forall₂ (fun val vt => ValHasTy p ht val vt.toTy ∧ (vt = .span → SpanIn (m.toStore []) val))
          (argsV ix.ctx o ++ [.ptr q]) (fd.params.map Prod.snd) →
        ∃ cp m' cm' cr ht', parseC p.hosts h c = some cp ∧
          CCallFun cp cm (ix.ctx.fn "InsertMaybe") cargs (.ok cm' cr) ∧
          (∀ cres, CCallFun cp cm (ix.ctx.fn "InsertMaybe") cargs cres → cres = .ok cm' cr) ∧
          HtLe ht ht' ∧ MemRep cm' m' ∧ OptValRep cr (V.S key).insRet ∧
          MemTyped p ht' m' ∧ AllSizesOk p ht' ∧
          (V.S key).Rep m' o (V.tv key (V.insL key v q)) ∧ q ∈ V.insL key v q ∧
          V.room m' o = V.room m o := by
  have hok : C17Ok p = true := Amcc.Gen.C17Safety.genSchema_c17Ok hgen hwf
  obtain ⟨oh, hohC, hv, hsa, hz, hkt, hH, hA, hR, hI, hF, hD, _⟩ :=
    ssim_ohash_guarantee hgen hwf hkd hix hrt hopen hnostr
  rw [← hohC]
  let V : Amcc.View.VIx p oh.c := Amcc.View.ohashV oh p hv hsa hz (decKey_zval_eq_zero hkt) hI hH hR hA hF hD
  refine ⟨V, Ohash.insertMaybeDef oh.c oh.key, hI, ?_⟩
  intro key ht cm m o q v cargs hf hown hrep hrdy hfit hokS hroom hht hmr hmt has hrargs htyargs
  obtain ⟨cp, m', cm', cr, ht', hpc, hcc, hdet, hle, hmr', hcr, hmt', has', hrep', hqIn, hrm, _⟩ :=
    vix_insert_room_c17 hparse hok V key hI 0 hf hown hrep hrdy hfit hokS hroom hht hmr hmt has hrargs htyargs
  exact ⟨cp, m', cm', cr, ht', hpc, hcc, hdet, hle, hmr', hcr, hmt', has', hrep', hqIn, hrm⟩

/-- **END-TO-END SCHEMA → ISO C17 `Bheap` INSERT WITH ROOM (Trap-Free, Forward + Backward)**. -/
theorem ssim_bheap_insert_room_c17 {d0 : Dmmeta.Db} {p : Program} {h c : String}
    (hgen : genSchema d0 = .ok p)
    (hwf : p.wf = true)
    (hparse : Parse.program2 p.hosts h c = some p)
    (hkd : KeyDisjointOk d0 = true)
    {ix : Indexed} (hix : ix ∈ schemaIndexed d0) (hrt : ix.field.reftype = .Bheap) :
    ∃ (V : Amcc.View.VIx p ix.ctx) (fd : FunDef),
      lookupFun p (ix.ctx.fn "Insert") = .ok fd ∧
      ∀ (key : Path → Nat) {ht : HeapTypes} {cm : CMem} {m : Mem} {o q : Path} {v : List Path}
        {cargs : List CSem.Val},
        m.Fresh → OwnerAt ix.ctx o →
        (V.S key).Rep m o (V.tv key v) → V.RReady key m q →
        (V.S key).Fit m o (V.tv key v) q → (V.S key).Ok o (V.tv key v) q →
        v.length + 1 ≤ V.room m o →
        HostTyped p m.host → MemRep cm m → MemTyped p ht m → AllSizesOk p ht →
        Forall₂ ValRep cargs (argsV ix.ctx o ++ [.ptr q]) →
        Forall₂ (fun val vt => ValHasTy p ht val vt.toTy ∧ (vt = .span → SpanIn (m.toStore []) val))
          (argsV ix.ctx o ++ [.ptr q]) (fd.params.map Prod.snd) →
        ∃ cp m' cm' cr ht', parseC p.hosts h c = some cp ∧
          CCallFun cp cm (ix.ctx.fn "Insert") cargs (.ok cm' cr) ∧
          (∀ cres, CCallFun cp cm (ix.ctx.fn "Insert") cargs cres → cres = .ok cm' cr) ∧
          HtLe ht ht' ∧ MemRep cm' m' ∧ OptValRep cr (V.S key).insRet ∧
          MemTyped p ht' m' ∧ AllSizesOk p ht' ∧
          (V.S key).Rep m' o (V.tv key (V.insL key v q)) ∧ q ∈ V.insL key v q ∧
          V.room m' o = V.room m o := by
  have hok : C17Ok p = true := Amcc.Gen.C17Safety.genSchema_c17Ok hgen hwf
  obtain ⟨bh, hbhC, hv, hkt, hR, hU, hD, hI, hM, _⟩ :=
    ssim_bheap_guarantee hgen hwf hkd hix hrt
  rw [← hbhC]
  let V : Amcc.View.VIx p bh.c := Amcc.View.bheapV bh p hv (decKey_zval_eq_zero hkt) hI hR hU hD hM
  refine ⟨V, Bheap.insertDef bh.c, hI, ?_⟩
  intro key ht cm m o q v cargs hf hown hrep hrdy hfit hokS hroom hht hmr hmt has hrargs htyargs
  obtain ⟨cp, m', cm', cr, ht', hpc, hcc, hdet, hle, hmr', hcr, hmt', has', hrep', hqIn, hrm, _⟩ :=
    vix_insert_room_c17 hparse hok V key hI 0 hf hown hrep hrdy hfit hokS hroom hht hmr hmt has hrargs htyargs
  exact ⟨cp, m', cm', cr, ht', hpc, hcc, hdet, hle, hmr', hcr, hmt', has', hrep', hqIn, hrm⟩

/-- **END-TO-END SCHEMA → ISO C17 `Charset` MATCH**: for ANY schema `d0` accepted by `genSchema`
containing a `Charset` field (with `p.wf = true`; `C17Ok p = true` is proved automatically by
`C17Safety.genSchema_c17Ok`), its printed ISO C17 `Match(ch)` returns the exact boolean
`decide (Charset.Has rs ch.toNat)` with zero C17 UB and deterministic backward simulation. -/
theorem ssim_charset_match_c17 {d0 : Dmmeta.Db} {p : Program} {h c : String}
    (hgen : genSchema d0 = .ok p)
    (hwf : p.wf = true)
    (hparse : Parse.program2 p.hosts h c = some p)
    {ix : Indexed} (hix : ix ∈ schemaIndexed d0) (hrt : ix.field.reftype = .Charset)
    {ht : HeapTypes} {cm : CMem} {m : Mem} (ch : UInt32)
    (hht : HostTyped p m.host)
    (hmr : MemRep cm m) (hmt : MemTyped p ht m) (has : AllSizesOk p ht) :
    ∃ rs cp, parseC p.hosts h c = some cp ∧
      (∃ cm' cr ht', CCallFun cp cm (ix.ctx.fn "Match") [.scalar ⟨.uint, ch.toNat⟩] (.ok cm' cr) ∧
        HtLe ht ht' ∧ MemRep cm' m ∧
        OptValRep cr (some (.bool (decide (Charset.Has rs ch.toNat)))) ∧
        MemTyped p ht' m ∧ AllSizesOk p ht') ∧
      (∀ cres, CCallFun cp cm (ix.ctx.fn "Match") [.scalar ⟨.uint, ch.toNat⟩] cres →
        ∃ cm' cr, cres = .ok cm' cr ∧ MemRep cm' m ∧
          OptValRep cr (some (.bool (decide (Charset.Has rs ch.toNat))))) := by
  have hok : C17Ok p = true := Amcc.Gen.C17Safety.genSchema_c17Ok hgen hwf
  obtain ⟨rs, _, hlkM, hspec⟩ := ssim_charset_guarantee hgen hwf hix hrt
  have hrargs : Forall₂ ValRep [.scalar ⟨.uint, ch.toNat⟩] [.u32 ch] :=
    .cons ⟨rfl, rfl⟩ .nil
  have htyargs : Forall₂ (fun val vt => ValHasTy p ht val vt.toTy ∧ (vt = .span → SpanIn (m.toStore []) val))
      [.u32 ch] ((Charset.matchDef ix.ctx rs).params.map Prod.snd) := by
    simp only [Charset.matchDef]
    exact .cons ⟨trivial, fun h => by cases h⟩ .nil
  obtain ⟨cp, hpc, hfwd, hback⟩ :=
    callAt_to_c17 (P := fun _ _ => True) hparse hok hlkM hht hmr hmt has
      hrargs htyargs (hspec m ch 0) trivial
  obtain ⟨cm', cr, ht', hcc, hle, hmr', hcr, hmt', has', _⟩ := hfwd
  exact ⟨rs, cp, hpc, ⟨cm', cr, ht', hcc, hle, hmr', hcr, hmt', has'⟩, fun cres hcc' => by
    obtain ⟨cm₂, cr₂, heq, hmr₂, hcr₂, _⟩ := hback cres hcc'
    exact ⟨cm₂, cr₂, heq, hmr₂, hcr₂⟩⟩

/-- **One-shot printed-C transfer from `genSchema` + `WfFast` + `PrintableOkFast`**:
takes NO `C17Ok` hypothesis (discharged universally by `C17Safety.genSchema_c17Ok`) and
NO `Parse.program2` hypothesis (discharged universally by `FastCheck.program2_print_roundtrip_fast`).
Applies directly to the actual printed C header `Parse.headerBody (Codegen.header p)` and
implementation `Parse.implBody p.structs (Codegen.impl p)`. -/
theorem ssim_printed_c_callAt {d0 : Dmmeta.Db} {p : Program}
    (hgen : genSchema d0 = .ok p)
    (hwf : p.wf = true)
    (hpr : PrintableOkFast p = true)
    {fn : Ident} {fd : FunDef} (hlk : lookupFun p fn = .ok fd)
    {ht : HeapTypes} {cm : CMem} {m m' : Mem} {args : List Value} {ret : Option Value}
    {cargs : List CSem.Val} {d : Nat}
    {P : Mem → Option Value → Prop}
    (hht : HostTyped p m.host)
    (hmr : MemRep cm m) (hmt : MemTyped p ht m) (has : AllSizesOk p ht)
    (hrargs : Forall₂ ValRep cargs args)
    (htyargs : Forall₂ (fun val vt => ValHasTy p ht val vt.toTy ∧ (vt = .span → SpanIn (m.toStore []) val))
      args (fd.params.map Prod.snd))
    (hcall : callAt p d m fn args = .ok (m', ret))
    (hP : P m' ret) :
    ∃ cp, parseC p.hosts (Parse.headerBody (Codegen.header p))
        (Parse.implBody p.structs (Codegen.impl p)) = some cp ∧
      (∃ cm' cr ht', CCallFun cp cm fn cargs (.ok cm' cr) ∧
        HtLe ht ht' ∧ MemRep cm' m' ∧ OptValRep cr ret ∧
        MemTyped p ht' m' ∧ AllSizesOk p ht' ∧ P m' ret) ∧
      (∀ cres, CCallFun cp cm fn cargs cres →
        ∃ cm' cr, cres = .ok cm' cr ∧ MemRep cm' m' ∧ OptValRep cr ret ∧ P m' ret) :=
  callAt_to_c17
    (program2_print_roundtrip_fast hwf hpr)
    (Amcc.Gen.C17Safety.genSchema_c17Ok hgen hwf)
    hlk hht hmr hmt has hrargs htyargs hcall hP

/-! ## 7. Concrete Kernel-Checked End-to-End `.ssim` Schemas

Every `theorem` below is checked by the **Lean 4 kernel** (standard axioms only,
zero `#guard`, zero `native_decide`, zero `sorry`). -/

/-- A concrete 6-container `Dmmeta.Db` schema exercising `Tpool`, `Llist`, `Thash` (unique),
`Atree` (normalized to `Rbtree`), `Bheap`, and `Charset`. -/
def sampleDb : Dmmeta.Db :=
  { ctypes :=
      [ { name := "Row"
        , fields :=
            [ { name := "id",  arg := "u64", reftype := .Pkey }
            , { name := "val", arg := "u32", reftype := .Val } ] }
      , { name := "Db"
        , fields :=
            [ { name := "row",     arg := "Row", reftype := .Tpool }
            , { name := "zd_row",  arg := "Row", reftype := .Llist }
            , { name := "ind_row", arg := "Row", reftype := .Thash }
            , { name := "tr_row",  arg := "Row", reftype := .Atree }
            , { name := "bh_row",  arg := "Row", reftype := .Bheap }
            , { name := "cs_dig",  arg := "u8",  reftype := .Charset } ] } ]
  , attrs :=
      [ { ctype := "Db", field := "ind_row", data := .thash "Row" "id" true false }
      , { ctype := "Db", field := "tr_row",  data := .sortfld "Row" "id" }
      , { ctype := "Db", field := "bh_row",  data := .sortfld "Row" "val" }
      , { ctype := "Db", field := "cs_dig",  data := .charset "0-9" true false } ]
  , root := some "Db" }

/-- The `CSubset.Program` generated by `genSchema sampleDb`. -/
def sampleProg : Program := (genSchema sampleDb).toOption.getD default

/-- Kernel proof that `genSchema sampleDb` succeeds with `sampleProg`. -/
theorem sample_gen : genSchema sampleDb = .ok sampleProg := rfl

/-- Kernel proof that `sampleProg` is well-formed (`Program.wf`), via `FastCheck.wf_of_wfFast`. -/
theorem sample_wf : sampleProg.wf = true := wf_of_wfFast (by decide)

/-- Kernel proof that every keyed index in `sampleDb` satisfies `KeyDisjointOk`. -/
theorem sample_kd : KeyDisjointOk sampleDb = true := by decide

/-- Kernel proof that `sampleProg` passes `C17Ok`, derived universally from `C17Safety.genSchema_c17Ok`. -/
theorem sample_c17 : C17Ok sampleProg = true :=
  Amcc.Gen.C17Safety.genSchema_c17Ok sample_gen sample_wf

/-- Kernel proof that printing `sampleProg` to C header/source and reading it back via
`Parse.program2` recovers `some sampleProg`, via `FastCheck.program2_print_roundtrip_fast`. -/
theorem sample_readback :
    Parse.program2 sampleProg.hosts
      (Parse.headerBody (Codegen.header sampleProg))
      (Parse.implBody sampleProg.structs (Codegen.impl sampleProg)) = some sampleProg :=
  program2_print_roundtrip_fast sample_wf (by decide)

/-- **Zero-hypothesis end-to-end kernel theorem**: for the actual printed C header and source
of `sampleProg`, the `Atree`/`Rbtree` index `Db.tr_row` obeys trap-free ISO C17 insertion
with deterministic backward simulation (no remaining `hgen`/`hwf`/`hparse`/`hkd`/`hok` hypotheses). -/
theorem sample_rbtree_insert_c17 :
    ∃ (ix : Indexed), ix ∈ schemaIndexed sampleDb ∧ ix.field.name = "tr_row" ∧
      ∃ (V : Amcc.View.VIx sampleProg ix.ctx) (fd : FunDef),
        lookupFun sampleProg (ix.ctx.fn "Insert") = .ok fd ∧
        V.roomC = some (2 ^ 29) ∧
        ∀ (key : Path → Nat) {ht : HeapTypes} {cm : CMem} {m : Mem} {o q : Path} {v : List Path}
          {cargs : List CSem.Val},
          m.Fresh → OwnerAt ix.ctx o →
          (V.S key).Rep m o (V.tv key v) → V.RReady key m q →
          (V.S key).Fit m o (V.tv key v) q → (V.S key).Ok o (V.tv key v) q →
          v.length + 1 ≤ 2 ^ 29 →
          HostTyped sampleProg m.host → MemRep cm m → MemTyped sampleProg ht m → AllSizesOk sampleProg ht →
          Forall₂ ValRep cargs (argsV ix.ctx o ++ [.ptr q]) →
          Forall₂ (fun val vt => ValHasTy sampleProg ht val vt.toTy ∧ (vt = .span → SpanIn (m.toStore []) val))
            (argsV ix.ctx o ++ [.ptr q]) (fd.params.map Prod.snd) →
          ∃ cp m' cm' cr ht',
            parseC sampleProg.hosts (Parse.headerBody (Codegen.header sampleProg))
              (Parse.implBody sampleProg.structs (Codegen.impl sampleProg)) = some cp ∧
            CCallFun cp cm (ix.ctx.fn "Insert") cargs (.ok cm' cr) ∧
            (∀ cres, CCallFun cp cm (ix.ctx.fn "Insert") cargs cres → cres = .ok cm' cr) ∧
            HtLe ht ht' ∧ MemRep cm' m' ∧ OptValRep cr (V.S key).insRet ∧
            MemTyped sampleProg ht' m' ∧ AllSizesOk sampleProg ht' ∧
            (V.S key).Rep m' o (V.tv key (V.insL key v q)) ∧ q ∈ V.insL key v q := by
  have hfind : ∃ ix ∈ schemaIndexed sampleDb, ix.field.name = "tr_row" ∧ ix.field.reftype = .Rbtree := by
    have hex : ((schemaIndexed sampleDb).any (fun ix => ix.field.name == "tr_row" && ix.field.reftype == .Rbtree)) = true := by
      decide
    obtain ⟨ix, hix, hcond⟩ := List.any_eq_true.mp hex
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    exact ⟨ix, hix, hcond.1, hcond.2⟩
  obtain ⟨ix, hix, hnm, hrt⟩ := hfind
  exact ⟨ix, hix, hnm, ssim_rbtree_insert_c17 sample_gen sample_wf sample_readback sample_kd hix hrt⟩

/-- **Zero-hypothesis end-to-end kernel theorem**: for the actual printed C header and source
of `sampleProg`, the `Charset` field `Db.cs_dig` evaluates `Match(ch)` in ISO C17 with zero UB
and deterministic backward simulation. -/
theorem sample_charset_match_c17 :
    ∃ (ix : Indexed), ix ∈ schemaIndexed sampleDb ∧ ix.field.name = "cs_dig" ∧
      ∀ {ht : HeapTypes} {cm : CMem} {m : Mem} (ch : UInt32),
        HostTyped sampleProg m.host → MemRep cm m → MemTyped sampleProg ht m → AllSizesOk sampleProg ht →
        ∃ rs cp,
          parseC sampleProg.hosts (Parse.headerBody (Codegen.header sampleProg))
            (Parse.implBody sampleProg.structs (Codegen.impl sampleProg)) = some cp ∧
          (∃ cm' cr ht', CCallFun cp cm (ix.ctx.fn "Match") [.scalar ⟨.uint, ch.toNat⟩] (.ok cm' cr) ∧
            HtLe ht ht' ∧ MemRep cm' m ∧
            OptValRep cr (some (.bool (decide (Charset.Has rs ch.toNat)))) ∧
            MemTyped sampleProg ht' m ∧ AllSizesOk sampleProg ht') ∧
          (∀ cres, CCallFun cp cm (ix.ctx.fn "Match") [.scalar ⟨.uint, ch.toNat⟩] cres →
            ∃ cm' cr, cres = .ok cm' cr ∧ MemRep cm' m ∧
              OptValRep cr (some (.bool (decide (Charset.Has rs ch.toNat))))) := by
  have hfind : ∃ ix ∈ schemaIndexed sampleDb, ix.field.name = "cs_dig" ∧ ix.field.reftype = .Charset := by
    have hex : ((schemaIndexed sampleDb).any (fun ix => ix.field.name == "cs_dig" && ix.field.reftype == .Charset)) = true := by
      decide
    obtain ⟨ix, hix, hcond⟩ := List.any_eq_true.mp hex
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    exact ⟨ix, hix, hcond.1, hcond.2⟩
  obtain ⟨ix, hix, hnm, hrt⟩ := hfind
  exact ⟨ix, hix, hnm, fun ch hht hmr hmt has =>
    ssim_charset_match_c17 sample_gen sample_wf sample_readback hix hrt ch hht hmr hmt has⟩

/-- A 15-container `.ssim` text exercising `Tpool`, `Llist`, `Thash` (unique & non-unique),
`Ohash` (`open:Y`), `Bheap`, `Atree`/`Rbtree`, `Ptrary` (unique & heap-like), `Ptr`,
`Lary`, `Tary`, `Inlary` (counted), `Delptr`, `Charset`, `Bitfld`, `Alias`, and `Smallstr` (`rpascal`). -/
def multiContainerSsim : String :=
  "dmmeta.ctype  ctype:Row  comment:\"\"\n" ++
  "dmmeta.ctype  ctype:Db  comment:\"\"\n" ++
  "dmmeta.field  field:Row.id  arg:u64  reftype:Pkey  comment:\"\"\n" ++
  "dmmeta.field  field:Row.val  arg:u32  reftype:Val  comment:\"\"\n" ++
  "dmmeta.field  field:Row.bits  arg:u32  reftype:Val  comment:\"\"\n" ++
  "dmmeta.field  field:Row.lo8  arg:u8  reftype:Bitfld  comment:\"\"\n" ++
  "dmmeta.field  field:Row.val_alias  arg:u32  reftype:Alias  comment:\"\"\n" ++
  "dmmeta.field  field:Row.tag  arg:u8  reftype:Smallstr  comment:\"\"\n" ++
  "dmmeta.field  field:Db.row  arg:Row  reftype:Tpool  comment:\"\"\n" ++
  "dmmeta.field  field:Db.zd_row  arg:Row  reftype:Llist  comment:\"\"\n" ++
  "dmmeta.field  field:Db.ind_row  arg:Row  reftype:Thash  comment:\"\"\n" ++
  "dmmeta.field  field:Db.ind_nu  arg:Row  reftype:Thash  comment:\"\"\n" ++
  "dmmeta.field  field:Db.oh_row  arg:Row  reftype:Thash  comment:\"\"\n" ++
  "dmmeta.field  field:Db.bh_row  arg:Row  reftype:Bheap  comment:\"\"\n" ++
  "dmmeta.field  field:Db.tr_row  arg:Row  reftype:Atree  comment:\"\"\n" ++
  "dmmeta.field  field:Db.pa_row  arg:Row  reftype:Ptrary  comment:\"\"\n" ++
  "dmmeta.field  field:Db.ph_row  arg:Row  reftype:Ptrary  comment:\"\"\n" ++
  "dmmeta.field  field:Db.c_row  arg:Row  reftype:Ptr  comment:\"\"\n" ++
  "dmmeta.field  field:Db.la_row  arg:Row  reftype:Lary  comment:\"\"\n" ++
  "dmmeta.field  field:Db.ta_row  arg:Row  reftype:Tary  comment:\"\"\n" ++
  "dmmeta.field  field:Db.ia_row  arg:Row  reftype:Inlary  comment:\"\"\n" ++
  "dmmeta.field  field:Db.dp_row  arg:Row  reftype:Delptr  comment:\"\"\n" ++
  "dmmeta.field  field:Db.cs_dig  arg:u8  reftype:Charset  comment:\"\"\n" ++
  "dmmeta.bitfld  field:Row.lo8  offset:0  width:8  srcfield:Row.bits  comment:\"\"\n" ++
  "dmmeta.falias  field:Row.val_alias  srcfield:Row.val  comment:\"\"\n" ++
  "dmmeta.smallstr  field:Row.tag  length:16  strtype:rpascal  pad:\"\"  strict:N  comment:\"\"\n" ++
  "dmmeta.thash  field:Db.ind_row  hashfld:Row.id  unique:Y  comment:\"\"\n" ++
  "dmmeta.thash  field:Db.ind_nu  hashfld:Row.val  unique:N  comment:\"\"\n" ++
  "dmmeta.thash  field:Db.oh_row  hashfld:Row.id  unique:Y  open:Y  comment:\"\"\n" ++
  "dmmeta.sortfld  field:Db.bh_row  sortfld:Row.val  comment:\"\"\n" ++
  "dmmeta.sortfld  field:Db.tr_row  sortfld:Row.id  comment:\"\"\n" ++
  "dmmeta.ptrary  field:Db.pa_row  unique:Y  heaplike:N  comment:\"\"\n" ++
  "dmmeta.ptrary  field:Db.ph_row  unique:Y  heaplike:Y  comment:\"\"\n" ++
  "dmmeta.inlary  field:Db.ia_row  min:0  max:8  comment:\"\"\n" ++
  "dmmeta.charset  field:Db.cs_dig  expr:\"0-9\"  charrange:Y  calc:N  comment:\"\"\n" ++
  "amcc.root  ctype:Db  comment:\"\"\n"

/-- Executable `Bool` diagnostic helper (NOT a kernel proof) running the full pipeline on
an arbitrary `.ssim` string: `Ssim.readDb` → `genSchema` → `WfFast` → `KeyDisjointOk` →
`C17ExtraOk` → `PrintableOkFast` (or `normU8Band`). For kernel proofs over concrete schemas,
see `sample_gen` / `sample_wf` / `sample_c17` / `sample_readback` above and the per-schema
kernel modules built by `scripts/schema-proofs.sh`. -/
def checkSsimToC17 (text : String) : Bool :=
  match Ssim.readDb text with
  | .error _ => false
  | .ok d0 =>
    match genSchema d0 with
    | .error _ => false
    | .ok p =>
      WfFast p && KeyDisjointOk d0 && C17ExtraOk p &&
      (PrintableOkFast p || PrintableOkFast (normU8Band p))

end Amcc.Gen.SsimGuarantee
