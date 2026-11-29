import Amcc.Codegen.CRep
import Amcc.Logic.Basic
import Amcc.Templates.ArrayTableInsert
import Amcc.Codegen.PrintChecks
import Amcc.CSubset.SpanChecks

/-!
# Full `CSubset` → ISO C17 Compilation & Semantic Transfer Theorem

Proves that any printed C program accepted by AMCC's verified read-back checker
`Parse.program2` (and satisfying the decidable C17-safety check `C17Ok`)
implements `CSubset` operational semantics (`execStmt`, `callAt`, `callFun`,
`runProgram`, `runCalls`) under the formal ISO C17 operational semantics
(`Codegen.CSem`) with **zero C17 undefined behavior** and **full determinism**:

1. **Decidable C17 safety (`C17Ok`)**: extends `Program.wf` with the three
   exact C17 conditions that `CSubset.Wf` did not check:
   - `forN`/`forW` loop bounds are `< 2^32`, distinct from the loop variable,
     and unassigned in the loop body (closing the `Wf.checkStmt` gap where C17
     re-evaluates the bound on every iteration and writes `x = 0u` before the
     first test);
   - literal array subscripts and `amcc_alloc_n` counts fit in `uint32_t`;
   - `freeSpanSafe`: no function holding a live `amcc_span` local can free a
     heap block whose layout contains a `uint8_t[k]` array.
2. **Statement, loop, and call refinement (`resolveS_refines`,
   `resolveC_callAt_refines`, `resolveC_callFun_refines`,
   `resolveC_runProgram_refines`, `resolveC_runCalls_refines`)**: proves
   forward simulation from `CSubset` into `CSem` for ANY parsed C17 program
   `cp` with `resolveC cp = some p`.
3. **Printed-C compilation & backward simulation (`printed_c_refines_callFun`,
   `printed_c_backward_callFun`, `printed_c_refines_runProgram`,
   `printed_c_refines_runCalls`)**: composes `Parse.program2 = parseC >>= resolveC`
   with forward simulation and `CSem` determinism (`cCallFun_det`), removing
   `Print.lean` from the trusted computing base.
4. **Semantic transfer (`transfer_callAt_to_c17`, `transfer_arrayTable_to_c17`)**:
   transfers every `Amcc.Logic.callAt` / `View` / `Gen` / `ArrayTable` theorem
   directly to the printed ISO C17 code.
-/

namespace Codegen
namespace CCompileProof

open CSubset Parse IntC SpanC CSem CRep

/-! ## Decidable C17 safety check (`C17Ok`) -/

/-- Whether type `t` contains a `uint8_t[k]` array (the only memory object an
`amcc_span` can point into), given the table of already-processed structs. -/
def tyHasU8ArrTbl (tbl : List (Ident × Bool)) : Ty → Bool
  | .arr (.scalar .u8) _ => true
  | .arr t _             => tyHasU8ArrTbl tbl t
  | .strct nm            => ((tbl.find? (·.1 == nm)).map Prod.snd).getD true
  | _                    => false

/-- Forward pass over `structs` computing for each struct whether its layout
contains any `uint8_t[k]` array. -/
def buildU8ArrTbl (ss : List StructDef) : List (Ident × Bool) :=
  ss.foldl (fun tbl sd =>
    let has := sd.fields.any (fun fv => tyHasU8ArrTbl tbl fv.2)
    tbl ++ [(sd.name, has)]) []

/-- Whether statement `s` may free a heap block whose type contains a `uint8_t[k]`
array (directly or via a callee in `ftbl`). -/
def stmtMayFreeU8 (u8tbl : List (Ident × Bool)) (ftbl : List (Ident × Bool)) : Stmt → Bool
  | .free _ t        => tyHasU8ArrTbl u8tbl t
  | .call _ f _      => ((ftbl.find? (·.1 == f)).map Prod.snd).getD true
  | .seq a b         => stmtMayFreeU8 u8tbl ftbl a || stmtMayFreeU8 u8tbl ftbl b
  | .cond _ a b      => stmtMayFreeU8 u8tbl ftbl a || stmtMayFreeU8 u8tbl ftbl b
  | .forN _ _ b      => stmtMayFreeU8 u8tbl ftbl b
  | .forW _ _ _ b    => stmtMayFreeU8 u8tbl ftbl b
  | _                => false

/-- Forward pass over `p.funs` computing for each function whether calling it
may free a heap block containing a `uint8_t[k]` array. -/
def buildFreeU8Tbl (p : Program) : List (Ident × Bool) :=
  let u8tbl := buildU8ArrTbl p.structs
  p.funs.foldl (fun ftbl fd =>
    ftbl ++ [(fd.name, stmtMayFreeU8 u8tbl ftbl fd.body)]) []

/-- Whether function `fd` has any `amcc_span` parameter or local variable. -/
def funHasSpan (fd : FunDef) : Bool :=
  fd.params.any (fun p => p.2 == .span) || fd.locals.any (fun l => l.ty == .span)

/-- No function holding a `ValTy.span` local/parameter can free (directly or
transitively) a heap block whose type contains a `uint8_t[k]` array. -/
def freeSpanSafe (p : Program) : Bool :=
  let ftbl := buildFreeU8Tbl p
  p.funs.all fun fd =>
    !(funHasSpan fd && ((ftbl.find? (·.1 == fd.name)).map Prod.snd).getD true)

/-- Every `forN`/`forW` loop bound fits in `uint32_t`, is distinct from the loop
variable, and is not assigned in the loop body. -/
def stmtLoopOk : Stmt → Bool
  | .seq a b       => stmtLoopOk a && stmtLoopOk b
  | .cond _ a b    => stmtLoopOk a && stmtLoopOk b
  | .forN x b body =>
    (match b with
     | .lit n => decide (n < 2 ^ 32)
     | .var n => n != x && !(Wf.Stmt.assigns body).contains n) &&
    stmtLoopOk body
  | .forW x b _ body =>
    (match b with
     | .lit n => decide (n < 2 ^ 32)
     | .var n => n != x && !(Wf.Stmt.assigns body).contains n) &&
    stmtLoopOk body
  | _ => true

/-- Every literal array subscript and literal `amcc_alloc_n` count in `s` fits
in `uint32_t`. -/
def stmtIdxOk : Stmt → Bool
  | .skip | .ret none | .trap _ | .free _ _ => true
  | .assign l e            => lvalIdxOk l && exprIdxOk e
  | .seq a b               => stmtIdxOk a && stmtIdxOk b
  | .cond c a b            => exprIdxOk c && stmtIdxOk a && stmtIdxOk b
  | .forN _ _ body         => stmtIdxOk body
  | .forW _ _ g body       => exprIdxOk g && stmtIdxOk body
  | .ret (some e)          => exprIdxOk e
  | .call _ _ args         => args.all exprIdxOk
  | .host _ _ args         => args.all exprIdxOk
  | .alloc _ _ (some (.lit k)) => decide (k < 2 ^ 32)
  | .alloc _ _ _           => true

/-- **Decidable C17 safety check** on a `CSubset.Program`. -/
def C17Ok (p : Program) : Bool :=
  p.wf &&
  freeSpanSafe p &&
  p.funs.all fun fd =>
    fd.locals.all (fun l => exprIdxOk l.init) &&
    stmtLoopOk fd.body &&
    stmtIdxOk fd.body

/-! ## List / distinctness / `Wf.check` unpacking helpers -/

theorem pairwise_find?_of_mem {α : Type} {f : α → Ident} {xs : List α}
    (hpw : (xs.map f).Pairwise (· ≠ ·)) {a : α} (hmem : a ∈ xs) :
    xs.find? (fun x => f x == f a) = some a := by
  induction xs with
  | nil => cases hmem
  | cons y rest ih =>
    simp only [List.map_cons, List.pairwise_cons] at hpw
    simp only [List.find?]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · simp
    · have hne : f y ≠ f a := hpw.1 (f a) (List.mem_map_of_mem hrest)
      simp only [beq_false_of_ne hne]
      exact ih hpw.2 hrest

theorem distinct_nil_pairwise {what : String} {xs : List Ident}
    (h : Wf.distinct what xs = []) : xs.Pairwise (· ≠ ·) := by
  unfold Wf.distinct at h
  have hd : Wf.dups xs = [] := by
    cases h1 : Wf.dups xs with
    | nil => rfl
    | cons _ _ => rw [h1] at h; cases h
  exact dups_eq_nil_iff.mp hd

theorem append_eq_nil_iff {α : Type} {xs ys : List α} :
    xs ++ ys = [] ↔ xs = [] ∧ ys = [] :=
  List.append_eq_nil_iff

theorem flatMap_eq_nil_iff {α β : Type} {xs : List α} {f : α → List β} :
    xs.flatMap f = [] ↔ ∀ x ∈ xs, f x = [] := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.append_eq_nil_iff, ih, List.mem_cons, forall_eq_or_imp]

theorem wf_unpack {p : Program} (hwf : p.wf = true) :
    Wf.checkStructs p.structs = [] ∧
    Wf.checkGlobals p.structs p.globals p.ro = [] ∧
    (p.funs.map FunDef.name).Pairwise (· ≠ ·) ∧
    (∀ i (fd : FunDef), p.funs[i]? = some fd →
      Wf.checkFun p.structs p.globals (p.funs.take i) fd p.hosts p.ro = []) := by
  have hchk : Wf.check p = [] := List.isEmpty_iff.mp hwf
  unfold Wf.check at hchk
  simp only [List.append_eq_nil_iff] at hchk
  rcases hchk with ⟨⟨⟨hs, hg⟩, hf⟩, hfs⟩
  refine ⟨hs, hg, distinct_nil_pairwise hf, ?_⟩
  intro i fd hget
  have hmem : (fd, i) ∈ p.funs.zipIdx := by
    have hlen : i < p.funs.length := (List.getElem?_eq_some_iff.mp hget).1
    have hval : p.funs[i] = fd := (List.getElem?_eq_some_iff.mp hget).2
    have hzg : p.funs.zipIdx[i]? = some (fd, i) := by
      simp [List.getElem?_zipIdx, hget]
    exact List.mem_of_getElem? hzg
  exact (flatMap_eq_nil_iff.mp hfs) (fd, i) hmem

theorem checkStructs_distinct {ss : List StructDef} (h : Wf.checkStructs ss = []) :
    (ss.map StructDef.name).Pairwise (· ≠ ·) := by
  unfold Wf.checkStructs at h
  exact distinct_nil_pairwise (List.append_eq_nil_iff.mp h).1

theorem checkStructs_find?_of_mem {ss : List StructDef} (h : Wf.checkStructs ss = [])
    {sd : StructDef} (hmem : sd ∈ ss) :
    ss.find? (·.name == sd.name) = some sd :=
  pairwise_find?_of_mem (checkStructs_distinct h) hmem

theorem checkStructs_field_props {ss : List StructDef} (h : Wf.checkStructs ss = [])
    {i : Nat} {sd : StructDef} (hget : ss[i]? = some sd) :
    (∀ fv ∈ sd.fields,
      Wf.Ty.sizesOk fv.2 = true ∧
      (∀ n ∈ Wf.Ty.layoutDeps fv.2, n ∈ (ss.take i).map StructDef.name)) := by
  unfold Wf.checkStructs at h
  have hrest := (List.append_eq_nil_iff.mp h).2
  have hmem : (sd, i) ∈ ss.zipIdx := by
    have hzg : ss.zipIdx[i]? = some (sd, i) := by simp [List.getElem?_zipIdx, hget]
    exact List.mem_of_getElem? hzg
  have hsd := (flatMap_eq_nil_iff.mp hrest) (sd, i) hmem
  have hfields := (List.append_eq_nil_iff.mp hsd).2
  intro fv hfv
  have hfv0 := (flatMap_eq_nil_iff.mp hfields) fv hfv
  simp only [List.append_eq_nil_iff] at hfv0
  rcases hfv0 with ⟨⟨hsz, _⟩, hdep⟩
  constructor
  · cases hs : Wf.Ty.sizesOk fv.2 <;> simp [hs] at hsz; rfl
  · intro n hn
    have hn0 := (flatMap_eq_nil_iff.mp hdep) n hn
    cases hc : ((ss.take i).map StructDef.name).contains n
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hn0; cases hn0
    · obtain ⟨m, hm, hbeq⟩ := List.contains_iff_exists_mem_beq.mp hc
      exact (eq_of_beq hbeq) ▸ hm

theorem checkGlobals_sizesOk {ss : List StructDef} {gs ros : List GlobalDef}
    (h : Wf.checkGlobals ss gs ros = []) :
    (∀ g ∈ gs, Wf.Ty.sizesOk g.ty = true) ∧ (∀ g ∈ ros, Wf.Ty.sizesOk g.ty = true) := by
  unfold Wf.checkGlobals at h
  have hall := (List.append_eq_nil_iff.mp h).2
  have hmem : ∀ g ∈ Wf.allGlobals gs ros, Wf.Ty.sizesOk g.ty = true := by
    intro g hg
    have hg0 := (flatMap_eq_nil_iff.mp hall) g hg
    have hsz := (List.append_eq_nil_iff.mp hg0).1
    cases hs : Wf.Ty.sizesOk g.ty <;> simp [hs] at hsz; rfl
  cases ros with
  | nil => exact ⟨fun g hg => hmem g hg, fun _ hm => by cases hm⟩
  | cons r rs =>
    exact ⟨fun g hg => hmem g (List.mem_append_left _ hg),
           fun g hg => hmem g (List.mem_append_right _ hg)⟩

/-! ## `AllSizesOk`, no spans in memory, and static `u8`-array / `free` tables -/

/-- All structs, globals, ro globals, and live heap block types satisfy `Wf.Ty.sizesOk`
(in particular, no memory cell can hold a `Ty.span`). -/
structure AllSizesOk (p : Program) (ht : HeapTypes) : Prop where
  structs : Wf.checkStructs p.structs = []
  globals : Wf.checkGlobals p.structs p.globals p.ro = []
  hp      : ∀ b t, ht b = some t → Wf.Ty.sizesOk t = true

theorem sizesOk_of_stepTy {p : Program} {ht : HeapTypes} (has : AllSizesOk p ht)
    {t t' : Ty} {s : PathStep} (htok : Wf.Ty.sizesOk t = true)
    (hs : stepTy p.structs t s = some t') : Wf.Ty.sizesOk t' = true := by
  cases s with
  | fld f =>
    cases t with
    | strct nm =>
      simp only [stepTy, Parse.fieldTy, bind, Option.bind] at hs
      cases hsd : p.structs.find? (·.name == nm) with
      | none => rw [hsd] at hs; cases hs
      | some sd =>
        rw [hsd] at hs
        cases hfv : sd.fields.find? (·.1 == f) with
        | none => simp [hfv] at hs
        | some fv =>
          simp only [hfv, Option.map_some, Option.some.injEq] at hs; subst hs
          obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some hsd)
          have hget : p.structs[i]? = some sd := List.getElem?_eq_some_iff.mpr ⟨hi, heq⟩
          exact (checkStructs_field_props has.structs hget fv (List.mem_of_find?_eq_some hfv)).1
    | _ => simp only [stepTy] at hs; cases hs
  | idx i =>
    cases t with
    | arr et n =>
      simp only [stepTy, Option.some.injEq] at hs; subst hs
      simp only [Wf.Ty.sizesOk, Bool.and_eq_true] at htok
      exact htok.2
    | _ => simp only [stepTy] at hs; cases hs

theorem sizesOk_of_stepsTy {p : Program} {ht : HeapTypes} (has : AllSizesOk p ht) :
    ∀ (steps : List PathStep) {t t' : Ty},
      Wf.Ty.sizesOk t = true → stepsTy p.structs t steps = some t' → Wf.Ty.sizesOk t' = true
  | [], _, _, hok, hs => by cases hs; exact hok
  | s :: ss, t, t', hok, hs => by
    simp only [stepsTy] at hs
    cases hst : stepTy p.structs t s with
    | none => rw [hst] at hs; cases hs
    | some tm =>
      rw [hst] at hs
      exact sizesOk_of_stepsTy has ss (sizesOk_of_stepTy has hok hst) hs

theorem sizesOk_of_pathTy {p : Program} {ht : HeapTypes} (has : AllSizesOk p ht)
    {q : Path} {t : Ty} (hq : pathTy p ht q = some t) : Wf.Ty.sizesOk t = true := by
  simp only [pathTy] at hq
  cases hrt : rootTy p ht q.root with
  | none => rw [hrt] at hq; cases hq
  | some rt =>
    rw [hrt] at hq
    have hrtOk : Wf.Ty.sizesOk rt = true := by
      cases hqr : q.root with
      | glob g =>
        rw [hqr] at hrt; simp only [rootTy] at hrt
        cases hf : p.globals.find? (·.name == g) with
        | none => simp [hf] at hrt
        | some d =>
          simp only [hf, Option.map_some, Option.some.injEq] at hrt; subst hrt
          exact (checkGlobals_sizesOk has.globals).1 d (List.mem_of_find?_eq_some hf)
      | ro g =>
        rw [hqr] at hrt; simp only [rootTy] at hrt
        cases hf : p.ro.find? (·.name == g) with
        | none => simp [hf] at hrt
        | some d =>
          simp only [hf, Option.map_some, Option.some.injEq] at hrt; subst hrt
          exact (checkGlobals_sizesOk has.globals).2 d (List.mem_of_find?_eq_some hf)
      | blk b =>
        rw [hqr] at hrt; exact has.hp b rt hrt
    exact sizesOk_of_stepsTy has q.steps hrtOk hq

/-- Memory never contains a `Value.span` (since `Ty.sizesOk .span = false`). -/
theorem no_span_in_mem {p : Program} {ht : HeapTypes} {σ : Store}
    (hm : MemTyped p ht σ.toMem) (has : AllSizesOk p ht)
    {q P : Path} {o n : Nat} :
    σ.readPath q = some (.span P o n) → False := by
  intro hr
  -- Show q has a well-defined pathTy from MemTyped + readPath
  have hroot : ∃ rt, rootTy p ht q.root = some rt ∧ ∃ rv, σ.rootVal q.root = some rv ∧ ValHasTy p ht rv rt := by
    simp only [Store.readPath] at hr
    cases hrv : σ.rootVal q.root with
    | none => rw [hrv] at hr; cases hr
    | some rv =>
      cases hqr : q.root with
      | glob g =>
        rw [hqr] at hrv; simp only [Store.rootVal] at hrv
        have hi := envTyped_get?_isSome_iff hm.glb g
        simp only [Store.toMem, hrv, Option.isSome_some] at hi
        obtain ⟨kv, hkv, hbeq⟩ := List.any_eq_true.mp hi.symm
        obtain ⟨d, hd, hdeq⟩ := List.mem_map.mp hkv
        have heq : d.name = g := by rw [← hdeq] at hbeq; exact eq_of_beq hbeq
        cases hf : p.globals.find? (·.name == g) with
        | none => have := List.find?_eq_none.mp hf d hd; simp [heq] at this
        | some d' =>
          refine ⟨d'.ty, by simp [rootTy, hf], rv, rfl, ?_⟩
          have hfm : ((p.globals.map fun d => (d.name, d.ty)).find? (·.1 == g)).map Prod.snd = some d'.ty := by
            clear hrv hi hd heq hkv hbeq hdeq
            generalize p.globals = gs at hf ⊢
            induction gs with
            | nil => cases hf
            | cons x rest ih =>
              simp only [List.map_cons, List.find?] at hf ⊢
              cases hx : (x.name == g)
              · simp only [hx] at hf ⊢; exact ih hf
              · simp only [hx, Option.some.injEq] at hf ⊢; subst hf; rfl
          exact envTyped_get?_some hm.glb hrv hfm
      | ro g =>
        rw [hqr] at hrv; simp only [Store.rootVal] at hrv
        have hi := envTyped_get?_isSome_iff hm.ro g
        simp only [Store.toMem, hrv, Option.isSome_some] at hi
        obtain ⟨kv, hkv, hbeq⟩ := List.any_eq_true.mp hi.symm
        obtain ⟨d, hd, hdeq⟩ := List.mem_map.mp hkv
        have heq : d.name = g := by rw [← hdeq] at hbeq; exact eq_of_beq hbeq
        cases hf : p.ro.find? (·.name == g) with
        | none => have := List.find?_eq_none.mp hf d hd; simp [heq] at this
        | some d' =>
          refine ⟨d'.ty, by simp [rootTy, hf], rv, rfl, ?_⟩
          have hfm : ((p.ro.map fun d => (d.name, d.ty)).find? (·.1 == g)).map Prod.snd = some d'.ty := by
            clear hrv hi hd heq hkv hbeq hdeq
            generalize p.ro = ros at hf ⊢
            induction ros with
            | nil => cases hf
            | cons x rest ih =>
              simp only [List.map_cons, List.find?] at hf ⊢
              cases hx : (x.name == g)
              · simp only [hx] at hf ⊢; exact ih hf
              · simp only [hx, Option.some.injEq] at hf ⊢; subst hf; rfl
          exact envTyped_get?_some hm.ro hrv hfm
      | blk b =>
        rw [hqr] at hrv; simp only [Store.rootVal] at hrv
        obtain ⟨tb, htb, hty⟩ := hm.hp b rv hrv
        exact ⟨tb, htb, rv, rfl, hty⟩
  obtain ⟨rt, hrt, rv, hrv, hrvTy⟩ := hroot
  simp only [Store.readPath, hrv] at hr
  have hstep : ∀ (steps : List PathStep) {v w : Value} {t : Ty},
      ValHasTy p ht v t → v.getPath steps = some w →
      ∃ t', stepsTy p.structs t steps = some t' ∧ ValHasTy p ht w t' := by
    intro steps
    induction steps with
    | nil => intro v w t hv hg; cases hg; exact ⟨t, rfl, hv⟩
    | cons s ss ih =>
      intro v w t hv hg
      simp only [Value.getPath] at hg
      cases hgs : v.getStep s with
      | none => rw [hgs] at hg; cases hg
      | some sub =>
        rw [hgs] at hg
        have hst : ∃ tm, stepTy p.structs t s = some tm ∧ ValHasTy p ht sub tm := by
          cases s with
          | fld f =>
            cases v <;> simp only [Value.getStep] at hgs <;> try cases hgs
            cases t <;> simp only [ValHasTy] at hv <;> try exact hv.elim
            obtain ⟨sd, hsd, hfs⟩ := hv
            have hg' := envTyped_get? (valFieldsHasTy_iff.mp hfs) f
            rw [hgs] at hg'
            cases hf : sd.fields.find? (·.1 == f) with
            | none => rw [hf] at hg'; exact hg'.elim
            | some fv =>
              rw [hf] at hg'
              exact ⟨fv.2, by simp [stepTy, Parse.fieldTy, hsd, hf], hg'⟩
          | idx i =>
            cases v <;> simp only [Value.getStep] at hgs <;> try cases hgs
            cases t <;> simp only [ValHasTy] at hv <;> try exact hv.elim
            rename_i vs et k
            exact ⟨et, rfl, (valListHasTy_iff.mp hv) sub (List.mem_of_getElem? hgs)⟩
        obtain ⟨tm, hstm, hsubTy⟩ := hst
        obtain ⟨t', hss, hwTy⟩ := ih hsubTy hg
        exact ⟨t', by simp [stepsTy, hstm, hss], hwTy⟩
  obtain ⟨t', hst', hspTy⟩ := hstep q.steps hrvTy hr
  have hpty : pathTy p ht q = some t' := by simp [pathTy, hrt, hst']
  have hok := sizesOk_of_pathTy has hpty
  cases t' <;> simp [ValHasTy] at hspTy
  simp [Wf.Ty.sizesOk] at hok

/-- When a local scope has no `ValTy.span` entries, `SpansLive σ` holds automatically
from `MemTyped`, `EnvTyped`, and `AllSizesOk`. -/
theorem spansLive_of_noSpanScope {p : Program} {ht : HeapTypes} {scope : List (Ident × ValTy)}
    {σ : Store} (hm : MemTyped p ht σ.toMem) (hloc : EnvTyped p ht σ.loc (scope.map fun lv => (lv.1, lv.2.toTy)))
    (has : AllSizesOk p ht) (hno : scope.all (fun kv => kv.2 != .span) = true) :
    SpansLive σ := by
  refine ⟨fun x P o n hx => ?_, fun q P o n hq => False.elim (no_span_in_mem hm has hq)⟩
  exfalso
  have hget := envTyped_get? hloc x
  simp only [Store.getLocal] at hx
  rw [hx] at hget
  cases hf : (scope.map fun lv => (lv.1, lv.2.toTy)).find? (·.1 == x) with
  | none => rw [hf] at hget; exact hget.elim
  | some dt =>
    rcases dt with ⟨dk, dty⟩
    rw [hf] at hget; dsimp only at hget
    obtain ⟨lv, hlv, heq⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hf)
    have hneq : lv.2 ≠ .span := bne_iff_ne.mp (List.all_eq_true.mp hno lv hlv)
    have hdt : dty = lv.2.toTy := by cases heq; rfl
    rw [hdt] at hget
    cases hlt : lv.2 <;> rw [hlt] at hget hneq <;>
      first | exact hneq rfl | cases hget

/-! ### Static soundness of `buildU8ArrTbl` and `buildFreeU8Tbl` -/

private theorem find?_append_left_some {α : Type} {p : α → Bool} {xs ys : List α} {a : α}
    (h : xs.find? p = some a) : (xs ++ ys).find? p = some a := by
  rw [List.find?_append, h]; rfl

private theorem tyHasU8ArrTbl_extend {tbl ext : List (Ident × Bool)}
    (hsub : ∀ k b, tbl.find? (·.1 == k) = some (k, b) → (tbl ++ ext).find? (·.1 == k) = some (k, b)) :
    ∀ t : Ty, (∀ n ∈ Wf.Ty.layoutDeps t, ∃ b, tbl.find? (·.1 == n) = some (n, b)) →
      tyHasU8ArrTbl (tbl ++ ext) t = tyHasU8ArrTbl tbl t
  | .scalar _, _ => rfl
  | .ptr _, _    => rfl
  | .span, _     => rfl
  | .strct nm, h => by
    obtain ⟨b, hb⟩ := h nm (by simp [Wf.Ty.layoutDeps])
    simp only [tyHasU8ArrTbl, hb, hsub nm b hb]
  | .arr (.scalar .u8) _, _ => rfl
  | .arr t k, h => by
    cases t with
    | scalar s => cases s <;> rfl
    | ptr _ => rfl
    | span => rfl
    | strct nm =>
      obtain ⟨b, hb⟩ := h nm (by simp [Wf.Ty.layoutDeps])
      simp only [tyHasU8ArrTbl, hb, hsub nm b hb]
    | arr a m =>
      simp only [tyHasU8ArrTbl]
      exact tyHasU8ArrTbl_extend hsub (.arr a m) (fun n hn => h n (by simpa [Wf.Ty.layoutDeps] using hn))

private theorem buildU8ArrTbl_fold_keys (ss : List StructDef) (acc : List (Ident × Bool)) :
    (ss.foldl (fun tbl sd => tbl ++ [(sd.name, sd.fields.any (fun fv => tyHasU8ArrTbl tbl fv.2))]) acc).map Prod.fst =
      acc.map Prod.fst ++ ss.map StructDef.name := by
  induction ss generalizing acc with
  | nil => simp
  | cons sd rest ih =>
    simp only [List.foldl_cons, ih, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.cons_append, List.nil_append]

/-- If `Wf.checkStructs ss = []` and `sd ∈ ss`, then `buildU8ArrTbl ss` stores `sd.name ↦ has`
where `has = false` implies every field of `sd` also has `tyHasU8ArrTbl = false`. -/
theorem buildU8ArrTbl_sound {ss : List StructDef} (hchk : Wf.checkStructs ss = []) :
    ∀ {nm : Ident} {sd : StructDef},
      ss.find? (·.name == nm) = some sd →
      tyHasU8ArrTbl (buildU8ArrTbl ss) (.strct nm) = false →
      ∀ fv ∈ sd.fields, tyHasU8ArrTbl (buildU8ArrTbl ss) fv.2 = false := by
  -- Prove by tracking prefix foldl: every struct processed at step i has all layoutDeps in take i
  have hmain : ∀ (pre suf : List StructDef),
      ss = pre ++ suf →
      ∀ (acc : List (Ident × Bool)),
        acc.map Prod.fst = pre.map StructDef.name →
        (∀ nm' sd', pre.find? (·.name == nm') = some sd' →
          (acc.find? (·.1 == nm')).map Prod.snd = some false →
          ∀ fv ∈ sd'.fields, tyHasU8ArrTbl acc fv.2 = false) →
        let final := suf.foldl (fun tbl sd => tbl ++ [(sd.name, sd.fields.any (fun fv => tyHasU8ArrTbl tbl fv.2))]) acc
        ∀ nm' sd', ss.find? (·.name == nm') = some sd' →
          (final.find? (·.1 == nm')).map Prod.snd = some false →
          ∀ fv ∈ sd'.fields, tyHasU8ArrTbl final fv.2 = false := by
    intro pre suf
    induction suf generalizing pre with
    | nil =>
      intro hss acc _ hinv _ nm' sd' hfind hfalse fv hfv
      simp only [List.append_nil] at hss; subst hss
      exact hinv nm' sd' hfind hfalse fv hfv
    | cons sd rest ih =>
      intro hss acc hkeys hinv
      simp only [List.foldl_cons]
      have hpw := checkStructs_distinct hchk
      have hget : ss[pre.length]? = some sd := by
        rw [hss, List.getElem?_append_right (Nat.le_refl _)]
        simp
      have hdeps := checkStructs_field_props hchk hget
      have htake : ss.take pre.length = pre := by
        rw [hss, List.take_left]
      have hacc_mem : ∀ n ∈ pre.map StructDef.name, ∃ b, acc.find? (·.1 == n) = some (n, b) := by
        intro n hn
        rw [← hkeys] at hn
        obtain ⟨kv, hkv, rfl⟩ := List.mem_map.mp hn
        cases hf : acc.find? (·.1 == kv.1) with
        | none => have := List.find?_eq_none.mp hf kv hkv; simp at this
        | some kv' =>
          have hbeq := List.find?_some hf; simp only at hbeq
          have heq : kv'.1 = kv.1 := eq_of_beq hbeq
          exact ⟨kv'.2, by rw [← heq]⟩
      let has := sd.fields.any (fun fv => tyHasU8ArrTbl acc fv.2)
      let acc' := acc ++ [(sd.name, has)]
      have hsub : ∀ k b, acc.find? (·.1 == k) = some (k, b) → acc'.find? (·.1 == k) = some (k, b) :=
        fun _ _ h => find?_append_left_some h
      have hnotInAcc : acc.find? (·.1 == sd.name) = none := by
        cases hf : acc.find? (·.1 == sd.name) with
        | none => rfl
        | some kv =>
          exfalso
          have hmemA : kv.1 ∈ acc.map Prod.fst := List.mem_map_of_mem (List.mem_of_find?_eq_some hf)
          have hbeq := List.find?_some hf; simp only at hbeq
          have hkeq : kv.1 = sd.name := eq_of_beq hbeq
          rw [hkeq, hkeys] at hmemA
          rw [hss, List.map_append, List.map_cons] at hpw
          have hpw2 := List.pairwise_append.mp hpw
          exact (hpw2.2.2 sd.name hmemA sd.name (List.mem_cons_self ..)) rfl
      apply ih (pre ++ [sd]) (by rw [hss, List.append_assoc]; rfl) acc'
        (by simp [acc', hkeys])
      intro nm' sd' hfind hfalse fv hfv
      rw [List.find?_append] at hfind
      cases hfp : pre.find? (·.name == nm') with
      | some sd₀ =>
        rw [hfp] at hfind
        simp only [Option.some_or, Option.some.injEq] at hfind; subst hfind
        have hmemP : sd₀.name ∈ pre.map StructDef.name :=
          List.mem_map_of_mem (List.mem_of_find?_eq_some hfp)
        have hbeq := List.find?_some hfp; simp only at hbeq
        have hnmEq : sd₀.name = nm' := eq_of_beq hbeq
        obtain ⟨b, hb⟩ := hacc_mem nm' (hnmEq ▸ hmemP)
        have hb' := hsub nm' b hb
        rw [hb'] at hfalse; simp only [Option.map_some, Option.some.injEq] at hfalse; subst hfalse
        have hprev := hinv nm' sd₀ hfp (by simp [hb]) fv hfv
        have hidxP : ∃ j < pre.length, ss[j]? = some sd₀ := by
          obtain ⟨j, hj, heqj⟩ := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some hfp)
          exact ⟨j, hj, by rw [hss, List.getElem?_append_left hj, List.getElem?_eq_getElem hj, heqj]⟩
        obtain ⟨j, hj, hgetj⟩ := hidxP
        have hdepsj := checkStructs_field_props hchk hgetj fv hfv
        rw [tyHasU8ArrTbl_extend hsub fv.2 (fun n hn => by
          apply hacc_mem n
          have hsubTake : n ∈ (pre.take j).map StructDef.name := by
            have ht : ss.take j = pre.take j := by rw [hss, List.take_append_of_le_length (Nat.le_of_lt hj)]
            rw [← ht]; exact hdepsj.2 n hn
          obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hsubTake
          exact List.mem_map_of_mem (List.mem_of_mem_take hs₀))]
        exact hprev
      | none =>
        rw [hfp] at hfind
        simp only [List.find?, Option.none_or] at hfind
        cases hsdnm : (sd.name == nm') with
        | false => simp [hsdnm] at hfind
        | true =>
          simp only [hsdnm, Option.some.injEq] at hfind; subst hfind
          have hnmEq : sd.name = nm' := eq_of_beq hsdnm
          subst hnmEq
          have hfind' : acc'.find? (·.1 == sd.name) = some (sd.name, has) := by
            simp [acc', List.find?_append, hnotInAcc]
          rw [hfind'] at hfalse
          simp only [Option.map_some, Option.some.injEq] at hfalse
          have hfvF : tyHasU8ArrTbl acc fv.2 = false := by
            cases h1 : tyHasU8ArrTbl acc fv.2
            · rfl
            · exfalso
              have htrue : has = true := List.any_eq_true.mpr ⟨fv, hfv, h1⟩
              rw [htrue] at hfalse; cases hfalse
          rw [tyHasU8ArrTbl_extend hsub fv.2 (fun n hn => hacc_mem n (by rw [← htake]; exact (hdeps fv hfv).2 n hn))]
          exact hfvF
  intro nm sd hfind hfalse fv hfv
  have h1 := hmain [] ss rfl [] rfl (fun _ _ h => by cases h) nm sd hfind
  simp only [tyHasU8ArrTbl] at hfalse
  cases hfl : (buildU8ArrTbl ss).find? (·.1 == nm) with
  | none => simp [hfl] at hfalse
  | some kv =>
    rw [hfl] at hfalse; simp only [Option.map_some, Option.getD_some] at hfalse
    unfold buildU8ArrTbl at hfl
    exact h1 (by simp [hfl, hfalse]) fv hfv

/-- If `tyHasU8ArrTbl (buildU8ArrTbl p.structs) t = false`, no `stepsTy` from `t`
can ever reach a `uint8_t[k]` array. -/
theorem no_u8Arr_of_tyHasU8ArrTbl_false {p : Program} (hchk : Wf.checkStructs p.structs = []) :
    ∀ (steps : List PathStep) {t : Ty} {k : Nat},
      tyHasU8ArrTbl (buildU8ArrTbl p.structs) t = false →
      stepsTy p.structs t steps = some (.arr (.scalar .u8) k) → False
  | [], t, k, hfalse, hs => by
    cases hs; simp [tyHasU8ArrTbl] at hfalse
  | s :: ss, t, k, hfalse, hs => by
    simp only [stepsTy] at hs
    cases hst : stepTy p.structs t s with
    | none => rw [hst] at hs; cases hs
    | some tm =>
      rw [hst] at hs
      have htm : tyHasU8ArrTbl (buildU8ArrTbl p.structs) tm = false := by
        cases s with
        | fld f =>
          cases t with
          | strct nm =>
            simp only [stepTy, Parse.fieldTy, bind, Option.bind] at hst
            cases hsd : p.structs.find? (·.name == nm) with
            | none => rw [hsd] at hst; cases hst
            | some sd =>
              rw [hsd] at hst
              cases hfv : sd.fields.find? (·.1 == f) with
              | none => simp [hfv] at hst
              | some fv =>
                simp only [hfv, Option.map_some, Option.some.injEq] at hst; subst hst
                exact buildU8ArrTbl_sound hchk hsd hfalse fv (List.mem_of_find?_eq_some hfv)
          | _ => simp only [stepTy] at hst; cases hst
        | idx i =>
          cases t with
          | arr et m =>
            simp only [stepTy, Option.some.injEq] at hst; subst hst
            cases et with
            | scalar sc => cases sc <;> simp [tyHasU8ArrTbl] at hfalse ⊢
            | ptr _ | span => rfl
            | strct _ | arr _ _ => exact hfalse
          | _ => simp only [stepTy] at hst; cases hst
      exact no_u8Arr_of_tyHasU8ArrTbl_false hchk ss htm hs

private theorem stmtMayFreeU8_extend {u8tbl ftbl ext : List (Ident × Bool)}
    (hsub : ∀ f b, ftbl.find? (·.1 == f) = some (f, b) → (ftbl ++ ext).find? (·.1 == f) = some (f, b))
    {wc : Wf.Ctx} {ret : Option ValTy}
    (hknown : ∀ f, (wc.fun? f).isSome → ∃ b, ftbl.find? (·.1 == f) = some (f, b)) :
    ∀ {s : Stmt}, Wf.checkStmt wc ret s = [] →
      stmtMayFreeU8 u8tbl (ftbl ++ ext) s = stmtMayFreeU8 u8tbl ftbl s
  | .skip, _ | .assign _ _, _ | .ret _, _ | .trap _, _ | .alloc _ _ _, _ | .free _ _, _ | .host _ _ _, _ => rfl
  | .seq a b, h => by
    simp only [Wf.checkStmt, List.append_eq_nil_iff] at h
    simp only [stmtMayFreeU8,
      stmtMayFreeU8_extend hsub hknown h.1, stmtMayFreeU8_extend hsub hknown h.2]
  | .cond _ a b, h => by
    simp only [Wf.checkStmt, List.append_eq_nil_iff] at h
    simp only [stmtMayFreeU8,
      stmtMayFreeU8_extend hsub hknown h.1.2, stmtMayFreeU8_extend hsub hknown h.2]
  | .forN _ _ b, h => by
    simp only [Wf.checkStmt, List.append_eq_nil_iff] at h
    simpa only [stmtMayFreeU8] using stmtMayFreeU8_extend hsub hknown h.2
  | .forW _ _ _ b, h => by
    simp only [Wf.checkStmt, List.append_eq_nil_iff] at h
    simpa only [stmtMayFreeU8] using stmtMayFreeU8_extend hsub hknown h.2
  | .call _ f _, h => by
    simp only [Wf.checkStmt] at h
    cases hf : wc.fun? f with
    | none => simp [hf] at h
    | some fd =>
      obtain ⟨b, hb⟩ := hknown f (by simp [hf])
      simp only [stmtMayFreeU8, hb, hsub f b hb]

/-- For a well-formed program `p`, if `buildFreeU8Tbl p` maps `fd.name ↦ false`,
then `stmtMayFreeU8 (buildU8ArrTbl p.structs) (buildFreeU8Tbl p) fd.body = false`. -/
theorem buildFreeU8Tbl_sound {p : Program} (hwf : p.wf = true) :
    ∀ {fd : FunDef}, fd ∈ p.funs →
      ((buildFreeU8Tbl p).find? (·.1 == fd.name)).map Prod.snd = some false →
      stmtMayFreeU8 (buildU8ArrTbl p.structs) (buildFreeU8Tbl p) fd.body = false := by
  obtain ⟨_, _, hpw, hcf⟩ := wf_unpack hwf
  let u8tbl := buildU8ArrTbl p.structs
  have hmain : ∀ (pre suf : List FunDef),
      p.funs = pre ++ suf →
      ∀ (acc : List (Ident × Bool)),
        acc.map Prod.fst = pre.map FunDef.name →
        (∀ fd' ∈ pre, (acc.find? (·.1 == fd'.name)).map Prod.snd = some false →
          stmtMayFreeU8 u8tbl acc fd'.body = false) →
        let final := suf.foldl (fun ftbl fd => ftbl ++ [(fd.name, stmtMayFreeU8 u8tbl ftbl fd.body)]) acc
        ∀ fd' ∈ p.funs, (final.find? (·.1 == fd'.name)).map Prod.snd = some false →
          stmtMayFreeU8 u8tbl final fd'.body = false := by
    intro pre suf
    induction suf generalizing pre with
    | nil =>
      intro hfs acc _ hinv _ fd' hmem hfalse
      simp only [List.append_nil] at hfs; subst hfs
      exact hinv fd' hmem hfalse
    | cons fd rest ih =>
      intro hfs acc hkeys hinv
      simp only [List.foldl_cons]
      have hget : p.funs[pre.length]? = some fd := by
        rw [hfs, List.getElem?_append_right (Nat.le_refl _)]; simp
      have htake : p.funs.take pre.length = pre := by rw [hfs, List.take_left]
      have hacc_mem : ∀ f ∈ pre.map FunDef.name, ∃ b, acc.find? (·.1 == f) = some (f, b) := by
        intro f hf
        rw [← hkeys] at hf
        obtain ⟨kv, hkv, rfl⟩ := List.mem_map.mp hf
        cases hfa : acc.find? (·.1 == kv.1) with
        | none => have := List.find?_eq_none.mp hfa kv hkv; simp at this
        | some kv' =>
          have hbeq := List.find?_some hfa; simp only at hbeq
          have heq : kv'.1 = kv.1 := eq_of_beq hbeq
          exact ⟨kv'.2, by rw [← heq]⟩
      let m := stmtMayFreeU8 u8tbl acc fd.body
      let acc' := acc ++ [(fd.name, m)]
      have hsub : ∀ f b, acc.find? (·.1 == f) = some (f, b) → acc'.find? (·.1 == f) = some (f, b) :=
        fun _ _ h => find?_append_left_some h
      have hnotInAcc : acc.find? (·.1 == fd.name) = none := by
        cases hfa : acc.find? (·.1 == fd.name) with
        | none => rfl
        | some kv =>
          exfalso
          have hmemA : kv.1 ∈ acc.map Prod.fst := List.mem_map_of_mem (List.mem_of_find?_eq_some hfa)
          have hbeq := List.find?_some hfa; simp only at hbeq
          have hkeq : kv.1 = fd.name := eq_of_beq hbeq
          rw [hkeq, hkeys] at hmemA
          rw [hfs, List.map_append, List.map_cons] at hpw
          exact ((List.pairwise_append.mp hpw).2.2 fd.name hmemA fd.name (List.mem_cons_self ..)) rfl
      apply ih (pre ++ [fd]) (by rw [hfs, List.append_assoc]; rfl) acc' (by simp [acc', hkeys])
      intro fd' hmem' hfalse'
      rcases List.mem_append.mp hmem' with hp | hs
      · obtain ⟨j, hj, heqj⟩ := List.mem_iff_getElem.mp hp
        have hgetj : p.funs[j]? = some fd' := by
          rw [hfs, List.getElem?_append_left hj, List.getElem?_eq_getElem hj, heqj]
        have hcfj := hcf j fd' hgetj
        unfold Wf.checkFun at hcfj
        simp only [List.append_eq_nil_iff] at hcfj
        have hbodyj := hcfj.1.2
        have hmemNm : fd'.name ∈ pre.map FunDef.name := List.mem_map_of_mem hp
        obtain ⟨b, hb⟩ := hacc_mem fd'.name hmemNm
        have hb' := hsub fd'.name b hb
        rw [hb'] at hfalse'; simp only [Option.map_some, Option.some.injEq] at hfalse'; subst hfalse'
        have hprev := hinv fd' hp (by simp [hb])
        rw [stmtMayFreeU8_extend hsub (fun f hf => by
          obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp hf
          simp only [Wf.Ctx.fun?] at hg
          have hmemT := List.mem_of_find?_eq_some hg
          have htakej : p.funs.take j = pre.take j := by
            rw [hfs, List.take_append_of_le_length (Nat.le_of_lt hj)]
          rw [htakej] at hmemT
          have hbeq := List.find?_some hg; simp only at hbeq
          have hgname : g.name = f := eq_of_beq hbeq
          exact hacc_mem f (hgname ▸ List.mem_map_of_mem (List.mem_of_mem_take hmemT))) hbodyj]
        exact hprev
      · simp only [List.mem_singleton] at hs; subst hs
        have hcf0 := hcf pre.length fd' hget
        unfold Wf.checkFun at hcf0
        simp only [List.append_eq_nil_iff] at hcf0
        have hbody := hcf0.1.2
        have hfind' : acc'.find? (·.1 == fd'.name) = some (fd'.name, m) := by
          simp [acc', List.find?_append, hnotInAcc]
        rw [hfind'] at hfalse'; simp only [Option.map_some, Option.some.injEq] at hfalse'
        rw [stmtMayFreeU8_extend hsub (fun f hf => by
          obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp hf
          simp only [Wf.Ctx.fun?] at hg
          have hmemT := List.mem_of_find?_eq_some hg
          rw [htake] at hmemT
          have hbeq := List.find?_some hg; simp only at hbeq
          have hgname : g.name = f := eq_of_beq hbeq
          exact hacc_mem f (hgname ▸ List.mem_map_of_mem hmemT)) hbody]
        exact hfalse'
  exact hmain [] p.funs rfl [] rfl (fun _ hm => by cases hm)

/-! ## Store, local-frame, and span preservation lemmas -/

theorem env_get?_set_self (e : CSubset.Env) (x : Ident) (v : Value)
    (h : CSubset.Env.get? e x = some v) : CSubset.Env.set e x v = e := by
  induction e with
  | nil => cases h
  | cons a rest ih =>
    rcases a with ⟨k, w⟩
    simp only [CSubset.Env.get?, CSubset.Env.set] at h ⊢
    by_cases hx : k = x
    · subst hx; simp only [↓reduceIte, Option.some.injEq] at h ⊢; subst h; rfl
    · simp only [hx, ↓reduceIte] at h ⊢; rw [ih h]

theorem store_setLocal_self {σ : Store} {x : Ident} {v : Value}
    (h : σ.getLocal x = some v) : σ.setLocal x v = σ := by
  cases σ
  simp only [Store.setLocal, Store.getLocal] at h ⊢
  congr 1; exact env_get?_set_self _ x v h

theorem env_get?_set_ne (e : CSubset.Env) {x y : Ident} (hne : x ≠ y) (v : Value) :
    CSubset.Env.get? (CSubset.Env.set e x v) y = CSubset.Env.get? e y := by
  induction e with
  | nil => rfl
  | cons a rest ih =>
    simp only [CSubset.Env.set, CSubset.Env.get?]
    by_cases hax : a.1 = x
    · subst hax; simp [CSubset.Env.get?, hne]
    · simp only [hax, ↓reduceIte, CSubset.Env.get?]
      by_cases hay : a.1 = y
      · simp [hay]
      · simp [hay, ih]

theorem store_getLocal_setLocal_ne (σ : Store) {x y : Ident} (hne : x ≠ y) (v : Value) :
    (σ.setLocal x v).getLocal y = σ.getLocal y :=
  env_get?_set_ne σ.loc hne v

theorem store_getLocal_setLocal_eq (σ : Store) {x : Ident} {v w : Value}
    (h : σ.getLocal x = some v) : (σ.setLocal x w).getLocal x = some w := by
  simp only [Store.getLocal, Store.setLocal] at h ⊢
  generalize σ.loc = e at h ⊢
  induction e with
  | nil => cases h
  | cons a rest ih =>
    simp only [CSubset.Env.get?, CSubset.Env.set] at h ⊢
    by_cases hx : a.1 = x
    · simp [CSubset.Env.get?, hx]
    · simp only [hx, ↓reduceIte, CSubset.Env.get?] at h ⊢; exact ih h

theorem heap_get?_filter_ne (h : CSubset.Heap) (b b' : Nat) :
    CSubset.Heap.get? (h.filter (fun kv => !(kv.1 == b))) b' =
      if b' = b then none else h.get? b' := by
  induction h with
  | nil => simp [CSubset.Heap.get?]
  | cons a rest ih =>
    simp only [List.filter_cons]
    by_cases hab : a.1 = b
    · subst hab
      have hbt : (!(a.1 == a.1)) = false := by simp
      simp only [hbt, Bool.false_eq_true, ↓reduceIte, ih, CSubset.Heap.get?]
      by_cases hb' : b' = a.1
      · subst hb'; simp
      · have hne : a.1 ≠ b' := Ne.symm hb'
        simp [hb', hne]
    · have hbf : (!(a.1 == b)) = true := by simp [beq_false_of_ne hab]
      simp only [hbf, ↓reduceIte, CSubset.Heap.get?]
      by_cases ha' : a.1 = b'
      · subst ha'; simp [hab]
      · simp [ha', ih]

theorem val_getPath_of_setPath :
    ∀ (steps : List PathStep) {v w v' : Value},
      v.setPath steps w = some v' → ∃ old, v.getPath steps = some old
  | [], v, _, _, _ => ⟨v, rfl⟩
  | s :: ss, v, w, v', h => by
    simp only [Value.setPath] at h
    cases hg : v.getStep s with
    | none => rw [hg] at h; cases h
    | some sub =>
      rw [hg] at h; simp only at h
      cases hs : sub.setPath ss w with
      | none => rw [hs] at h; cases h
      | some sub' =>
        obtain ⟨old, hold⟩ := val_getPath_of_setPath ss hs
        exact ⟨old, by simp [Value.getPath, hg, hold]⟩

theorem readPath_of_writePath {σ σ' : Store} {q : Path} {w : Value}
    (h : σ.writePath q w = some σ') : ∃ old, σ.readPath q = some old := by
  simp only [Store.writePath] at h
  cases hrt : σ.rootVal q.root with
  | none => rw [hrt] at h; cases h
  | some rv =>
    rw [hrt] at h; simp only at h
    cases hsp : rv.setPath q.steps w with
    | none => rw [hsp] at h; cases h
    | some rv' =>
      obtain ⟨old, hold⟩ := val_getPath_of_setPath q.steps hsp
      exact ⟨old, by simp [Store.readPath, hrt, hold]⟩

/-- A `writeLoc` at a non-local path does not modify any local variable. -/
theorem writeLoc_preserves_local {σ σ' : Store} {loc : Loc} {v : Value} {y : Ident}
    (h : writeLoc σ loc v = .ok σ') (hne : loc ≠ .lcl y) :
    σ'.getLocal y = σ.getLocal y := by
  cases loc with
  | lcl x =>
    simp only [writeLoc] at h
    cases hx : σ.getLocal x <;> rw [hx] at h <;> cases h
    exact store_getLocal_setLocal_ne σ (fun heq => hne (by subst heq; rfl)) v
  | glb q =>
    simp only [writeLoc] at h
    split at h
    · cases h
    · cases hwp : σ.writePath q v with
      | none => rw [hwp] at h; cases h
      | some σ'' =>
        rw [hwp] at h; cases h
        simp only [Store.writePath] at hwp
        cases hrt : σ.rootVal q.root <;> rw [hrt] at hwp <;> try cases hwp
        simp only at hwp
        cases hsp : Value.setPath _ q.steps v <;> rw [hsp] at hwp <;> cases hwp
        cases q.root <;> rfl

/-- If `y ∉ Wf.Stmt.assigns s`, then `execAt p callee s σ` preserves `σ.getLocal y`
for ANY `callee` (since `.call` restores the caller's local frame). -/
theorem execAt_preserves_unassigned {p : Program}
    {callee : Stmt → Store → Except Err (Store × Outcome)} :
    ∀ {s : Stmt} {σ σ' : Store} {out : Outcome} {y : Ident},
      y ∉ Wf.Stmt.assigns s →
      execAt p callee s σ = .ok (σ', out) →
      σ'.getLocal y = σ.getLocal y := by
  intro s
  induction s with
  | skip => intro _ _ _ _ _ h; cases h; rfl
  | assign l e =>
    intro σ σ' out y hna h
    simp only [execAt, bind, Except.bind] at h
    cases hrl : resolve σ l with
    | error _ => rw [hrl] at h; cases h
    | ok loc =>
      rw [hrl] at h; dsimp only at h
      cases he : evalExpr σ e with
      | error _ => rw [he] at h; cases h
      | ok v =>
        rw [he] at h; dsimp only at h
        cases hw : writeLoc σ loc v with
        | error _ => rw [hw] at h; cases h
        | ok σ₁ =>
          rw [hw] at h; cases h
          have hne : loc ≠ .lcl y := by
            cases l with
            | var x =>
              simp only [Wf.Stmt.assigns, List.mem_singleton] at hna
              simp only [resolve] at hrl
              cases hx : σ.getLocal x <;> rw [hx] at hrl <;> cases hrl
              intro heq; cases heq; exact hna rfl
            | glob g =>
              simp only [resolve] at hrl
              cases h1 : σ.glb.get? g with
              | some _ => rw [h1] at hrl; cases hrl; exact Loc.noConfusion
              | none =>
                rw [h1] at hrl
                cases h2 : σ.ro.get? g <;> rw [h2] at hrl <;> cases hrl
                exact Loc.noConfusion
            | deref x =>
              simp only [resolve] at hrl
              cases hx : σ.getLocal x <;> rw [hx] at hrl <;> try cases hrl
              rename_i v'; cases v' <;> try cases hrl
              dsimp only at hrl
              cases hrt : σ.rootVal _ <;> rw [hrt] at hrl <;> cases hrl
              exact Loc.noConfusion
            | fld l' f =>
              simp only [resolve, bind, Except.bind] at hrl
              cases hr0 : resolve σ l' <;> rw [hr0] at hrl <;> try cases hrl
              dsimp only at hrl; rename_i l0; cases l0 <;> try cases hrl
              dsimp only at hrl
              cases hread : σ.readPath _ <;> rw [hread] at hrl <;> cases hrl
              exact Loc.noConfusion
            | idx l' i =>
              simp only [resolve, bind, Except.bind] at hrl
              cases hi0 : evalIndex σ i <;> rw [hi0] at hrl <;> try cases hrl
              dsimp only at hrl
              cases hr0 : resolve σ l' <;> rw [hr0] at hrl <;> try cases hrl
              dsimp only at hrl; rename_i l0; cases l0 <;> try cases hrl
              dsimp only at hrl
              cases hread : σ.readPath _ <;> rw [hread] at hrl <;> try cases hrl
              rename_i av; cases av <;> try cases hrl
              dsimp only at hrl; split at hrl <;> cases hrl
              exact Loc.noConfusion
          exact writeLoc_preserves_local hw hne
  | seq a b iha ihb =>
    intro σ σ' out y hna h
    simp only [Wf.Stmt.assigns, List.mem_append, not_or] at hna
    simp only [execAt, bind, Except.bind] at h
    cases ha : execAt p callee a σ with
    | error _ => rw [ha] at h; cases h
    | ok r₁ =>
      rw [ha] at h; dsimp only at h
      rcases r₁ with ⟨σ₁, o₁⟩
      cases o₁ with
      | normal => exact (ihb hna.2 h).trans (iha hna.1 ha)
      | ret _ => cases h; exact iha hna.1 ha
  | cond c a b iha ihb =>
    intro σ σ' out y hna h
    simp only [Wf.Stmt.assigns, List.mem_append, not_or] at hna
    simp only [execAt, bind, Except.bind] at h
    cases hc : evalExpr σ c with
    | error _ => rw [hc] at h; cases h
    | ok vc =>
      rw [hc] at h; dsimp only at h
      cases vc <;> try cases h
      rename_i bc; cases bc
      · exact ihb hna.2 h
      · exact iha hna.1 h
  | forN x b body ihb =>
    intro σ σ' out y hna h
    simp only [Wf.Stmt.assigns, List.mem_cons, not_or] at hna
    simp only [execAt, bind, Except.bind] at h
    cases hb : evalIndex σ b with
    | error _ => rw [hb] at h; cases h
    | ok n =>
      rw [hb] at h; dsimp only at h
      have hloop : ∀ rem i σ₀, forLoop (execAt p callee body) x i rem σ₀ = .ok (σ', out) →
          σ'.getLocal y = σ₀.getLocal y := by
        intro rem; induction rem with
        | zero =>
          intro i σ₀ hl; cases hl
          exact store_getLocal_setLocal_ne σ₀ (Ne.symm hna.1) _
        | succ r ih =>
          intro i σ₀ hl
          simp only [forLoop, bind, Except.bind] at hl
          cases hbd : execAt p callee body (σ₀.setLocal x (.u32 (UInt32.ofNat i))) with
          | error _ => rw [hbd] at hl; cases hl
          | ok r₁ =>
            rw [hbd] at hl; dsimp only at hl
            rcases r₁ with ⟨σ₁, o₁⟩
            have h1 := ihb hna.2 hbd
            have h0 := store_getLocal_setLocal_ne σ₀ (Ne.symm hna.1) (.u32 (UInt32.ofNat i))
            cases o₁ with
            | normal => exact (ih (i + 1) σ₁ hl).trans (h1.trans h0)
            | ret _ => cases hl; exact h1.trans h0
      exact hloop n 0 σ h
  | forW x b g body ihb =>
    intro σ σ' out y hna h
    simp only [Wf.Stmt.assigns, List.mem_cons, not_or] at hna
    simp only [execAt, bind, Except.bind] at h
    cases hb : evalIndex σ b with
    | error _ => rw [hb] at h; cases h
    | ok n =>
      rw [hb] at h; dsimp only at h
      have hloop : ∀ rem i σ₀, forLoopW (execAt p callee body) g x i rem σ₀ = .ok (σ', out) →
          σ'.getLocal y = σ₀.getLocal y := by
        intro rem; induction rem with
        | zero =>
          intro i σ₀ hl; cases hl
          exact store_getLocal_setLocal_ne σ₀ (Ne.symm hna.1) _
        | succ r ih =>
          intro i σ₀ hl
          simp only [forLoopW, bind, Except.bind] at hl
          have h0 := store_getLocal_setLocal_ne σ₀ (Ne.symm hna.1) (.u32 (UInt32.ofNat i))
          cases hg : evalExpr (σ₀.setLocal x (.u32 (UInt32.ofNat i))) g with
          | error _ => rw [hg] at hl; cases hl
          | ok vg =>
            rw [hg] at hl; dsimp only at hl; cases vg <;> try cases hl
            rename_i bg; cases bg
            · cases hl; exact h0
            · cases hbd : execAt p callee body (σ₀.setLocal x (.u32 (UInt32.ofNat i))) with
              | error _ => rw [hbd] at hl; cases hl
              | ok r₁ =>
                rw [hbd] at hl; dsimp only at hl
                rcases r₁ with ⟨σ₁, o₁⟩
                have h1 := ihb hna.2 hbd
                cases o₁ with
                | normal => exact (ih (i + 1) σ₁ hl).trans (h1.trans h0)
                | ret _ => cases hl; exact h1.trans h0
      exact hloop n 0 σ h
  | ret oe =>
    intro σ σ' out y _ h
    cases oe with
    | none => cases h; rfl
    | some e =>
      simp only [execAt, bind, Except.bind] at h
      cases he : evalExpr σ e <;> rw [he] at h <;> cases h; rfl
  | trap _ => intro _ _ _ _ _ h; cases h
  | host dst f args =>
    intro σ σ' out y hna h
    simp only [execAt, bind, Except.bind] at h
    cases hvs : args.mapM (evalExpr σ) with
    | error _ => rw [hvs] at h; cases h
    | ok vs =>
      rw [hvs] at h; dsimp only at h
      cases hr : σ.host.reply f vs σ.tr <;> rw [hr] at h <;> try cases h
      rename_i ov
      cases dst with
      | none => cases h; rfl
      | some x =>
        cases ov with
        | none => cases h
        | some v =>
          dsimp only at h
          simp only [Wf.Stmt.assigns, List.mem_singleton] at hna
          cases hw : writeLoc { σ with tr := σ.tr ++ [(f, vs)] } (.lcl x) v with
          | error _ => rw [hw] at h; cases h
          | ok σ₂ =>
            rw [hw] at h; cases h
            simpa [Store.getLocal] using
              writeLoc_preserves_local hw (fun heq => by cases heq; exact hna rfl)
  | alloc x t n =>
    intro σ σ' out y hna h
    simp only [Wf.Stmt.assigns, List.mem_singleton] at hna
    simp only [execAt, bind, Except.bind] at h
    cases har : allocReq p σ t n with
    | error _ => rw [har] at h; cases h
    | ok rv =>
      rw [har] at h; dsimp only at h
      split at h
      · cases hw : writeLoc { (σ.allocBlock rv.2).1 with ah := .alloc rv.1 σ.next :: σ.ah } (.lcl x) _ with
        | error _ => rw [hw] at h; cases h
        | ok σ₂ =>
          rw [hw] at h; cases h
          simpa [Store.getLocal, Store.allocBlock] using
            writeLoc_preserves_local hw (fun heq => by cases heq; exact hna rfl)
      · cases hw : writeLoc { σ with ah := .refuse rv.1 :: σ.ah } (.lcl x) .null with
        | error _ => rw [hw] at h; cases h
        | ok σ₂ =>
          rw [hw] at h; cases h
          simpa [Store.getLocal] using
            writeLoc_preserves_local hw (fun heq => by cases heq; exact hna rfl)
  | free x _ =>
    intro σ σ' out y _ h
    simp only [execAt] at h
    cases hx : σ.getLocal x <;> rw [hx] at h <;> try cases h
    rename_i v; cases v <;> try cases h
    rename_i q; cases q with
    | mk rt st =>
      cases rt <;> try cases h
      cases st <;> try cases h
      dsimp only at h
      cases hhp : σ.hp.get? _ <;> rw [hhp] at h <;> cases h; rfl
  | call dst f args =>
    intro σ σ' out y hna h
    simp only [execAt, bind, Except.bind] at h
    cases hlk : lookupFun p f with
    | error _ => rw [hlk] at h; cases h
    | ok fd =>
      rw [hlk] at h; dsimp only at h
      cases hvs : args.mapM (evalExpr σ) with
      | error _ => rw [hvs] at h; cases h
      | ok vs =>
        rw [hvs] at h; dsimp only at h
        cases hfr : buildFrame σ.toMem fd vs with
        | error _ => rw [hfr] at h; cases h
        | ok fr =>
          rw [hfr] at h; dsimp only at h
          cases hbd : callee fd.body (σ.toMem.toStore fr) with
          | error _ => rw [hbd] at h; cases h
          | ok r₁ =>
            rw [hbd] at h; dsimp only at h; rcases r₁ with ⟨σ₁, o₁⟩
            cases dst with
            | none => cases h; rfl
            | some x =>
              simp only [Wf.Stmt.assigns, List.mem_singleton] at hna
              cases o₁ with
              | normal => cases h
              | ret ov =>
                cases ov with
                | none => cases h
                | some v =>
                  dsimp only at h
                  cases hw : writeLoc (σ₁.toMem.toStore σ.loc) (.lcl x) v with
                  | error _ => rw [hw] at h; cases h
                  | ok σ₃ =>
                    rw [hw] at h; cases h
                    simpa [Store.getLocal] using
                      writeLoc_preserves_local hw (fun heq => by cases heq; exact hna rfl)

/-- If `y ∉ Wf.Stmt.assigns s`, then `execStmt p d s σ` preserves `σ.getLocal y`. -/
theorem execStmt_preserves_unassigned {p : Program} (d : Nat)
    {s : Stmt} {σ σ' : Store} {out : Outcome} {y : Ident}
    (hna : y ∉ Wf.Stmt.assigns s) (h : execStmt p d s σ = .ok (σ', out)) :
    σ'.getLocal y = σ.getLocal y := by
  cases d with
  | zero => exact execAt_preserves_unassigned hna h
  | succ d => exact execAt_preserves_unassigned hna h

/-- If `Wf.Stmt.alwaysReturns s = true`, executing `s` can never finish with `.normal`. -/
theorem execAt_alwaysReturns_no_normal {p : Program}
    {callee : Stmt → Store → Except Err (Store × Outcome)} :
    ∀ {s : Stmt} {σ σ' : Store},
      Wf.Stmt.alwaysReturns s = true → execAt p callee s σ = .ok (σ', .normal) → False
  | .ret none, _, _, _, h => by cases h
  | .ret (some e), σ, _, _, h => by
    simp only [execAt, bind, Except.bind] at h
    cases he : evalExpr σ e <;> rw [he] at h <;> cases h
  | .trap _, _, _, _, h => by cases h
  | .seq a b, σ, σ', har, h => by
    simp only [Wf.Stmt.alwaysReturns, Bool.or_eq_true] at har
    simp only [execAt, bind, Except.bind] at h
    cases ha : execAt p callee a σ with
    | error _ => rw [ha] at h; cases h
    | ok r₁ =>
      rw [ha] at h; dsimp only at h; rcases r₁ with ⟨σ₁, o₁⟩
      cases o₁ with
      | normal =>
        rcases har with h1 | h2
        · exact execAt_alwaysReturns_no_normal h1 ha
        · exact execAt_alwaysReturns_no_normal h2 h
      | ret _ => cases h
  | .cond c a b, σ, σ', har, h => by
    simp only [Wf.Stmt.alwaysReturns, Bool.and_eq_true] at har
    simp only [execAt, bind, Except.bind] at h
    cases hc : evalExpr σ c with
    | error _ => rw [hc] at h; cases h
    | ok vc =>
      rw [hc] at h; dsimp only at h; cases vc <;> try cases h
      rename_i bc; cases bc
      · exact execAt_alwaysReturns_no_normal har.2 h
      · exact execAt_alwaysReturns_no_normal har.1 h

theorem alwaysReturns_no_normal {p : Program} {d : Nat} {s : Stmt} {σ σ' : Store}
    (har : Wf.Stmt.alwaysReturns s = true) (h : execStmt p d s σ = .ok (σ', .normal)) : False := by
  cases d with
  | zero => exact execAt_alwaysReturns_no_normal har h
  | succ d => exact execAt_alwaysReturns_no_normal har h

/-! ### `writePath` preserves every array's length (hence every `SpanIn`!) -/

/-! ### `writePath`, `allocBlock`, `freeBlock` preserve `SpanIn` -/

/-- A non-aggregate `CSubset.Value` (scalar, pointer, or span — matching `Wf.isValTy`). -/
def IsScalarOrPtrOrSpan : Value → Prop
  | .strct _ | .arr _ => False
  | _ => True

theorem valHasTy_isScalarOrPtrOrSpan {p : Program} {ht : HeapTypes} {v : Value} {t : Ty}
    (hv : ValHasTy p ht v t) (hvt : Wf.isValTy t = true) : IsScalarOrPtrOrSpan v := by
  cases t with
  | scalar s => cases s <;> cases v <;> simp_all [ValHasTy, IsScalarOrPtrOrSpan]
  | ptr _ => cases v <;> simp_all [ValHasTy, IsScalarOrPtrOrSpan]
  | span => cases v <;> simp_all [ValHasTy, IsScalarOrPtrOrSpan]
  | strct _ | arr _ _ => simp [Wf.isValTy] at hvt

private theorem val_setStep_getStep_eq {v sub' v' : Value} {s : PathStep}
    (hset : v.setStep s sub' = some v') : v'.getStep s = some sub' := by
  cases s with
  | fld f =>
    cases v <;> simp only [Value.setStep] at hset <;> try cases hset
    rename_i fs
    cases hg : CSubset.Env.get? fs f with
    | none => rw [hg] at hset; cases hset
    | some old =>
      rw [hg] at hset; cases hset
      simp only [Value.getStep]
      induction fs with
      | nil => cases hg
      | cons a rest ih =>
        simp only [CSubset.Env.get?, CSubset.Env.set] at hg ⊢
        by_cases hf : a.1 = f
        · simp [CSubset.Env.get?, hf]
        · simp only [hf, ↓reduceIte, CSubset.Env.get?] at hg ⊢; exact ih hg
  | idx i =>
    cases v <;> simp only [Value.setStep] at hset <;> try cases hset
    rename_i vs
    split at hset
    · rename_i hlt; cases hset
      simp only [Value.getStep, List.getElem?_set_self hlt]
    · cases hset

private theorem val_setStep_getStep_ne {v sub' v' : Value} {s q : PathStep}
    (hne : s ≠ q) (hset : v.setStep s sub' = some v') : v'.getStep q = v.getStep q := by
  cases s with
  | fld f =>
    cases v <;> simp only [Value.setStep] at hset <;> try cases hset
    rename_i fs
    cases hg : CSubset.Env.get? fs f with
    | none => rw [hg] at hset; cases hset
    | some old =>
      rw [hg] at hset; cases hset
      cases q with
      | idx _ => rfl
      | fld f' =>
        have hfn : f ≠ f' := fun heq => hne (heq ▸ rfl)
        exact env_get?_set_ne fs hfn sub'
  | idx i =>
    cases v <;> simp only [Value.setStep] at hset <;> try cases hset
    rename_i vs
    split at hset
    · rename_i hlt; cases hset
      cases q with
      | fld _ => rfl
      | idx j =>
        have hin : i ≠ j := fun heq => hne (heq ▸ rfl)
        simp only [Value.getStep, List.getElem?_set_ne hin]
    · cases hset

private theorem val_setPath_preserves_arrLen :
    ∀ (steps : List PathStep) {v w v' : Value} (qsteps : List PathStep) {vs : List Value},
      (∀ old, v.getPath steps = some old → IsScalarOrPtrOrSpan old) →
      v.setPath steps w = some v' →
      v.getPath qsteps = some (.arr vs) →
      ∃ vs', v'.getPath qsteps = some (.arr vs') ∧ vs'.length = vs.length
  | [], v, w, v', qsteps, vs, hold, hsp, hgp => by
    have hv : IsScalarOrPtrOrSpan v := hold v rfl
    cases qsteps with
    | nil => cases hgp; exact False.elim hv
    | cons q qs =>
      simp only [Value.getPath] at hgp
      cases v <;> simp only [IsScalarOrPtrOrSpan] at hv <;> try exact hv.elim
      all_goals cases q <;> simp only [Value.getStep] at hgp <;> cases hgp
  | s :: ss, v, w, v', qsteps, vs, hold, hsp, hgp => by
    simp only [Value.setPath] at hsp
    cases hg : v.getStep s with
    | none => rw [hg] at hsp; cases hsp
    | some sub =>
      rw [hg] at hsp; simp only at hsp
      cases hsub : sub.setPath ss w with
      | none => rw [hsub] at hsp; cases hsp
      | some sub' =>
        rw [hsub] at hsp; simp only at hsp
        cases qsteps with
        | nil =>
          cases hgp
          cases s with
          | fld _ => cases hsp
          | idx i =>
            simp only [Value.setStep] at hsp
            split at hsp
            · cases hsp; exact ⟨_, rfl, List.length_set⟩
            · cases hsp
        | cons q qs =>
          simp only [Value.getPath] at hgp ⊢
          by_cases hsq : s = q
          · subst hsq
            rw [hg] at hgp
            rw [val_setStep_getStep_eq hsp]
            exact val_setPath_preserves_arrLen ss qs
              (fun old ho => hold old (by simp [Value.getPath, hg, ho])) hsub hgp
          · rw [val_setStep_getStep_ne hsq hsp]; exact ⟨vs, hgp, rfl⟩

/-- Writing a `Wf.isValTy` value at `q` preserves `SpanIn` for every span. -/
theorem writePath_preserves_spanIn {p : Program} {ht : HeapTypes} {σ σ' : Store}
    (hm : MemTyped p ht σ.toMem) {q : Path} {t : Ty} {w : Value}
    (hq : pathTy p ht q = some t) (hvt : Wf.isValTy t = true)
    (hwp : σ.writePath q w = some σ') {P : Path} {o n : Nat}
    (hsp : SpanIn σ (.span P o n)) : SpanIn σ' (.span P o n) := by
  obtain ⟨vs, hreadP, hbn⟩ := hsp
  simp only [Store.writePath] at hwp
  cases hrt : σ.rootVal q.root with
  | none => rw [hrt] at hwp; cases hwp
  | some rv =>
    rw [hrt] at hwp; simp only at hwp
    cases hset : rv.setPath q.steps w with
    | none => rw [hset] at hwp; cases hwp
    | some rv' =>
      rw [hset] at hwp; cases hwp
      by_cases hreq : q.root = P.root
      · have hold : ∀ old, rv.getPath q.steps = some old → IsScalarOrPtrOrSpan old := by
          intro old ho
          have hrq : σ.readPath q = some old := by simp [Store.readPath, hrt, ho]
          exact valHasTy_isScalarOrPtrOrSpan (readPath_hasTy hm hq hrq) hvt
        simp only [Store.readPath, ← hreq, hrt] at hreadP
        obtain ⟨vs', hgp', hlen⟩ := val_setPath_preserves_arrLen q.steps P.steps hold hset hreadP
        refine ⟨vs', ?_, hlen ▸ hbn⟩
        simp only [Store.readPath, ← hreq]
        have hroot' : (σ.setRoot q.root rv').rootVal q.root = some rv' := by
          rw [Store.rootVal_setRoot_self, hrt]; rfl
        rw [hroot']; exact hgp'
      · refine ⟨vs, ?_, hbn⟩
        have hroot' : (σ.setRoot q.root rv').rootVal P.root = σ.rootVal P.root :=
          Store.rootVal_setRoot_ne σ (Ne.symm hreq) rv'
        simp only [Store.readPath, hroot']; exact hreadP

/-- All spans whose paths have type `u8[k]` remain live from `σ` to `σ'`. -/
def SpanPreserved (p : Program) (ht : HeapTypes) (σ σ' : Store) : Prop :=
  ∀ q o n, (∃ k, pathTy p ht q = some (.arr (.scalar .u8) k)) →
    SpanIn σ (.span q o n) → SpanIn σ' (.span q o n)

theorem spanPreserved_refl (p : Program) (ht : HeapTypes) (σ : Store) :
    SpanPreserved p ht σ σ := fun _ _ _ _ h => h

theorem spanPreserved_trans {p : Program} {ht ht' : HeapTypes} {σ₁ σ₂ σ₃ : Store}
    (hle : HtLe ht ht') (h₁ : SpanPreserved p ht σ₁ σ₂) (h₂ : SpanPreserved p ht' σ₂ σ₃) :
    SpanPreserved p ht σ₁ σ₃ :=
  fun q o n ⟨k, hq⟩ hsp => h₂ q o n ⟨k, pathTy_mono hle hq⟩ (h₁ q o n ⟨k, hq⟩ hsp)

theorem allocBlock_preserves_spanIn {p : Program} {ht : HeapTypes} {σ : Store}
    (hm : MemTyped p ht σ.toMem) {obj : Value} {ah' : List AllocEv} {P : Path} {o n : Nat}
    (hsp : SpanIn σ (.span P o n)) :
    SpanIn { (σ.allocBlock obj).1 with ah := ah' } (.span P o n) := by
  obtain ⟨vs, hr, hbn⟩ := hsp
  refine ⟨vs, ?_, hbn⟩
  have hroot : ({ (σ.allocBlock obj).1 with ah := ah' } : Store).rootVal P.root = σ.rootVal P.root := by
    cases hpr : P.root with
    | glob _ | ro _ => rfl
    | blk b =>
      simp only [Store.allocBlock, Store.rootVal, CSubset.Heap.get?]
      have hne : σ.next ≠ b := by
        intro heq; subst heq
        simp only [Store.readPath, hpr, Store.rootVal] at hr
        cases hget : σ.hp.get? σ.next with
        | none => rw [hget] at hr; cases hr
        | some v =>
          obtain ⟨tb, htb, _⟩ := hm.hp σ.next v hget
          have hlt := hm.fresh σ.next (by simp [htb])
          exact Nat.lt_irrefl _ hlt
      simp [hne]
  simp only [Store.readPath, hroot]; exact hr

theorem freeBlock_preserves_spanPreserved {p : Program} {ht : HeapTypes} {σ : Store}
    (hchk : Wf.checkStructs p.structs = []) {b : Nat} {t : Ty} {ah' : List AllocEv}
    (hb : ht b = some t)
    (hnoU8 : tyHasU8ArrTbl (buildU8ArrTbl p.structs) t = false) :
    SpanPreserved p ht σ { σ.freeBlock b with ah := ah' } := by
  intro q o n ⟨k, hq⟩ ⟨vs, hr, hbn⟩
  refine ⟨vs, ?_, hbn⟩
  have hroot : ({ σ.freeBlock b with ah := ah' } : Store).rootVal q.root = σ.rootVal q.root := by
    cases hqr : q.root with
    | glob _ | ro _ => rfl
    | blk b' =>
      simp only [Store.freeBlock, Store.rootVal]
      rw [heap_get?_filter_ne]
      have hne : b' ≠ b := by
        intro heq; subst heq
        simp only [pathTy, hqr, rootTy, hb, Option.bind_some] at hq
        exact no_u8Arr_of_tyHasU8ArrTbl_false hchk q.steps hnoU8 hq
      simp [hne]
  simp only [Store.readPath, hroot]; exact hr

/-! ### `EnvTyped` / `MemTyped` / `StoreTyped` monotonicity & `cWriteLoc` refinement -/

theorem envTyped_mono {p : Program} {ht ht' : HeapTypes} (hle : HtLe ht ht')
    {e : CSubset.Env} {ds : List (Ident × Ty)} (h : EnvTyped p ht e ds) :
    EnvTyped p ht' e ds :=
  Forall₂.mono (fun _ _ hd => ⟨hd.1, valHasTy_mono hle hd.2⟩) h

theorem memTyped_mono_alloc {p : Program} {ht : HeapTypes} {σ : Store}
    (hm : MemTyped p ht σ.toMem) {t : Ty} {obj : Value}
    (hobj : ValHasTy p (fun k => if k = σ.next then some t else ht k) obj t)
    {ah' : List AllocEv} :
    let ht' : HeapTypes := fun k => if k = σ.next then some t else ht k
    HtLe ht ht' ∧ MemTyped p ht' ({ (σ.allocBlock obj).1 with ah := ah' }).toMem := by
  let ht' : HeapTypes := fun k => if k = σ.next then some t else ht k
  have hle : HtLe ht ht' := by
    intro b tb htb
    have hlt := hm.fresh b (by simp [htb])
    have hne : b ≠ σ.next := Nat.ne_of_lt hlt
    simp [ht', hne, htb]
  refine ⟨hle, ?_⟩
  refine
    { glb := envTyped_mono hle hm.glb
    , ro  := envTyped_mono hle hm.ro
    , hp  := fun b v hv => ?_
    , fresh := fun b hb => ?_ }
  · simp only [Store.allocBlock, Store.toMem, CSubset.Heap.get?] at hv
    by_cases hbn : σ.next = b
    · subst hbn; simp only [↓reduceIte, Option.some.injEq] at hv; subst hv
      exact ⟨t, by simp, hobj⟩
    · simp only [hbn, ↓reduceIte] at hv
      obtain ⟨tb, htb, hty⟩ := hm.hp b v hv
      exact ⟨tb, hle b tb htb, valHasTy_mono hle hty⟩
  · simp only [Store.allocBlock, Store.toMem]
    by_cases hbn : b = σ.next
    · subst hbn; exact Nat.lt_succ_self _
    · simp only [hbn, ↓reduceIte] at hb
      exact Nat.lt_trans (hm.fresh b hb) (Nat.lt_succ_self _)

theorem memTyped_free {p : Program} {ht : HeapTypes} {σ : Store}
    (hm : MemTyped p ht σ.toMem) (b : Nat) {ah' : List AllocEv} :
    MemTyped p ht ({ σ.freeBlock b with ah := ah' }).toMem where
  glb := hm.glb
  ro := hm.ro
  hp := fun b' v hv => by
    simp only [Store.freeBlock, Store.toMem] at hv
    rw [heap_get?_filter_ne] at hv
    split at hv
    · cases hv
    · exact hm.hp b' v hv
  fresh := hm.fresh

/-- Refinement of `writeLoc` → `cWriteLoc` for a well-typed target location and value. -/
theorem cWriteLoc_refines {p : Program} {ht : HeapTypes} {scope : List (Ident × ValTy)}
    {cσ : CStore} {σ σ' : Store} {loc : Loc} {t : Ty} {cv : CSem.Val} {v : Value}
    (hr : StoreRep cσ σ) (hst : StoreTyped p ht scope σ)
    (hlocTy : match loc with
      | .lcl x => ∃ old, σ.getLocal x = some old ∧ ValHasTy p ht old t
      | .glb q => pathTy p ht q = some t)
    (hvt : Wf.isValTy t = true)
    (hvTy : ValHasTy p ht v t)
    (hcv : ValRep cv v)
    (hw : writeLoc σ loc v = .ok σ') :
    ∃ cσ', cWriteLoc cσ loc cv = some cσ' ∧ StoreRep cσ' σ' := by
  cases loc with
  | lcl x =>
    obtain ⟨old, hx, holdTy⟩ := hlocTy
    simp only [writeLoc, hx] at hw; cases hw
    obtain ⟨cold, hcold, hrold⟩ := envRep_get?_some hr.loc hx
    have hsk : SameKind old v := valHasTy_sameKind holdTy hvTy hvt
    obtain ⟨cv', hconv, hsrep⟩ := cConvertAssign_rep hrold hcv hsk
    refine ⟨cσ.setLocal x cv', ?_, hr.mem, envRep_set hr.loc x hsrep⟩
    simp only [cWriteLoc, bind, Option.bind, Option.pure_def, CStore.getLocal, hcold, hconv]
  | glb q =>
    simp only [writeLoc] at hw
    split at hw
    · cases hw
    · rename_i hnotRo
      have hnotRoF : q.root.isRo = false := Bool.eq_false_iff.mpr hnotRo
      cases hwp : σ.writePath q v with
      | none => rw [hwp] at hw; cases hw
      | some σ₁ =>
        rw [hwp] at hw; cases hw
        obtain ⟨old, hreadOld⟩ := readPath_of_writePath hwp
        have holdTy := readPath_hasTy hst.mem hlocTy hreadOld
        obtain ⟨cold, hcold, hrold⟩ := storeRep_readPath_some hr hreadOld
        have hsk : SameKind old v := valHasTy_sameKind holdTy hvTy hvt
        obtain ⟨cv', hconv, hsrep⟩ := cConvertAssign_rep hrold hcv hsk
        obtain ⟨cσ', hcwp, hsr'⟩ := storeRep_writePath hr hsrep hwp
        refine ⟨cσ', ?_, hsr'⟩
        simp only [cWriteLoc, hnotRoF, Bool.false_eq_true, ↓reduceIte, bind, Option.bind, hcold, hconv, hcwp]

/-- `writeLoc` preserves `StoreTyped` and `SpanPreserved`. -/
theorem writeLoc_preserves_storeTyped {p : Program} {ht : HeapTypes} {scope : List (Ident × ValTy)}
    {σ σ' : Store} {loc : Loc} {t : Ty} {v : Value}
    (hst : StoreTyped p ht scope σ) (has : AllSizesOk p ht)
    (hlocTy : match loc with
      | .lcl x => ((scope.map fun lv => (lv.1, lv.2.toTy)).find? (·.1 == x)).map Prod.snd = some t
      | .glb q => pathTy p ht q = some t)
    (hvt : Wf.isValTy t = true)
    (hvTy : ValHasTy p ht v t)
    (hvSpan : t = .span → SpanIn σ v)
    (hw : writeLoc σ loc v = .ok σ') :
    StoreTyped p ht scope σ' ∧ SpanPreserved p ht σ σ' := by
  cases loc with
  | lcl x =>
    simp only [writeLoc] at hw
    cases hx : σ.getLocal x with
    | none => rw [hx] at hw; cases hw
    | some old =>
      rw [hx] at hw; cases hw
      refine ⟨⟨hst.mem, envTyped_set hst.loc hlocTy hvTy, ?_⟩, spanPreserved_refl p ht σ⟩
      refine ⟨fun y P o n hy => ?_, hst.spans.2⟩
      by_cases hxy : x = y
      · subst hxy
        rw [store_getLocal_setLocal_eq σ hx] at hy; cases hy
        have htSpan : t = .span := by cases t <;> simp [ValHasTy] at hvTy; rfl
        exact hvSpan htSpan
      · rw [store_getLocal_setLocal_ne σ hxy] at hy
        exact hst.spans.1 y P o n hy
  | glb q =>
    simp only [writeLoc] at hw
    split at hw
    · cases hw
    · cases hwp : σ.writePath q v with
      | none => rw [hwp] at hw; cases hw
      | some σ₁ =>
        rw [hwp] at hw; cases hw
        have hm' := writePath_preserves_memTyped hst.mem hlocTy hvTy hwp
        have hlocEq : σ'.loc = σ.loc := by
          simp only [Store.writePath] at hwp
          cases hrt : σ.rootVal q.root <;> rw [hrt] at hwp <;> try cases hwp
          simp only at hwp
          cases hsp : Value.setPath _ q.steps v <;> rw [hsp] at hwp <;> cases hwp
          exact Store.setRoot_loc σ q.root _
        have hspPres : SpanPreserved p ht σ σ' :=
          fun P o n _ hsp => writePath_preserves_spanIn hst.mem hlocTy hvt hwp hsp
        refine ⟨⟨hm', hlocEq ▸ hst.loc, ?_⟩, hspPres⟩
        refine ⟨fun y P o n hy => ?_, fun q' P o n hq' => False.elim (no_span_in_mem hm' has hq')⟩
        have hy' : σ.getLocal y = some (.span P o n) := by
          simp only [Store.getLocal] at hy ⊢; rw [← hlocEq]; exact hy
        exact writePath_preserves_spanIn hst.mem hlocTy hvt hwp (hst.spans.1 y P o n hy')

/-! ## Host ABI typing & `resolveC` structural correspondence -/

/-- Host ABI contract: any value returned by a host function matches its declared
`HostDecl.ret` type (and if a span, refers to a live `u8` array).
Holds vacuously for `CSubset.Host.none`. -/
def HostTyped (p : Program) (h : CSubset.Host) : Prop :=
  ∀ ht (σ : Store) (hd : HostDecl) (vs : List Value) (v : Value) (rt : ValTy),
    MemTyped p ht σ.toMem → AllSizesOk p ht →
    p.hosts.find? (·.name == hd.name) = some hd →
    hd.ret = some rt →
    h.reply hd.name vs σ.tr = .ret (some v) →
    ValHasTy p ht v rt.toTy ∧ (rt = .span → SpanIn σ v)

theorem hostTyped_none (p : Program) : HostTyped p CSubset.Host.none := by
  intro _ _ _ _ _ _ _ _ _ _ hr; cases hr

/-- Parsed-to-resolved correspondence extracted from `resolveC cp = some p`. -/
structure ResolvedProg (cp : CProgram) (p : Program) : Prop where
  structs : cp.structs = p.structs
  globals : cp.globals = p.globals
  ro      : cp.ro = p.ro
  hosts   : cp.hosts = p.hosts
  consts  : cp.consts = p.consts
  funs    : Forall₂ (fun cfd fd =>
    let ctx : Parse.Ctx :=
      { structs := p.structs, globals := Wf.allGlobals p.globals p.ro,
        funs := cp.funs.map CFunDef.sig, hosts := p.hosts, scope := [], ret := none }
    Parse.resolveFun ctx cfd.sig cfd.locals cfd.body = some fd) cp.funs p.funs

private theorem mapM_forall₂ {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → Forall₂ (fun a b => f a = some b) xs ys
  | [], _, h => by cases h; exact .nil
  | a :: as, _, h => by
    simp only [List.mapM_cons, bind, Option.bind, Option.pure_def] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      simp only [ha] at h
      cases hr : as.mapM f with
      | none => simp [hr] at h
      | some bs => simp only [hr] at h; cases h; exact .cons ha (mapM_forall₂ hr)

theorem resolvedProg_of_resolveC {cp : CProgram} {p : Program} (h : resolveC cp = some p) :
    ResolvedProg cp p := by
  unfold resolveC at h
  simp only [bind, Option.bind, Option.pure_def] at h
  cases hf : cp.funs.mapM (fun fd => Parse.resolveFun
      { structs := cp.structs, globals := Wf.allGlobals cp.globals cp.ro,
        funs := cp.funs.map CFunDef.sig, hosts := cp.hosts, scope := [], ret := none }
      fd.sig fd.locals fd.body) with
  | none => rw [hf] at h; cases h
  | some funs =>
    rw [hf] at h; dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h
          exact ⟨rfl, rfl, rfl, rfl, rfl, mapM_forall₂ hf⟩

theorem resolveFun_sig {ctx : Parse.Ctx} {cfd : CFunDef} {fd : FunDef}
    (h : Parse.resolveFun ctx cfd.sig cfd.locals cfd.body = some fd) :
    cfd.sig.name = fd.name ∧
    cfd.sig.params = fd.params ∧
    cfd.sig.ret = fd.ret ∧
    cfd.locals.map (fun l => (l.1, l.2.1)) = fd.locals.map (fun l => (l.name, l.ty)) ∧
    Parse.resolveLocals { ctx with ret := cfd.sig.ret } cfd.sig.params cfd.locals = some fd.locals ∧
    Parse.resolveS { ctx with scope := fd.params ++ fd.locals.map (fun l => (l.name, l.ty)), ret := fd.ret } cfd.body = some fd.body := by
  unfold Parse.resolveFun at h
  simp only [bind, Option.bind, Option.pure_def] at h
  cases hl : Parse.resolveLocals { ctx with ret := cfd.sig.ret } cfd.sig.params cfd.locals with
  | none => rw [hl] at h; cases h
  | some locs =>
    rw [hl] at h; dsimp only at h
    cases hb : Parse.resolveS { ctx with scope := cfd.sig.params ++ cfd.locals.map (fun (x, vt, _) => (x, vt)), ret := cfd.sig.ret } cfd.body with
    | none => rw [hb] at h; cases h
    | some body =>
      rw [hb] at h; cases h
      have hlocEq : cfd.locals.map (fun l => (l.1, l.2.1)) = locs.map (fun l => (l.name, l.ty)) := by
        clear hb
        generalize cfd.sig.params = sc at hl
        generalize cfd.locals = clocs at hl ⊢
        induction clocs generalizing sc locs with
        | nil => cases hl; rfl
        | cons a rest ih =>
          rcases a with ⟨x, vt, e⟩
          unfold Parse.resolveLocals at hl
          simp only [bind, Option.bind, Option.pure_def] at hl
          cases he : Parse.resolveE { ctx with scope := sc, ret := cfd.sig.ret } e (some vt.toTy) with
          | none => rw [he] at hl; cases hl
          | some e' =>
            rw [he] at hl; dsimp only at hl
            cases hr : Parse.resolveLocals { ctx with ret := cfd.sig.ret } (sc ++ [(x, vt)]) rest with
            | none => rw [hr] at hl; cases hl
            | some tl =>
              rw [hr] at hl; cases hl
              simp only [List.map_cons, ih tl (sc ++ [(x, vt)]) hr]
      refine ⟨rfl, rfl, rfl, hlocEq, rfl, ?_⟩
      simpa only [hlocEq] using hb

theorem cLookupFun_of_lookupFun {cp : CProgram} {p : Program} (hr : ResolvedProg cp p)
    {f : Ident} {fd : FunDef} (hlk : lookupFun p f = .ok fd) :
    ∃ cfd, cLookupFun cp f = some cfd ∧
      Parse.resolveFun
        { structs := p.structs, globals := Wf.allGlobals p.globals p.ro,
          funs := cp.funs.map CFunDef.sig, hosts := p.hosts, scope := [], ret := none }
        cfd.sig cfd.locals cfd.body = some fd := by
  simp only [lookupFun] at hlk
  cases hf : p.funs.find? (fun fd => fd.name == f) with
  | none => rw [hf] at hlk; cases hlk
  | some fd' =>
    rw [hf] at hlk; cases hlk
    unfold cLookupFun
    let fsigs := cp.funs.map CFunDef.sig
    have hfa : Forall₂ (fun cfd fd =>
        Parse.resolveFun
          { structs := p.structs, globals := Wf.allGlobals p.globals p.ro,
            funs := fsigs, hosts := p.hosts, scope := [], ret := none }
          cfd.sig cfd.locals cfd.body = some fd) cp.funs p.funs := hr.funs
    change ∃ cfd, cp.funs.find? (fun fd => fd.sig.name == f) = some cfd ∧
      Parse.resolveFun
        { structs := p.structs, globals := Wf.allGlobals p.globals p.ro,
          funs := fsigs, hosts := p.hosts, scope := [], ret := none }
        cfd.sig cfd.locals cfd.body = some fd
    revert hf
    generalize cp.funs = cfuns at hfa ⊢
    generalize p.funs = pfuns at hfa
    intro hf
    induction hfa with
    | nil => cases hf
    | @cons cfd fd0 crest prest hd _ ih =>
      have hnm : cfd.sig.name = fd0.name := (resolveFun_sig hd).1
      simp only [List.find?, hnm] at hf ⊢
      cases hbe : (fd0.name == f) with
      | true => simp [hbe] at hf; subst hf; exact ⟨cfd, rfl, hd⟩
      | false => simp [hbe] at hf; exact ih hf

/-! ## Argument evaluation & callee frame refinement -/

theorem cEvalArgs_refines {p : Program} {pc : Parse.Ctx} {wc : Wf.Ctx} {ht : HeapTypes}
    {cσ : CStore} {σ : Store} (hp : CtxOfProg p wc) (hm : CtxMatch pc wc)
    (hr : StoreRep cσ σ) (hst : StoreTyped p ht wc.locals σ) :
    ∀ {pargs : List PExpr} {pts : List ValTy} {args : List Expr} {vs : List Value},
      Parse.resolveArgs pc pargs pts = some args →
      args.all exprIdxOk = true →
      (List.zip args pts).all (fun ap => Wf.inferExpr wc ap.1 == some ap.2.toTy) = true →
      args.mapM (evalExpr σ) = .ok vs →
      ∃ cvs, pargs.mapM (cEvalExpr cσ) = some cvs ∧
        Forall₂ ValRep cvs vs ∧
        Forall₂ (fun v vt => ValHasTy p ht v vt.toTy ∧ (vt = .span → SpanIn σ v)) vs pts
  | [], [], args, vs, hres, _, _, hev => by
    cases hres; cases hev; exact ⟨[], rfl, .nil, .nil⟩
  | pe :: pres, pt :: pts, args, vs, hres, hidx, hty, hev => by
    simp only [Parse.resolveArgs, bind, Option.bind, Option.pure_def] at hres
    cases he1 : Parse.resolveE pc pe (some pt.toTy) with
    | none => simp [he1] at hres
    | some e =>
      simp only [he1] at hres
      cases hr2 : Parse.resolveArgs pc pres pts with
      | none => simp [hr2] at hres
      | some es =>
        simp only [hr2] at hres; cases hres
        simp only [List.all_cons, Bool.and_eq_true, List.zip_cons_cons] at hidx hty
        have hte : Wf.inferExpr wc e = some pt.toTy := eq_of_beq hty.1
        simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at hev
        cases hv1 : evalExpr σ e with
        | error _ => rw [hv1] at hev; cases hev
        | ok v =>
          rw [hv1] at hev; simp only at hev
          cases hvs : es.mapM (evalExpr σ) with
          | error _ => rw [hvs] at hev; cases hev
          | ok vrest =>
            rw [hvs] at hev; cases hev
            obtain ⟨cv, hcv, hrv⟩ := cEvalExpr_refines hp hm hr hst he1 hte hidx.1 hv1
            have htyv := evalExpr_hasTy hp hst hte hv1
            obtain ⟨cvs, hcvs, hrvs, htyvs⟩ := cEvalArgs_refines hp hm hr hst hr2 hidx.2 hty.2 hvs
            refine ⟨cv :: cvs, by simp [hcv, hcvs], .cons hrv hrvs, .cons ⟨htyv.1, fun hsp => htyv.2 (by rw [hsp]; rfl)⟩ htyvs⟩
  | [], _ :: _, _, _, hres, _, _, _ => by cases hres
  | _ :: _, [], _, _, hres, _, _, _ => by cases hres

theorem cBindParams_refines {p : Program} {ht : HeapTypes} {m : Mem} :
    ∀ {ps : List (Ident × ValTy)} {cvs : List CSem.Val} {vs : List Value} {env : CSubset.Env},
      Forall₂ ValRep cvs vs →
      Forall₂ (fun v vt => ValHasTy p ht v vt.toTy ∧ (vt = .span → SpanIn (m.toStore []) v)) vs (ps.map Prod.snd) →
      bindParams ps vs = .ok env →
      ∃ cenv, cBindParams ps cvs = some cenv ∧
        EnvRep cenv env ∧
        EnvTyped p ht env (ps.map fun lv => (lv.1, lv.2.toTy)) ∧
        (∀ x P o n, CSubset.Env.get? env x = some (.span P o n) → SpanIn (m.toStore env) (.span P o n))
  | [], [], [], env, _, _, hbp => by
    cases hbp; exact ⟨[], rfl, .nil, .nil, fun _ _ _ _ h => by cases h⟩
  | (x, vt) :: ps, cv :: cvs, v :: vs, env, hrv, htv, hbp => by
    cases hrv with
    | cons hd_rv tl_rv =>
      cases htv with
      | cons hd_tv tl_tv =>
        simp only [bindParams, bind, Except.bind] at hbp
        cases hrest : bindParams ps vs with
        | error _ => rw [hrest] at hbp; cases hbp
        | ok erest =>
          rw [hrest] at hbp; cases hbp
          obtain ⟨cv', hconv, hsrep⟩ := cConvertValTy_rep hd_rv (valHasTy_hasValKind hd_tv.1)
          obtain ⟨crest, hcb, her, het, hsp⟩ := cBindParams_refines tl_rv tl_tv hrest
          refine ⟨(x, cv') :: crest, by simp [cBindParams, hconv, hcb],
            .cons ⟨rfl, hsrep⟩ her, .cons ⟨rfl, hd_tv.1⟩ het, ?_⟩
          intro y P o n hy
          simp only [CSubset.Env.get?] at hy
          by_cases hxy : x = y
          · simp only [hxy, ↓reduceIte, Option.some.injEq] at hy; subst hy
            have hvtSpan : vt = .span := by cases vt <;> simp [ValTy.toTy, ValHasTy] at hd_tv; rfl
            exact hd_tv.2 hvtSpan
          · simp only [hxy, ↓reduceIte] at hy
            exact hsp y P o n hy
  | [], _ :: _, [], _, hrv, _, _ => by cases hrv
  | [], _ :: _, _ :: _, _, _, htv, _ => by cases htv
  | _ :: _, [], [], _, _, _, hbp => by cases hbp
  | _ :: _, [], _ :: _, _, hrv, _, _ => by cases hrv
  | _ :: _, _ :: _, [], _, hrv, _, _ => by cases hrv
  | [], [], _ :: _, _, hrv, _, _ => by cases hrv

private theorem env_get?_append_singleton (e : CSubset.Env) (x : Ident) (v : Value) (y : Ident) :
    CSubset.Env.get? (e ++ [(x, v)]) y =
      match CSubset.Env.get? e y with
      | some w => some w
      | none => if x = y then some v else none := by
  induction e with
  | nil => simp [CSubset.Env.get?]
  | cons a rest ih =>
    simp only [List.cons_append, CSubset.Env.get?]
    by_cases hay : a.1 = y
    · simp [hay]
    · simp [hay, ih]

theorem cBuildFrame_refines {p : Program} {cp : CProgram} {ht : HeapTypes}
    {cm : CMem} {m : Mem} {cfd : CFunDef} {fd : FunDef}
    {cvs : List CSem.Val} {vs : List Value} {fr : CSubset.Env}
    (_hres : ResolvedProg cp p)
    (hfun : Parse.resolveFun
      { structs := p.structs, globals := Wf.allGlobals p.globals p.ro,
        funs := cp.funs.map CFunDef.sig, hosts := p.hosts, scope := [], ret := none }
      cfd.sig cfd.locals cfd.body = some fd)
    (hwfF : Wf.checkFun p.structs p.globals earlier fd p.hosts p.ro = [])
    (hidxL : fd.locals.all (fun l => exprIdxOk l.init) = true)
    (hmr : MemRep cm m) (hmt : MemTyped p ht m) (has : AllSizesOk p ht)
    (hrvs : Forall₂ ValRep cvs vs)
    (htvs : Forall₂ (fun v vt => ValHasTy p ht v vt.toTy ∧ (vt = .span → SpanIn (m.toStore []) v)) vs (fd.params.map Prod.snd))
    (hbf : buildFrame m fd vs = .ok fr) :
    ∃ cfr, cBuildFrame cm cfd cvs = some cfr ∧
      EnvRep cfr fr ∧
      StoreTyped p ht (fd.params ++ fd.locals.map (fun l => (l.name, l.ty))) (m.toStore fr) := by
  obtain ⟨_, hparams, hret, _, hrlocs, _⟩ := resolveFun_sig hfun
  unfold buildFrame at hbf; simp only [bind, Except.bind] at hbf
  cases hbp : bindParams fd.params vs with
  | error _ => rw [hbp] at hbf; cases hbf
  | ok penv =>
    rw [hbp] at hbf
    obtain ⟨cpenv, hcbp, herP, hetP, hspP⟩ := cBindParams_refines hrvs htvs hbp
    unfold Wf.checkFun at hwfF
    simp only [List.append_eq_nil_iff] at hwfF
    have hinitChk := hwfF.1.1.2
    let pc0 : Parse.Ctx :=
      { structs := p.structs, globals := Wf.allGlobals p.globals p.ro,
        funs := cp.funs.map CFunDef.sig, hosts := p.hosts, scope := [], ret := cfd.sig.ret }
    -- Fold over local initializers left-to-right
    have hfold : ∀ (pre : List LocalDef) (clocs : List (Ident × ValTy × PExpr)) (locs : List LocalDef)
        (cacc : CEnv) (acc : CSubset.Env),
        fd.locals = pre ++ locs →
        Parse.resolveLocals pc0 (fd.params ++ pre.map (fun l => (l.name, l.ty))) clocs = some locs →
        locs.all (fun l => exprIdxOk l.init) = true →
        EnvRep cacc acc →
        StoreTyped p ht (fd.params ++ pre.map (fun l => (l.name, l.ty))) (m.toStore acc) →
        locs.foldlM (fun a ld => do let v ← evalExpr (m.toStore a) ld.init; .ok (a ++ [(ld.name, v)])) acc = .ok fr →
        ∃ cfr,
          clocs.foldlM (fun a (x, vt, initE) => do
            let v ← cEvalExpr (cm.toStore a) initE
            let v' ← cConvertValTy vt v
            pure (a ++ [(x, v')])) cacc = some cfr ∧
          EnvRep cfr fr ∧
          StoreTyped p ht (fd.params ++ fd.locals.map (fun l => (l.name, l.ty))) (m.toStore fr) := by
      intro pre clocs
      induction clocs generalizing pre with
      | nil =>
        intro locs cacc acc hfdl hrl _ her hst hf
        cases locs with
        | cons _ _ => cases hrl
        | nil =>
          simp only [List.append_nil] at hfdl
          cases hf
          exact ⟨cacc, rfl, her, hfdl ▸ hst⟩
      | cons cl crest ih =>
        rcases cl with ⟨x, vt, pe⟩
        intro locs cacc acc hfdl hrl hidx her hst hf
        unfold Parse.resolveLocals at hrl
        simp only [bind, Option.bind, Option.pure_def] at hrl
        cases he1 : Parse.resolveE { pc0 with scope := fd.params ++ pre.map (fun l => (l.name, l.ty)) } pe (some vt.toTy) with
        | none => rw [he1] at hrl; cases hrl
        | some e' =>
          rw [he1] at hrl; dsimp only at hrl
          cases hr2 : Parse.resolveLocals pc0 (fd.params ++ pre.map (fun l => (l.name, l.ty)) ++ [(x, vt)]) crest with
          | none => rw [hr2] at hrl; cases hrl
          | some lrest =>
            rw [hr2] at hrl; cases hrl
            simp only [List.all_cons, Bool.and_eq_true] at hidx
            simp only [List.foldlM_cons, bind, Except.bind] at hf
            cases hev : evalExpr (m.toStore acc) e' with
            | error _ => rw [hev] at hf; cases hf
            | ok v =>
              rw [hev] at hf; simp only at hf
              -- Extract init check for this local at index `pre.length`
              have hget : fd.locals[pre.length]? = some ⟨x, vt, e'⟩ := by
                rw [hfdl, List.getElem?_append_right (Nat.le_refl _)]; simp
              have hmemZ : (⟨x, vt, e'⟩, pre.length) ∈ fd.locals.zipIdx := by
                have hzg : fd.locals.zipIdx[pre.length]? = some (⟨x, vt, e'⟩, pre.length) := by
                  simp [List.getElem?_zipIdx, hget]
                exact List.mem_of_getElem? hzg
              have hchk1 := (flatMap_eq_nil_iff.mp hinitChk) (⟨x, vt, e'⟩, pre.length) hmemZ
              have htake : fd.locals.take pre.length = pre := by rw [hfdl, List.take_left]
              simp only [List.append_eq_nil_iff, htake] at hchk1
              have htyInit := hchk1.2
              let wc : Wf.Ctx :=
                { structs := p.structs, globals := p.globals, funs := earlier,
                  locals := fd.params ++ pre.map (fun l => (l.name, l.ty)), hosts := p.hosts, ro := p.ro }
              have hinf : Wf.inferExpr wc e' = some vt.toTy := by
                cases hi : Wf.inferExpr wc e' with
                | none => simp [wc, hi] at htyInit
                | some te =>
                  simp only [wc, hi] at htyInit
                  split at htyInit
                  · rename_i hc; exact congrArg some (eq_of_beq (Bool.and_eq_true_iff.mp hc).1).symm
                  · simp at htyInit
              have hctxP : CtxOfProg p wc := ⟨rfl, rfl, rfl⟩
              have hctxM : CtxMatch { pc0 with scope := fd.params ++ pre.map (fun l => (l.name, l.ty)) } wc :=
                ⟨rfl, rfl, rfl⟩
              have hsr : StoreRep (cm.toStore cacc) (m.toStore acc) := ⟨hmr, her⟩
              obtain ⟨cv, hcv, hrv⟩ := cEvalExpr_refines hctxP hctxM hsr hst he1 hinf hidx.1 hev
              have htyv := evalExpr_hasTy hctxP hst hinf hev
              obtain ⟨cv', hconv, hsrep⟩ := cConvertValTy_rep hrv (valHasTy_hasValKind htyv.1)
              have her' : EnvRep (cacc ++ [(x, cv')]) (acc ++ [(x, v)]) :=
                envRep_append her (.cons ⟨rfl, hsrep⟩ .nil)
              have hst' : StoreTyped p ht (fd.params ++ (pre ++ [LocalDef.mk x vt e']).map (fun l => (l.name, l.ty)))
                  (m.toStore (acc ++ [(x, v)])) := by
                refine ⟨hmt, ?_, ?_⟩
                · have heq : (fd.params ++ (pre ++ [LocalDef.mk x vt e']).map (fun l => (l.name, l.ty))).map (fun lv => (lv.1, lv.2.toTy)) =
                      (fd.params ++ pre.map (fun l => (l.name, l.ty))).map (fun lv => (lv.1, lv.2.toTy)) ++ [(x, vt.toTy)] := by
                    simp [List.map_append, List.append_assoc]
                  rw [heq]
                  exact Forall₂.append hst.loc (.cons ⟨rfl, htyv.1⟩ .nil)
                · refine ⟨fun y P o n hy => ?_, hst.spans.2⟩
                  simp only [Store.getLocal, Mem.toStore] at hy
                  have hgetApp := env_get?_append_singleton acc x v y
                  rw [hgetApp] at hy
                  cases h0 : CSubset.Env.get? acc y with
                  | some w =>
                    rw [h0] at hy; cases hy
                    exact hst.spans.1 y P o n h0
                  | none =>
                    rw [h0] at hy; dsimp only at hy
                    by_cases hxy : x = y
                    · simp only [hxy, ↓reduceIte, Option.some.injEq] at hy; subst hy
                      have hvtSpan : vt = .span := by
                        have h1 := htyv.1
                        cases vt <;> simp [ValTy.toTy, ValHasTy] at h1
                        rfl
                      exact htyv.2 (by rw [hvtSpan]; rfl)
                    · simp only [hxy, ↓reduceIte] at hy; cases hy
              have hrl' : Parse.resolveLocals pc0
                  (fd.params ++ (pre ++ [LocalDef.mk x vt e']).map (fun l => (l.name, l.ty))) crest = some lrest := by
                simpa only [List.map_append, List.map_cons, List.map_nil, List.append_assoc] using hr2
              obtain ⟨cfr, hcf, herF, hstF⟩ :=
                ih (pre ++ [LocalDef.mk x vt e']) lrest (cacc ++ [(x, cv')]) (acc ++ [(x, v)])
                  (by rw [hfdl, List.append_assoc]; rfl) hrl' hidx.2 her' hst' hf
              refine ⟨cfr, ?_, herF, hstF⟩
              simp only [List.foldlM_cons, bind, Option.bind, Option.pure_def, hcv, hconv]
              exact hcf
    have hst0 : StoreTyped p ht (fd.params ++ ([] : List LocalDef).map (fun l => (l.name, l.ty))) (m.toStore penv) := by
      simp only [List.map_nil, List.append_nil]
      exact ⟨hmt, hetP, ⟨hspP, fun q P o n hq => False.elim (no_span_in_mem hmt has hq)⟩⟩
    obtain ⟨cfr, hcf, herF, hstF⟩ :=
      hfold [] cfd.locals fd.locals cpenv penv rfl (by simpa [pc0, hparams] using hrlocs) hidxL herP hst0 hbf
    refine ⟨cfr, ?_, herF, hstF⟩
    unfold cBuildFrame
    simp only [bind, Option.bind, hparams, hcbp]
    exact hcf

/-! ## Loop helpers for ISO C17 `forN` / `forW` -/

private theorem cLoopCond_agrees {cσ : CStore} {σ : Store} (hr : StoreRep cσ σ)
    {x : Ident} {b : Index} {i n : Nat}
    (hlt_i : i < 2 ^ 32) (hlt_n : n < 2 ^ 32)
    (hx : σ.getLocal x = some (.u32 (UInt32.ofNat i)))
    (hb : evalIndex σ b = .ok n) :
    cLoopCond cσ x b = some (decide (i < n)) := by
  obtain ⟨cxv, hcxv, hrx⟩ := envRep_get?_some hr.loc hx
  cases cxv <;> simp only [StoredRep] at hrx <;> try exact hrx.elim
  rename_i cx
  have hcb : cIndexVal cσ b = some ⟨.uint, n⟩ := by
    cases b with
    | lit k =>
      simp only [evalIndex] at hb; cases hb
      simp [cIndexVal, hlt_n]
    | var y =>
      simp only [evalIndex] at hb
      cases hy : σ.getLocal y with
      | none => rw [hy] at hb; cases hb
      | some vy =>
        rw [hy] at hb
        cases vy with
        | u32 u =>
          simp only [Except.ok.injEq] at hb; subst hb
          obtain ⟨cyv, hcyv, hry⟩ := envRep_get?_some hr.loc hy
          cases cyv <;> simp only [StoredRep] at hry <;> try exact hry.elim
          rename_i cy
          rcases cy with ⟨ty, v⟩; obtain ⟨rfl, rfl⟩ := hry
          simp [cIndexVal, CStore.getLocal, hcyv]
        | _ => cases hb
  have hrx' : IntC.Rep cx (.u32 (UInt32.ofNat i)) := hrx
  have hrb' : IntC.Rep ⟨.uint, n⟩ (.u32 (UInt32.ofNat n)) :=
    ⟨rfl, by simp [UInt32.toNat_ofNat_of_lt' hlt_n]⟩
  obtain ⟨cr, hcr, _, hval⟩ := IntC.bin_u32 .lt (UInt32.ofNat i) (UInt32.ofNat n)
    (.bool (decide (UInt32.ofNat i < UInt32.ofNat n))) cx ⟨.uint, n⟩ rfl hrx' hrb'
  have hdec : decide (UInt32.ofNat i < UInt32.ofNat n) = decide (i < n) := by
    simp only [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hlt_i, UInt32.toNat_ofNat_of_lt' hlt_n]
  simp only [cLoopCond, CStore.getLocal, hcxv, hcb, bind, Option.bind, Option.pure_def, hcr, hval, hdec]
  cases decide (i < n) <;> rfl

private theorem cIncrU32_agrees {cσ : CStore} {σ : Store} (hr : StoreRep cσ σ)
    {x : Ident} {i : Nat} (hlt : i + 1 < 2 ^ 32)
    (hx : σ.getLocal x = some (.u32 (UInt32.ofNat i))) :
    ∃ cσ', cIncrU32 cσ x = some cσ' ∧
      StoreRep cσ' (σ.setLocal x (.u32 (UInt32.ofNat (i + 1)))) := by
  obtain ⟨cxv, hcxv, hrx⟩ := envRep_get?_some hr.loc hx
  cases cxv <;> simp only [StoredRep] at hrx <;> try exact hrx.elim
  rename_i cx
  have hlt_i : i < 2 ^ 32 := by omega
  have hadd : IntC.cBin .add cx ⟨.uint, 1⟩ = some ⟨.uint, i + 1⟩ := by
    have h1 : IntC.Rep cx (.u32 (UInt32.ofNat i)) := hrx
    have h2 : IntC.Rep ⟨.uint, 1⟩ (.u32 1) := ⟨rfl, rfl⟩
    obtain ⟨cr, hcr, hty, hv⟩ := IntC.bin_u32 .add (UInt32.ofNat i) 1 (.u32 (UInt32.ofNat i + 1)) cx ⟨.uint, 1⟩ rfl h1 h2
    have heq : (UInt32.ofNat i + (1 : UInt32)).toNat = i + 1 := by
      simp [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' hlt_i, Nat.mod_eq_of_lt hlt]
    rcases cr with ⟨t, v⟩; simp only at hty hv; subst hty; rw [heq] at hv; subst hv; exact hcr
  have hconv : cConvertAssign (.scalar cx) (.scalar ⟨.uint, i + 1⟩) = some (.scalar ⟨.uint, i + 1⟩) := by
    have hmod : ((i : Int) + 1) % (2 ^ 32 : Int) = (i : Int) + 1 := Int.emod_eq_of_lt (by omega) (by omega)
    simp only [cConvertAssign, hrx.1, IntC.conv, Option.map_some, hmod]
  have htoNat : (UInt32.ofNat (i + 1)).toNat = i + 1 := UInt32.toNat_ofNat_of_lt' hlt
  refine ⟨cσ.setLocal x (.scalar ⟨.uint, i + 1⟩), ?_, hr.mem, envRep_set hr.loc x ⟨rfl, by simp only [htoNat]; omega⟩⟩
  simp only [cIncrU32, CStore.getLocal, hcxv, bind, Option.bind, hadd, cWriteLoc, hconv, Option.pure_def]

/-! ## Core statement & function-call refinement (`resolveS_refines`, `resolveC_callAt_refines`) -/

/-- Check that `s` obeys the `mayFree = false` invariant against `p`. -/
def StmtFreeOk (p : Program) (mayFree : Bool) (s : Stmt) : Prop :=
  mayFree = false → stmtMayFreeU8 (buildU8ArrTbl p.structs) (buildFreeU8Tbl p) s = false

/-- Local-scope span safety for `s`: either `mayFree = false` (never frees a `u8`-array
containing block), OR `scope` contains no `ValTy.span`. -/
def ScopeFreeOk (_p : Program) (scope : List (Ident × ValTy)) (mayFree : Bool) : Prop :=
  mayFree = false ∨ scope.all (fun kv => kv.2 != .span) = true

private theorem wf_checkStmt_unpack_assign {wc : Wf.Ctx} {ret : Option ValTy} {l : LVal} {e : Expr}
    (h : Wf.checkStmt wc ret (.assign l e) = []) :
    ∃ t, Wf.inferLVal wc l = some t ∧ Wf.inferExpr wc e = some t ∧ Wf.isValTy t = true := by
  simp only [Wf.checkStmt, List.append_eq_nil_iff] at h
  have h2 := h.2
  cases hl : Wf.inferLVal wc l with
  | none => simp [hl] at h2
  | some tl =>
    cases he : Wf.inferExpr wc e with
    | none => simp [hl, he] at h2
    | some te =>
      simp only [hl, he] at h2
      split at h2
      · simp at h2
      · split at h2
        · simp at h2
        · rename_i hvt
          have hvt' : Wf.isValTy tl = true := by cases h1 : Wf.isValTy tl <;> simp_all
          split at h2
          · rename_i hc
            have hteq : tl = te := eq_of_beq (Bool.and_eq_true_iff.mp hc).1
            exact ⟨tl, rfl, by rw [hteq], hvt'⟩
          · simp at h2

private theorem find?_map_valTy_eq (ls : List (Ident × ValTy)) (x : Ident) :
    ((ls.map fun lv => (lv.1, lv.2.toTy)).find? (·.1 == x)).map Prod.snd =
      (ls.find? (·.1 == x)).map (fun lv => lv.2.toTy) := by
  induction ls with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.find?]
    cases a.1 == x
    · exact ih
    · rfl

private theorem cAllocReq_refines {cp : CProgram} {p : Program} {cfd : CFunDef} {fd : FunDef}
    {cσ : CStore} {σ : Store} {x : Ident} {t : Ty} {n : Option Index} {req : AllocReq} {obj : Value}
    (hres : ResolvedProg cp p)
    (hfun : Parse.resolveFun
      { structs := p.structs, globals := Wf.allGlobals p.globals p.ro,
        funs := cp.funs.map CFunDef.sig, hosts := p.hosts, scope := [], ret := none }
      cfd.sig cfd.locals cfd.body = some fd)
    (hloc : (fd.params ++ fd.locals.map fun l => (l.name, l.ty)).find? (·.1 == x) = some (x, .ptr t))
    (hr : StoreRep cσ σ)
    {pt : Ty} {pn : Option Index}
    (hallocP : Parse.resolveS
      { structs := p.structs, globals := Wf.allGlobals p.globals p.ro,
        funs := cp.funs.map CFunDef.sig, hosts := p.hosts,
        scope := fd.params ++ fd.locals.map fun l => (l.name, l.ty), ret := fd.ret }
      (.alloc x pt pn) = some (.alloc x t n))
    (hidx : stmtIdxOk (.alloc x t n) = true)
    (har : allocReq p σ t n = .ok (req, obj)) :
    ∃ cobj, cAllocReq cp cfd cσ x pt pn = some (req, cobj) ∧ StoredRep cobj obj := by
  obtain ⟨_, hparams, _, hlocsEq, _, _⟩ := resolveFun_sig hfun
  have hlt : cfd.localTy x = some (.ptr t) := by
    simp only [CFunDef.localTy, hparams, hlocsEq, hloc, Option.map_some]
  have hzt := cZeroTableFwd_rep p.structs
  have hvar : Parse.varTy
      { structs := p.structs, globals := Wf.allGlobals p.globals p.ro,
        funs := cp.funs.map CFunDef.sig, hosts := p.hosts,
        scope := fd.params ++ fd.locals.map fun l => (l.name, l.ty), ret := fd.ret } x = some (.ptr t) := by
    simp [Parse.varTy, hloc, ValTy.toTy]
  cases pn with
  | none =>
    simp only [Parse.resolveS, hvar] at hallocP
    split at hallocP
    · rename_i heqt; cases hallocP; clear heqt
      simp only [allocReq] at har
      cases hz : zeroOfTy (zeroTable p.structs) t with
      | none => rw [hz] at har; cases har
      | some z =>
        rw [hz] at har; cases har
        obtain ⟨cz, hcz, hrz⟩ := cZeroOfTy_rep hzt t hz
        refine ⟨cz, ?_, hrz⟩
        simp only [cAllocReq, hlt, hres.structs, ↓reduceIte, hcz, Option.map_some]
    · cases hallocP
  | some i =>
    simp only [Parse.resolveS, hvar] at hallocP
    cases t with
    | arr e bound =>
      simp only at hallocP
      split at hallocP
      · rename_i heqe; cases hallocP; subst heqe
        simp only [allocReq, bind, Except.bind] at har
        cases hi : evalIndex σ i with
        | error _ => rw [hi] at har; cases har
        | ok k =>
          rw [hi] at har; simp only at har
          split at har
          · rename_i hkb
            cases hz : zeroOfTy (zeroTable p.structs) e with
            | none => rw [hz] at har; cases har
            | some z =>
              rw [hz] at har; cases har
              have hklt : k < 2 ^ 32 := by
                cases i with
                | lit m =>
                  simp only [evalIndex] at hi; cases hi
                  exact of_decide_eq_true hidx
                | var y =>
                  simp only [evalIndex] at hi
                  cases hy : σ.getLocal y with
                  | none => rw [hy] at hi; cases hi
                  | some wy =>
                    rw [hy] at hi; cases wy <;> try cases hi
                    exact UInt32.toNat_lt _
              have hci := cEvalIndex_refines hr hklt hi
              obtain ⟨cz, hcz, hrz⟩ := cZeroOfTy_rep hzt e hz
              refine ⟨.arr (List.replicate k cz), ?_, ?_⟩
              · simp only [cAllocReq, bind, Option.bind, hci, hlt, hkb, and_self, ↓reduceIte,
                  hres.structs, hcz, Option.map_some]
              · simp only [Value.arrOf, StoredRep]
                clear hi hci hz hcz hkb hklt
                induction k with
                | zero => trivial
                | succ m ih => exact ⟨hrz, ih⟩
          · cases har
      · cases hallocP
    | _ => cases hallocP


/-! ## Pure operations never produce `Err.trap` -/

private theorem evalIndex_no_trap {σ : Store} {i : Index} {k : Nat} :
    evalIndex σ i ≠ .error (.trap k) := by
  cases i with
  | lit _ => simp [evalIndex]
  | var x =>
    simp only [evalIndex]
    cases σ.getLocal x with
    | none => simp
    | some v => cases v <;> simp

private theorem resolve_no_trap {σ : Store} :
    ∀ {l : LVal} {k : Nat}, resolve σ l ≠ .error (.trap k)
  | .var x, _ => by simp only [resolve]; cases σ.getLocal x <;> simp
  | .glob g, _ => by
    simp only [resolve]
    cases σ.glb.get? g with
    | none => cases σ.ro.get? g <;> simp
    | some _ => simp
  | .deref x, _ => by
    simp only [resolve]
    cases σ.getLocal x with
    | none => simp
    | some v =>
      cases v with
      | ptr q => simp only; cases σ.rootVal q.root <;> simp
      | _ => simp
  | .fld l f, k => by
    simp only [resolve, bind, Except.bind]
    cases hr : resolve σ l with
    | error e =>
      intro h; cases h; exact resolve_no_trap hr
    | ok loc =>
      cases loc with
      | lcl _ => simp
      | glb q => simp only; cases σ.readPath { root := q.root, steps := q.steps ++ [.fld f] } <;> simp
  | .idx l i, k => by
    simp only [resolve, bind, Except.bind]
    cases hi : evalIndex σ i with
    | error e => intro h; cases h; exact evalIndex_no_trap hi
    | ok n =>
      cases hr : resolve σ l with
      | error e => intro h; cases h; exact resolve_no_trap hr
      | ok loc =>
        cases loc with
        | lcl _ => simp
        | glb q =>
          simp only
          cases σ.readPath q with
          | none => simp
          | some av =>
            cases av with
            | arr vs => simp only; split <;> simp
            | _ => simp

private theorem evalExpr_no_trap {σ : Store} :
    ∀ {e : Expr} {k : Nat}, evalExpr σ e ≠ .error (.trap k)
  | .lit (.u8 _), _ | .lit (.u32 _), _ | .lit (.u64 _), _ | .lit (.bool _), _ | .null _, _ => by
    simp [evalExpr]
  | .rd l, k => by
    simp only [evalExpr, bind, Except.bind]
    cases hr : resolve σ l with
    | error e => intro h; cases h; exact resolve_no_trap hr
    | ok loc => cases loc <;> simp only [readLoc] <;> split <;> simp
  | .un o e, k => by
    simp only [evalExpr, bind, Except.bind]
    cases he : evalExpr σ e with
    | error _ => intro h; cases h; exact evalExpr_no_trap he
    | ok v => cases o <;> cases v <;> simp [evalUn, evalIsNeg]
  | .bin o a b, k => by
    cases o with
    | land =>
      simp only [evalExpr, bind, Except.bind]
      cases ha : evalExpr σ a with
      | error _ => intro h; cases h; exact evalExpr_no_trap ha
      | ok va =>
        cases va <;> try simp
        rename_i ba; cases ba <;> try simp
        cases hb : evalExpr σ b with
        | error _ => intro h; cases h; exact evalExpr_no_trap hb
        | ok vb => cases vb <;> simp
    | lor =>
      simp only [evalExpr, bind, Except.bind]
      cases ha : evalExpr σ a with
      | error _ => intro h; cases h; exact evalExpr_no_trap ha
      | ok va =>
        cases va <;> try simp
        rename_i ba; cases ba <;> try simp
        cases hb : evalExpr σ b with
        | error _ => intro h; cases h; exact evalExpr_no_trap hb
        | ok vb => cases vb <;> simp
    | _ =>
      simp only [evalExpr, bind, Except.bind]
      cases ha : evalExpr σ a with
      | error _ => intro h; cases h; exact evalExpr_no_trap ha
      | ok va =>
        cases hb : evalExpr σ b with
        | error _ => intro h; cases h; exact evalExpr_no_trap hb
        | ok vb =>
          cases va <;> cases vb <;> simp [evalBin, evalDivMod, evalShr, evalShl, evalSignedBin] <;>
            try (split <;> simp)
  | .cast s e, k => by
    simp only [evalExpr, bind, Except.bind]
    cases he : evalExpr σ e with
    | error _ => intro h; cases h; exact evalExpr_no_trap he
    | ok v => cases s <;> cases v <;> simp [evalCast]
  | .addr l, k => by
    simp only [evalExpr, bind, Except.bind]
    cases hr : resolve σ l with
    | error _ => intro h; cases h; exact resolve_no_trap hr
    | ok loc => cases loc <;> simp
  | .cond c a b, k => by
    simp only [evalExpr, bind, Except.bind]
    cases hc : evalExpr σ c with
    | error _ => intro h; cases h; exact evalExpr_no_trap hc
    | ok vc =>
      cases vc <;> try simp
      rename_i bc; cases bc <;> exact evalExpr_no_trap
  | .spanOf l o n, k => by
    simp only [evalExpr, bind, Except.bind]
    cases hr : resolve σ l with
    | error _ => intro h; cases h; exact resolve_no_trap hr
    | ok loc =>
      cases ho : evalExpr σ o with
      | error _ => intro h; cases h; exact evalExpr_no_trap ho
      | ok vo =>
        cases hn : evalExpr σ n with
        | error _ => intro h; cases h; exact evalExpr_no_trap hn
        | ok vn =>
          cases loc <;> cases vo <;> cases vn <;> simp [spanOfLoc]
          cases σ.readPath _ <;> try simp
          rename_i av; cases av <;> try simp
          split <;> simp
  | .spanLen e, k => by
    simp only [evalExpr, bind, Except.bind]
    cases he : evalExpr σ e with
    | error _ => intro h; cases h; exact evalExpr_no_trap he
    | ok v => cases v <;> simp [spanLenV]
  | .spanAt e i, k => by
    simp only [evalExpr, bind, Except.bind]
    cases he : evalExpr σ e with
    | error _ => intro h; cases h; exact evalExpr_no_trap he
    | ok ve =>
      cases hi : evalExpr σ i with
      | error _ => intro h; cases h; exact evalExpr_no_trap hi
      | ok vi =>
        cases ve with
        | span P o n =>
          cases vi with
          | u32 iu =>
            simp only [spanAtV]
            split <;> try simp
            cases σ.rootVal P.root <;> try simp
            cases σ.readPath P with
            | none => simp
            | some av =>
              cases av with
              | arr vs =>
                simp only
                cases vs[o + iu.toNat]? with
                | none => simp
                | some el => cases el <;> simp
              | _ => simp
          | _ => simp [spanAtV]
        | _ => cases vi <;> simp [spanAtV]
  | .spanSub e o n, k => by
    simp only [evalExpr, bind, Except.bind]
    cases he : evalExpr σ e with
    | error _ => intro h; cases h; exact evalExpr_no_trap he
    | ok ve =>
      cases ho : evalExpr σ o with
      | error _ => intro h; cases h; exact evalExpr_no_trap ho
      | ok vo =>
        cases hn : evalExpr σ n with
        | error _ => intro h; cases h; exact evalExpr_no_trap hn
        | ok vn =>
          cases ve <;> cases vo <;> cases vn <;> simp [spanSubV]
          split <;> simp

private theorem evalArgs_no_trap {σ : Store} :
    ∀ {args : List Expr} {k : Nat}, args.mapM (evalExpr σ) ≠ .error (.trap k)
  | [], _ => by simp [pure, Except.pure]
  | e :: es, k => by
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure]
    cases he : evalExpr σ e with
    | error _ => intro h; cases h; exact evalExpr_no_trap he
    | ok _ =>
      cases hes : es.mapM (evalExpr σ) with
      | error _ => intro h; cases h; exact evalArgs_no_trap hes
      | ok _ => simp

private theorem writeLoc_no_trap {σ : Store} {loc : Loc} {v : Value} {k : Nat} :
    writeLoc σ loc v ≠ .error (.trap k) := by
  cases loc with
  | lcl _ => simp only [writeLoc]; cases σ.getLocal _ <;> simp
  | glb _ =>
    simp only [writeLoc]
    split
    · simp
    · cases σ.writePath _ _ <;> simp

private theorem allocReq_no_trap {p : Program} {σ : Store} {t : Ty} {n : Option Index} {k : Nat} :
    allocReq p σ t n ≠ .error (.trap k) := by
  cases n with
  | none => simp only [allocReq]; cases zeroOfTy (zeroTable p.structs) t <;> simp
  | some i =>
    simp only [allocReq, bind, Except.bind]
    cases hi : evalIndex σ i with
    | error _ => intro h; cases h; exact evalIndex_no_trap hi
    | ok m =>
      cases t <;> try simp
      split
      · cases zeroOfTy (zeroTable p.structs) _ <;> simp
      · simp

private theorem bindParams_no_trap :
    ∀ {ps : List (Ident × ValTy)} {vs : List Value} {k : Nat}, bindParams ps vs ≠ .error (.trap k)
  | [], [], _ => by simp [bindParams]
  | [], _ :: _, _ => by simp [bindParams]
  | _ :: _, [], _ => by simp [bindParams]
  | (_, _) :: ps, _ :: vs, k => by
    simp only [bindParams, bind, Except.bind]
    cases h : bindParams ps vs with
    | error _ => intro heq; cases heq; exact bindParams_no_trap h
    | ok _ => simp

private theorem buildFrame_no_trap {m : Mem} {fd : FunDef} {vs : List Value} {k : Nat} :
    buildFrame m fd vs ≠ .error (.trap k) := by
  simp only [buildFrame, bind, Except.bind]
  cases hbp : bindParams fd.params vs with
  | error _ => intro h; cases h; exact bindParams_no_trap hbp
  | ok penv =>
    have hfold : ∀ (ls : List LocalDef) (acc : CSubset.Env),
        ls.foldlM (fun a ld => do let v ← evalExpr (m.toStore a) ld.init; .ok (a ++ [(ld.name, v)])) acc ≠ .error (.trap k) := by
      intro ls; induction ls with
      | nil => intro _; simp [pure, Except.pure]
      | cons ld rest ih =>
        intro acc
        simp only [List.foldlM_cons, bind, Except.bind]
        cases he : evalExpr (m.toStore acc) ld.init with
        | error _ => intro h; cases h; exact evalExpr_no_trap he
        | ok _ => exact ih _
    exact hfold fd.locals penv

private theorem lookupFun_no_trap {p : Program} {f : Ident} {k : Nat} :
    lookupFun p f ≠ .error (.trap k) := by
  simp only [lookupFun]; cases p.funs.find? _ <;> simp

private theorem writeLoc_preserves_host {σ σ' : Store} {loc : Loc} {v : Value}
    (h : writeLoc σ loc v = .ok σ') : σ'.host = σ.host := by
  cases loc with
  | lcl x => simp only [writeLoc] at h; cases hx : σ.getLocal x <;> rw [hx] at h <;> cases h; rfl
  | glb q =>
    simp only [writeLoc] at h; split at h; · cases h
    cases hwp : σ.writePath q v with
    | none => rw [hwp] at h; cases h
    | some σ₁ =>
      rw [hwp] at h; cases h
      simp only [Store.writePath] at hwp
      cases hrt : σ.rootVal q.root <;> rw [hrt] at hwp <;> try cases hwp
      simp only at hwp
      cases hsp : Value.setPath _ q.steps v <;> rw [hsp] at hwp <;> cases hwp
      cases q.root <;> rfl

private theorem execAt_preserves_host {p : Program}
    {callee : Stmt → Store → Except Err (Store × Outcome)}
    (hch : ∀ s σ σ' out, callee s σ = .ok (σ', out) → σ'.host = σ.host) :
    ∀ {s : Stmt} {σ σ' : Store} {out : Outcome},
      execAt p callee s σ = .ok (σ', out) → σ'.host = σ.host
  | .skip, _, _, _, h => by cases h; rfl
  | .assign l e, σ, σ', out, h => by
    simp only [execAt, bind, Except.bind] at h
    cases hrl : resolve σ l with
    | error _ => rw [hrl] at h; cases h
    | ok loc =>
      rw [hrl] at h; dsimp only at h
      cases he : evalExpr σ e with
      | error _ => rw [he] at h; cases h
      | ok v =>
        rw [he] at h; dsimp only at h
        cases hw : writeLoc σ loc v <;> rw [hw] at h <;> cases h
        exact writeLoc_preserves_host hw
  | .seq a b, σ, σ', out, h => by
    simp only [execAt, bind, Except.bind] at h
    cases ha : execAt p callee a σ with
    | error _ => rw [ha] at h; cases h
    | ok r₁ =>
      rw [ha] at h; dsimp only at h; rcases r₁ with ⟨σ₁, o₁⟩
      cases o₁ with
      | normal => exact (execAt_preserves_host hch h).trans (execAt_preserves_host hch ha)
      | ret _ => cases h; exact execAt_preserves_host hch ha
  | .cond c a b, σ, σ', out, h => by
    simp only [execAt, bind, Except.bind] at h
    cases hc : evalExpr σ c <;> rw [hc] at h <;> try cases h
    dsimp only at h; rename_i vc; cases vc <;> try cases h
    rename_i bc; cases bc <;> exact execAt_preserves_host hch h
  | .forN x b body, σ, σ', out, h => by
    simp only [execAt, bind, Except.bind] at h
    cases hb : evalIndex σ b <;> rw [hb] at h <;> try cases h
    dsimp only at h; rename_i n
    have hloop : ∀ rem i σ₀, forLoop (execAt p callee body) x i rem σ₀ = .ok (σ', out) → σ'.host = σ₀.host := by
      intro rem; induction rem with
      | zero => intro _ _ hl; cases hl; rfl
      | succ r ih =>
        intro i σ₀ hl
        simp only [forLoop, bind, Except.bind] at hl
        cases hbd : execAt p callee body (σ₀.setLocal x (.u32 (UInt32.ofNat i))) with
        | error _ => rw [hbd] at hl; cases hl
        | ok r₁ =>
          rw [hbd] at hl; dsimp only at hl; rcases r₁ with ⟨σ₁, o₁⟩
          have h1 : σ₁.host = σ₀.host := execAt_preserves_host hch (σ := σ₀.setLocal x (.u32 (UInt32.ofNat i))) hbd
          cases o₁ with
          | normal => exact (ih (i + 1) σ₁ hl).trans h1
          | ret _ => cases hl; exact h1
    exact hloop n 0 σ h
  | .forW x b g body, σ, σ', out, h => by
    simp only [execAt, bind, Except.bind] at h
    cases hb : evalIndex σ b <;> rw [hb] at h <;> try cases h
    dsimp only at h; rename_i n
    have hloop : ∀ rem i σ₀, forLoopW (execAt p callee body) g x i rem σ₀ = .ok (σ', out) → σ'.host = σ₀.host := by
      intro rem; induction rem with
      | zero => intro _ _ hl; cases hl; rfl
      | succ r ih =>
        intro i σ₀ hl
        simp only [forLoopW, bind, Except.bind] at hl
        cases hg : evalExpr (σ₀.setLocal x (.u32 (UInt32.ofNat i))) g <;> rw [hg] at hl <;> try cases hl
        dsimp only at hl; rename_i vg; cases vg <;> try cases hl
        rename_i bg; cases bg
        · cases hl; rfl
        · cases hbd : execAt p callee body (σ₀.setLocal x (.u32 (UInt32.ofNat i))) with
          | error _ => rw [hbd] at hl; cases hl
          | ok r₁ =>
            rw [hbd] at hl; dsimp only at hl; rcases r₁ with ⟨σ₁, o₁⟩
            have h1 : σ₁.host = σ₀.host := execAt_preserves_host hch (σ := σ₀.setLocal x (.u32 (UInt32.ofNat i))) hbd
            cases o₁ with
            | normal => exact (ih (i + 1) σ₁ hl).trans h1
            | ret _ => cases hl; exact h1
    exact hloop n 0 σ h
  | .ret none, _, _, _, h => by cases h; rfl
  | .ret (some e), σ, _, _, h => by
    simp only [execAt, bind, Except.bind] at h
    cases he : evalExpr σ e <;> rw [he] at h <;> cases h; rfl
  | .trap _, _, _, _, h => by cases h
  | .host dst f args, σ, σ', out, h => by
    simp only [execAt, bind, Except.bind] at h
    cases hvs : args.mapM (evalExpr σ) with
    | error _ => rw [hvs] at h; cases h
    | ok vs =>
      rw [hvs] at h; dsimp only at h
      cases hr : σ.host.reply f vs σ.tr <;> rw [hr] at h <;> try cases h
      rename_i ov; cases dst with
      | none => cases h; rfl
      | some x =>
        cases ov with
        | none => cases h
        | some v =>
          dsimp only at h
          cases hw : writeLoc { σ with tr := σ.tr ++ [(f, vs)] } (.lcl x) v <;> rw [hw] at h <;> cases h
          simpa using writeLoc_preserves_host hw
  | .alloc x t n, σ, σ', out, h => by
    simp only [execAt, bind, Except.bind] at h
    cases har : allocReq p σ t n with
    | error _ => rw [har] at h; cases h
    | ok rv =>
      rw [har] at h; dsimp only at h; split at h
      · cases hw : writeLoc { (σ.allocBlock rv.2).1 with ah := .alloc rv.1 σ.next :: σ.ah } (.lcl x) _ <;> rw [hw] at h <;> cases h
        simpa [Store.allocBlock] using writeLoc_preserves_host hw
      · cases hw : writeLoc { σ with ah := .refuse rv.1 :: σ.ah } (.lcl x) .null <;> rw [hw] at h <;> cases h
        simpa using writeLoc_preserves_host hw
  | .free x _, σ, σ', out, h => by
    simp only [execAt] at h
    cases hx : σ.getLocal x <;> rw [hx] at h <;> try cases h
    rename_i v; cases v <;> try cases h
    rename_i q; cases q with
    | mk rt st =>
      cases rt <;> try cases h
      cases st <;> try cases h
      dsimp only at h; cases hhp : σ.hp.get? _ <;> rw [hhp] at h <;> cases h; rfl
  | .call dst f args, σ, σ', out, h => by
    simp only [execAt, bind, Except.bind] at h
    cases hlk : lookupFun p f with
    | error _ => rw [hlk] at h; cases h
    | ok fd =>
      rw [hlk] at h; dsimp only at h
      cases hvs : args.mapM (evalExpr σ) with
      | error _ => rw [hvs] at h; cases h
      | ok vs =>
        rw [hvs] at h; dsimp only at h
        cases hfr : buildFrame σ.toMem fd vs with
        | error _ => rw [hfr] at h; cases h
        | ok fr =>
          rw [hfr] at h; dsimp only at h
          cases hbd : callee fd.body (σ.toMem.toStore fr) with
          | error _ => rw [hbd] at h; cases h
          | ok r₁ =>
            rw [hbd] at h; dsimp only at h; rcases r₁ with ⟨σ₁, o₁⟩
            have h1 : σ₁.host = σ.host := hch _ (σ.toMem.toStore fr) _ _ hbd
            cases dst with
            | none => cases h; exact h1
            | some x =>
              cases o₁ with
              | normal => cases h
              | ret ov =>
                cases ov with
                | none => cases h
                | some v =>
                  dsimp only at h
                  cases hw : writeLoc (σ₁.toMem.toStore σ.loc) (.lcl x) v <;> rw [hw] at h <;> cases h
                  exact (writeLoc_preserves_host hw).trans h1

private theorem execStmt_preserves_host {p : Program} :
    ∀ (d : Nat) {s : Stmt} {σ σ' : Store} {out : Outcome},
      execStmt p d s σ = .ok (σ', out) → σ'.host = σ.host
  | 0 => execAt_preserves_host (fun _ _ _ _ h => by cases h)
  | d + 1 => execAt_preserves_host (fun _ _ _ _ h => execStmt_preserves_host d h)

private theorem valTy_canAccept_toTy {lt rt : ValTy} (h : lt.canAccept rt = true) :
    lt.toTy = rt.toTy := by
  cases lt <;> cases rt <;> simp only [ValTy.canAccept, ValTy.toTy] at h ⊢
  all_goals first | rfl | cases h | (have heq := eq_of_beq h; cases heq; rfl)

/-- Hypothesis on the callee evaluator passed into `execAt`. -/
def CalleeRefines (cp : CProgram) (p : Program)
    (callee : Stmt → Store → Except Err (Store × Outcome)) : Prop :=
  (∀ s σ σ' out, callee s σ = .ok (σ', out) → σ'.host = σ.host) ∧
  ∀ {cfd : CFunDef} {fd : FunDef} {ht : HeapTypes} {cm : CMem} {m : Mem}
    {cfr : CEnv} {fr : CSubset.Env} {mayFree : Bool},
    cLookupFun cp fd.name = some cfd →
    fd ∈ p.funs →
    Parse.resolveFun
      { structs := p.structs, globals := Wf.allGlobals p.globals p.ro,
        funs := cp.funs.map CFunDef.sig, hosts := p.hosts, scope := [], ret := none }
      cfd.sig cfd.locals cfd.body = some fd →
    (mayFree = false → ((buildFreeU8Tbl p).find? (·.1 == fd.name)).map Prod.snd = some false) →
    HostTyped p m.host →
    MemRep cm m → MemTyped p ht m → AllSizesOk p ht →
    EnvRep cfr fr →
    StoreTyped p ht (fd.params ++ fd.locals.map fun l => (l.name, l.ty)) (m.toStore fr) →
    (∀ σ' out, callee fd.body (m.toStore fr) = .ok (σ', out) →
      ∃ cm' cov ht', CCallBody cp cfd (cm.toStore cfr) (.ok cm' cov) ∧
        HtLe ht ht' ∧ MemRep cm' σ'.toMem ∧ MemTyped p ht' σ'.toMem ∧ AllSizesOk p ht' ∧
        (mayFree = false → SpanPreserved p ht (m.toStore fr) σ') ∧
        (match out with
         | .normal => fd.ret = none ∧ cov = none
         | .ret ov => OptValRep cov ov ∧
             match fd.ret, ov with
             | some rt, some v => ValHasTy p ht' v rt.toTy ∧ (rt = .span → SpanIn σ' v)
             | none, none => True
             | _, _ => False)) ∧
    (∀ k, callee fd.body (m.toStore fr) = .error (.trap k) →
      CCallBody cp cfd (cm.toStore cfr) (.trap k))

/-- **Single-level statement refinement (`CSubset.execAt` → ISO C17 `CSem.CEvalStmt`)**:
Handles all 11 statement forms (including true re-evaluating ISO C17 `forN`/`forW` loops,
`alloc`, `free`, `host`, and `call`) once, without duplicating across call depths. -/
theorem execAt_refines {cp : CProgram} {p : Program}
    {callee : Stmt → Store → Except Err (Store × Outcome)}
    (hres : ResolvedProg cp p) (hok : C17Ok p = true)
    (hcallee : CalleeRefines cp p callee)
    {cfd : CFunDef} {fd : FunDef} {earlier : List FunDef}
    (hfun : Parse.resolveFun
      { structs := p.structs, globals := Wf.allGlobals p.globals p.ro,
        funs := cp.funs.map CFunDef.sig, hosts := p.hosts, scope := [], ret := none }
      cfd.sig cfd.locals cfd.body = some fd)
    (hearlier : ∀ f ∈ earlier, f ∈ p.funs) :
    let pc : Parse.Ctx :=
      { structs := p.structs, globals := Wf.allGlobals p.globals p.ro,
        funs := cp.funs.map CFunDef.sig, hosts := p.hosts,
        scope := fd.params ++ fd.locals.map (fun l => (l.name, l.ty)), ret := fd.ret }
    let wc : Wf.Ctx :=
      { structs := p.structs, globals := p.globals, funs := earlier,
        locals := fd.params ++ fd.locals.map (fun l => (l.name, l.ty)),
        hosts := p.hosts, ro := p.ro }
    ∀ {ps : PStmt} {s : Stmt} {ht : HeapTypes} {cσ : CStore} {σ : Store} {mayFree : Bool},
      Parse.resolveS pc ps = some s →
      Wf.checkStmt wc fd.ret s = [] →
      stmtLoopOk s = true →
      stmtIdxOk s = true →
      StmtFreeOk p mayFree s →
      ScopeFreeOk p wc.locals mayFree →
      HostTyped p σ.host →
      StoreRep cσ σ →
      StoreTyped p ht wc.locals σ →
      AllSizesOk p ht →
      (∀ σ', execAt p callee s σ = .ok (σ', .normal) →
        ∃ cσ' ht', CEvalStmt cp cfd cσ ps (.normal cσ') ∧
          HtLe ht ht' ∧ StoreRep cσ' σ' ∧ StoreTyped p ht' wc.locals σ' ∧
          AllSizesOk p ht' ∧ (mayFree = false → SpanPreserved p ht σ σ')) ∧
      (∀ σ' ov, execAt p callee s σ = .ok (σ', .ret ov) →
        ∃ cσ' cov ht', CEvalStmt cp cfd cσ ps (.ret cσ' cov) ∧
          HtLe ht ht' ∧ StoreRep cσ' σ' ∧ OptValRep cov ov ∧
          MemTyped p ht' σ'.toMem ∧ AllSizesOk p ht' ∧
          (mayFree = false → SpanPreserved p ht σ σ') ∧
          (match fd.ret, ov with
           | some rt, some v => ValHasTy p ht' v rt.toTy ∧ (rt = .span → SpanIn σ' v)
           | none, none => True
           | _, _ => False)) ∧
      (∀ k, execAt p callee s σ = .error (.trap k) →
        CEvalStmt cp cfd cσ ps (.trap k)) := by
  have ⟨hwf1, _, hfunOk⟩ :
      p.wf = true ∧ freeSpanSafe p = true ∧
      p.funs.all (fun fd => fd.locals.all (fun l => exprIdxOk l.init) && stmtLoopOk fd.body && stmtIdxOk fd.body) = true := by
    simp only [C17Ok, Bool.and_eq_true] at hok
    exact ⟨hok.1.1, hok.1.2, hok.2⟩
  obtain ⟨hchkS, hchkG, hfunPW, hcheckFuns⟩ := wf_unpack hwf1
  obtain ⟨_, hparams, hret, hlocsEq, _, _⟩ := resolveFun_sig hfun
  intro pc wc ps
  induction ps with
  | skip =>
    intro s ht cσ σ mayFree hps _ _ _ _ _ _ hr hst has
    cases hps
    exact ⟨(fun σ' h => by cases h; exact ⟨cσ, ht, .skip, fun _ _ h => h, hr, hst, has, fun _ => spanPreserved_refl p ht σ⟩),
           (fun _ _ h => by cases h),
           (fun _ h => by cases h)⟩
  | assign pl pe =>
    intro s ht cσ σ mayFree hps hwf _ hidx _ _ _ hr hst has
    simp only [Parse.resolveS, bind, Option.bind, Option.pure_def] at hps
    cases hrl : Parse.resolveL pc pl with
    | none => rw [hrl] at hps; cases hps
    | some l =>
      rw [hrl] at hps; dsimp only at hps
      cases hre : Parse.resolveE pc pe (Parse.lvTy pc l) with
      | none => rw [hre] at hps; cases hps
      | some e =>
        rw [hre] at hps; cases hps
        obtain ⟨t, htl, hte, hvt⟩ := wf_checkStmt_unpack_assign hwf
        simp only [stmtIdxOk, Bool.and_eq_true] at hidx
        have hctxP : CtxOfProg p wc := ⟨rfl, rfl, rfl⟩
        have hctxM : CtxMatch pc wc := ⟨rfl, rfl, rfl⟩
        refine ⟨fun σ' h => ?_, fun _ _ h => ?_, fun k h => ?_⟩
        · simp only [execAt, bind, Except.bind] at h
          cases hresL : resolve σ l with
          | error _ => rw [hresL] at h; cases h
          | ok loc =>
            rw [hresL] at h; dsimp only at h
            cases hev : evalExpr σ e with
            | error _ => rw [hev] at h; cases h
            | ok v =>
              rw [hev] at h; dsimp only at h
              cases hwl : writeLoc σ loc v with
              | error _ => rw [hwl] at h; cases h
              | ok σ₁ =>
                rw [hwl] at h; cases h
                have hcloc := cResolveLVal_refines hctxM hr hst hrl hidx.1 hresL
                obtain ⟨cv, hcv, hrv⟩ := cEvalExpr_refines hctxP hctxM hr hst hre hte hidx.2 hev
                have htyv := evalExpr_hasTy hctxP hst hte hev
                have hlocT1 := resolve_hasTy hctxP hst htl hresL
                obtain ⟨cσ', hcw, hr'⟩ := cWriteLoc_refines hr hst hlocT1 hvt htyv.1 hrv hwl
                have hlocT2 : (fun loc' : Loc => match loc' with
                    | .lcl x => (((fd.params ++ fd.locals.map fun l => (l.name, l.ty)).map fun lv => (lv.1, lv.2.toTy)).find? (·.1 == x)).map Prod.snd = some t
                    | .glb q => pathTy p ht q = some t) loc := by
                  cases loc with
                  | glb q => exact hlocT1
                  | lcl x =>
                    dsimp only
                    cases l with
                    | var y =>
                      simp only [resolve] at hresL
                      cases hy : σ.getLocal y <;> rw [hy] at hresL <;> cases hresL
                      simp only [Wf.inferLVal, Wf.Ctx.local?, wc] at htl
                      rw [find?_map_valTy_eq]
                      cases hf : (fd.params ++ fd.locals.map fun l => (l.name, l.ty)).find? (·.1 == x) with
                      | none => simp [hf] at htl
                      | some lv => simp only [hf, Option.map_some] at htl ⊢; exact htl
                    | glob g =>
                      exfalso; simp only [resolve] at hresL
                      cases h1 : σ.glb.get? g with
                      | some _ => rw [h1] at hresL; cases hresL
                      | none => rw [h1] at hresL; cases h2 : σ.ro.get? g <;> rw [h2] at hresL <;> cases hresL
                    | deref y =>
                      exfalso; simp only [resolve] at hresL
                      cases hx : σ.getLocal y <;> rw [hx] at hresL <;> try cases hresL
                      rename_i v'; cases v' <;> try cases hresL
                      dsimp only at hresL; cases hrt : σ.rootVal _ <;> rw [hrt] at hresL <;> cases hresL
                    | fld l' f =>
                      exfalso; simp only [resolve, bind, Except.bind] at hresL
                      cases hr0 : resolve σ l' <;> rw [hr0] at hresL <;> try cases hresL
                      dsimp only at hresL; rename_i l0; cases l0 <;> try cases hresL
                      dsimp only at hresL; cases hread : σ.readPath _ <;> rw [hread] at hresL <;> cases hresL
                    | idx l' i =>
                      exfalso; simp only [resolve, bind, Except.bind] at hresL
                      cases hi0 : evalIndex σ i <;> rw [hi0] at hresL <;> try cases hresL
                      dsimp only at hresL; cases hr0 : resolve σ l' <;> rw [hr0] at hresL <;> try cases hresL
                      dsimp only at hresL; rename_i l0; cases l0 <;> try cases hresL
                      dsimp only at hresL; cases hrp : σ.readPath _ <;> rw [hrp] at hresL <;> try cases hresL
                      rename_i av; cases av <;> try cases hresL
                      dsimp only at hresL; split at hresL <;> cases hresL
                obtain ⟨hst', hsp'⟩ := writeLoc_preserves_storeTyped hst has hlocT2 hvt htyv.1 htyv.2 hwl
                exact ⟨cσ', ht, .assign hcloc hcv hcw, fun _ _ h => h, hr', hst', has, fun _ => hsp'⟩
        · simp only [execAt, bind, Except.bind] at h
          cases h1 : resolve σ l with
          | error _ => rw [h1] at h; cases h
          | ok loc =>
            rw [h1] at h; dsimp only at h
            cases h2 : evalExpr σ e with
            | error _ => rw [h2] at h; cases h
            | ok v =>
              rw [h2] at h; dsimp only at h
              cases h3 : writeLoc σ loc v <;> rw [h3] at h <;> cases h
        · simp only [execAt, bind, Except.bind] at h
          cases h1 : resolve σ l with
          | error _ => rw [h1] at h; cases h; exact False.elim (resolve_no_trap h1)
          | ok loc =>
            rw [h1] at h; dsimp only at h
            cases h2 : evalExpr σ e with
            | error _ => rw [h2] at h; cases h; exact False.elim (evalExpr_no_trap h2)
            | ok v =>
              rw [h2] at h; dsimp only at h
              cases h3 : writeLoc σ loc v with
              | error _ => rw [h3] at h; cases h; exact False.elim (writeLoc_no_trap h3)
              | ok _ => rw [h3] at h; cases h
  | seq pa pb iha ihb =>
    intro s ht cσ σ mayFree hps hwf hloop hidx hfree hsc hht hr hst has
    simp only [Parse.resolveS, bind, Option.bind, Option.pure_def] at hps
    cases hra : Parse.resolveS pc pa with
    | none => rw [hra] at hps; cases hps
    | some a =>
      rw [hra] at hps; dsimp only at hps
      cases hrb : Parse.resolveS pc pb with
      | none => rw [hrb] at hps; cases hps
      | some b =>
        rw [hrb] at hps; cases hps
        simp only [Wf.checkStmt, List.append_eq_nil_iff] at hwf
        simp only [stmtLoopOk, stmtIdxOk, Bool.and_eq_true] at hloop hidx
        have hfa : StmtFreeOk p mayFree a := fun hm => (Bool.or_eq_false_iff.mp (hfree hm)).1
        have hfb : StmtFreeOk p mayFree b := fun hm => (Bool.or_eq_false_iff.mp (hfree hm)).2
        have qa := iha hra hwf.1 hloop.1 hidx.1 hfa hsc hht hr hst has
        refine ⟨fun σ' h => ?_, fun σ' ov h => ?_, fun k h => ?_⟩
        · simp only [execAt, bind, Except.bind] at h
          cases ha : execAt p callee a σ with
          | error _ => rw [ha] at h; cases h
          | ok r₁ =>
            rw [ha] at h; dsimp only at h; rcases r₁ with ⟨σ₁, o₁⟩
            cases o₁ with
            | ret _ => cases h
            | normal =>
              obtain ⟨cσ₁, ht₁, hevA, hle₁, hr₁, hst₁, has₁, hsp₁⟩ := qa.1 σ₁ ha
              have hht₁ : HostTyped p σ₁.host := (execAt_preserves_host hcallee.1 ha).symm ▸ hht
              have qb := ihb hrb hwf.2 hloop.2 hidx.2 hfb hsc hht₁ hr₁ hst₁ has₁
              obtain ⟨cσ₂, ht₂, hevB, hle₂, hr₂, hst₂, has₂, hsp₂⟩ := qb.1 σ' h
              exact ⟨cσ₂, ht₂, .seq_normal hevA hevB, fun b t hb => hle₂ b t (hle₁ b t hb),
                hr₂, hst₂, has₂, fun hm => spanPreserved_trans hle₁ (hsp₁ hm) (hsp₂ hm)⟩
        · simp only [execAt, bind, Except.bind] at h
          cases ha : execAt p callee a σ with
          | error _ => rw [ha] at h; cases h
          | ok r₁ =>
            rw [ha] at h; dsimp only at h; rcases r₁ with ⟨σ₁, o₁⟩
            cases o₁ with
            | ret ov₁ =>
              cases h
              obtain ⟨cσ₁, cov, ht₁, hevA, hle₁, hr₁, hov, hmt₁, has₁, hsp₁, hrt₁⟩ := qa.2.1 σ' ov ha
              exact ⟨cσ₁, cov, ht₁, .seq_ret hevA, hle₁, hr₁, hov, hmt₁, has₁, hsp₁, hrt₁⟩
            | normal =>
              obtain ⟨cσ₁, ht₁, hevA, hle₁, hr₁, hst₁, has₁, hsp₁⟩ := qa.1 σ₁ ha
              have hht₁ : HostTyped p σ₁.host := (execAt_preserves_host hcallee.1 ha).symm ▸ hht
              have qb := ihb hrb hwf.2 hloop.2 hidx.2 hfb hsc hht₁ hr₁ hst₁ has₁
              obtain ⟨cσ₂, cov, ht₂, hevB, hle₂, hr₂, hov, hmt₂, has₂, hsp₂, hrt₂⟩ := qb.2.1 σ' ov h
              exact ⟨cσ₂, cov, ht₂, .seq_normal hevA hevB, fun b t hb => hle₂ b t (hle₁ b t hb),
                hr₂, hov, hmt₂, has₂, fun hm => spanPreserved_trans hle₁ (hsp₁ hm) (hsp₂ hm), hrt₂⟩
        · simp only [execAt, bind, Except.bind] at h
          cases ha : execAt p callee a σ with
          | error e =>
            rw [ha] at h; cases h; exact .seq_trap (qa.2.2 k ha)
          | ok r₁ =>
            rw [ha] at h; dsimp only at h; rcases r₁ with ⟨σ₁, o₁⟩
            cases o₁ with
            | ret _ => cases h
            | normal =>
              obtain ⟨cσ₁, ht₁, hevA, _, hr₁, hst₁, has₁, _⟩ := qa.1 σ₁ ha
              have hht₁ : HostTyped p σ₁.host := (execAt_preserves_host hcallee.1 ha).symm ▸ hht
              have qb := ihb hrb hwf.2 hloop.2 hidx.2 hfb hsc hht₁ hr₁ hst₁ has₁
              exact .seq_normal hevA (qb.2.2 k h)
  | cond pc' pa pb iha ihb =>
    intro s ht cσ σ mayFree hps hwf hloop hidx hfree hsc hht hr hst has
    simp only [Parse.resolveS, bind, Option.bind, Option.pure_def] at hps
    cases hrc : Parse.resolveE pc pc' Parse.boolTy with
    | none => rw [hrc] at hps; cases hps
    | some c =>
      rw [hrc] at hps; dsimp only at hps
      cases hra : Parse.resolveS pc pa with
      | none => rw [hra] at hps; cases hps
      | some a =>
        rw [hra] at hps; dsimp only at hps
        cases hrb : Parse.resolveS pc pb with
        | none => rw [hrb] at hps; cases hps
        | some b =>
          rw [hrb] at hps; cases hps
          simp only [Wf.checkStmt, List.append_eq_nil_iff] at hwf
          have htc : Wf.inferExpr wc c = some (.scalar .bool) := by
            have h1 := hwf.1.1.2
            split at h1
            · exact eq_of_beq (by assumption)
            · simp at h1
          simp only [stmtLoopOk, stmtIdxOk, Bool.and_eq_true] at hloop hidx
          have hfa : StmtFreeOk p mayFree a := fun hm => (Bool.or_eq_false_iff.mp (hfree hm)).1
          have hfb : StmtFreeOk p mayFree b := fun hm => (Bool.or_eq_false_iff.mp (hfree hm)).2
          have hctxP : CtxOfProg p wc := ⟨rfl, rfl, rfl⟩
          have hctxM : CtxMatch pc wc := ⟨rfl, rfl, rfl⟩
          have qa := iha hra hwf.1.2 hloop.1 hidx.1.2 hfa hsc hht hr hst has
          have qb := ihb hrb hwf.2 hloop.2 hidx.2 hfb hsc hht hr hst has
          refine ⟨fun σ' h => ?_, fun σ' ov h => ?_, fun k h => ?_⟩
          · simp only [execAt, bind, Except.bind] at h
            cases hc : evalExpr σ c with
            | error _ => rw [hc] at h; cases h
            | ok vc =>
              rw [hc] at h; dsimp only at h; cases vc <;> try cases h
              rename_i bc
              obtain ⟨cc, hcc, hrcc⟩ := cEvalExpr_refines hctxP hctxM hr hst hrc htc hidx.1.1 hc
              have hct : cIsTrue cc = some bc := by
                cases cc <;> simp only [ValRep] at hrcc <;> try exact hrcc.elim
                simp only [cIsTrue, hrcc.2]; cases bc <;> rfl
              cases bc
              · obtain ⟨cσ', ht', hev, hrest⟩ := qb.1 σ' h
                exact ⟨cσ', ht', .cond_false hcc hct hev, hrest⟩
              · obtain ⟨cσ', ht', hev, hrest⟩ := qa.1 σ' h
                exact ⟨cσ', ht', .cond_true hcc hct hev, hrest⟩
          · simp only [execAt, bind, Except.bind] at h
            cases hc : evalExpr σ c with
            | error _ => rw [hc] at h; cases h
            | ok vc =>
              rw [hc] at h; dsimp only at h; cases vc <;> try cases h
              rename_i bc
              obtain ⟨cc, hcc, hrcc⟩ := cEvalExpr_refines hctxP hctxM hr hst hrc htc hidx.1.1 hc
              have hct : cIsTrue cc = some bc := by
                cases cc <;> simp only [ValRep] at hrcc <;> try exact hrcc.elim
                simp only [cIsTrue, hrcc.2]; cases bc <;> rfl
              cases bc
              · obtain ⟨cσ', cov, ht', hev, hrest⟩ := qb.2.1 σ' ov h
                exact ⟨cσ', cov, ht', .cond_false hcc hct hev, hrest⟩
              · obtain ⟨cσ', cov, ht', hev, hrest⟩ := qa.2.1 σ' ov h
                exact ⟨cσ', cov, ht', .cond_true hcc hct hev, hrest⟩
          · simp only [execAt, bind, Except.bind] at h
            cases hc : evalExpr σ c with
            | error _ => rw [hc] at h; cases h; exact False.elim (evalExpr_no_trap hc)
            | ok vc =>
              rw [hc] at h; dsimp only at h; cases vc <;> try cases h
              rename_i bc
              obtain ⟨cc, hcc, hrcc⟩ := cEvalExpr_refines hctxP hctxM hr hst hrc htc hidx.1.1 hc
              have hct : cIsTrue cc = some bc := by
                cases cc <;> simp only [ValRep] at hrcc <;> try exact hrcc.elim
                simp only [cIsTrue, hrcc.2]; cases bc <;> rfl
              cases bc
              · exact .cond_false hcc hct (qb.2.2 k h)
              · exact .cond_true hcc hct (qa.2.2 k h)
  | forN x b pbody ihb =>
    intro s ht cσ σ mayFree hps hwf hloop hidx hfree hsc hht hr hst has
    simp only [Parse.resolveS] at hps
    cases hrb : Parse.resolveS pc pbody with
    | none => rw [hrb] at hps; cases hps
    | some body =>
      rw [hrb] at hps; simp only [Option.map_some, Option.some.injEq] at hps; subst hps
      simp only [Wf.checkStmt, List.append_eq_nil_iff] at hwf
      have hxTy : ((fd.params ++ fd.locals.map fun l => (l.name, l.ty)).find? (·.1 == x)).map Prod.snd = some (.scalar .u32) := by
        have h1 := hwf.1.1.1.1
        split at h1
        · exact eq_of_beq (by assumption)
        · simp at h1
      have hxTyM : (((fd.params ++ fd.locals.map fun l => (l.name, l.ty)).map fun lv => (lv.1, lv.2.toTy)).find? (·.1 == x)).map Prod.snd = some (.scalar .u32) := by
        rw [find?_map_valTy_eq]
        cases hf : (fd.params ++ fd.locals.map fun l => (l.name, l.ty)).find? (·.1 == x) with
        | none => simp [hf] at hxTy
        | some lv => simp only [hf, Option.map_some, Option.some.injEq] at hxTy ⊢; rw [hxTy]; rfl
      have hxNotAss : x ∉ Wf.Stmt.assigns body := by
        have h1 := hwf.1.2
        split at h1
        · simp at h1
        · rename_i hnc; intro hm; exact hnc (by simp [hm])
      simp only [stmtLoopOk, Bool.and_eq_true] at hloop
      have hbProps : (∀ y, b = .var y → y ≠ x ∧ y ∉ Wf.Stmt.assigns body) ∧
                     (∀ k, b = .lit k → k < 2 ^ 32) := by
        cases b with
        | lit k =>
          exact ⟨(fun _ h => by cases h), (fun k' h => by cases h; exact of_decide_eq_true hloop.1)⟩
        | var y =>
          have ⟨hne, hna⟩ := Bool.and_eq_true_iff.mp hloop.1
          exact ⟨(fun y' h => by
            cases h
            refine ⟨bne_iff_ne.mp hne, fun hm => ?_⟩
            simp [hm] at hna),
            (fun _ h => by cases h)⟩
      have hwfB := hwf.2
      have hfreeB : StmtFreeOk p mayFree body := hfree
      -- Initial write `x = 0u`
      have hinitX : ∀ (σ₀ : Store) (cσ₀ : CStore) (ht₀ : HeapTypes),
          StoreRep cσ₀ σ₀ → StoreTyped p ht₀ wc.locals σ₀ → AllSizesOk p ht₀ →
          ∀ n, evalIndex σ₀ b = .ok n →
          ∃ cσ₁, cWriteLoc cσ₀ (.lcl x) (.scalar ⟨.uint, 0⟩) = some cσ₁ ∧
            StoreRep cσ₁ (σ₀.setLocal x (.u32 0)) ∧
            StoreTyped p ht₀ wc.locals (σ₀.setLocal x (.u32 0)) ∧
            (σ₀.setLocal x (.u32 0)).getLocal x = some (.u32 0) ∧
            evalIndex (σ₀.setLocal x (.u32 0)) b = .ok n ∧
            n < 2 ^ 32 := by
        intro σ₀ cσ₀ ht₀ hr₀ hst₀ has₀ n hbn
        have hxSome : ∃ old, σ₀.getLocal x = some old ∧ ValHasTy p ht₀ old (.scalar .u32) := by
          have hg := envTyped_get? hst₀.loc x
          simp only [wc] at hg
          cases hf : ((fd.params ++ fd.locals.map fun l => (l.name, l.ty)).map fun lv => (lv.1, lv.2.toTy)).find? (·.1 == x) with
          | none => rw [hf] at hxTyM; cases hxTyM
          | some dt =>
            rcases dt with ⟨dk, dty⟩
            simp only [hf, Option.map_some, Option.some.injEq] at hxTyM; subst hxTyM; rw [hf] at hg
            cases hgx : σ₀.loc.get? x with
            | none => rw [hgx] at hg; exact hg.elim
            | some old => rw [hgx] at hg; exact ⟨old, hgx, hg⟩
        obtain ⟨old, hxOld, holdTy⟩ := hxSome
        have hwl : writeLoc σ₀ (.lcl x) (.u32 0) = .ok (σ₀.setLocal x (.u32 0)) := by simp [writeLoc, hxOld]
        obtain ⟨cσ₁, hcw, hr₁⟩ := cWriteLoc_refines (loc := .lcl x) (t := .scalar .u32) (cv := .scalar ⟨.uint, 0⟩) (v := .u32 0) hr₀ hst₀ ⟨old, hxOld, holdTy⟩ rfl (by trivial) ⟨rfl, rfl⟩ hwl
        obtain ⟨hst₁, _⟩ := writeLoc_preserves_storeTyped hst₀ has₀ hxTyM rfl (by trivial) (fun h => by cases h) hwl
        have hnlt : n < 2 ^ 32 := by
          cases b with
          | lit k => simp only [evalIndex] at hbn; cases hbn; exact hbProps.2 n rfl
          | var y =>
            simp only [evalIndex] at hbn
            cases hy : σ₀.getLocal y with
            | none => rw [hy] at hbn; cases hbn
            | some vy =>
              rw [hy] at hbn
              cases vy with
              | u32 u => cases hbn; exact UInt32.toNat_lt u
              | _ => cases hbn
        have hb' : evalIndex (σ₀.setLocal x (.u32 0)) b = .ok n := by
          cases b with
          | lit k => exact hbn
          | var y =>
            have hne := (hbProps.1 y rfl).1
            simp only [evalIndex, store_getLocal_setLocal_ne σ₀ (Ne.symm hne)]
            exact hbn
        exact ⟨cσ₁, hcw, hr₁, hst₁, store_getLocal_setLocal_eq σ₀ hxOld, hb', hnlt⟩
      -- Loop invariant by induction on remaining iterations `rem`
      have hloopInd : ∀ (rem i n : Nat) (ht₀ : HeapTypes) (cσ₀ : CStore) (σ₀ : Store),
          i + rem = n → n < 2 ^ 32 →
          σ₀.getLocal x = some (.u32 (UInt32.ofNat i)) →
          evalIndex σ₀ b = .ok n →
          HostTyped p σ₀.host →
          StoreRep cσ₀ σ₀ → StoreTyped p ht₀ wc.locals σ₀ → AllSizesOk p ht₀ →
          (∀ σ', forLoop (execAt p callee body) x i rem σ₀ = .ok (σ', .normal) →
            ∃ cσ' ht', CForNLoop cp cfd x b pbody cσ₀ (.normal cσ') ∧
              HtLe ht₀ ht' ∧ StoreRep cσ' σ' ∧ StoreTyped p ht' wc.locals σ' ∧
              AllSizesOk p ht' ∧ (mayFree = false → SpanPreserved p ht₀ σ₀ σ')) ∧
          (∀ σ' ov, forLoop (execAt p callee body) x i rem σ₀ = .ok (σ', .ret ov) →
            ∃ cσ' cov ht', CForNLoop cp cfd x b pbody cσ₀ (.ret cσ' cov) ∧
              HtLe ht₀ ht' ∧ StoreRep cσ' σ' ∧ OptValRep cov ov ∧
              MemTyped p ht' σ'.toMem ∧ AllSizesOk p ht' ∧
              (mayFree = false → SpanPreserved p ht₀ σ₀ σ') ∧
              (match fd.ret, ov with
               | some rt, some v => ValHasTy p ht' v rt.toTy ∧ (rt = .span → SpanIn σ' v)
               | none, none => True
               | _, _ => False)) ∧
          (∀ k, forLoop (execAt p callee body) x i rem σ₀ = .error (.trap k) →
            CForNLoop cp cfd x b pbody cσ₀ (.trap k)) := by
        intro rem; induction rem with
        | zero =>
          intro i n ht₀ cσ₀ σ₀ hsum hnlt hx₀ hb₀ _ hr₀ hst₀ has₀
          have hi : i = n := by omega
          subst hi
          have hcond : cLoopCond cσ₀ x b = some false := by
            rw [cLoopCond_agrees hr₀ hnlt hnlt hx₀ hb₀]; simp
          refine ⟨fun σ' h => ?_, (fun _ _ h => by cases h), (fun _ h => by cases h)⟩
          cases h
          rw [store_setLocal_self hx₀]
          exact ⟨cσ₀, ht₀, .done hcond, fun _ _ h => h, hr₀, hst₀, has₀, fun _ => spanPreserved_refl p ht₀ σ₀⟩
        | succ r ih =>
          intro i n ht₀ cσ₀ σ₀ hsum hnlt hx₀ hb₀ hht₀ hr₀ hst₀ has₀
          have hilt : i < n := by omega
          have hi32 : i < 2 ^ 32 := by omega
          have hi1 : i + 1 < 2 ^ 32 := by omega
          have hcond : cLoopCond cσ₀ x b = some true := by
            rw [cLoopCond_agrees hr₀ hi32 hnlt hx₀ hb₀]; simp [hilt]
          have hsetSelf : σ₀.setLocal x (.u32 (UInt32.ofNat i)) = σ₀ := store_setLocal_self hx₀
          have qb := ihb hrb hwfB hloop.2 hidx hfreeB hsc hht₀ hr₀ hst₀ has₀
          refine ⟨fun σ' h => ?_, fun σ' ov h => ?_, fun k h => ?_⟩
          · simp only [forLoop, hsetSelf, bind, Except.bind] at h
            cases hbd : execAt p callee body σ₀ with
            | error _ => rw [hbd] at h; cases h
            | ok r₁ =>
              rw [hbd] at h; rcases r₁ with ⟨σ₁, o₁⟩
              cases o₁ with
              | ret _ => cases h
              | normal =>
                obtain ⟨cσ₁, ht₁, hevB, hle₁, hr₁, hst₁, has₁, hsp₁⟩ := qb.1 σ₁ hbd
                have hx₁ : σ₁.getLocal x = some (.u32 (UInt32.ofNat i)) :=
                  (execAt_preserves_unassigned hxNotAss hbd).trans hx₀
                have hb₁ : evalIndex σ₁ b = .ok n := by
                  cases b with
                  | lit _ => exact hb₀
                  | var y =>
                    simp only [evalIndex] at hb₀ ⊢
                    rw [execAt_preserves_unassigned (hbProps.1 y rfl).2 hbd]; exact hb₀
                obtain ⟨cσ₂, hinc, hr₂⟩ := cIncrU32_agrees hr₁ hi1 hx₁
                have hwl₂ : writeLoc σ₁ (.lcl x) (.u32 (UInt32.ofNat (i + 1))) = .ok (σ₁.setLocal x (.u32 (UInt32.ofNat (i + 1)))) := by
                  simp [writeLoc, hx₁]
                obtain ⟨hst₂, hsp₂⟩ := writeLoc_preserves_storeTyped hst₁ has₁ hxTyM rfl (by trivial) (fun h => by cases h) hwl₂
                have hx₂ : (σ₁.setLocal x (.u32 (UInt32.ofNat (i + 1)))).getLocal x = some (.u32 (UInt32.ofNat (i + 1))) :=
                  store_getLocal_setLocal_eq σ₁ hx₁
                have hb₂ : evalIndex (σ₁.setLocal x (.u32 (UInt32.ofNat (i + 1)))) b = .ok n := by
                  cases b with
                  | lit _ => exact hb₁
                  | var y =>
                    simp only [evalIndex, store_getLocal_setLocal_ne σ₁ (Ne.symm (hbProps.1 y rfl).1)]
                    exact hb₁
                have hht₂ : HostTyped p (σ₁.setLocal x (.u32 (UInt32.ofNat (i + 1)))).host :=
                  (execAt_preserves_host hcallee.1 hbd).symm ▸ hht₀
                have hrem : forLoop (execAt p callee body) x (i + 1) r (σ₁.setLocal x (.u32 (UInt32.ofNat (i + 1)))) = .ok (σ', .normal) := by
                  cases r with
                  | zero =>
                    simp only [forLoop] at h ⊢
                    rw [store_setLocal_self hx₂]
                    exact h
                  | succ r' =>
                    simp only [forLoop] at h ⊢
                    have hss : (σ₁.setLocal x (.u32 (UInt32.ofNat (i + 1)))).setLocal x (.u32 (UInt32.ofNat (i + 1))) =
                        σ₁.setLocal x (.u32 (UInt32.ofNat (i + 1))) := store_setLocal_self hx₂
                    rw [hss]; exact h
                obtain ⟨cσ', ht', hfl, hle₂, hr', hst', has', hsp₃⟩ :=
                  (ih (i + 1) n ht₁ cσ₂ (σ₁.setLocal x (.u32 (UInt32.ofNat (i + 1)))) (by omega) hnlt hx₂ hb₂ hht₂ hr₂ hst₂ has₁).1 σ' hrem
                exact ⟨cσ', ht', .step_normal hcond hevB hinc hfl,
                  fun b t hb => hle₂ b t (hle₁ b t hb), hr', hst', has',
                  fun hm => spanPreserved_trans hle₁ (hsp₁ hm) (spanPreserved_trans (fun _ _ h => h) hsp₂ (hsp₃ hm))⟩
          · simp only [forLoop, hsetSelf, bind, Except.bind] at h
            cases hbd : execAt p callee body σ₀ with
            | error _ => rw [hbd] at h; cases h
            | ok r₁ =>
              rw [hbd] at h; rcases r₁ with ⟨σ₁, o₁⟩
              cases o₁ with
              | ret ov₁ =>
                cases h
                obtain ⟨cσ₁, cov, ht₁, hevB, hrest⟩ := qb.2.1 σ' ov hbd
                exact ⟨cσ₁, cov, ht₁, .step_ret hcond hevB, hrest⟩
              | normal =>
                obtain ⟨cσ₁, ht₁, hevB, hle₁, hr₁, hst₁, has₁, hsp₁⟩ := qb.1 σ₁ hbd
                have hx₁ := (execAt_preserves_unassigned hxNotAss hbd).trans hx₀
                have hb₁ : evalIndex σ₁ b = .ok n := by
                  cases b with | lit _ => exact hb₀ | var y => simp only [evalIndex] at hb₀ ⊢; rw [execAt_preserves_unassigned (hbProps.1 y rfl).2 hbd]; exact hb₀
                obtain ⟨cσ₂, hinc, hr₂⟩ := cIncrU32_agrees hr₁ hi1 hx₁
                have hwl₂ : writeLoc σ₁ (.lcl x) (.u32 (UInt32.ofNat (i + 1))) = .ok (σ₁.setLocal x (.u32 (UInt32.ofNat (i + 1)))) := by simp [writeLoc, hx₁]
                obtain ⟨hst₂, hsp₂⟩ := writeLoc_preserves_storeTyped hst₁ has₁ hxTyM rfl (by trivial) (fun h => by cases h) hwl₂
                have hx₂ := store_getLocal_setLocal_eq (w := .u32 (UInt32.ofNat (i + 1))) σ₁ hx₁
                have hb₂ : evalIndex (σ₁.setLocal x (.u32 (UInt32.ofNat (i + 1)))) b = .ok n := by
                  cases b with | lit _ => exact hb₁ | var y => simp only [evalIndex, store_getLocal_setLocal_ne σ₁ (Ne.symm (hbProps.1 y rfl).1)]; exact hb₁
                have hht₂ : HostTyped p (σ₁.setLocal x (.u32 (UInt32.ofNat (i + 1)))).host := (execAt_preserves_host hcallee.1 hbd).symm ▸ hht₀
                have hrem : forLoop (execAt p callee body) x (i + 1) r (σ₁.setLocal x (.u32 (UInt32.ofNat (i + 1)))) = .ok (σ', .ret ov) := by
                  cases r with
                  | zero => simp only [forLoop] at h; cases h
                  | succ r' => simp only [forLoop] at h ⊢; rw [store_setLocal_self hx₂]; exact h
                obtain ⟨cσ', cov, ht', hfl, hle₂, hr', hov, hmt', has', hsp₃, hrt'⟩ :=
                  (ih (i + 1) n ht₁ cσ₂ (σ₁.setLocal x (.u32 (UInt32.ofNat (i + 1)))) (by omega) hnlt hx₂ hb₂ hht₂ hr₂ hst₂ has₁).2.1 σ' ov hrem
                exact ⟨cσ', cov, ht', .step_normal hcond hevB hinc hfl,
                  fun b t hb => hle₂ b t (hle₁ b t hb), hr', hov, hmt', has',
                  fun hm => spanPreserved_trans hle₁ (hsp₁ hm) (spanPreserved_trans (fun _ _ h => h) hsp₂ (hsp₃ hm)), hrt'⟩
          · simp only [forLoop, hsetSelf, bind, Except.bind] at h
            cases hbd : execAt p callee body σ₀ with
            | error _ => rw [hbd] at h; cases h; exact .step_trap hcond (qb.2.2 k hbd)
            | ok r₁ =>
              rw [hbd] at h; rcases r₁ with ⟨σ₁, o₁⟩
              cases o₁ with
              | ret _ => cases h
              | normal =>
                obtain ⟨cσ₁, ht₁, hevB, _, hr₁, hst₁, has₁, _⟩ := qb.1 σ₁ hbd
                have hx₁ := (execAt_preserves_unassigned hxNotAss hbd).trans hx₀
                have hb₁ : evalIndex σ₁ b = .ok n := by
                  cases b with | lit _ => exact hb₀ | var y => simp only [evalIndex] at hb₀ ⊢; rw [execAt_preserves_unassigned (hbProps.1 y rfl).2 hbd]; exact hb₀
                obtain ⟨cσ₂, hinc, hr₂⟩ := cIncrU32_agrees hr₁ hi1 hx₁
                have hwl₂ : writeLoc σ₁ (.lcl x) (.u32 (UInt32.ofNat (i + 1))) = .ok (σ₁.setLocal x (.u32 (UInt32.ofNat (i + 1)))) := by simp [writeLoc, hx₁]
                obtain ⟨hst₂, _⟩ := writeLoc_preserves_storeTyped hst₁ has₁ hxTyM rfl (by trivial) (fun h => by cases h) hwl₂
                have hx₂ := store_getLocal_setLocal_eq (w := .u32 (UInt32.ofNat (i + 1))) σ₁ hx₁
                have hb₂ : evalIndex (σ₁.setLocal x (.u32 (UInt32.ofNat (i + 1)))) b = .ok n := by
                  cases b with | lit _ => exact hb₁ | var y => simp only [evalIndex, store_getLocal_setLocal_ne σ₁ (Ne.symm (hbProps.1 y rfl).1)]; exact hb₁
                have hht₂ : HostTyped p (σ₁.setLocal x (.u32 (UInt32.ofNat (i + 1)))).host := (execAt_preserves_host hcallee.1 hbd).symm ▸ hht₀
                have hrem : forLoop (execAt p callee body) x (i + 1) r (σ₁.setLocal x (.u32 (UInt32.ofNat (i + 1)))) = .error (.trap k) := by
                  cases r with
                  | zero => simp only [forLoop] at h; cases h
                  | succ r' => simp only [forLoop] at h ⊢; rw [store_setLocal_self hx₂]; exact h
                exact .step_normal hcond hevB hinc
                  ((ih (i + 1) n ht₁ cσ₂ (σ₁.setLocal x (.u32 (UInt32.ofNat (i + 1)))) (by omega) hnlt hx₂ hb₂ hht₂ hr₂ hst₂ has₁).2.2 k hrem)
      -- Connect `execAt` for `.forN` to `hinitX` + `hloopInd`
      have hforEq : ∀ (n : Nat),
          forLoop (execAt p callee body) x 0 n (σ.setLocal x (.u32 0)) =
            forLoop (execAt p callee body) x 0 n σ := by
        intro n
        have hss : (σ.setLocal x (.u32 0)).setLocal x (.u32 0) = σ.setLocal x (.u32 0) := by
          cases σ with
          | mk _ loc _ _ _ _ _ _ _ =>
            simp only [Store.setLocal]; congr 1
            clear hwf hloop hidx hfree hr hst has hht
            induction loc with
            | nil => rfl
            | cons a rest ih =>
              rcases a with ⟨k, v⟩
              simp only [CSubset.Env.set]
              by_cases hkx : k = x
              · simp [CSubset.Env.set, hkx]
              · simp [CSubset.Env.set, hkx, ih]
        cases n with
        | zero => simp [forLoop, hss]
        | succ m => simp [forLoop, hss]
      refine ⟨fun σ' h => ?_, fun σ' ov h => ?_, fun k h => ?_⟩
      · simp only [execAt, bind, Except.bind] at h
        cases hb : evalIndex σ b with
        | error _ => rw [hb] at h; cases h
        | ok n =>
          rw [hb] at h; dsimp only at h
          obtain ⟨cσ₀, hcw, hr₀, hst₀, hx₀, hb₀, hnlt⟩ := hinitX σ cσ ht hr hst has n hb
          rw [← hforEq n] at h
          obtain ⟨cσ', ht', hfl, hle, hr', hst', has', hsp'⟩ :=
            (hloopInd n 0 n ht cσ₀ (σ.setLocal x (.u32 0)) (Nat.zero_add n) hnlt hx₀ hb₀ hht hr₀ hst₀ has).1 σ' h
          exact ⟨cσ', ht', .forN hcw hfl, hle, hr', hst', has', hsp'⟩
      · simp only [execAt, bind, Except.bind] at h
        cases hb : evalIndex σ b with
        | error _ => rw [hb] at h; cases h
        | ok n =>
          rw [hb] at h; dsimp only at h
          obtain ⟨cσ₀, hcw, hr₀, hst₀, hx₀, hb₀, hnlt⟩ := hinitX σ cσ ht hr hst has n hb
          rw [← hforEq n] at h
          obtain ⟨cσ', cov, ht', hfl, hrest⟩ :=
            (hloopInd n 0 n ht cσ₀ (σ.setLocal x (.u32 0)) (Nat.zero_add n) hnlt hx₀ hb₀ hht hr₀ hst₀ has).2.1 σ' ov h
          exact ⟨cσ', cov, ht', .forN hcw hfl, hrest⟩
      · simp only [execAt, bind, Except.bind] at h
        cases hb : evalIndex σ b with
        | error _ => rw [hb] at h; cases h; exact False.elim (evalIndex_no_trap hb)
        | ok n =>
          rw [hb] at h; dsimp only at h
          obtain ⟨cσ₀, hcw, hr₀, hst₀, hx₀, hb₀, hnlt⟩ := hinitX σ cσ ht hr hst has n hb
          rw [← hforEq n] at h
          exact .forN hcw
            ((hloopInd n 0 n ht cσ₀ (σ.setLocal x (.u32 0)) (Nat.zero_add n) hnlt hx₀ hb₀ hht hr₀ hst₀ has).2.2 k h)
  | forW x b pg pbody ihb =>
    intro s ht cσ σ mayFree hps hwf hloop hidx hfree hsc hht hr hst has
    simp only [Parse.resolveS, bind, Option.bind, Option.pure_def] at hps
    cases hrg : Parse.resolveE pc pg Parse.boolTy with
    | none => rw [hrg] at hps; cases hps
    | some g =>
      rw [hrg] at hps; dsimp only at hps
      cases hrb : Parse.resolveS pc pbody with
      | none => rw [hrb] at hps; cases hps
      | some body =>
        rw [hrb] at hps; cases hps
        simp only [Wf.checkStmt, List.append_eq_nil_iff] at hwf
        have hxTy : ((fd.params ++ fd.locals.map fun l => (l.name, l.ty)).find? (·.1 == x)).map Prod.snd = some (.scalar .u32) := by
          have h1 := hwf.1.1.1.1.1.1
          split at h1
          · exact eq_of_beq (by assumption)
          · simp at h1
        have hxTyM : (((fd.params ++ fd.locals.map fun l => (l.name, l.ty)).map fun lv => (lv.1, lv.2.toTy)).find? (·.1 == x)).map Prod.snd = some (.scalar .u32) := by
          rw [find?_map_valTy_eq]
          cases hf : (fd.params ++ fd.locals.map fun l => (l.name, l.ty)).find? (·.1 == x) with
          | none => simp [hf] at hxTy
          | some lv => simp only [hf, Option.map_some, Option.some.injEq] at hxTy ⊢; rw [hxTy]; rfl
        have htg : Wf.inferExpr wc g = some (.scalar .bool) := by
          have h1 := hwf.1.2
          split at h1
          · exact eq_of_beq (by assumption)
          · simp at h1
        have hxNotAss : x ∉ Wf.Stmt.assigns body := by
          have h1 := hwf.1.1.1.2
          split at h1
          · simp at h1
          · rename_i hnc; intro hm; exact hnc (by simp [hm])
        simp only [stmtLoopOk, stmtIdxOk, Bool.and_eq_true] at hloop hidx
        have hbProps : (∀ y, b = .var y → y ≠ x ∧ y ∉ Wf.Stmt.assigns body) ∧
                       (∀ k, b = .lit k → k < 2 ^ 32) := by
          cases b with
          | lit k => exact ⟨(fun _ h => by cases h), (fun k' h => by cases h; exact of_decide_eq_true hloop.1)⟩
          | var y =>
            have ⟨hne, hna⟩ := Bool.and_eq_true_iff.mp hloop.1
            exact ⟨(fun y' h => by
              cases h
              refine ⟨bne_iff_ne.mp hne, fun hm => ?_⟩
              simp [hm] at hna),
              (fun _ h => by cases h)⟩
        have hwfB := hwf.2
        have hfreeB : StmtFreeOk p mayFree body := hfree
        have hctxP : CtxOfProg p wc := ⟨rfl, rfl, rfl⟩
        have hctxM : CtxMatch pc wc := ⟨rfl, rfl, rfl⟩
        have hinitX : ∀ (σ₀ : Store) (cσ₀ : CStore) (ht₀ : HeapTypes),
            StoreRep cσ₀ σ₀ → StoreTyped p ht₀ wc.locals σ₀ → AllSizesOk p ht₀ →
            ∀ n, evalIndex σ₀ b = .ok n →
            ∃ cσ₁, cWriteLoc cσ₀ (.lcl x) (.scalar ⟨.uint, 0⟩) = some cσ₁ ∧
              StoreRep cσ₁ (σ₀.setLocal x (.u32 0)) ∧
              StoreTyped p ht₀ wc.locals (σ₀.setLocal x (.u32 0)) ∧
              (σ₀.setLocal x (.u32 0)).getLocal x = some (.u32 0) ∧
              evalIndex (σ₀.setLocal x (.u32 0)) b = .ok n ∧
              n < 2 ^ 32 := by
          intro σ₀ cσ₀ ht₀ hr₀ hst₀ has₀ n hbn
          have hxSome : ∃ old, σ₀.getLocal x = some old ∧ ValHasTy p ht₀ old (.scalar .u32) := by
            have hg := envTyped_get? hst₀.loc x
            simp only [wc] at hg
            cases hf : ((fd.params ++ fd.locals.map fun l => (l.name, l.ty)).map fun lv => (lv.1, lv.2.toTy)).find? (·.1 == x) with
            | none => rw [hf] at hxTyM; cases hxTyM
            | some dt =>
              rcases dt with ⟨dk, dty⟩
              simp only [hf, Option.map_some, Option.some.injEq] at hxTyM; subst hxTyM; rw [hf] at hg
              cases hgx : σ₀.loc.get? x with
              | none => rw [hgx] at hg; exact hg.elim
              | some old => rw [hgx] at hg; exact ⟨old, hgx, hg⟩
          obtain ⟨old, hxOld, holdTy⟩ := hxSome
          have hwl : writeLoc σ₀ (.lcl x) (.u32 0) = .ok (σ₀.setLocal x (.u32 0)) := by simp [writeLoc, hxOld]
          obtain ⟨cσ₁, hcw, hr₁⟩ := cWriteLoc_refines (loc := .lcl x) (t := .scalar .u32) (cv := .scalar ⟨.uint, 0⟩) (v := .u32 0) hr₀ hst₀ ⟨old, hxOld, holdTy⟩ rfl (by trivial) ⟨rfl, rfl⟩ hwl
          obtain ⟨hst₁, _⟩ := writeLoc_preserves_storeTyped hst₀ has₀ hxTyM rfl (by trivial) (fun h => by cases h) hwl
          have hnlt : n < 2 ^ 32 := by
            cases b with
            | lit k => simp only [evalIndex] at hbn; cases hbn; exact hbProps.2 n rfl
            | var y =>
              simp only [evalIndex] at hbn
              cases hy : σ₀.getLocal y with
              | none => rw [hy] at hbn; cases hbn
              | some vy =>
                rw [hy] at hbn
                cases vy with
                | u32 u => cases hbn; exact UInt32.toNat_lt u
                | _ => cases hbn
          have hb' : evalIndex (σ₀.setLocal x (.u32 0)) b = .ok n := by
            cases b with
            | lit _ => exact hbn
            | var y => simp only [evalIndex, store_getLocal_setLocal_ne σ₀ (Ne.symm (hbProps.1 y rfl).1)]; exact hbn
          exact ⟨cσ₁, hcw, hr₁, hst₁, store_getLocal_setLocal_eq σ₀ hxOld, hb', hnlt⟩
        have hloopInd : ∀ (rem i n : Nat) (ht₀ : HeapTypes) (cσ₀ : CStore) (σ₀ : Store),
            i + rem = n → n < 2 ^ 32 →
            σ₀.getLocal x = some (.u32 (UInt32.ofNat i)) →
            evalIndex σ₀ b = .ok n →
            HostTyped p σ₀.host →
            StoreRep cσ₀ σ₀ → StoreTyped p ht₀ wc.locals σ₀ → AllSizesOk p ht₀ →
            (∀ σ', forLoopW (execAt p callee body) g x i rem σ₀ = .ok (σ', .normal) →
              ∃ cσ' ht', CForWLoop cp cfd x b pg pbody cσ₀ (.normal cσ') ∧
                HtLe ht₀ ht' ∧ StoreRep cσ' σ' ∧ StoreTyped p ht' wc.locals σ' ∧
                AllSizesOk p ht' ∧ (mayFree = false → SpanPreserved p ht₀ σ₀ σ')) ∧
            (∀ σ' ov, forLoopW (execAt p callee body) g x i rem σ₀ = .ok (σ', .ret ov) →
              ∃ cσ' cov ht', CForWLoop cp cfd x b pg pbody cσ₀ (.ret cσ' cov) ∧
                HtLe ht₀ ht' ∧ StoreRep cσ' σ' ∧ OptValRep cov ov ∧
                MemTyped p ht' σ'.toMem ∧ AllSizesOk p ht' ∧
                (mayFree = false → SpanPreserved p ht₀ σ₀ σ') ∧
                (match fd.ret, ov with
                 | some rt, some v => ValHasTy p ht' v rt.toTy ∧ (rt = .span → SpanIn σ' v)
                 | none, none => True
                 | _, _ => False)) ∧
            (∀ k, forLoopW (execAt p callee body) g x i rem σ₀ = .error (.trap k) →
              CForWLoop cp cfd x b pg pbody cσ₀ (.trap k)) := by
          intro rem; induction rem with
          | zero =>
            intro i n ht₀ cσ₀ σ₀ hsum hnlt hx₀ hb₀ _ hr₀ hst₀ has₀
            have hi : i = n := by omega
            subst hi
            have hcond : cLoopCond cσ₀ x b = some false := by
              rw [cLoopCond_agrees hr₀ hnlt hnlt hx₀ hb₀]; simp
            refine ⟨fun σ' h => ?_, (fun _ _ h => by cases h), (fun _ h => by cases h)⟩
            cases h; rw [store_setLocal_self hx₀]
            exact ⟨cσ₀, ht₀, .done_bound hcond, fun _ _ h => h, hr₀, hst₀, has₀, fun _ => spanPreserved_refl p ht₀ σ₀⟩
          | succ r ih =>
            intro i n ht₀ cσ₀ σ₀ hsum hnlt hx₀ hb₀ hht₀ hr₀ hst₀ has₀
            have hilt : i < n := by omega
            have hi32 : i < 2 ^ 32 := by omega
            have hi1 : i + 1 < 2 ^ 32 := by omega
            have hcond : cLoopCond cσ₀ x b = some true := by
              rw [cLoopCond_agrees hr₀ hi32 hnlt hx₀ hb₀]; simp [hilt]
            have hsetSelf : σ₀.setLocal x (.u32 (UInt32.ofNat i)) = σ₀ := store_setLocal_self hx₀
            have qb := ihb hrb hwfB hloop.2 hidx.2 hfreeB hsc hht₀ hr₀ hst₀ has₀
            refine ⟨fun σ' h => ?_, fun σ' ov h => ?_, fun k h => ?_⟩
            · simp only [forLoopW, hsetSelf, bind, Except.bind] at h
              cases hg : evalExpr σ₀ g with
              | error _ => rw [hg] at h; cases h
              | ok vg =>
                rw [hg] at h; cases vg <;> try cases h
                rename_i bg
                obtain ⟨cg, hcg, hrcg⟩ := cEvalExpr_refines hctxP hctxM hr₀ hst₀ hrg htg hidx.1 hg
                have hgt : cIsTrue cg = some bg := by
                  cases cg <;> simp only [ValRep] at hrcg <;> try exact hrcg.elim
                  simp only [cIsTrue, hrcg.2]; cases bg <;> rfl
                cases bg
                · cases h
                  exact ⟨cσ₀, ht₀, .done_guard hcond hcg hgt, fun _ _ h => h, hr₀, hst₀, has₀, fun _ => spanPreserved_refl p ht₀ σ₀⟩
                · cases hbd : execAt p callee body σ₀ with
                  | error _ => rw [hbd] at h; cases h
                  | ok r₁ =>
                    rw [hbd] at h; rcases r₁ with ⟨σ₁, o₁⟩
                    cases o₁ with
                    | ret _ => cases h
                    | normal =>
                      obtain ⟨cσ₁, ht₁, hevB, hle₁, hr₁, hst₁, has₁, hsp₁⟩ := qb.1 σ₁ hbd
                      have hx₁ := (execAt_preserves_unassigned hxNotAss hbd).trans hx₀
                      have hb₁ : evalIndex σ₁ b = .ok n := by
                        cases b with | lit _ => exact hb₀ | var y => simp only [evalIndex] at hb₀ ⊢; rw [execAt_preserves_unassigned (hbProps.1 y rfl).2 hbd]; exact hb₀
                      obtain ⟨cσ₂, hinc, hr₂⟩ := cIncrU32_agrees hr₁ hi1 hx₁
                      have hwl₂ : writeLoc σ₁ (.lcl x) (.u32 (UInt32.ofNat (i + 1))) = .ok (σ₁.setLocal x (.u32 (UInt32.ofNat (i + 1)))) := by simp [writeLoc, hx₁]
                      obtain ⟨hst₂, hsp₂⟩ := writeLoc_preserves_storeTyped hst₁ has₁ hxTyM rfl (by trivial) (fun h => by cases h) hwl₂
                      have hx₂ := store_getLocal_setLocal_eq (w := .u32 (UInt32.ofNat (i + 1))) σ₁ hx₁
                      have hb₂ : evalIndex (σ₁.setLocal x (.u32 (UInt32.ofNat (i + 1)))) b = .ok n := by
                        cases b with | lit _ => exact hb₁ | var y => simp only [evalIndex, store_getLocal_setLocal_ne σ₁ (Ne.symm (hbProps.1 y rfl).1)]; exact hb₁
                      have hht₂ : HostTyped p (σ₁.setLocal x (.u32 (UInt32.ofNat (i + 1)))).host := (execAt_preserves_host hcallee.1 hbd).symm ▸ hht₀
                      have hrem : forLoopW (execAt p callee body) g x (i + 1) r (σ₁.setLocal x (.u32 (UInt32.ofNat (i + 1)))) = .ok (σ', .normal) := by
                        cases r with
                        | zero => simp only [forLoopW] at h ⊢; rw [store_setLocal_self hx₂]; exact h
                        | succ r' => simp only [forLoopW] at h ⊢; rw [store_setLocal_self hx₂]; exact h
                      obtain ⟨cσ', ht', hfl, hle₂, hr', hst', has', hsp₃⟩ :=
                        (ih (i + 1) n ht₁ cσ₂ (σ₁.setLocal x (.u32 (UInt32.ofNat (i + 1)))) (by omega) hnlt hx₂ hb₂ hht₂ hr₂ hst₂ has₁).1 σ' hrem
                      exact ⟨cσ', ht', .step_normal hcond hcg hgt hevB hinc hfl,
                        fun b t hb => hle₂ b t (hle₁ b t hb), hr', hst', has',
                        fun hm => spanPreserved_trans hle₁ (hsp₁ hm) (spanPreserved_trans (fun _ _ h => h) hsp₂ (hsp₃ hm))⟩
            · simp only [forLoopW, hsetSelf, bind, Except.bind] at h
              cases hg : evalExpr σ₀ g with
              | error _ => rw [hg] at h; cases h
              | ok vg =>
                rw [hg] at h; cases vg <;> try cases h
                rename_i bg
                obtain ⟨cg, hcg, hrcg⟩ := cEvalExpr_refines hctxP hctxM hr₀ hst₀ hrg htg hidx.1 hg
                have hgt : cIsTrue cg = some bg := by
                  cases cg <;> simp only [ValRep] at hrcg <;> try exact hrcg.elim
                  simp only [cIsTrue, hrcg.2]; cases bg <;> rfl
                cases bg
                · cases h
                · cases hbd : execAt p callee body σ₀ with
                  | error _ => rw [hbd] at h; cases h
                  | ok r₁ =>
                    rw [hbd] at h; rcases r₁ with ⟨σ₁, o₁⟩
                    cases o₁ with
                    | ret ov₁ =>
                      cases h
                      obtain ⟨cσ₁, cov, ht₁, hevB, hrest⟩ := qb.2.1 σ' ov hbd
                      exact ⟨cσ₁, cov, ht₁, .step_ret hcond hcg hgt hevB, hrest⟩
                    | normal =>
                      obtain ⟨cσ₁, ht₁, hevB, hle₁, hr₁, hst₁, has₁, hsp₁⟩ := qb.1 σ₁ hbd
                      have hx₁ := (execAt_preserves_unassigned hxNotAss hbd).trans hx₀
                      have hb₁ : evalIndex σ₁ b = .ok n := by
                        cases b with | lit _ => exact hb₀ | var y => simp only [evalIndex] at hb₀ ⊢; rw [execAt_preserves_unassigned (hbProps.1 y rfl).2 hbd]; exact hb₀
                      obtain ⟨cσ₂, hinc, hr₂⟩ := cIncrU32_agrees hr₁ hi1 hx₁
                      have hwl₂ : writeLoc σ₁ (.lcl x) (.u32 (UInt32.ofNat (i + 1))) = .ok (σ₁.setLocal x (.u32 (UInt32.ofNat (i + 1)))) := by simp [writeLoc, hx₁]
                      obtain ⟨hst₂, hsp₂⟩ := writeLoc_preserves_storeTyped hst₁ has₁ hxTyM rfl (by trivial) (fun h => by cases h) hwl₂
                      have hx₂ := store_getLocal_setLocal_eq (w := .u32 (UInt32.ofNat (i + 1))) σ₁ hx₁
                      have hb₂ : evalIndex (σ₁.setLocal x (.u32 (UInt32.ofNat (i + 1)))) b = .ok n := by
                        cases b with | lit _ => exact hb₁ | var y => simp only [evalIndex, store_getLocal_setLocal_ne σ₁ (Ne.symm (hbProps.1 y rfl).1)]; exact hb₁
                      have hht₂ : HostTyped p (σ₁.setLocal x (.u32 (UInt32.ofNat (i + 1)))).host := (execAt_preserves_host hcallee.1 hbd).symm ▸ hht₀
                      have hrem : forLoopW (execAt p callee body) g x (i + 1) r (σ₁.setLocal x (.u32 (UInt32.ofNat (i + 1)))) = .ok (σ', .ret ov) := by
                        cases r with
                        | zero => simp only [forLoopW] at h; cases h
                        | succ r' => simp only [forLoopW] at h ⊢; rw [store_setLocal_self hx₂]; exact h
                      obtain ⟨cσ', cov, ht', hfl, hle₂, hr', hov, hmt', has', hsp₃, hrt'⟩ :=
                        (ih (i + 1) n ht₁ cσ₂ (σ₁.setLocal x (.u32 (UInt32.ofNat (i + 1)))) (by omega) hnlt hx₂ hb₂ hht₂ hr₂ hst₂ has₁).2.1 σ' ov hrem
                      exact ⟨cσ', cov, ht', .step_normal hcond hcg hgt hevB hinc hfl,
                        fun b t hb => hle₂ b t (hle₁ b t hb), hr', hov, hmt', has',
                        fun hm => spanPreserved_trans hle₁ (hsp₁ hm) (spanPreserved_trans (fun _ _ h => h) hsp₂ (hsp₃ hm)), hrt'⟩
            · simp only [forLoopW, hsetSelf, bind, Except.bind] at h
              cases hg : evalExpr σ₀ g with
              | error _ => rw [hg] at h; cases h; exact False.elim (evalExpr_no_trap hg)
              | ok vg =>
                rw [hg] at h; cases vg <;> try cases h
                rename_i bg
                obtain ⟨cg, hcg, hrcg⟩ := cEvalExpr_refines hctxP hctxM hr₀ hst₀ hrg htg hidx.1 hg
                have hgt : cIsTrue cg = some bg := by
                  cases cg <;> simp only [ValRep] at hrcg <;> try exact hrcg.elim
                  simp only [cIsTrue, hrcg.2]; cases bg <;> rfl
                cases bg
                · cases h
                · cases hbd : execAt p callee body σ₀ with
                  | error _ => rw [hbd] at h; cases h; exact .step_trap hcond hcg hgt (qb.2.2 k hbd)
                  | ok r₁ =>
                    rw [hbd] at h; rcases r₁ with ⟨σ₁, o₁⟩
                    cases o₁ with
                    | ret _ => cases h
                    | normal =>
                      obtain ⟨cσ₁, ht₁, hevB, _, hr₁, hst₁, has₁, _⟩ := qb.1 σ₁ hbd
                      have hx₁ := (execAt_preserves_unassigned hxNotAss hbd).trans hx₀
                      have hb₁ : evalIndex σ₁ b = .ok n := by
                        cases b with | lit _ => exact hb₀ | var y => simp only [evalIndex] at hb₀ ⊢; rw [execAt_preserves_unassigned (hbProps.1 y rfl).2 hbd]; exact hb₀
                      obtain ⟨cσ₂, hinc, hr₂⟩ := cIncrU32_agrees hr₁ hi1 hx₁
                      have hwl₂ : writeLoc σ₁ (.lcl x) (.u32 (UInt32.ofNat (i + 1))) = .ok (σ₁.setLocal x (.u32 (UInt32.ofNat (i + 1)))) := by simp [writeLoc, hx₁]
                      obtain ⟨hst₂, _⟩ := writeLoc_preserves_storeTyped hst₁ has₁ hxTyM rfl (by trivial) (fun h => by cases h) hwl₂
                      have hx₂ := store_getLocal_setLocal_eq (w := .u32 (UInt32.ofNat (i + 1))) σ₁ hx₁
                      have hb₂ : evalIndex (σ₁.setLocal x (.u32 (UInt32.ofNat (i + 1)))) b = .ok n := by
                        cases b with | lit _ => exact hb₁ | var y => simp only [evalIndex, store_getLocal_setLocal_ne σ₁ (Ne.symm (hbProps.1 y rfl).1)]; exact hb₁
                      have hht₂ : HostTyped p (σ₁.setLocal x (.u32 (UInt32.ofNat (i + 1)))).host := (execAt_preserves_host hcallee.1 hbd).symm ▸ hht₀
                      have hrem : forLoopW (execAt p callee body) g x (i + 1) r (σ₁.setLocal x (.u32 (UInt32.ofNat (i + 1)))) = .error (.trap k) := by
                        cases r with
                        | zero => simp only [forLoopW] at h; cases h
                        | succ r' => simp only [forLoopW] at h ⊢; rw [store_setLocal_self hx₂]; exact h
                      exact .step_normal hcond hcg hgt hevB hinc
                        ((ih (i + 1) n ht₁ cσ₂ (σ₁.setLocal x (.u32 (UInt32.ofNat (i + 1)))) (by omega) hnlt hx₂ hb₂ hht₂ hr₂ hst₂ has₁).2.2 k hrem)
        have hforEq : ∀ (n : Nat),
            forLoopW (execAt p callee body) g x 0 n (σ.setLocal x (.u32 0)) =
              forLoopW (execAt p callee body) g x 0 n σ := by
          intro n
          have hss : (σ.setLocal x (.u32 0)).setLocal x (.u32 0) = σ.setLocal x (.u32 0) := by
            cases σ with
            | mk _ loc _ _ _ _ _ _ _ =>
              simp only [Store.setLocal]; congr 1
              clear hwf hloop hidx hfree hr hst has hht
              induction loc with
              | nil => rfl
              | cons a rest ih =>
                rcases a with ⟨k, v⟩
                simp only [CSubset.Env.set]
                by_cases hkx : k = x
                · simp [CSubset.Env.set, hkx]
                · simp [CSubset.Env.set, hkx, ih]
          cases n <;> simp [forLoopW, hss]
        refine ⟨fun σ' h => ?_, fun σ' ov h => ?_, fun k h => ?_⟩
        · simp only [execAt, bind, Except.bind] at h
          cases hb : evalIndex σ b with
          | error _ => rw [hb] at h; cases h
          | ok n =>
            rw [hb] at h; dsimp only at h
            obtain ⟨cσ₀, hcw, hr₀, hst₀, hx₀, hb₀, hnlt⟩ := hinitX σ cσ ht hr hst has n hb
            rw [← hforEq n] at h
            obtain ⟨cσ', ht', hfl, hle, hr', hst', has', hsp'⟩ :=
              (hloopInd n 0 n ht cσ₀ (σ.setLocal x (.u32 0)) (Nat.zero_add n) hnlt hx₀ hb₀ hht hr₀ hst₀ has).1 σ' h
            exact ⟨cσ', ht', .forW hcw hfl, hle, hr', hst', has', hsp'⟩
        · simp only [execAt, bind, Except.bind] at h
          cases hb : evalIndex σ b with
          | error _ => rw [hb] at h; cases h
          | ok n =>
            rw [hb] at h; dsimp only at h
            obtain ⟨cσ₀, hcw, hr₀, hst₀, hx₀, hb₀, hnlt⟩ := hinitX σ cσ ht hr hst has n hb
            rw [← hforEq n] at h
            obtain ⟨cσ', cov, ht', hfl, hrest⟩ :=
              (hloopInd n 0 n ht cσ₀ (σ.setLocal x (.u32 0)) (Nat.zero_add n) hnlt hx₀ hb₀ hht hr₀ hst₀ has).2.1 σ' ov h
            exact ⟨cσ', cov, ht', .forW hcw hfl, hrest⟩
        · simp only [execAt, bind, Except.bind] at h
          cases hb : evalIndex σ b with
          | error _ => rw [hb] at h; cases h; exact False.elim (evalIndex_no_trap hb)
          | ok n =>
            rw [hb] at h; dsimp only at h
            obtain ⟨cσ₀, hcw, hr₀, hst₀, hx₀, hb₀, hnlt⟩ := hinitX σ cσ ht hr hst has n hb
            rw [← hforEq n] at h
            exact .forW hcw
              ((hloopInd n 0 n ht cσ₀ (σ.setLocal x (.u32 0)) (Nat.zero_add n) hnlt hx₀ hb₀ hht hr₀ hst₀ has).2.2 k h)
  | ret poe =>
    intro s ht cσ σ mayFree hps hwf _ hidx _ _ _ hr hst has
    cases poe with
    | none =>
      cases hps
      have hretNone : fd.ret = none := by
        simp only [Wf.checkStmt] at hwf
        cases hr0 : fd.ret with
        | none => rfl
        | some _ => simp [hr0] at hwf
      refine ⟨(fun _ h => by cases h), fun σ' ov h => ?_, (fun _ h => by cases h)⟩
      cases h
      exact ⟨cσ, none, ht, .ret_none (hret.trans hretNone), fun _ _ h => h, hr, trivial,
        hst.mem, has, fun _ => spanPreserved_refl p ht σ, by rw [hretNone]; trivial⟩
    | some pe =>
      simp only [Parse.resolveS] at hps
      cases hre : Parse.resolveE pc pe (pc.ret.map ValTy.toTy) with
      | none => rw [hre] at hps; cases hps
      | some e =>
        simp only [hre, Option.map_some, Function.comp, Option.some.injEq] at hps; subst hps
        simp only [Wf.checkStmt, List.append_eq_nil_iff] at hwf
        have hwf2 := hwf.2
        cases hrt : fd.ret with
        | none =>
          cases hte : Wf.inferExpr wc e <;> simp [hrt, hte] at hwf2
        | some rt =>
          cases hte : Wf.inferExpr wc e with
          | none => simp [hrt, hte] at hwf2
          | some te =>
            simp only [hrt, hte] at hwf2
            have hteq : rt.toTy = te := by
              split at hwf2
              · rename_i hc; exact eq_of_beq (Bool.and_eq_true_iff.mp hc).1
              · simp at hwf2
            have hctxP : CtxOfProg p wc := ⟨rfl, rfl, rfl⟩
            have hctxM : CtxMatch pc wc := ⟨rfl, rfl, rfl⟩
            refine ⟨fun _ h => ?_, fun σ' ov h => ?_, fun k h => ?_⟩
            · simp only [execAt, bind, Except.bind] at h; cases hev : evalExpr σ e <;> rw [hev] at h <;> cases h
            · simp only [execAt, bind, Except.bind] at h
              cases hev : evalExpr σ e with
              | error _ => rw [hev] at h; cases h
              | ok v =>
                rw [hev] at h; cases h
                obtain ⟨cv, hcv, hrv⟩ := cEvalExpr_refines hctxP hctxM hr hst hre (hteq ▸ hte) hidx hev
                have htyv := evalExpr_hasTy hctxP hst (hteq ▸ hte) hev
                obtain ⟨cv', hconv, hsrep⟩ := cConvertValTy_rep hrv (valHasTy_hasValKind htyv.1)
                exact ⟨cσ, some cv', ht, .ret_some (hret.trans hrt) hcv hconv, fun _ _ h => h,
                  hr, hsrep, hst.mem, has, fun _ => spanPreserved_refl p ht σ,
                  ⟨htyv.1, fun hsp => htyv.2 (by rw [hsp]; rfl)⟩⟩
            · simp only [execAt, bind, Except.bind] at h
              cases hev : evalExpr σ e with
              | error _ => rw [hev] at h; cases h; exact False.elim (evalExpr_no_trap hev)
              | ok _ => rw [hev] at h; cases h
  | trap k =>
    intro s ht cσ σ mayFree hps hwf _ _ _ _ _ _ _ _
    cases hps
    have hk : k < 2 ^ 31 := by
      simp only [Wf.checkStmt] at hwf
      split at hwf
      · assumption
      · simp at hwf
    exact ⟨(fun _ h => by cases h), (fun _ _ h => by cases h), (fun k' h => by cases h; exact .trap hk)⟩
  | alloc x pt pn =>
    intro s ht cσ σ mayFree hps hwf _ hidx _ _ _ hr hst has
    have hvar : ∃ t n, s = .alloc x t n := by
      simp only [Parse.resolveS] at hps
      split at hps
      · split at hps <;> cases hps; exact ⟨_, _, rfl⟩
      · split at hps <;> cases hps; exact ⟨_, _, rfl⟩
      · cases hps
    obtain ⟨t, n, rfl⟩ := hvar
    simp only [Wf.checkStmt, List.append_eq_nil_iff] at hwf
    have hxTy : ((fd.params ++ fd.locals.map fun l => (l.name, l.ty)).find? (·.1 == x)).map Prod.snd = some (.ptr t) := by
      have h1 := hwf.1.1.1
      split at h1
      · exact eq_of_beq (by assumption)
      · simp at h1
    have hlocX : (fd.params ++ fd.locals.map fun l => (l.name, l.ty)).find? (·.1 == x) = some (x, .ptr t) := by
      cases hf : (fd.params ++ fd.locals.map fun l => (l.name, l.ty)).find? (·.1 == x) with
      | none => simp [hf] at hxTy
      | some lv =>
        simp only [hf, Option.map_some, Option.some.injEq] at hxTy
        have hbeq := List.find?_some hf; simp only at hbeq
        have hnm : lv.1 = x := eq_of_beq hbeq
        rcases lv with ⟨a, b⟩; simp only at hnm hxTy; subst hnm; subst hxTy; rfl
    have hxTyM : (((fd.params ++ fd.locals.map fun l => (l.name, l.ty)).map fun lv => (lv.1, lv.2.toTy)).find? (·.1 == x)).map Prod.snd = some (.ptr t) := by
      rw [find?_map_valTy_eq, hlocX]; rfl
    have htSizes : Wf.Ty.sizesOk t = true := by
      have h1 := hwf.1.1.2
      split at h1
      · assumption
      · simp at h1
    refine ⟨fun σ' h => ?_, fun _ _ h => ?_, fun k h => ?_⟩
    · simp only [execAt, bind, Except.bind] at h
      cases har : allocReq p σ t n with
      | error _ => rw [har] at h; cases h
      | ok ro =>
        rw [har] at h; rcases ro with ⟨req, obj⟩; simp only at h
        obtain ⟨cobj, hcar, hrobj⟩ := cAllocReq_refines hres hfun hlocX hr hps hidx har
        have huniq : ∀ sd ∈ p.structs, p.structs.find? (·.name == sd.name) = some sd :=
          fun sd hsd => checkStructs_find?_of_mem hchkS hsd
        have hxOld : ∃ old, σ.getLocal x = some old ∧ ValHasTy p ht old (.ptr t) := by
          have hg := envTyped_get? hst.loc x
          simp only [wc] at hg
          cases hf : ((fd.params ++ fd.locals.map fun l => (l.name, l.ty)).map fun lv => (lv.1, lv.2.toTy)).find? (·.1 == x) with
          | none => rw [hf] at hxTyM; cases hxTyM
          | some dt =>
            rcases dt with ⟨dk, dty⟩
            simp only [hf, Option.map_some, Option.some.injEq] at hxTyM; subst hxTyM; rw [hf] at hg
            cases hgx : σ.loc.get? x with
            | none => rw [hgx] at hg; exact hg.elim
            | some old => rw [hgx] at hg; exact ⟨old, hgx, hg⟩
        obtain ⟨old, hxOldEq, holdTy⟩ := hxOld
        have hnext : cσ.next = σ.next := hr.mem.next
        have hah : cσ.ah = σ.ah := hr.mem.ah
        have hal : cσ.al = σ.al := hr.mem.al
        split at h
        · rename_i hgrant
          cases hw : writeLoc { (σ.allocBlock obj).1 with ah := .alloc req σ.next :: σ.ah } (.lcl x) (.ptr ⟨.blk σ.next, []⟩) with
          | error _ => rw [hw] at h; cases h
          | ok σ₂ =>
            rw [hw] at h; cases h
            let ht' : HeapTypes := fun k => if k = σ.next then some t else ht k
            have hobjTy : ValHasTy p ht' obj t := by
              cases n with
              | none =>
                simp only [allocReq] at har
                cases hz : zeroOfTy (zeroTable p.structs) t with
                | none => rw [hz] at har; cases har
                | some z => rw [hz] at har; cases har; exact zeroOfTy_hasTy (zeroTable_typed huniq) t hz
              | some i =>
                simp only [allocReq, bind, Except.bind] at har
                cases hi : evalIndex σ i with
                | error _ => rw [hi] at har; cases har
                | ok k =>
                  rw [hi] at har; dsimp only at har
                  cases t with
                  | arr e bound =>
                    simp only at har; split at har <;> try cases har
                    cases hz : zeroOfTy (zeroTable p.structs) e with
                    | none => rw [hz] at har; cases har
                    | some z =>
                      rw [hz] at har; cases har
                      have htz := zeroOfTy_hasTy (ht := ht') (zeroTable_typed huniq) e hz
                      simp only [Value.arrOf, ValHasTy]
                      clear hi hz hgrant hw hcar hrobj
                      induction k with
                      | zero => trivial
                      | succ m ih => exact ⟨htz, ih (by omega)⟩
                  | _ => cases har
            obtain ⟨hle, hm'⟩ := memTyped_mono_alloc hst.mem hobjTy (ah' := .alloc req σ.next :: σ.ah)
            have has' : AllSizesOk p ht' := ⟨has.structs, has.globals, fun b tb htb => by
              by_cases hbn : b = σ.next
              · subst hbn; simp [ht'] at htb; subst htb; exact htSizes
              · simp [ht', hbn] at htb; exact has.hp b tb htb⟩
            have hr₁ : StoreRep { (cσ.allocBlock cobj).1 with ah := .alloc req cσ.next :: cσ.ah }
                { (σ.allocBlock obj).1 with ah := .alloc req σ.next :: σ.ah } := by
              refine ⟨⟨hr.mem.glb, .cons ⟨hr.mem.next, hrobj⟩ hr.mem.hp, congrArg Nat.succ hr.mem.next,
                hr.mem.tr, hr.mem.host,
                by simp only [CStore.toMem, Store.toMem]; rw [hah, hnext],
                hr.mem.al, hr.mem.ro⟩, hr.loc⟩
            have hst₁ : StoreTyped p ht' wc.locals { (σ.allocBlock obj).1 with ah := .alloc req σ.next :: σ.ah } :=
              ⟨hm', envTyped_mono hle hst.loc,
               ⟨fun y P o n hy => allocBlock_preserves_spanIn hst.mem (hst.spans.1 y P o n hy),
                fun q P o n hq => False.elim (no_span_in_mem hm' has' hq)⟩⟩
            have hptrTy : ValHasTy p ht' (.ptr ⟨.blk σ.next, []⟩) (.ptr t) := by
              simp [ValHasTy, pathTy, rootTy, ht', stepsTy]
            obtain ⟨cσ', hcw, hr'⟩ := cWriteLoc_refines (loc := .lcl x) (t := .ptr t)
              (cv := .ptr ⟨.blk cσ.next, []⟩) (v := .ptr ⟨.blk σ.next, []⟩) hr₁ hst₁
              ⟨old, hxOldEq, valHasTy_mono hle holdTy⟩ rfl hptrTy (by simp [ValRep, hnext]) hw
            obtain ⟨hst', hsp₂⟩ := writeLoc_preserves_storeTyped hst₁ has' hxTyM rfl hptrTy (fun h => by cases h) hw
            have hgrC : cσ.al.grant cσ.ah req = true := by rw [hal, hah]; exact hgrant
            exact ⟨cσ', ht', .alloc_grant hcar hgrC hcw, hle, hr', hst', has',
              fun _ => spanPreserved_trans hle (fun _ _ _ _ hsp => allocBlock_preserves_spanIn hst.mem hsp) hsp₂⟩
        · rename_i href
          have href' : σ.al.grant σ.ah req = false := by cases h1 : σ.al.grant σ.ah req <;> simp_all
          cases hw : writeLoc { σ with ah := .refuse req :: σ.ah } (.lcl x) .null with
          | error _ => rw [hw] at h; cases h
          | ok σ₂ =>
            rw [hw] at h; cases h
            have hr₁ : StoreRep { cσ with ah := .refuse req :: cσ.ah } { σ with ah := .refuse req :: σ.ah } :=
              ⟨{ hr.mem with ah := by simp only [CStore.toMem, Store.toMem]; rw [hah] }, hr.loc⟩
            have hst₁ : StoreTyped p ht wc.locals { σ with ah := .refuse req :: σ.ah } :=
              ⟨⟨hst.mem.glb, hst.mem.ro, hst.mem.hp, hst.mem.fresh⟩, hst.loc, ⟨hst.spans.1, hst.spans.2⟩⟩
            obtain ⟨cσ', hcw, hr'⟩ := cWriteLoc_refines (loc := .lcl x) (t := .ptr t) (cv := .null) (v := .null)
              hr₁ hst₁ ⟨old, hxOldEq, holdTy⟩ rfl (by trivial) trivial hw
            obtain ⟨hst', hsp₂⟩ := writeLoc_preserves_storeTyped hst₁ has hxTyM rfl (by trivial) (fun h => by cases h) hw
            have hrefC : cσ.al.grant cσ.ah req = false := by rw [hal, hah]; exact href'
            exact ⟨cσ', ht, .alloc_refuse hcar hrefC hcw, fun _ _ h => h, hr', hst', has, fun _ => hsp₂⟩
    · simp only [execAt, bind, Except.bind] at h
      cases har : allocReq p σ t n <;> rw [har] at h <;> try cases h
      dsimp only at h
      split at h <;> (cases hw : writeLoc _ (.lcl x) _ <;> rw [hw] at h <;> cases h)
    · simp only [execAt, bind, Except.bind] at h
      cases har : allocReq p σ t n with
      | error _ => rw [har] at h; cases h; exact False.elim (allocReq_no_trap har)
      | ok ro =>
        rw [har] at h; dsimp only at h; split at h
        · cases hw : writeLoc _ (.lcl x) _ with
          | error _ => rw [hw] at h; cases h; exact False.elim (writeLoc_no_trap hw)
          | ok _ => rw [hw] at h; cases h
        · cases hw : writeLoc _ (.lcl x) _ with
          | error _ => rw [hw] at h; cases h; exact False.elim (writeLoc_no_trap hw)
          | ok _ => rw [hw] at h; cases h
  | free x ot =>
    intro s ht cσ σ mayFree hps hwf _ _ hfree hsc _ hr hst has
    have hvar : ∃ t, s = .free x t ∧
        (fun ot' : Option Ty => match ot' with
         | none => ∃ e n, t = .arr e n
         | some t₀ => t = t₀) ot := by
      simp only [Parse.resolveS] at hps
      split at hps
      · cases hps; exact ⟨_, rfl, _, _, rfl⟩
      · split at hps
        · cases hps; exact ⟨_, rfl, rfl⟩
        · cases hps
      · cases hps
    obtain ⟨t, rfl, hot⟩ := hvar
    have hxTy : ((fd.params ++ fd.locals.map fun l => (l.name, l.ty)).find? (·.1 == x)).map Prod.snd = some (.ptr t) := by
      simp only [Wf.checkStmt] at hwf
      split at hwf
      · exact eq_of_beq (by assumption)
      · simp at hwf
    have hlt : cfd.localTy x = some (.ptr t) := by
      simp only [CFunDef.localTy, hparams, hlocsEq, hxTy]
    have hfreeMatch :
        (fun (ot' : Option Ty) (lt : Option ValTy) =>
          match ot', lt with
          | none, some (.ptr (.arr _ _)) => True
          | some t₀, some (.ptr t') => t' = t₀
          | _, _ => False) ot (cfd.localTy x) := by
      cases ot with
      | none => obtain ⟨e, n, rfl⟩ := hot; rw [hlt]; trivial
      | some t₀ => rw [hlt]; exact hot
    have hxTyM : (((fd.params ++ fd.locals.map fun l => (l.name, l.ty)).map fun lv => (lv.1, lv.2.toTy)).find? (·.1 == x)).map Prod.snd = some (.ptr t) := by
      rw [find?_map_valTy_eq]
      cases hf : (fd.params ++ fd.locals.map fun l => (l.name, l.ty)).find? (·.1 == x) with
      | none => simp [hf] at hxTy
      | some lv => simp only [hf, Option.map_some, Option.some.injEq] at hxTy ⊢; rw [hxTy]; rfl
    refine ⟨fun σ' h => ?_, fun _ _ h => ?_, fun k h => ?_⟩
    · simp only [execAt] at h
      cases hx : σ.getLocal x with
      | none => rw [hx] at h; cases h
      | some vx =>
        rw [hx] at h; cases vx <;> try cases h
        rename_i q; cases q with
        | mk rt st =>
          cases rt <;> try cases h
          rename_i b
          cases st <;> try cases h
          dsimp only at h
          cases hhp : σ.hp.get? b with
          | none => rw [hhp] at h; cases h
          | some bv =>
            rw [hhp] at h; cases h
            obtain ⟨cvx, hcvx, hrvx⟩ := envRep_get?_some hr.loc hx
            cases cvx <;> simp only [StoredRep] at hrvx <;> try exact hrvx.elim
            subst hrvx
            obtain ⟨cbv, hcbv, _⟩ := heapRep_get?_some hr.mem.hp hhp
            have hr' : StoreRep { cσ.freeBlock b with ah := .free b :: cσ.ah }
                { σ.freeBlock b with ah := .free b :: σ.ah } :=
              ⟨⟨hr.mem.glb, heapRep_filter hr.mem.hp b, hr.mem.next, hr.mem.tr, hr.mem.host,
                by simp only [CStore.toMem, Store.toMem, CStore.freeBlock, Store.freeBlock]; exact congrArg (.free b :: ·) hr.mem.ah,
                hr.mem.al, hr.mem.ro⟩, hr.loc⟩
            have hm' := memTyped_free hst.mem b (ah' := .free b :: σ.ah)
            have hbt : ht b = some t := by
              have htyP := envTyped_get?_some hst.loc hx hxTyM
              simpa [ValHasTy, pathTy, rootTy, stepsTy] using htyP
            have hspPres : mayFree = false → SpanPreserved p ht σ { σ.freeBlock b with ah := .free b :: σ.ah } := by
              intro hmf
              have hnoU8 : tyHasU8ArrTbl (buildU8ArrTbl p.structs) t = false := hfree hmf
              exact freeBlock_preserves_spanPreserved hchkS hbt hnoU8
            have hspans' : SpansLive { σ.freeBlock b with ah := .free b :: σ.ah } := by
              rcases hsc with hmf | hnoSp
              · refine ⟨fun y P o n hy => ?_, fun q P o n hq => False.elim (no_span_in_mem hm' has hq)⟩
                have hget := envTyped_get? hst.loc y
                simp only [Store.getLocal, Store.freeBlock] at hy
                rw [hy] at hget
                cases hf : ((fd.params ++ fd.locals.map fun l => (l.name, l.ty)).map fun lv => (lv.1, lv.2.toTy)).find? (·.1 == y) with
                | none => rw [hf] at hget; exact hget.elim
                | some dt =>
                  rcases dt with ⟨dk, dty⟩
                  rw [hf] at hget; dsimp only at hget
                  cases dty <;> simp only [ValHasTy] at hget <;> try exact hget.elim
                  exact hspPres hmf P o n hget.2 (hst.spans.1 y P o n hy)
              · exact spansLive_of_noSpanScope hm' hst.loc has hnoSp
            exact ⟨_, ht, .free hfreeMatch hcvx hcbv, fun _ _ h => h, hr', ⟨hm', hst.loc, hspans'⟩, has, hspPres⟩
    · simp only [execAt] at h
      cases hx : σ.getLocal x <;> rw [hx] at h <;> try cases h
      rename_i v; cases v <;> try cases h
      rename_i q; cases q with
      | mk rt st =>
        cases rt with
        | glob _ => simp at h
        | ro _ => simp at h
        | blk b =>
          cases st with
          | cons _ _ => simp at h
          | nil => dsimp only at h; cases hhp : σ.hp.get? b <;> rw [hhp] at h <;> cases h
    · simp only [execAt] at h
      cases hx : σ.getLocal x <;> rw [hx] at h <;> try cases h
      rename_i v; cases v <;> try cases h
      rename_i q; cases q with
      | mk rt st =>
        cases rt with
        | glob _ => simp at h
        | ro _ => simp at h
        | blk b =>
          cases st with
          | cons _ _ => simp at h
          | nil => dsimp only at h; cases hhp : σ.hp.get? b <;> rw [hhp] at h <;> cases h
  | call dst f pargs =>
    intro s ht cσ σ mayFree hps hwf _ hidx hfree hsc hht hr hst has
    have hctxP : CtxOfProg p wc := ⟨rfl, rfl, rfl⟩
    have hctxM : CtxMatch pc wc := ⟨rfl, rfl, rfl⟩
    cases hhost : p.hosts.find? (·.name == f) with
    | some hd =>
      -- Host call branch!
      simp only [Parse.resolveS, pc, hhost] at hps
      cases hra : Parse.resolveArgs pc pargs hd.params with
      | none => rw [hra] at hps; cases hps
      | some args =>
        rw [hra] at hps; simp only [Option.map_some, Option.some.injEq] at hps; subst hps
        have hch : cLookupHost cp f = some hd := by simp [cLookupHost, hres.hosts, hhost]
        have hdName : hd.name = f := by
          have hbeq := List.find?_some hhost; simp only at hbeq; exact eq_of_beq hbeq
        simp only [Wf.checkStmt, Wf.Ctx.host?, wc, hhost, List.append_eq_nil_iff] at hwf
        have hargTy : (List.zip args hd.params).all (fun ap => Wf.inferExpr wc ap.1 == some ap.2.toTy) = true := by
          have h1 := hwf.1.2
          split at h1
          · simp at h1
          · refine List.all_eq_true.mpr fun ap hap => ?_
            have h2 := (flatMap_eq_nil_iff.mp h1) ap hap
            split at h2
            · rename_i hc; exact (Bool.and_eq_true_iff.mp hc).1
            · simp at h2
        refine ⟨fun σ' h => ?_, fun _ _ h => ?_, fun k h => ?_⟩
        · simp only [execAt, bind, Except.bind] at h
          cases hvs : args.mapM (evalExpr σ) with
          | error _ => rw [hvs] at h; cases h
          | ok vs =>
            rw [hvs] at h; dsimp only at h
            obtain ⟨cvs, hcvs, hrcvs, _⟩ := cEvalArgs_refines hctxP hctxM hr hst hra hidx hargTy hvs
            have hrep := hr.mem.host f cvs vs cσ.tr σ.tr hrcvs hr.mem.tr
            simp only [Store.toMem, CStore.toMem] at hrep
            cases hrepS : σ.host.reply f vs σ.tr with
            | stuck => rw [hrepS] at h; cases h
            | trap _ => rw [hrepS] at h; cases h
            | ret ov =>
              rw [hrepS] at h hrep
              cases hrepC : cσ.host.reply f cvs cσ.tr with
              | stuck => rw [hrepC] at hrep; cases ov <;> exact hrep.elim
              | trap _ => rw [hrepC] at hrep; cases ov <;> exact hrep.elim
              | ret cov =>
                rw [hrepC] at hrep
                have hrTr : StoreRep { cσ with tr := cσ.tr ++ [(f, cvs)] } { σ with tr := σ.tr ++ [(f, vs)] } :=
                  ⟨{ hr.mem with tr := Forall₂.append hr.mem.tr (.cons ⟨rfl, hrcvs⟩ .nil) }, hr.loc⟩
                have hstTr : StoreTyped p ht wc.locals { σ with tr := σ.tr ++ [(f, vs)] } :=
                  ⟨⟨hst.mem.glb, hst.mem.ro, hst.mem.hp, hst.mem.fresh⟩, hst.loc, ⟨hst.spans.1, hst.spans.2⟩⟩
                cases dst with
                | none =>
                  cases h
                  exact ⟨_, ht, .call_host_none hch hcvs hrepC, fun _ _ h => h, hrTr, hstTr, has, fun _ => spanPreserved_refl p ht σ⟩
                | some x =>
                  cases ov with
                  | none => cases h
                  | some v =>
                    cases cov with
                    | none => exact hrep.elim
                    | some cv =>
                      dsimp only at h
                      cases hw : writeLoc { σ with tr := σ.tr ++ [(f, vs)] } (.lcl x) v with
                      | error _ => rw [hw] at h; cases h
                      | ok σ₂ =>
                        rw [hw] at h; cases h
                        have hdst := hwf.2
                        cases hrt : hd.ret with
                        | none => simp [hrt] at hdst
                        | some rt =>
                          simp only [hrt, Wf.Ctx.local?] at hdst
                          cases hfx : (fd.params ++ fd.locals.map fun l => (l.name, l.ty)).find? (·.1 == x) with
                          | none => simp [hfx] at hdst
                          | some lv =>
                            simp only [hfx, Option.map_some] at hdst
                            have hacc : lv.2.canAccept rt = true := by
                              split at hdst
                              · assumption
                              · simp at hdst
                            have hlteq : lv.2.toTy = rt.toTy := valTy_canAccept_toTy hacc
                            have hxTyM : (((fd.params ++ fd.locals.map fun l => (l.name, l.ty)).map fun lv => (lv.1, lv.2.toTy)).find? (·.1 == x)).map Prod.snd = some rt.toTy := by
                              rw [find?_map_valTy_eq, hfx, Option.map_some, hlteq]
                            have hxOld : ∃ old, ({ σ with tr := σ.tr ++ [(f, vs)] } : Store).getLocal x = some old ∧ ValHasTy p ht old rt.toTy := by
                              simp only [writeLoc, Store.getLocal] at hw ⊢
                              cases hx : σ.loc.get? x with
                              | none => rw [hx] at hw; cases hw
                              | some old => exact ⟨old, rfl, envTyped_get?_some hst.loc hx hxTyM⟩
                            have hvTy := hht ht σ hd vs v rt hst.mem has (hdName ▸ hhost) hrt (hdName ▸ hrepS)
                            have hvt : Wf.isValTy rt.toTy = true := by cases rt <;> rfl
                            obtain ⟨cσ', hcw, hr'⟩ := cWriteLoc_refines hrTr hstTr hxOld hvt hvTy.1 hrep hw
                            obtain ⟨hst', hsp'⟩ := writeLoc_preserves_storeTyped hstTr has hxTyM hvt hvTy.1
                              (fun hsp => hvTy.2 (by cases rt <;> simp [ValTy.toTy] at hsp; rfl)) hw
                            exact ⟨cσ', ht, .call_host_some hch hcvs hrepC hcw, fun _ _ h => h, hr', hst', has, fun _ => hsp'⟩
        · simp only [execAt, bind, Except.bind] at h
          cases hvs : args.mapM (evalExpr σ) with
          | error _ => rw [hvs] at h; cases h
          | ok vs =>
            rw [hvs] at h; dsimp only at h
            cases hrepS : σ.host.reply f vs σ.tr with
            | stuck => rw [hrepS] at h; cases h
            | trap _ => rw [hrepS] at h; cases h
            | ret ov =>
              rw [hrepS] at h
              cases dst with
              | none => cases h
              | some x =>
                cases ov with
                | none => cases h
                | some v =>
                  dsimp only at h
                  cases hw : writeLoc { σ with tr := σ.tr ++ [(f, vs)] } (.lcl x) v <;> rw [hw] at h <;> cases h
        · simp only [execAt, bind, Except.bind] at h
          cases hvs : args.mapM (evalExpr σ) with
          | error _ => rw [hvs] at h; cases h; exact False.elim (evalArgs_no_trap hvs)
          | ok vs =>
            rw [hvs] at h; dsimp only at h
            obtain ⟨cvs, hcvs, hrcvs, _⟩ := cEvalArgs_refines hctxP hctxM hr hst hra hidx hargTy hvs
            have hrep := hr.mem.host f cvs vs cσ.tr σ.tr hrcvs hr.mem.tr
            simp only [Store.toMem, CStore.toMem] at hrep
            cases hrepS : σ.host.reply f vs σ.tr with
            | stuck => rw [hrepS] at h; cases h
            | trap k' =>
              rw [hrepS] at h hrep; cases h
              cases hrepC : cσ.host.reply f cvs cσ.tr <;> rw [hrepC] at hrep <;> try exact hrep.elim
              subst hrep
              exact .call_host_trap hch hcvs hrepC
            | ret ov =>
              rw [hrepS] at h
              cases dst with
              | none => cases h
              | some x =>
                cases ov with
                | none => cases h
                | some v =>
                  dsimp only at h
                  cases hw : writeLoc { σ with tr := σ.tr ++ [(f, vs)] } (.lcl x) v with
                  | error _ => rw [hw] at h; cases h; exact False.elim (writeLoc_no_trap hw)
                  | ok _ => rw [hw] at h; cases h
    | none =>
      -- Function call branch!
      simp only [Parse.resolveS, pc, hhost] at hps
      have hchNone : cLookupHost cp f = none := by simp [cLookupHost, hres.hosts, hhost]
      cases hsg : (cp.funs.map CFunDef.sig).find? (·.name == f) with
      | none => rw [hsg] at hps; cases hps
      | some sg =>
        rw [hsg] at hps; dsimp only at hps
        cases hra : Parse.resolveArgs pc pargs (sg.params.map Prod.snd) with
        | none => rw [hra] at hps; cases hps
        | some args =>
          rw [hra] at hps; simp only [Option.map_some, Option.some.injEq] at hps; subst hps
          simp only [Wf.checkStmt, Wf.Ctx.fun?, wc] at hwf
          cases hfe : earlier.find? (·.name == f) with
          | none => rw [hfe] at hwf; cases hwf
          | some fd0 =>
            rw [hfe] at hwf; simp only [List.append_eq_nil_iff] at hwf
            have hfd0Mem : fd0 ∈ p.funs := hearlier fd0 (List.mem_of_find?_eq_some hfe)
            have hfd0Name : fd0.name = f := by
              have hbeq := List.find?_some hfe; simp only at hbeq; exact eq_of_beq hbeq
            have hlk0 : lookupFun p f = .ok fd0 := by
              simp only [lookupFun, ← hfd0Name, pairwise_find?_of_mem hfunPW hfd0Mem]
            obtain ⟨cfd0, hclk0, hrfun0⟩ := cLookupFun_of_lookupFun hres hlk0
            have hsgEq : sg = cfd0.sig := by
              have hcl := hclk0
              unfold cLookupFun at hcl
              have hmapFind : (cp.funs.map CFunDef.sig).find? (·.name == f) = (cp.funs.find? (fun d => d.sig.name == f)).map CFunDef.sig := by
                clear hsg hcl; induction cp.funs with
                | nil => rfl
                | cons d rest ih =>
                  simp only [List.map_cons, List.find?]
                  cases d.sig.name == f
                  · exact ih
                  · rfl
              rw [hmapFind, hcl, Option.map_some] at hsg; cases hsg; rfl
            obtain ⟨_, hparams0, hret0, _, _, _⟩ := resolveFun_sig hrfun0
            have hparamsEq : sg.params = fd0.params := hsgEq ▸ hparams0
            have hargTy : (List.zip args (sg.params.map Prod.snd)).all (fun ap => Wf.inferExpr wc ap.1 == some ap.2.toTy) = true := by
              have h1 := hwf.1.2
              split at h1
              · simp at h1
              · rw [hparamsEq]
                have hzip : ∀ (as : List Expr) (ps : List (Ident × ValTy)),
                    (List.zip as ps).flatMap (fun ap =>
                      if (Wf.inferExpr wc ap.1 == some ap.2.2.toTy && (!Wf.exprIsRoPtr wc ap.1 || ap.2.2.isCptr)) = true then []
                      else [s!"call to {f}: argument type mismatch"]) = [] →
                    (List.zip as (ps.map Prod.snd)).all (fun ap => Wf.inferExpr wc ap.1 == some ap.2.toTy) = true := by
                  intro as; induction as with
                  | nil => intro ps _; cases ps <;> rfl
                  | cons a rest ih =>
                    intro ps hfl
                    cases ps with
                    | nil => rfl
                    | cons p0 prest =>
                      simp only [List.zip_cons_cons, List.flatMap_cons, List.append_eq_nil_iff] at hfl
                      simp only [List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true]
                      refine ⟨?_, ih prest hfl.2⟩
                      have h1 := hfl.1
                      split at h1
                      · rename_i hc; exact (Bool.and_eq_true_iff.mp hc).1
                      · simp at h1
                exact hzip args fd0.params h1
            -- Get checkFun and C17Ok facts for fd0
            obtain ⟨idx0, hidx0Lt, hidx0Eq⟩ := List.mem_iff_getElem.mp hfd0Mem
            have hwf0 := hcheckFuns idx0 fd0 (by rw [List.getElem?_eq_getElem hidx0Lt, hidx0Eq])
            have hidxL0 : fd0.locals.all (fun l => exprIdxOk l.init) = true :=
              (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hfunOk fd0 hfd0Mem)).1).1
            have hmayFree0 : mayFree = false → ((buildFreeU8Tbl p).find? (·.1 == fd0.name)).map Prod.snd = some false := by
              intro hmf
              have hf0 := hfree hmf
              simp only [stmtMayFreeU8, ← hfd0Name] at hf0
              cases hf1 : (buildFreeU8Tbl p).find? (·.1 == fd0.name) with
              | none => simp [hf1] at hf0
              | some kv => rw [hf1] at hf0; simp only [Option.map_some, Option.getD_some] at hf0; simp [hf0]
            refine ⟨fun σ' h => ?_, fun _ _ h => ?_, fun k h => ?_⟩
            · simp only [execAt, hlk0, bind, Except.bind] at h
              cases hvs : args.mapM (evalExpr σ) with
              | error _ => rw [hvs] at h; cases h
              | ok vs =>
                rw [hvs] at h; dsimp only at h
                cases hfr : buildFrame σ.toMem fd0 vs with
                | error _ => rw [hfr] at h; cases h
                | ok fr =>
                  rw [hfr] at h; dsimp only at h
                  cases hbd : callee fd0.body (σ.toMem.toStore fr) with
                  | error _ => rw [hbd] at h; cases h
                  | ok r₁ =>
                    rw [hbd] at h; dsimp only at h; rcases r₁ with ⟨σ₁, o₁⟩
                    obtain ⟨cvs, hcvs, hrcvs, htyvs⟩ := cEvalArgs_refines hctxP hctxM hr hst hra hidx hargTy hvs
                    rw [hparamsEq] at htyvs
                    obtain ⟨cfr, hcfr, hrcfr, hstfr⟩ := cBuildFrame_refines hres hrfun0 hwf0 hidxL0 hr.mem hst.mem has hrcvs htyvs hfr
                    have hq := hcallee.2 (hfd0Name ▸ hclk0) hfd0Mem hrfun0 hmayFree0 hht hr.mem hst.mem has hrcfr hstfr
                    obtain ⟨cm', cov, ht', hcb, hle', hmr', hmt', has', hsp', hout'⟩ := hq.1 σ₁ o₁ hbd
                    have hspansRest : SpansLive (σ₁.toMem.toStore σ.loc) := by
                      rcases hsc with hmf | hnoSp
                      · refine ⟨fun y P o n hy => ?_, fun q P o n hq => False.elim (no_span_in_mem hmt' has' hq)⟩
                        have hget := envTyped_get? hst.loc y
                        simp only [Store.getLocal, Mem.toStore] at hy
                        rw [hy] at hget
                        cases hf : ((fd.params ++ fd.locals.map fun l => (l.name, l.ty)).map fun lv => (lv.1, lv.2.toTy)).find? (·.1 == y) with
                        | none => rw [hf] at hget; exact hget.elim
                        | some dt =>
                          rcases dt with ⟨dk, dty⟩
                          rw [hf] at hget; dsimp only at hget
                          cases dty <;> simp only [ValHasTy] at hget <;> try exact hget.elim
                          exact hsp' hmf P o n hget.2 (hst.spans.1 y P o n hy)
                      · exact spansLive_of_noSpanScope hmt' (envTyped_mono hle' hst.loc) has' hnoSp
                    have hstRest : StoreTyped p ht' wc.locals (σ₁.toMem.toStore σ.loc) :=
                      ⟨hmt', envTyped_mono hle' hst.loc, hspansRest⟩
                    have hrRest : StoreRep (cm'.toStore cσ.loc) (σ₁.toMem.toStore σ.loc) := ⟨hmr', hr.loc⟩
                    cases dst with
                    | none =>
                      cases h
                      exact ⟨_, ht', .call_fun_none hchNone hclk0 hcvs hcfr hcb, hle', hrRest, hstRest, has', hsp'⟩
                    | some x =>
                      cases o₁ with
                      | normal => cases h
                      | ret ov =>
                        cases ov with
                        | none => cases h
                        | some v =>
                          dsimp only at h
                          cases hw : writeLoc (σ₁.toMem.toStore σ.loc) (.lcl x) v with
                          | error _ => rw [hw] at h; cases h
                          | ok σ₃ =>
                            rw [hw] at h; cases h
                            obtain ⟨hov, hrtv⟩ := hout'
                            cases cov with
                            | none => exact hov.elim
                            | some cv =>
                              have hdst := hwf.2
                              cases hrt0 : fd0.ret with
                              | none => simp [hrt0] at hdst
                              | some rt0 =>
                                rw [hrt0] at hrtv
                                simp only [hrt0, Wf.Ctx.local?] at hdst
                                cases hfx : (fd.params ++ fd.locals.map fun l => (l.name, l.ty)).find? (·.1 == x) with
                                | none => simp [hfx] at hdst
                                | some lv =>
                                  simp only [hfx, Option.map_some] at hdst
                                  have hacc : lv.2.canAccept rt0 = true := by
                                    split at hdst
                                    · assumption
                                    · simp at hdst
                                  have hlteq : lv.2.toTy = rt0.toTy := valTy_canAccept_toTy hacc
                                  have hxTyM : (((fd.params ++ fd.locals.map fun l => (l.name, l.ty)).map fun lv => (lv.1, lv.2.toTy)).find? (·.1 == x)).map Prod.snd = some rt0.toTy := by
                                    rw [find?_map_valTy_eq, hfx, Option.map_some, hlteq]
                                  have hxOld : ∃ old, (σ₁.toMem.toStore σ.loc).getLocal x = some old ∧ ValHasTy p ht' old rt0.toTy := by
                                    simp only [writeLoc, Store.getLocal, Mem.toStore] at hw ⊢
                                    cases hx : σ.loc.get? x with
                                    | none => rw [hx] at hw; cases hw
                                    | some old => exact ⟨old, rfl, envTyped_get?_some (envTyped_mono hle' hst.loc) hx hxTyM⟩
                                  have hvt0 : Wf.isValTy rt0.toTy = true := by cases rt0 <;> rfl
                                  obtain ⟨cσ', hcw, hr'⟩ := cWriteLoc_refines hrRest hstRest hxOld hvt0 hrtv.1 (storedRep_valRep hov) hw
                                  obtain ⟨hst', hsp₂⟩ := writeLoc_preserves_storeTyped hstRest has' hxTyM hvt0 hrtv.1
                                    (fun hsp => hrtv.2 (by cases rt0 <;> simp [ValTy.toTy] at hsp; rfl)) hw
                                  exact ⟨cσ', ht', .call_fun_some hchNone hclk0 hcvs hcfr hcb hcw, hle', hr', hst', has',
                                    fun hmf => spanPreserved_trans hle' (hsp' hmf) hsp₂⟩
            · simp only [execAt, hlk0, bind, Except.bind] at h
              cases hvs : args.mapM (evalExpr σ) with
              | error _ => rw [hvs] at h; cases h
              | ok vs =>
                rw [hvs] at h; dsimp only at h
                cases hfr : buildFrame σ.toMem fd0 vs with
                | error _ => rw [hfr] at h; cases h
                | ok fr =>
                  rw [hfr] at h; dsimp only at h
                  cases hbd : callee fd0.body (σ.toMem.toStore fr) with
                  | error _ => rw [hbd] at h; cases h
                  | ok r₁ =>
                    rw [hbd] at h; dsimp only at h; rcases r₁ with ⟨σ₁, o₁⟩
                    cases dst with
                    | none => cases h
                    | some x =>
                      cases o₁ with
                      | normal => cases h
                      | ret ov =>
                        cases ov with
                        | none => cases h
                        | some v =>
                          dsimp only at h
                          cases hw : writeLoc (σ₁.toMem.toStore σ.loc) (.lcl x) v <;> rw [hw] at h <;> cases h
            · simp only [execAt, hlk0, bind, Except.bind] at h
              cases hvs : args.mapM (evalExpr σ) with
              | error _ => rw [hvs] at h; cases h; exact False.elim (evalArgs_no_trap hvs)
              | ok vs =>
                rw [hvs] at h; dsimp only at h
                cases hfr : buildFrame σ.toMem fd0 vs with
                | error _ => rw [hfr] at h; cases h; exact False.elim (buildFrame_no_trap hfr)
                | ok fr =>
                  rw [hfr] at h; dsimp only at h
                  obtain ⟨cvs, hcvs, hrcvs, htyvs⟩ := cEvalArgs_refines hctxP hctxM hr hst hra hidx hargTy hvs
                  rw [hparamsEq] at htyvs
                  obtain ⟨cfr, hcfr, hrcfr, hstfr⟩ := cBuildFrame_refines hres hrfun0 hwf0 hidxL0 hr.mem hst.mem has hrcvs htyvs hfr
                  have hq := hcallee.2 (hfd0Name ▸ hclk0) hfd0Mem hrfun0 hmayFree0 hht hr.mem hst.mem has hrcfr hstfr
                  cases hbd : callee fd0.body (σ.toMem.toStore fr) with
                  | error _ =>
                    rw [hbd] at h; cases h
                    exact .call_fun_trap hchNone hclk0 hcvs hcfr (hq.2 k hbd)
                  | ok r₁ =>
                    rw [hbd] at h; dsimp only at h; rcases r₁ with ⟨σ₁, o₁⟩
                    cases dst with
                    | none => cases h
                    | some x =>
                      cases o₁ with
                      | normal => cases h
                      | ret ov =>
                        cases ov with
                        | none => cases h
                        | some v =>
                          dsimp only at h
                          cases hw : writeLoc (σ₁.toMem.toStore σ.loc) (.lcl x) v with
                          | error _ => rw [hw] at h; cases h; exact False.elim (writeLoc_no_trap hw)
                          | ok _ => rw [hw] at h; cases h

/-- `execStmt p d` satisfies `CalleeRefines` for every call-depth budget `d`. -/
theorem execStmt_calleeRefines {cp : CProgram} {p : Program}
    (hres : ResolvedProg cp p) (hok : C17Ok p = true) :
    ∀ d : Nat, CalleeRefines cp p (execStmt p d) := by
  have ⟨hwf1, hfreeSafe, hfunOk⟩ :
      p.wf = true ∧ freeSpanSafe p = true ∧
      p.funs.all (fun fd => fd.locals.all (fun l => exprIdxOk l.init) && stmtLoopOk fd.body && stmtIdxOk fd.body) = true := by
    simp only [C17Ok, Bool.and_eq_true] at hok
    exact ⟨hok.1.1, hok.1.2, hok.2⟩
  obtain ⟨_, _, _, hcheckFuns⟩ := wf_unpack hwf1
  have step : ∀ {callee : Stmt → Store → Except Err (Store × Outcome)},
      CalleeRefines cp p callee → CalleeRefines cp p (execAt p callee) := by
    intro callee hcal
    refine ⟨fun _ _ _ _ h => execAt_preserves_host hcal.1 h, ?_⟩
    intro cfd fd ht cm m cfr fr mayFree _ hfdMem hrfun hmayFree hht hmr hmt has hrcfr hstfr
    obtain ⟨idx, hidxLt, hidxEq⟩ := List.mem_iff_getElem.mp hfdMem
    have hwfF := hcheckFuns idx fd (by rw [List.getElem?_eq_getElem hidxLt, hidxEq])
    unfold Wf.checkFun at hwfF
    simp only [List.append_eq_nil_iff] at hwfF
    have hbodyWf := hwfF.1.2
    have hretWf := hwfF.2
    have hokF := List.all_eq_true.mp hfunOk fd hfdMem
    simp only [Bool.and_eq_true] at hokF
    obtain ⟨_, _, hretEq, _, _, hbodyRes⟩ := resolveFun_sig hrfun
    have hhearlier : ∀ g ∈ p.funs.take idx, g ∈ p.funs := fun _ hg => List.mem_of_mem_take hg
    -- Determine the function's own `mayFree` flag (at least as tight as caller's `mayFree`)
    let fFree : Bool := ((buildFreeU8Tbl p).find? (·.1 == fd.name)).map Prod.snd |>.getD true
    have hfreeB : StmtFreeOk p fFree fd.body := by
      intro hfF
      have hfs : ((buildFreeU8Tbl p).find? (·.1 == fd.name)).map Prod.snd = some false := by
        cases h1 : (buildFreeU8Tbl p).find? (·.1 == fd.name) with
        | none => simp [fFree, h1] at hfF
        | some kv => simp only [fFree, h1, Option.map_some, Option.getD_some] at hfF; simp [hfF]
      exact buildFreeU8Tbl_sound hwf1 hfdMem hfs
    have hscF : ScopeFreeOk p (fd.params ++ fd.locals.map fun l => (l.name, l.ty)) fFree := by
      cases hfF : fFree with
      | false => exact .inl rfl
      | true =>
        right
        have hfs := List.all_eq_true.mp hfreeSafe fd hfdMem
        simp only [Bool.not_and, Bool.or_eq_true, Bool.not_eq_true'] at hfs
        have hfSp : funHasSpan fd = false := by
          rcases hfs with h1 | h2
          · exact h1
          · simp only [fFree] at hfF; rw [hfF] at h2; cases h2
        simp only [funHasSpan, Bool.or_eq_false_iff] at hfSp
        rw [List.all_append, Bool.and_eq_true]
        refine ⟨List.all_eq_true.mpr fun kv hkv => ?_, List.all_eq_true.mpr fun kv hkv => ?_⟩
        · cases h1 : (kv.2 == .span)
          · simp [bne, h1]
          · exfalso
            have htrue : (fd.params.any fun p => p.2 == .span) = true := List.any_eq_true.mpr ⟨kv, hkv, h1⟩
            rw [hfSp.1] at htrue; cases htrue
        · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hkv
          cases h1 : (l.ty == .span)
          · simp [bne, h1]
          · exfalso
            have htrue : (fd.locals.any fun l => l.ty == .span) = true := List.any_eq_true.mpr ⟨l, hl, h1⟩
            rw [hfSp.2] at htrue; cases htrue
    have hfImplies : mayFree = false → fFree = false := by
      intro hmf; simp only [fFree, hmayFree hmf, Option.getD_some]
    have hsrfr : StoreRep (cm.toStore cfr) (m.toStore fr) := ⟨hmr, hrcfr⟩
    have q := execAt_refines hres hok hcal hrfun hhearlier hbodyRes hbodyWf hokF.1.2 hokF.2 hfreeB hscF hht hsrfr hstfr has
    refine ⟨fun σ' out h => ?_, fun k h => .trap (q.2.2 k h)⟩
    cases out with
    | normal =>
      have hretNone : fd.ret = none := by
        cases hrt : fd.ret with
        | none => rfl
        | some rt =>
          exfalso
          simp only [hrt] at hretWf
          have har : Wf.Stmt.alwaysReturns fd.body = true := by
            split at hretWf
            · assumption
            · simp at hretWf
          exact execAt_alwaysReturns_no_normal har h
      obtain ⟨cσ', ht', hev, hle', hr', hst', has', hsp'⟩ := q.1 σ' h
      exact ⟨cσ'.toMem, none, ht', .normal (hretEq.trans hretNone) hev, hle', hr'.mem, hst'.mem, has',
        fun hmf => hsp' (hfImplies hmf), hretNone, rfl⟩
    | ret ov =>
      obtain ⟨cσ', cov, ht', hev, hle', hr', hov, hmt', has', hsp', hrtv⟩ := q.2.1 σ' ov h
      exact ⟨cσ'.toMem, cov, ht', .ret hev, hle', hr'.mem, hmt', has',
        fun hmf => hsp' (hfImplies hmf), hov, hrtv⟩
  intro d; induction d with
  | zero => exact step ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ _ _ _ _ _ _ => ⟨(fun _ _ h => by cases h), (fun _ h => by cases h)⟩)⟩
  | succ d ih => exact step ih

/-! ## Function-call, `callAt`, `callFun`, `runProgram`, and `runCalls` refinement -/

/-- **Call-level refinement (`Amcc.Logic.callAt` → ISO C17 `CSem.CCallFun`)**:
Works at ANY call-depth budget `d` (matching every `Amcc.View`, `Amcc.Gen.*Proof`,
and `Amcc.Templates.*` theorem!). -/
theorem resolveC_callAt_refines {cp : CProgram} {p : Program}
    (hres : ResolvedProg cp p) (hok : C17Ok p = true)
    {d : Nat} {ht : HeapTypes} {cm : CMem} {m : Mem} {f : Ident}
    {cargs : List CSem.Val} {args : List Value} {fd : FunDef}
    (hlk : lookupFun p f = .ok fd)
    (hht : HostTyped p m.host)
    (hmr : MemRep cm m) (hmt : MemTyped p ht m) (has : AllSizesOk p ht)
    (hrargs : Forall₂ ValRep cargs args)
    (htyargs : Forall₂ (fun v vt => ValHasTy p ht v vt.toTy ∧ (vt = .span → SpanIn (m.toStore []) v)) args (fd.params.map Prod.snd)) :
    (∀ m' r, Amcc.Logic.callAt p d m f args = .ok (m', r) →
      ∃ cm' cr ht', CCallFun cp cm f cargs (.ok cm' cr) ∧
        HtLe ht ht' ∧ MemRep cm' m' ∧ OptValRep cr r ∧ MemTyped p ht' m' ∧ AllSizesOk p ht') ∧
    (∀ k, Amcc.Logic.callAt p d m f args = .error (.trap k) →
      CCallFun cp cm f cargs (.trap k)) := by
  have ⟨hwf1, _, hfunOk⟩ :
      p.wf = true ∧ freeSpanSafe p = true ∧
      p.funs.all (fun fd => fd.locals.all (fun l => exprIdxOk l.init) && stmtLoopOk fd.body && stmtIdxOk fd.body) = true := by
    simp only [C17Ok, Bool.and_eq_true] at hok
    exact ⟨hok.1.1, hok.1.2, hok.2⟩
  obtain ⟨_, _, _, hcheckFuns⟩ := wf_unpack hwf1
  obtain ⟨cfd, hclk, hrfun⟩ := cLookupFun_of_lookupFun hres hlk
  have hfdMem : fd ∈ p.funs := by
    simp only [lookupFun] at hlk
    cases hf : p.funs.find? (·.name == f) <;> rw [hf] at hlk <;> cases hlk
    exact List.mem_of_find?_eq_some hf
  have hfdName : fd.name = f := by
    simp only [lookupFun] at hlk
    cases hf : p.funs.find? (·.name == f) <;> rw [hf] at hlk <;> cases hlk
    have hbeq := List.find?_some hf; simp only at hbeq
    exact eq_of_beq hbeq
  obtain ⟨idx, hidxLt, hidxEq⟩ := List.mem_iff_getElem.mp hfdMem
  have hwfF := hcheckFuns idx fd (by rw [List.getElem?_eq_getElem hidxLt, hidxEq])
  have hidxL : fd.locals.all (fun l => exprIdxOk l.init) = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hfunOk fd hfdMem)).1).1
  have hcal := execStmt_calleeRefines hres hok d
  refine ⟨fun m' r h => ?_, fun k h => ?_⟩
  · simp only [Amcc.Logic.callAt, hlk, bind, Except.bind] at h
    cases hfr : buildFrame m fd args with
    | error _ => rw [hfr] at h; cases h
    | ok fr =>
      rw [hfr] at h; dsimp only at h
      cases hbd : execStmt p d fd.body (m.toStore fr) with
      | error _ => rw [hbd] at h; cases h
      | ok res =>
        rw [hbd] at h; dsimp only at h; rcases res with ⟨σ', out⟩
        obtain ⟨cfr, hcfr, hrcfr, hstfr⟩ := cBuildFrame_refines hres hrfun hwfF hidxL hmr hmt has hrargs htyargs hfr
        have hq := hcal.2 (mayFree := true) (hfdName ▸ hclk) hfdMem hrfun (fun h => by cases h) hht hmr hmt has hrcfr hstfr
        obtain ⟨cm', cov, ht', hcb, hle', hmr', hmt', has', _, hout'⟩ := hq.1 σ' out hbd
        cases out with
        | normal =>
          cases h
          exact ⟨cm', cov, ht', ⟨hclk, hcfr, hcb⟩, hle', hmr', hout'.2 ▸ trivial, hmt', has'⟩
        | ret ov =>
          cases h
          exact ⟨cm', cov, ht', ⟨hclk, hcfr, hcb⟩, hle', hmr', hout'.1, hmt', has'⟩
  · simp only [Amcc.Logic.callAt, hlk, bind, Except.bind] at h
    cases hfr : buildFrame m fd args with
    | error _ => rw [hfr] at h; cases h; exact False.elim (buildFrame_no_trap hfr)
    | ok fr =>
      rw [hfr] at h; dsimp only at h
      cases hbd : execStmt p d fd.body (m.toStore fr) with
      | error _ =>
        rw [hbd] at h; cases h
        obtain ⟨cfr, hcfr, hrcfr, hstfr⟩ := cBuildFrame_refines hres hrfun hwfF hidxL hmr hmt has hrargs htyargs hfr
        have hq := hcal.2 (mayFree := true) (hfdName ▸ hclk) hfdMem hrfun (fun h => by cases h) hht hmr hmt has hrcfr hstfr
        exact ⟨hclk, hcfr, hq.2 k hbd⟩
      | ok res =>
        rw [hbd] at h; dsimp only at h; rcases res with ⟨_, out⟩; cases out <;> cases h

/-- **Function-call refinement (`CSubset.callFun` → ISO C17 `CSem.CCallFun`)**. -/
theorem resolveC_callFun_refines {cp : CProgram} {p : Program}
    (hres : ResolvedProg cp p) (hok : C17Ok p = true)
    {ht : HeapTypes} {cm : CMem} {m : Mem} {f : Ident}
    {cargs : List CSem.Val} {args : List Value} {fd : FunDef}
    (hlk : lookupFun p f = .ok fd)
    (hht : HostTyped p m.host)
    (hmr : MemRep cm m) (hmt : MemTyped p ht m) (has : AllSizesOk p ht)
    (hrargs : Forall₂ ValRep cargs args)
    (htyargs : Forall₂ (fun v vt => ValHasTy p ht v vt.toTy ∧ (vt = .span → SpanIn (m.toStore []) v)) args (fd.params.map Prod.snd)) :
    (∀ m' r, callFun p m f args = .ok (m', r) →
      ∃ cm' cr ht', CCallFun cp cm f cargs (.ok cm' cr) ∧
        HtLe ht ht' ∧ MemRep cm' m' ∧ OptValRep cr r ∧ MemTyped p ht' m' ∧ AllSizesOk p ht') ∧
    (∀ k, callFun p m f args = .error (.trap k) →
      CCallFun cp cm f cargs (.trap k)) :=
  resolveC_callAt_refines hres hok hlk hht hmr hmt has hrargs htyargs

/-- **Whole-program refinement (`CSubset.runProgram` → ISO C17 `CSem.CRunProgram`)**. -/
theorem resolveC_runProgram_refines {cp : CProgram} {p : Program}
    (hres : ResolvedProg cp p) (hok : C17Ok p = true)
    {f : Ident} {cargs : List CSem.Val} {args : List Value} {fd : FunDef}
    (hlk : lookupFun p f = .ok fd)
    (hrargs : Forall₂ ValRep cargs args)
    (htyargs : Forall₂ (fun v vt => ValHasTy p (fun _ => none) v vt.toTy ∧ vt ≠ .span) args (fd.params.map Prod.snd)) :
    (∀ m' r, runProgram p f args = .ok (m', r) →
      ∃ cm' cr, CRunProgram cp f cargs (.ok cm' cr) ∧ MemRep cm' m' ∧ OptValRep cr r) ∧
    (∀ k, runProgram p f args = .error (.trap k) →
      CRunProgram cp f cargs (.trap k)) := by
  have hwf1 : p.wf = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hok).1).1
  obtain ⟨hchkS, hchkG, _, _⟩ := wf_unpack hwf1
  have huniq : ∀ sd ∈ p.structs, p.structs.find? (·.name == sd.name) = some sd :=
    fun _ hsd => checkStructs_find?_of_mem hchkS hsd
  have has0 : AllSizesOk p (fun _ => none) := ⟨hchkS, hchkG, fun _ _ h => by cases h⟩
  refine ⟨fun m' r h => ?_, fun k h => ?_⟩
  · unfold runProgram at h
    cases hg : initGlobals p with
    | none => rw [hg] at h; cases h
    | some glb =>
      rw [hg] at h
      cases hro : initRo p with
      | none => rw [hro] at h; cases h
      | some ro =>
        rw [hro] at h
        obtain ⟨cgl, hcgl, hrgl⟩ := cInitGlobals_rep hres.structs hres.globals hg
        obtain ⟨cro, hcro, hrro⟩ := cInitRo_rep hres.structs hres.ro hro
        have hmr0 : MemRep { glb := cgl, hp := [], next := 0, ro := cro }
            { glb := glb, hp := [], next := 0, ro := ro } :=
          ⟨hrgl, .nil, rfl, .nil, hostRep_none, rfl, rfl, hrro⟩
        have hmt0 : MemTyped p (fun _ => none) { glb := glb, hp := [], next := 0, ro := ro } :=
          ⟨initGlobals_typed huniq hg, initRo_typed huniq hro, (fun _ _ h => by cases h), (fun _ h => by cases h)⟩
        have htyargs' : Forall₂ (fun v vt => ValHasTy p (fun _ => none) v vt.toTy ∧ (vt = .span → SpanIn (({ glb := glb, hp := [], next := 0, ro := ro } : Mem).toStore []) v)) args (fd.params.map Prod.snd) :=
          Forall₂.mono (fun _ _ hd => ⟨hd.1, fun hsp => absurd hsp hd.2⟩) htyargs
        obtain ⟨cm', cr, _, hcf, _, hmr', hcr, _, _⟩ :=
          (resolveC_callFun_refines hres hok hlk (hostTyped_none p) hmr0 hmt0 has0 hrargs htyargs').1 m' r h
        exact ⟨cm', cr, ⟨hcgl, hcro, hcf⟩, hmr', hcr⟩
  · unfold runProgram at h
    cases hg : initGlobals p with
    | none => rw [hg] at h; cases h
    | some glb =>
      rw [hg] at h
      cases hro : initRo p with
      | none => rw [hro] at h; cases h
      | some ro =>
        rw [hro] at h
        obtain ⟨cgl, hcgl, hrgl⟩ := cInitGlobals_rep hres.structs hres.globals hg
        obtain ⟨cro, hcro, hrro⟩ := cInitRo_rep hres.structs hres.ro hro
        have hmr0 : MemRep { glb := cgl, hp := [], next := 0, ro := cro }
            { glb := glb, hp := [], next := 0, ro := ro } :=
          ⟨hrgl, .nil, rfl, .nil, hostRep_none, rfl, rfl, hrro⟩
        have hmt0 : MemTyped p (fun _ => none) { glb := glb, hp := [], next := 0, ro := ro } :=
          ⟨initGlobals_typed huniq hg, initRo_typed huniq hro, (fun _ _ h => by cases h), (fun _ h => by cases h)⟩
        have htyargs' : Forall₂ (fun v vt => ValHasTy p (fun _ => none) v vt.toTy ∧ (vt = .span → SpanIn (({ glb := glb, hp := [], next := 0, ro := ro } : Mem).toStore []) v)) args (fd.params.map Prod.snd) :=
          Forall₂.mono (fun _ _ hd => ⟨hd.1, fun hsp => absurd hsp hd.2⟩) htyargs
        have hcf := (resolveC_callFun_refines hres hok hlk (hostTyped_none p) hmr0 hmt0 has0 hrargs htyargs').2 k h
        exact ⟨hcgl, hcro, hcf⟩

/-- **Call-sequence refinement (`CSubset.runCalls` → ISO C17 `CSem.CRunCalls`)**:
Matches the exact multi-call trace model driven by AMCC's differential harness. -/
theorem resolveC_runCalls_refines {cp : CProgram} {p : Program}
    (hres : ResolvedProg cp p) (hok : C17Ok p = true)
    {ccalls : List (Ident × List CSem.Val)} {calls : List (Ident × List Value)}
    (hcalls : Forall₂ (fun cc c =>
      cc.1 = c.1 ∧ Forall₂ ValRep cc.2 c.2 ∧
      ∃ fd, lookupFun p c.1 = .ok fd ∧
        Forall₂ (fun v vt => ValHasTy p (fun _ => none) v vt.toTy ∧ vt ≠ .span) c.2 (fd.params.map Prod.snd))
      ccalls calls)
    {m' : Mem} {rs : List (Option Value)}
    (hrun : runCalls p calls = .ok (m', rs)) :
    ∃ cgl cro cm' crs,
      cInitGlobals cp = some cgl ∧ cInitRo cp = some cro ∧
      CRunCalls cp { glb := cgl, hp := [], next := 0, ro := cro } ccalls cm' crs ∧
      MemRep cm' m' ∧ Forall₂ OptValRep crs rs := by
  have hwf1 : p.wf = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hok).1).1
  obtain ⟨hchkS, hchkG, _, _⟩ := wf_unpack hwf1
  have huniq : ∀ sd ∈ p.structs, p.structs.find? (·.name == sd.name) = some sd :=
    fun _ hsd => checkStructs_find?_of_mem hchkS hsd
  have has0 : AllSizesOk p (fun _ => none) := ⟨hchkS, hchkG, fun _ _ h => by cases h⟩
  unfold runCalls at hrun
  cases hg : initGlobals p with
  | none => rw [hg] at hrun; cases hrun
  | some glb =>
    rw [hg] at hrun
    cases hro : initRo p with
    | none => rw [hro] at hrun; cases hrun
    | some ro =>
      rw [hro] at hrun
      obtain ⟨cgl, hcgl, hrgl⟩ := cInitGlobals_rep hres.structs hres.globals hg
      obtain ⟨cro, hcro, hrro⟩ := cInitRo_rep hres.structs hres.ro hro
      have hmr0 : MemRep { glb := cgl, hp := [], next := 0, ro := cro }
          { glb := glb, hp := [], next := 0, ro := ro } :=
        ⟨hrgl, .nil, rfl, .nil, hostRep_none, rfl, rfl, hrro⟩
      have hmt0 : MemTyped p (fun _ => none) { glb := glb, hp := [], next := 0, ro := ro } :=
        ⟨initGlobals_typed huniq hg, initRo_typed huniq hro, (fun _ _ h => by cases h), (fun _ h => by cases h)⟩
      have hstep : ∀ {ccs cs} {ht : HeapTypes} {cm : CMem} {m : Mem} {crs0 : List (Option CSem.Val)} {rs0 : List (Option Value)},
          Forall₂ (fun cc c =>
            cc.1 = c.1 ∧ Forall₂ ValRep cc.2 c.2 ∧
            ∃ fd, lookupFun p c.1 = .ok fd ∧
              Forall₂ (fun v vt => ValHasTy p (fun _ => none) v vt.toTy ∧ vt ≠ .span) c.2 (fd.params.map Prod.snd)) ccs cs →
          HostTyped p m.host →
          MemRep cm m → MemTyped p ht m → AllSizesOk p ht →
          Forall₂ OptValRep crs0 rs0 →
          cs.foldlM (fun (acc : Mem × List (Option Value)) (c : Ident × List Value) => do
            let (g, r) ← callFun p acc.1 c.1 c.2
            .ok (g, acc.2 ++ [r])) (m, rs0) = .ok (m', rs) →
          ∃ cm' crs, CRunCalls cp cm ccs cm' crs ∧
            MemRep cm' m' ∧ Forall₂ OptValRep (crs0 ++ crs) rs := by
        intro ccs cs; induction ccs generalizing cs with
        | nil =>
          intro ht cm m crs0 rs0 hc _ hmr _ _ hrs hfl
          cases hc; cases hfl
          exact ⟨cm, [], .nil, hmr, by simpa using hrs⟩
        | cons cc crest ih =>
          intro ht cm m crs0 rs0 hc hht hmr hmt has hrs hfl
          cases hc with
          | cons hd tl =>
            rename_i c crest'
            obtain ⟨hnm, hrv, fd, hlk, hty0⟩ := hd
            simp only [List.foldlM_cons, bind, Except.bind] at hfl
            cases hcf : callFun p m c.1 c.2 with
            | error _ => rw [hcf] at hfl; cases hfl
            | ok gr =>
              rw [hcf] at hfl; dsimp only at hfl; rcases gr with ⟨m₁, r₁⟩
              have hle0 : HtLe (fun _ => none) ht := fun _ _ h => by cases h
              have hty1 : Forall₂ (fun v vt => ValHasTy p ht v vt.toTy ∧ (vt = .span → SpanIn (m.toStore []) v)) c.2 (fd.params.map Prod.snd) :=
                Forall₂.mono (fun _ _ hd => ⟨valHasTy_mono hle0 hd.1, fun hsp => absurd hsp hd.2⟩) hty0
              obtain ⟨cm₁, cr₁, ht₁, hccf, _, hmr₁, hcr₁, hmt₁, has₁⟩ :=
                (resolveC_callFun_refines hres hok hlk hht hmr hmt has hrv hty1).1 m₁ r₁ hcf
              have hht₁ : HostTyped p m₁.host := by
                simp only [callFun, hlk, bind, Except.bind] at hcf
                cases hbf : buildFrame m fd c.2 <;> rw [hbf] at hcf <;> try cases hcf
                dsimp only at hcf
                cases hbd : execStmt p p.funs.length fd.body (m.toStore _) with
                | error _ => rw [hbd] at hcf; cases hcf
                | ok res =>
                  rw [hbd] at hcf; dsimp only at hcf; rcases res with ⟨σ₁, out⟩
                  have hheq : σ₁.host = m.host := execStmt_preserves_host p.funs.length hbd
                  cases out with
                  | normal => cases hcf; exact show HostTyped p σ₁.host from hheq.symm ▸ hht
                  | ret _ => cases hcf; exact show HostTyped p σ₁.host from hheq.symm ▸ hht
              obtain ⟨cm', crs', hloop, hmr', hrs'⟩ :=
                ih tl hht₁ hmr₁ hmt₁ has₁ (Forall₂.append hrs (.cons hcr₁ .nil)) hfl
              refine ⟨cm', cr₁ :: crs', .cons (hnm.symm ▸ hccf) hloop, hmr', ?_⟩
              simpa only [List.append_assoc, List.singleton_append] using hrs'
      obtain ⟨cm', crs, hloop, hmr', hrs'⟩ :=
        hstep hcalls (hostTyped_none p) hmr0 hmt0 has0 .nil hrun
      exact ⟨cgl, cro, cm', crs, hcgl, hcro, hloop, hmr', hrs'⟩

/-! ## Master Printed-C Compilation & Backward Simulation Theorems -/

/-- **MASTER COMPILATION THEOREM (Call-at-depth `callAt`)**:
If printed C header/implementation texts `(h, c)` pass AMCC's read-back check
`Parse.program2 p.hosts h c = some p` and `C17Ok p = true`, then parsing `(h, c)`
via `parseC` yields a C17 program `cp` that refines `Amcc.Logic.callAt p d` under
ISO C17 semantics `CSem.CCallFun` with zero C17 UB!
(`Print.lean` is completely outside the trusted computing base.) -/
theorem printed_c_refines_callAt {p : Program} {h c : String}
    (hparse : Parse.program2 p.hosts h c = some p)
    (hok : C17Ok p = true)
    {d : Nat} {ht : HeapTypes} {cm : CMem} {m : Mem} {f : Ident}
    {cargs : List CSem.Val} {args : List Value} {fd : FunDef}
    (hlk : lookupFun p f = .ok fd)
    (hht : HostTyped p m.host)
    (hmr : MemRep cm m) (hmt : MemTyped p ht m) (has : AllSizesOk p ht)
    (hrargs : Forall₂ ValRep cargs args)
    (htyargs : Forall₂ (fun v vt => ValHasTy p ht v vt.toTy ∧ (vt = .span → SpanIn (m.toStore []) v)) args (fd.params.map Prod.snd)) :
    ∃ cp, parseC p.hosts h c = some cp ∧
      (∀ m' r, Amcc.Logic.callAt p d m f args = .ok (m', r) →
        ∃ cm' cr ht', CCallFun cp cm f cargs (.ok cm' cr) ∧
          HtLe ht ht' ∧ MemRep cm' m' ∧ OptValRep cr r ∧ MemTyped p ht' m' ∧ AllSizesOk p ht') ∧
      (∀ k, Amcc.Logic.callAt p d m f args = .error (.trap k) →
        CCallFun cp cm f cargs (.trap k)) := by
  rw [program2_eq_parseC_bind_resolveC] at hparse
  cases hpc : parseC p.hosts h c with
  | none => rw [hpc] at hparse; cases hparse
  | some cp =>
    rw [hpc, Option.bind_some] at hparse
    exact ⟨cp, rfl, resolveC_callAt_refines (resolvedProg_of_resolveC hparse) hok hlk hht hmr hmt has hrargs htyargs⟩

/-- **MASTER COMPILATION THEOREM (`callFun`)**:
Every `CSubset.callFun` execution of `p` transfers with zero C17 UB to the
printed ISO C17 program parsed from `(h, c)`. -/
theorem printed_c_refines_callFun {p : Program} {h c : String}
    (hparse : Parse.program2 p.hosts h c = some p)
    (hok : C17Ok p = true)
    {ht : HeapTypes} {cm : CMem} {m : Mem} {f : Ident}
    {cargs : List CSem.Val} {args : List Value} {fd : FunDef}
    (hlk : lookupFun p f = .ok fd)
    (hht : HostTyped p m.host)
    (hmr : MemRep cm m) (hmt : MemTyped p ht m) (has : AllSizesOk p ht)
    (hrargs : Forall₂ ValRep cargs args)
    (htyargs : Forall₂ (fun v vt => ValHasTy p ht v vt.toTy ∧ (vt = .span → SpanIn (m.toStore []) v)) args (fd.params.map Prod.snd)) :
    ∃ cp, parseC p.hosts h c = some cp ∧
      (∀ m' r, callFun p m f args = .ok (m', r) →
        ∃ cm' cr ht', CCallFun cp cm f cargs (.ok cm' cr) ∧
          HtLe ht ht' ∧ MemRep cm' m' ∧ OptValRep cr r ∧ MemTyped p ht' m' ∧ AllSizesOk p ht') ∧
      (∀ k, callFun p m f args = .error (.trap k) →
        CCallFun cp cm f cargs (.trap k)) :=
  printed_c_refines_callAt hparse hok hlk hht hmr hmt has hrargs htyargs

/-- **BACKWARD SIMULATION FOR PRINTED C17 (`callAt`)**:
Because ISO C17 execution (`CSem.CCallFun`) is deterministic (`cCallFun_det`),
ANY C17 behavior `cres` observed when running the printed C17 code `cp` on
`(cm, cargs)` MUST match the `CSubset` result `(m', r)`! -/
theorem printed_c_backward_callAt {p : Program} {h c : String} {cp : CProgram}
    (hpc : parseC p.hosts h c = some cp)
    (hparse : Parse.program2 p.hosts h c = some p)
    (hok : C17Ok p = true)
    {d : Nat} {ht : HeapTypes} {cm : CMem} {m m' : Mem} {f : Ident}
    {cargs : List CSem.Val} {args : List Value} {fd : FunDef} {r : Option Value}
    {cres : CCallRes}
    (hlk : lookupFun p f = .ok fd)
    (hht : HostTyped p m.host)
    (hmr : MemRep cm m) (hmt : MemTyped p ht m) (has : AllSizesOk p ht)
    (hrargs : Forall₂ ValRep cargs args)
    (htyargs : Forall₂ (fun v vt => ValHasTy p ht v vt.toTy ∧ (vt = .span → SpanIn (m.toStore []) v)) args (fd.params.map Prod.snd))
    (hsub : Amcc.Logic.callAt p d m f args = .ok (m', r))
    (hc17 : CCallFun cp cm f cargs cres) :
    ∃ cm' cr, cres = .ok cm' cr ∧ MemRep cm' m' ∧ OptValRep cr r := by
  obtain ⟨cp', hpc', hfwd, _⟩ := printed_c_refines_callAt hparse hok hlk hht hmr hmt has hrargs htyargs
  rw [hpc] at hpc'; cases hpc'
  obtain ⟨cm', cr, _, hc17', _, hmr', hcr, _, _⟩ := hfwd m' r hsub
  have heq := cCallFun_det hc17 hc17'
  exact ⟨cm', cr, heq, hmr', hcr⟩

/-- **BACKWARD SIMULATION FOR PRINTED C17 (`callFun`)**. -/
theorem printed_c_backward_callFun {p : Program} {h c : String} {cp : CProgram}
    (hpc : parseC p.hosts h c = some cp)
    (hparse : Parse.program2 p.hosts h c = some p)
    (hok : C17Ok p = true)
    {ht : HeapTypes} {cm : CMem} {m m' : Mem} {f : Ident}
    {cargs : List CSem.Val} {args : List Value} {fd : FunDef} {r : Option Value}
    {cres : CCallRes}
    (hlk : lookupFun p f = .ok fd)
    (hht : HostTyped p m.host)
    (hmr : MemRep cm m) (hmt : MemTyped p ht m) (has : AllSizesOk p ht)
    (hrargs : Forall₂ ValRep cargs args)
    (htyargs : Forall₂ (fun v vt => ValHasTy p ht v vt.toTy ∧ (vt = .span → SpanIn (m.toStore []) v)) args (fd.params.map Prod.snd))
    (hsub : callFun p m f args = .ok (m', r))
    (hc17 : CCallFun cp cm f cargs cres) :
    ∃ cm' cr, cres = .ok cm' cr ∧ MemRep cm' m' ∧ OptValRep cr r :=
  printed_c_backward_callAt hpc hparse hok hlk hht hmr hmt has hrargs htyargs hsub hc17

/-- **MASTER WHOLE-PROGRAM COMPILATION THEOREM (`runProgram`)**. -/
theorem printed_c_refines_runProgram {p : Program} {h c : String}
    (hparse : Parse.program2 p.hosts h c = some p)
    (hok : C17Ok p = true)
    {f : Ident} {cargs : List CSem.Val} {args : List Value} {fd : FunDef}
    (hlk : lookupFun p f = .ok fd)
    (hrargs : Forall₂ ValRep cargs args)
    (htyargs : Forall₂ (fun v vt => ValHasTy p (fun _ => none) v vt.toTy ∧ vt ≠ .span) args (fd.params.map Prod.snd)) :
    ∃ cp, parseC p.hosts h c = some cp ∧
      (∀ m' r, runProgram p f args = .ok (m', r) →
        ∃ cm' cr, CRunProgram cp f cargs (.ok cm' cr) ∧ MemRep cm' m' ∧ OptValRep cr r) ∧
      (∀ k, runProgram p f args = .error (.trap k) →
        CRunProgram cp f cargs (.trap k)) := by
  rw [program2_eq_parseC_bind_resolveC] at hparse
  cases hpc : parseC p.hosts h c with
  | none => rw [hpc] at hparse; cases hparse
  | some cp =>
    rw [hpc, Option.bind_some] at hparse
    exact ⟨cp, rfl, resolveC_runProgram_refines (resolvedProg_of_resolveC hparse) hok hlk hrargs htyargs⟩

/-- **BACKWARD SIMULATION FOR WHOLE-PROGRAM EXECUTION (`runProgram`)**. -/
theorem printed_c_backward_runProgram {p : Program} {h c : String} {cp : CProgram}
    (hpc : parseC p.hosts h c = some cp)
    (hparse : Parse.program2 p.hosts h c = some p)
    (hok : C17Ok p = true)
    {f : Ident} {cargs : List CSem.Val} {args : List Value} {fd : FunDef}
    {m' : Mem} {r : Option Value} {cres : CCallRes}
    (hlk : lookupFun p f = .ok fd)
    (hrargs : Forall₂ ValRep cargs args)
    (htyargs : Forall₂ (fun v vt => ValHasTy p (fun _ => none) v vt.toTy ∧ vt ≠ .span) args (fd.params.map Prod.snd))
    (hsub : runProgram p f args = .ok (m', r))
    (hc17 : CRunProgram cp f cargs cres) :
    ∃ cm' cr, cres = .ok cm' cr ∧ MemRep cm' m' ∧ OptValRep cr r := by
  obtain ⟨cp', hpc', hfwd, _⟩ := printed_c_refines_runProgram hparse hok hlk hrargs htyargs
  rw [hpc] at hpc'; cases hpc'
  obtain ⟨cm', cr, hc17', hmr', hcr⟩ := hfwd m' r hsub
  exact ⟨cm', cr, cRunProgram_det hc17 hc17', hmr', hcr⟩

/-- **MASTER CALL-SEQUENCE COMPILATION THEOREM (`runCalls`)**. -/
theorem printed_c_refines_runCalls {p : Program} {h c : String}
    (hparse : Parse.program2 p.hosts h c = some p)
    (hok : C17Ok p = true)
    {ccalls : List (Ident × List CSem.Val)} {calls : List (Ident × List Value)}
    (hcalls : Forall₂ (fun cc c =>
      cc.1 = c.1 ∧ Forall₂ ValRep cc.2 c.2 ∧
      ∃ fd, lookupFun p c.1 = .ok fd ∧
        Forall₂ (fun v vt => ValHasTy p (fun _ => none) v vt.toTy ∧ vt ≠ .span) c.2 (fd.params.map Prod.snd))
      ccalls calls)
    {m' : Mem} {rs : List (Option Value)}
    (hrun : runCalls p calls = .ok (m', rs)) :
    ∃ cp cgl cro cm' crs, parseC p.hosts h c = some cp ∧
      cInitGlobals cp = some cgl ∧ cInitRo cp = some cro ∧
      CRunCalls cp { glb := cgl, hp := [], next := 0, ro := cro } ccalls cm' crs ∧
      MemRep cm' m' ∧ Forall₂ OptValRep crs rs := by
  rw [program2_eq_parseC_bind_resolveC] at hparse
  cases hpc : parseC p.hosts h c with
  | none => rw [hpc] at hparse; cases hparse
  | some cp =>
    rw [hpc, Option.bind_some] at hparse
    obtain ⟨cgl, cro, cm', crs, hcgl, hcro, hrc, hmr, hrs⟩ :=
      resolveC_runCalls_refines (resolvedProg_of_resolveC hparse) hok hcalls hrun
    exact ⟨cp, cgl, cro, cm', crs, rfl, hcgl, hcro, hrc, hmr, hrs⟩

/-! ## Semantic Transfer Theorems (lifting AMCC's verified specs to ISO C17) -/

/-- **General Semantic Transfer Theorem (`Amcc.Logic.callAt` → ISO C17)**:
Any postcondition `Post m' r` proved for a `CSubset` call `callAt p d m f args = .ok (m', r)`
(covering every `Amcc.View`, `Amcc.Gen.*Proof`, `Llist`, `Thash`, `Ohash`, `Rbtree`,
`Bheap`, `Tpool`, `Tary`, `Lary`, and `ArrayTable` theorem in AMCC!) transfers directly
to the printed ISO C17 code `(h, c)`:
1. The printed C17 code has a defined, UB-free ISO C17 execution `CCallFun cp cm f cargs (.ok cm' cr)`.
2. Every ISO C17 execution of `cp` on `(cm, cargs)` lands in that unique `(cm', cr)` representing
   a `CSubset` outcome `(m', r)` satisfying `Post m' r`! -/
theorem transfer_callAt_to_c17 {p : Program} {h c : String}
    (hparse : Parse.program2 p.hosts h c = some p)
    (hok : C17Ok p = true)
    {d : Nat} {ht : HeapTypes} {cm : CMem} {m : Mem} {f : Ident}
    {cargs : List CSem.Val} {args : List Value} {fd : FunDef}
    {Post : Mem → Option Value → Prop}
    (hlk : lookupFun p f = .ok fd)
    (hht : HostTyped p m.host)
    (hmr : MemRep cm m) (hmt : MemTyped p ht m) (has : AllSizesOk p ht)
    (hrargs : Forall₂ ValRep cargs args)
    (htyargs : Forall₂ (fun v vt => ValHasTy p ht v vt.toTy ∧ (vt = .span → SpanIn (m.toStore []) v)) args (fd.params.map Prod.snd))
    (hspec : ∃ m' r, Amcc.Logic.callAt p d m f args = .ok (m', r) ∧ Post m' r) :
    ∃ cp, parseC p.hosts h c = some cp ∧
      ∃ cm' cr m' r,
        CCallFun cp cm f cargs (.ok cm' cr) ∧
        (∀ cres, CCallFun cp cm f cargs cres → cres = .ok cm' cr) ∧
        MemRep cm' m' ∧ OptValRep cr r ∧ Post m' r := by
  obtain ⟨m', r, hcall, hpost⟩ := hspec
  obtain ⟨cp, hpc, hfwd, _⟩ := printed_c_refines_callAt hparse hok hlk hht hmr hmt has hrargs htyargs
  obtain ⟨cm', cr, _, hc17, _, hmr', hcr, _, _⟩ := hfwd m' r hcall
  exact ⟨cp, hpc, cm', cr, m', r, hc17, fun cres h => cCallFun_det h hc17, hmr', hcr, hpost⟩

/-- **Transfer of `Templates.ArrayTable.milestoneTheorem` to Printed ISO C17**:
For ANY well-formed `Schema s` whose printed C `(h, c)` passes `Parse.program2` and
`C17Ok (genC s) = true`, and ANY well-typed state `(cm, m)` satisfying
`ArrayTable.RepInv s m.glb`, the printed ISO C17 `find` and `erase` operations execute
with zero C17 UB, deterministically, and satisfy the exact abstract map specifications
(`FindCorrect`, `EraseRefines`, `RepInvPreserved`) proved in
`Templates.ArrayTable.milestoneTheorem`! -/
theorem transfer_arrayTable_to_c17 {s : Schema} {h c : String}
    (hwfS : Schema.wf s = true)
    (hparse : Parse.program2 (Templates.ArrayTable.genC s).hosts h c = some (Templates.ArrayTable.genC s))
    (hok : C17Ok (Templates.ArrayTable.genC s) = true)
    {ht : HeapTypes} {cm : CMem} {m : Mem}
    {pk : Schema.Field} {k : Interface.Key} {ck : CSem.Val}
    (hpk : Schema.pkey? s = some pk)
    (hkty : k.ty = pk.ty)
    (hrep : Templates.ArrayTable.RepInv s m.glb)
    (hht : HostTyped (Templates.ArrayTable.genC s) m.host)
    (hmr : MemRep cm m) (hmt : MemTyped (Templates.ArrayTable.genC s) ht m)
    (has : AllSizesOk (Templates.ArrayTable.genC s) ht)
    (hck : ValRep ck k.toValue)
    {fdFind fdErase : FunDef}
    (hlkFind : lookupFun (Templates.ArrayTable.genC s) (Schema.names s).find = .ok fdFind)
    (hlkErase : lookupFun (Templates.ArrayTable.genC s) (Schema.names s).erase = .ok fdErase)
    (hargFind : Forall₂ (fun v vt => ValHasTy (Templates.ArrayTable.genC s) ht v vt.toTy ∧ (vt = .span → SpanIn (m.toStore []) v)) [k.toValue] (fdFind.params.map Prod.snd))
    (hargErase : Forall₂ (fun v vt => ValHasTy (Templates.ArrayTable.genC s) ht v vt.toTy ∧ (vt = .span → SpanIn (m.toStore []) v)) [k.toValue] (fdErase.params.map Prod.snd)) :
    ∃ cp, parseC (Templates.ArrayTable.genC s).hosts h c = some cp ∧
      -- `find` in ISO C17 agrees with `absOf s m.glb k` and preserves memory:
      (∃ cm' cr r,
        CCallFun cp cm (Schema.names s).find [ck] (.ok cm' cr) ∧
        (∀ cres, CCallFun cp cm (Schema.names s).find [ck] cres → cres = .ok cm' cr) ∧
        MemRep cm' m ∧
        OptValRep cr (some (match r with
          | some i => .ptr ⟨.glob (Schema.names s).storage, [.idx i]⟩
          | none   => .null)) ∧
        (r.isSome ↔ (Templates.ArrayTable.absOf s m.glb k).isSome)) ∧
      -- `erase` in ISO C17 refines `Interface.Abs.erase` and preserves `RepInv`:
      (∃ cm' cr m' b,
        CCallFun cp cm (Schema.names s).erase [ck] (.ok cm' cr) ∧
        (∀ cres, CCallFun cp cm (Schema.names s).erase [ck] cres → cres = .ok cm' cr) ∧
        MemRep cm' m' ∧ OptValRep cr (some (.bool b)) ∧
        Templates.ArrayTable.RepInv s m'.glb ∧
        Templates.ArrayTable.absOf s m'.glb = Interface.Abs.erase (Templates.ArrayTable.absOf s m.glb) k ∧
        (b = true ↔ (Templates.ArrayTable.absOf s m.glb k).isSome)) := by
  have hsim := Templates.ArrayTable.milestoneTheorem s hwfS
  obtain ⟨⟨_, _, hntErase⟩, hfindC, _, heraseR, hinvP⟩ := hsim
  obtain ⟨r, hfindEq, hfindIff⟩ := hfindC m pk k hwfS hpk hkty hrep
  obtain ⟨resE, heraseEq⟩ := hntErase m pk k hwfS hpk hkty hrep
  rcases resE with ⟨mE, rE⟩
  -- Transfer `find`
  obtain ⟨cp, hpc, hfwdF, _⟩ :=
    printed_c_refines_callFun hparse hok hlkFind hht hmr hmt has (.cons hck .nil) hargFind
  obtain ⟨cmF, crF, _, hcFind, _, hmrF, hcrF, _, _⟩ := hfwdF m _ hfindEq
  -- Transfer `erase`
  have hrepE := (hinvP m mE pk k (List.replicate (Schema.valFields s).length (.u8 0)) rE
    hwfS hpk hkty hrep (by simp)).2 heraseEq
  obtain ⟨cp2, hpc2, hfwdE, _⟩ :=
    printed_c_refines_callFun hparse hok hlkErase hht hmr hmt has (.cons hck .nil) hargErase
  rw [hpc] at hpc2; cases hpc2
  obtain ⟨cmE, crE, _, hcErase, _, hmrE, hcrE, _, _⟩ := hfwdE mE rE heraseEq
  have ⟨b, hbEq⟩ : ∃ b : Bool, rE = some (.bool b) := by
    obtain ⟨m0, hce, _, _⟩ := Templates.ArrayTable.call_erase hwfS hpk hkty hrep
    rw [hce] at heraseEq
    cases heraseEq
    exact ⟨_, rfl⟩
  subst hbEq
  obtain ⟨habsE, hbIff⟩ := heraseR m mE pk k b hwfS hpk hkty hrep heraseEq
  exact ⟨cp, hpc,
    ⟨cmF, crF, r, hcFind, fun cres h => cCallFun_det h hcFind, hmrF, hcrF, hfindIff⟩,
    ⟨cmE, crE, mE, b, hcErase, fun cres h => cCallFun_det h hcErase, hmrE, hcrE, hrepE, habsE, hbIff⟩⟩

/-! ## Kernel-checked `C17Ok` theorems on concrete AMCC programs

Unlike `#guard` (which runs in Lean's interpreter), each theorem below is
verified directly by the Lean kernel via `by decide` (only standard axiom
`propext`, zero `native_decide` / `Lean.ofReduceBool`). -/

theorem orders_c17ok : C17Ok (Templates.ArrayTable.genC Schema.Examples.orders) = true := by decide
theorem keysOnly_c17ok : C17Ok (Templates.ArrayTable.genC Schema.Examples.keysOnly) = true := by decide
theorem divTrap_c17ok : C17Ok PrintChecks.divTrap = true := by decide
theorem spanDemo_c17ok : C17Ok CSubset.SpanChecks.spanDemo = true := by decide

end CCompileProof
end Codegen
