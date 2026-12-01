import Amcc.Gen.Schema
import Amcc.Codegen.CCompileProof

/-!
# Universal `C17Ok` Safety Theorem for `genSchema`

Proves **once for every `.ssim` schema accepted by `Amcc.Gen.genSchema`** (assuming only
`p.wf = true`) that `Codegen.CCompileProof.C17Ok p = true`:

1. **Loop & index safety (`genSchema_funC17Ok`)**: every function emitted by every
   generator in `genSchema` satisfies:
   - `fd.locals.all (fun l => exprIdxOk l.init) = true`
   - `stmtLoopOk fd.body = true` (every `forN`/`forW` loop bound fits in `uint32_t`,
     is distinct from the loop variable, and is not assigned in the loop body)
   - `stmtIdxOk fd.body = true` (every literal array subscript and `amcc_alloc_n` count
     fits in `uint32_t`).
2. **Span-free safety (`genSchema_freeSpanSafe`)**: `freeSpanSafe p = true` — no function
   holding a live `ValTy.span` parameter or local can directly or transitively free a heap
   block whose layout contains a `uint8_t[k]` array (because only `Tary` growing operations
   and `Delptr.Delete` ever free a potentially `u8`-array-containing layout, none of them
   hold a `ValTy.span`, and no other emitted function ever calls them).
3. **Master theorem (`genSchema_c17Ok`)**:
   ```lean
   theorem genSchema_c17Ok {d0 : Dmmeta.Db} {p : Program}
       (hgen : genSchema d0 = .ok p) (hwf : p.wf = true) :
       C17Ok p = true
   ```
-/

namespace Amcc.Gen.C17Safety

open CSubset Amcc.Gen Codegen Codegen.CRep Codegen.CCompileProof

/-! ## 1. Loop-bound, index, and `Stmt.block` combinators -/

/-- Variable-bound loop safety: `Wf.checkStmt` already enforces `n < 2 ^ 32` for
every `.lit n` bound and `!(Wf.Stmt.assigns body).contains n` for every `.forW`
variable bound, so the only extra syntactic obligations are variable-bound distinctness
and `.forN` bound non-assignment. -/
def stmtLoopVarOk : Stmt → Bool
  | .seq a b              => stmtLoopVarOk a && stmtLoopVarOk b
  | .cond _ a b           => stmtLoopVarOk a && stmtLoopVarOk b
  | .forN x (.var n) body => n != x && !(Wf.Stmt.assigns body).contains n && stmtLoopVarOk body
  | .forN _ (.lit _) body => stmtLoopVarOk body
  | .forW x (.var n) _ body => n != x && stmtLoopVarOk body
  | .forW _ (.lit _) _ body => stmtLoopVarOk body
  | _ => true

/-- Combined per-function C17 check using `stmtLoopVarOk`. -/
def funLoopIdxOk (fd : FunDef) : Bool :=
  fd.locals.all (fun l => exprIdxOk l.init) &&
  stmtLoopVarOk fd.body &&
  stmtIdxOk fd.body

theorem stmtLoopOk_of_wf {c : Wf.Ctx} {ret : Option ValTy} :
    ∀ {s : Stmt}, Wf.checkStmt c ret s = [] → stmtLoopVarOk s = true → stmtLoopOk s = true
  | .skip, _, _ => rfl
  | .assign _ _, _, _ => rfl
  | .ret _, _, _ => rfl
  | .trap _, _, _ => rfl
  | .call _ _ _, _, _ => rfl
  | .host _ _ _, _, _ => rfl
  | .alloc _ _ _, _, _ => rfl
  | .free _ _, _, _ => rfl
  | .seq a b, hwf, hok => by
    simp only [Wf.checkStmt, List.append_eq_nil_iff] at hwf
    simp only [stmtLoopVarOk, Bool.and_eq_true] at hok
    simp only [stmtLoopOk, Bool.and_eq_true]
    exact ⟨stmtLoopOk_of_wf hwf.1 hok.1, stmtLoopOk_of_wf hwf.2 hok.2⟩
  | .cond e a b, hwf, hok => by
    simp only [Wf.checkStmt, List.append_eq_nil_iff] at hwf
    simp only [stmtLoopVarOk, Bool.and_eq_true] at hok
    simp only [stmtLoopOk, Bool.and_eq_true]
    exact ⟨stmtLoopOk_of_wf hwf.1.2 hok.1, stmtLoopOk_of_wf hwf.2 hok.2⟩
  | .forN x b body, hwf, hok => by
    simp only [Wf.checkStmt, List.append_eq_nil_iff] at hwf
    cases b with
    | lit n =>
      have h1 := hwf.1.1.2
      dsimp only at h1
      have hlt : n < 2 ^ 32 := by
        by_cases h : n < Wf.u32Bound
        · exact h
        · rw [if_neg h] at h1; cases h1
      simp only [stmtLoopVarOk] at hok
      simp only [stmtLoopOk, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hlt, stmtLoopOk_of_wf hwf.2 hok⟩
    | var n =>
      simp only [stmtLoopVarOk, Bool.and_eq_true] at hok
      simp only [stmtLoopOk, Bool.and_eq_true]
      exact ⟨hok.1, stmtLoopOk_of_wf hwf.2 hok.2⟩
  | .forW x b g body, hwf, hok => by
    simp only [Wf.checkStmt, List.append_eq_nil_iff] at hwf
    cases b with
    | lit n =>
      have h1 := hwf.1.1.1.1.2
      dsimp only at h1
      have hlt : n < 2 ^ 32 := by
        by_cases h : n < Wf.u32Bound
        · exact h
        · rw [if_neg h] at h1; cases h1
      simp only [stmtLoopVarOk] at hok
      simp only [stmtLoopOk, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hlt, stmtLoopOk_of_wf hwf.2 hok⟩
    | var n =>
      have h1 := hwf.1.1.1.1.2
      dsimp only at h1
      have hna : (!(Wf.Stmt.assigns body).contains n) = true := by
        cases hc : (Wf.Stmt.assigns body).contains n
        · rfl
        · rw [hc] at h1; cases h1
      simp only [stmtLoopVarOk, Bool.and_eq_true] at hok
      simp only [stmtLoopOk, Bool.and_eq_true]
      exact ⟨⟨hok.1, hna⟩, stmtLoopOk_of_wf hwf.2 hok.2⟩

theorem funC17Ok_of_wf {p : Program} (hwf : p.wf = true) {i : Nat} {fd : FunDef}
    (hget : p.funs[i]? = some fd) (hli : funLoopIdxOk fd = true) :
    (fd.locals.all (fun l => exprIdxOk l.init) && stmtLoopOk fd.body && stmtIdxOk fd.body) = true := by
  have ⟨_, _, _, hcf⟩ := wf_unpack hwf
  have hf := hcf i fd hget
  unfold Wf.checkFun at hf
  simp only [List.append_eq_nil_iff] at hf
  simp only [funLoopIdxOk, Bool.and_eq_true] at hli
  simp only [Bool.and_eq_true]
  exact ⟨⟨hli.1.1, stmtLoopOk_of_wf hf.1.2 hli.1.2⟩, hli.2⟩

/-! ### `Stmt.block` / `blk` / `when` / `ifte` / `loopW` simplification lemmas -/

@[simp] theorem stmtLoopVarOk_block : ∀ ss : List Stmt,
    stmtLoopVarOk (Stmt.block ss) = ss.all stmtLoopVarOk
  | [] => rfl
  | [s] => by simp [Stmt.block]
  | s :: t :: rest => by
    change stmtLoopVarOk (.seq s (Stmt.block (t :: rest))) = _
    simp only [stmtLoopVarOk, List.all_cons, stmtLoopVarOk_block (t :: rest)]

@[simp] theorem stmtLoopVarOk_blk (ss : List Stmt) :
    stmtLoopVarOk (blk ss) = ss.all stmtLoopVarOk := stmtLoopVarOk_block ss

@[simp] theorem stmtIdxOk_block : ∀ ss : List Stmt,
    stmtIdxOk (Stmt.block ss) = ss.all stmtIdxOk
  | [] => rfl
  | [s] => by simp [Stmt.block]
  | s :: t :: rest => by
    change stmtIdxOk (.seq s (Stmt.block (t :: rest))) = _
    simp only [stmtIdxOk, List.all_cons, stmtIdxOk_block (t :: rest)]

@[simp] theorem stmtIdxOk_blk (ss : List Stmt) :
    stmtIdxOk (blk ss) = ss.all stmtIdxOk := stmtIdxOk_block ss

@[simp] theorem assigns_block : ∀ ss : List Stmt,
    Wf.Stmt.assigns (Stmt.block ss) = ss.flatMap Wf.Stmt.assigns
  | [] => rfl
  | [s] => by simp [Stmt.block]
  | s :: t :: rest => by
    change Wf.Stmt.assigns (.seq s (Stmt.block (t :: rest))) = _
    simp only [Wf.Stmt.assigns, List.flatMap_cons, assigns_block (t :: rest)]

@[simp] theorem assigns_blk (ss : List Stmt) :
    Wf.Stmt.assigns (blk ss) = ss.flatMap Wf.Stmt.assigns := assigns_block ss

@[simp] theorem stmtLoopVarOk_when (c : Expr) (ss : List Stmt) :
    stmtLoopVarOk (when c ss) = ss.all stmtLoopVarOk := by
  simp [when, Stmt.when, stmtLoopVarOk]

@[simp] theorem stmtIdxOk_when (c : Expr) (ss : List Stmt) :
    stmtIdxOk (when c ss) = (exprIdxOk c && ss.all stmtIdxOk) := by
  simp [when, Stmt.when, stmtIdxOk]

@[simp] theorem assigns_when (c : Expr) (ss : List Stmt) :
    Wf.Stmt.assigns (when c ss) = ss.flatMap Wf.Stmt.assigns := by
  simp [when, Stmt.when, Wf.Stmt.assigns]

@[simp] theorem stmtLoopVarOk_ifte (c : Expr) (a b : List Stmt) :
    stmtLoopVarOk (ifte c a b) = (a.all stmtLoopVarOk && b.all stmtLoopVarOk) := by
  simp [ifte, stmtLoopVarOk]

@[simp] theorem stmtIdxOk_ifte (c : Expr) (a b : List Stmt) :
    stmtIdxOk (ifte c a b) = (exprIdxOk c && a.all stmtIdxOk && b.all stmtIdxOk) := by
  simp [ifte, stmtIdxOk, Bool.and_assoc]

@[simp] theorem assigns_ifte (c : Expr) (a b : List Stmt) :
    Wf.Stmt.assigns (ifte c a b) = a.flatMap Wf.Stmt.assigns ++ b.flatMap Wf.Stmt.assigns := by
  simp [ifte, Wf.Stmt.assigns]

@[simp] theorem exprIdxOk_litOf (t : ScalarTy) (n : Nat) : exprIdxOk (litOf t n) = true := by
  cases t <;> rfl

@[simp] theorem lvalIdxOk_pf (c : FieldCtx) (f : Ident) : lvalIdxOk (c.pf f) = true := by
  unfold FieldCtx.pf; cases c.glob <;> rfl

@[simp] theorem exprIdxOk_rpf (c : FieldCtx) (f : Ident) : exprIdxOk (c.rpf f) = true := by
  simp [FieldCtx.rpf, exprIdxOk]

@[simp] theorem exprIdxOk_condExpr (d : Dmmeta.Db) (e : Ident) : ∀ c : Dmmeta.Cond,
    exprIdxOk (condExpr d e c) = true
  | .tt | .ff => rfl
  | .fld _ => rfl
  | .cmp _ ne _ => by cases ne <;> simp [condExpr, Amcc.Gen.ne, Amcc.Gen.eq, rf, fx, exprIdxOk, lvalIdxOk]
  | .not c => by simp [condExpr, lnot, exprIdxOk, exprIdxOk_condExpr d e c]
  | .and a b => by simp [condExpr, land, exprIdxOk, exprIdxOk_condExpr d e a, exprIdxOk_condExpr d e b]
  | .or a b => by simp [condExpr, lor, exprIdxOk, exprIdxOk_condExpr d e a, exprIdxOk_condExpr d e b]

theorem all_args_exprIdxOk (c : FieldCtx) : c.args.all exprIdxOk = true := by
  unfold FieldCtx.args; cases c.glob <;> rfl

theorem all_args_exprIdxOk_append (c : FieldCtx) (xs : List Expr) (h : xs.all exprIdxOk = true) :
    (c.args ++ xs).all exprIdxOk = true := by
  simp [all_args_exprIdxOk, h]

theorem lval_not_var_assigns {l : LVal} {e : Expr} (h : ∀ x, l ≠ .var x) :
    Wf.Stmt.assigns (.assign l e) = [] := by
  cases l with
  | var x => exact absurd rfl (h x)
  | glob _ | deref _ | fld _ _ | idx _ _ => rfl

/-! ### `zeroAtF` / `copyAtF` safety from `Wf.checkStructs` -/

/-- Every struct in `ss` has `Wf.Ty.sizesOk` on every field. -/
def StructsSizesOk (ss : List StructDef) : Prop :=
  ∀ sd ∈ ss, ∀ fv ∈ sd.fields, Wf.Ty.sizesOk fv.2 = true

theorem structsSizesOk_of_checkStructs {ss : List StructDef} (h : Wf.checkStructs ss = []) :
    StructsSizesOk ss := by
  intro sd hsd fv hfv
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hsd
  have hget? : ss[i]? = some sd := by simp [List.getElem?_eq_getElem hi, hget]
  exact (checkStructs_field_props h hget? fv hfv).1

theorem structsSizesOk_subset {ss₁ ss₂ : List StructDef}
    (hsub : ∀ sd ∈ ss₁, sd ∈ ss₂) (hok : StructsSizesOk ss₂) : StructsSizesOk ss₁ :=
  fun sd hsd => hok sd (hsub sd hsd)

/-- Predicate for statements that never contain `.free` and never contain `.call`. -/
def stmtNoFreeNoCall : Stmt → Bool
  | .seq a b      => stmtNoFreeNoCall a && stmtNoFreeNoCall b
  | .cond _ a b   => stmtNoFreeNoCall a && stmtNoFreeNoCall b
  | .forN _ _ b   => stmtNoFreeNoCall b
  | .forW _ _ _ b => stmtNoFreeNoCall b
  | .free _ _     => false
  | .call _ _ _   => false
  | _             => true

theorem zeroAtF_props {ss : List StructDef} (hss : StructsSizesOk ss) :
    ∀ (n : Nat) (l : LVal) (t : Ty),
      (∀ x, l ≠ .var x) → lvalIdxOk l = true → Wf.Ty.sizesOk t = true →
      (zeroAtF ss n l t).flatMap Wf.Stmt.assigns = [] ∧
      (zeroAtF ss n l t).all stmtLoopVarOk = true ∧
      (zeroAtF ss n l t).all stmtIdxOk = true ∧
      (zeroAtF ss n l t).all stmtNoFreeNoCall = true
  | 0, _, _, _, _, _ => by simp [zeroAtF]
  | _ + 1, l, .scalar t, hnv, hli, _ => by
    simp [zeroAtF, lval_not_var_assigns hnv, set, stmtLoopVarOk, stmtIdxOk, hli, stmtNoFreeNoCall]
  | _ + 1, l, .ptr (.strct e), hnv, hli, _ => by
    simp [zeroAtF, lval_not_var_assigns hnv, set, nul, stmtLoopVarOk, stmtIdxOk, exprIdxOk, hli, stmtNoFreeNoCall]
  | _ + 1, l, .ptr (.scalar _), hnv, hli, _
  | _ + 1, l, .ptr (.arr _ _), hnv, hli, _
  | _ + 1, l, .ptr (.ptr _), hnv, hli, _
  | _ + 1, l, .ptr .span, hnv, hli, _ => by
    simp [zeroAtF, lval_not_var_assigns hnv, set, stmtLoopVarOk, stmtIdxOk, exprIdxOk, hli, stmtNoFreeNoCall]
  | _ + 1, _, .span, _, _, _ => by simp [zeroAtF]
  | n + 1, l, .strct s, _, hli, _ => by
    unfold zeroAtF
    cases hf : ss.find? (fun d => d.name == s) with
    | none => simp
    | some sd =>
      have hsd : sd ∈ ss := List.mem_of_find?_eq_some hf
      simp only [List.flatMap_eq_nil_iff, List.all_eq_true, List.mem_flatMap]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro st hst
        rcases hst with ⟨⟨f, tf⟩, hfv, hst'⟩
        have ih := zeroAtF_props hss n (.fld l f) tf (fun _ h => by cases h) (by simpa [lvalIdxOk] using hli) (hss sd hsd _ hfv)
        exact (List.flatMap_eq_nil_iff.mp ih.1) st hst'
      · intro st ⟨⟨f, tf⟩, hfv, hst'⟩
        have ih := zeroAtF_props hss n (.fld l f) tf (fun _ h => by cases h) (by simpa [lvalIdxOk] using hli) (hss sd hsd _ hfv)
        exact List.all_eq_true.mp ih.2.1 st hst'
      · intro st ⟨⟨f, tf⟩, hfv, hst'⟩
        have ih := zeroAtF_props hss n (.fld l f) tf (fun _ h => by cases h) (by simpa [lvalIdxOk] using hli) (hss sd hsd _ hfv)
        exact List.all_eq_true.mp ih.2.2.1 st hst'
      · intro st ⟨⟨f, tf⟩, hfv, hst'⟩
        have ih := zeroAtF_props hss n (.fld l f) tf (fun _ h => by cases h) (by simpa [lvalIdxOk] using hli) (hss sd hsd _ hfv)
        exact List.all_eq_true.mp ih.2.2.2 st hst'
  | n + 1, l, .arr t k, _, hli, hsz => by
    simp only [Wf.Ty.sizesOk, Bool.and_eq_true, decide_eq_true_eq] at hsz
    have hlt : k < 2 ^ 32 := hsz.1.2
    unfold zeroAtF
    simp only [List.flatMap_eq_nil_iff, List.all_eq_true, List.mem_flatMap]
    have hstep : ∀ i ∈ List.range k,
        (zeroAtF ss n (.idx l (.lit i)) t).flatMap Wf.Stmt.assigns = [] ∧
        (zeroAtF ss n (.idx l (.lit i)) t).all stmtLoopVarOk = true ∧
        (zeroAtF ss n (.idx l (.lit i)) t).all stmtIdxOk = true ∧
        (zeroAtF ss n (.idx l (.lit i)) t).all stmtNoFreeNoCall = true := fun i hi => by
      have hik : i < 2 ^ 32 := Nat.lt_trans (List.mem_range.mp hi) hlt
      exact zeroAtF_props hss n (.idx l (.lit i)) t (fun _ h => by cases h)
        (by simp [lvalIdxOk, hli, hik]) hsz.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro st hst
      rcases hst with ⟨i, hi, hst'⟩
      exact (List.flatMap_eq_nil_iff.mp (hstep i hi).1) st hst'
    · intro st ⟨i, hi, hst'⟩; exact List.all_eq_true.mp (hstep i hi).2.1 st hst'
    · intro st ⟨i, hi, hst'⟩; exact List.all_eq_true.mp (hstep i hi).2.2.1 st hst'
    · intro st ⟨i, hi, hst'⟩; exact List.all_eq_true.mp (hstep i hi).2.2.2 st hst'

theorem copyAtF_props {ss : List StructDef} (hss : StructsSizesOk ss) :
    ∀ (n : Nat) (dst src : LVal) (t : Ty),
      (∀ x, dst ≠ .var x) → lvalIdxOk dst = true → lvalIdxOk src = true → Wf.Ty.sizesOk t = true →
      (copyAtF ss n dst src t).flatMap Wf.Stmt.assigns = [] ∧
      (copyAtF ss n dst src t).all stmtLoopVarOk = true ∧
      (copyAtF ss n dst src t).all stmtIdxOk = true ∧
      (copyAtF ss n dst src t).all stmtNoFreeNoCall = true
  | 0, _, _, _, _, _, _, _ => by simp [copyAtF]
  | _ + 1, dst, src, .scalar _, hnv, hd, hs, _
  | _ + 1, dst, src, .ptr _, hnv, hd, hs, _ => by
    simp [copyAtF, lval_not_var_assigns hnv, set, stmtLoopVarOk, stmtIdxOk, exprIdxOk, hd, hs, stmtNoFreeNoCall]
  | _ + 1, _, _, .span, _, _, _, _ => by simp [copyAtF]
  | n + 1, dst, src, .strct s, _, hd, hs, _ => by
    unfold copyAtF
    cases hf : ss.find? (fun d => d.name == s) with
    | none => simp
    | some sd =>
      have hsd : sd ∈ ss := List.mem_of_find?_eq_some hf
      simp only [List.flatMap_eq_nil_iff, List.all_eq_true, List.mem_flatMap]
      have hstep : ∀ fv ∈ sd.fields,
          (copyAtF ss n (.fld dst fv.1) (.fld src fv.1) fv.2).flatMap Wf.Stmt.assigns = [] ∧
          (copyAtF ss n (.fld dst fv.1) (.fld src fv.1) fv.2).all stmtLoopVarOk = true ∧
          (copyAtF ss n (.fld dst fv.1) (.fld src fv.1) fv.2).all stmtIdxOk = true ∧
          (copyAtF ss n (.fld dst fv.1) (.fld src fv.1) fv.2).all stmtNoFreeNoCall = true := fun fv hfv =>
        copyAtF_props hss n (.fld dst fv.1) (.fld src fv.1) fv.2 (fun _ h => by cases h)
          (by simpa [lvalIdxOk] using hd) (by simpa [lvalIdxOk] using hs) (hss sd hsd fv hfv)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro st hst
        rcases hst with ⟨⟨f, tf⟩, hfv, hst'⟩
        exact (List.flatMap_eq_nil_iff.mp (hstep (f, tf) hfv).1) st hst'
      · intro st ⟨⟨f, tf⟩, hfv, hst'⟩; exact List.all_eq_true.mp (hstep (f, tf) hfv).2.1 st hst'
      · intro st ⟨⟨f, tf⟩, hfv, hst'⟩; exact List.all_eq_true.mp (hstep (f, tf) hfv).2.2.1 st hst'
      · intro st ⟨⟨f, tf⟩, hfv, hst'⟩; exact List.all_eq_true.mp (hstep (f, tf) hfv).2.2.2 st hst'
  | n + 1, dst, src, .arr t k, _, hd, hs, hsz => by
    simp only [Wf.Ty.sizesOk, Bool.and_eq_true, decide_eq_true_eq] at hsz
    have hlt : k < 2 ^ 32 := hsz.1.2
    unfold copyAtF
    simp only [List.flatMap_eq_nil_iff, List.all_eq_true, List.mem_flatMap]
    have hstep : ∀ i ∈ List.range k,
        (copyAtF ss n (.idx dst (.lit i)) (.idx src (.lit i)) t).flatMap Wf.Stmt.assigns = [] ∧
        (copyAtF ss n (.idx dst (.lit i)) (.idx src (.lit i)) t).all stmtLoopVarOk = true ∧
        (copyAtF ss n (.idx dst (.lit i)) (.idx src (.lit i)) t).all stmtIdxOk = true ∧
        (copyAtF ss n (.idx dst (.lit i)) (.idx src (.lit i)) t).all stmtNoFreeNoCall = true := fun i hi => by
      have hik : i < 2 ^ 32 := Nat.lt_trans (List.mem_range.mp hi) hlt
      exact copyAtF_props hss n (.idx dst (.lit i)) (.idx src (.lit i)) t (fun _ h => by cases h)
        (by simp [lvalIdxOk, hd, hik]) (by simp [lvalIdxOk, hs, hik]) hsz.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro st hst
      rcases hst with ⟨i, hi, hst'⟩
      exact (List.flatMap_eq_nil_iff.mp (hstep i hi).1) st hst'
    · intro st ⟨i, hi, hst'⟩; exact List.all_eq_true.mp (hstep i hi).2.1 st hst'
    · intro st ⟨i, hi, hst'⟩; exact List.all_eq_true.mp (hstep i hi).2.2.1 st hst'
    · intro st ⟨i, hi, hst'⟩; exact List.all_eq_true.mp (hstep i hi).2.2.2 st hst'

theorem zeroAt_props {ss : List StructDef} (hss : StructsSizesOk ss) {l : LVal} {e : Ident}
    (hnv : ∀ x, l ≠ .var x) (hli : lvalIdxOk l = true) :
    (zeroAt ss l (.strct e)).flatMap Wf.Stmt.assigns = [] ∧
    (zeroAt ss l (.strct e)).all stmtLoopVarOk = true ∧
    (zeroAt ss l (.strct e)).all stmtIdxOk = true ∧
    (zeroAt ss l (.strct e)).all stmtNoFreeNoCall = true :=
  zeroAtF_props hss _ l (.strct e) hnv hli rfl

theorem copyAt_props {ss : List StructDef} (hss : StructsSizesOk ss) {dst src : LVal} {e : Ident}
    (hnv : ∀ x, dst ≠ .var x) (hd : lvalIdxOk dst = true) (hs : lvalIdxOk src = true) :
    (copyAt ss dst src (.strct e)).flatMap Wf.Stmt.assigns = [] ∧
    (copyAt ss dst src (.strct e)).all stmtLoopVarOk = true ∧
    (copyAt ss dst src (.strct e)).all stmtIdxOk = true ∧
    (copyAt ss dst src (.strct e)).all stmtNoFreeNoCall = true :=
  copyAtF_props hss _ dst src (.strct e) hnv hd hs rfl

/-! ## 2. `freeSpanSafe` Partition Framework -/

/-- A statement `s` safely avoids freeing any `u8[k]`-containing layout under `u8tbl`
and never calls any function satisfying `Bad`. -/
def StmtSafeFree (u8tbl : List (Ident × Bool)) (Bad : Ident → Prop) : Stmt → Prop
  | .free _ t     => tyHasU8ArrTbl u8tbl t = false
  | .call _ f _   => ¬ Bad f
  | .seq a b      => StmtSafeFree u8tbl Bad a ∧ StmtSafeFree u8tbl Bad b
  | .cond _ a b   => StmtSafeFree u8tbl Bad a ∧ StmtSafeFree u8tbl Bad b
  | .forN _ _ b   => StmtSafeFree u8tbl Bad b
  | .forW _ _ _ b => StmtSafeFree u8tbl Bad b
  | _             => True

theorem stmtSafeFree_of_noFreeNoCall {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop}
    {s : Stmt} (h : stmtNoFreeNoCall s = true) : StmtSafeFree u8tbl Bad s := by
  induction s with
  | skip | assign _ _ | ret _ | trap _ | host _ _ _ | alloc _ _ _ => trivial
  | free _ _ => simp [stmtNoFreeNoCall] at h
  | call _ _ _ => simp [stmtNoFreeNoCall] at h
  | seq a b iha ihb =>
    simp only [stmtNoFreeNoCall, Bool.and_eq_true] at h
    exact ⟨iha h.1, ihb h.2⟩
  | cond _ a b iha ihb =>
    simp only [stmtNoFreeNoCall, Bool.and_eq_true] at h
    exact ⟨iha h.1, ihb h.2⟩
  | forN _ _ b ihb => exact ihb h
  | forW _ _ _ b ihb => exact ihb h

theorem stmtSafeFree_block {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop} :
    ∀ {ss : List Stmt}, (∀ s ∈ ss, StmtSafeFree u8tbl Bad s) → StmtSafeFree u8tbl Bad (Stmt.block ss)
  | [], _ => trivial
  | [s], h => h s (List.mem_cons_self ..)
  | s :: _ :: _, h =>
    ⟨h s (List.mem_cons_self ..), stmtSafeFree_block (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

theorem stmtSafeFree_blk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop} {ss : List Stmt}
    (h : ∀ s ∈ ss, StmtSafeFree u8tbl Bad s) : StmtSafeFree u8tbl Bad (blk ss) :=
  stmtSafeFree_block h

theorem stmtSafeFree_when {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop} {c : Expr} {ss : List Stmt}
    (h : ∀ s ∈ ss, StmtSafeFree u8tbl Bad s) : StmtSafeFree u8tbl Bad (when c ss) :=
  ⟨stmtSafeFree_blk h, trivial⟩

theorem stmtSafeFree_ifte {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop} {c : Expr} {a b : List Stmt}
    (ha : ∀ s ∈ a, StmtSafeFree u8tbl Bad s) (hb : ∀ s ∈ b, StmtSafeFree u8tbl Bad s) :
    StmtSafeFree u8tbl Bad (ifte c a b) :=
  ⟨stmtSafeFree_blk ha, stmtSafeFree_blk hb⟩

theorem stmtSafeFree_loopW {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop}
    {x : Ident} {bd : Index} {g : Expr} {ss : List Stmt}
    (h : ∀ s ∈ ss, StmtSafeFree u8tbl Bad s) : StmtSafeFree u8tbl Bad (loopW x bd g ss) :=
  stmtSafeFree_blk h

theorem stmtMayFreeU8_false_of_safe {u8tbl ftbl : List (Ident × Bool)} {Bad : Ident → Prop}
    {ctx : Wf.Ctx} {ret : Option ValTy}
    (hftbl : ∀ f, (ctx.funs.find? (·.name == f)).isSome = true → ¬ Bad f →
      ((ftbl.find? (·.1 == f)).map Prod.snd).getD true = false)
    {s : Stmt} (hwf : Wf.checkStmt ctx ret s = []) (hs : StmtSafeFree u8tbl Bad s) :
    stmtMayFreeU8 u8tbl ftbl s = false := by
  induction s with
  | skip | assign _ _ | ret _ | trap _ | host _ _ _ | alloc _ _ _ => rfl
  | free _ t => exact hs
  | call dst f args =>
    simp only [Wf.checkStmt, Wf.Ctx.fun?] at hwf
    cases hfd : ctx.funs.find? (fun fd => fd.name == f) with
    | none => rw [hfd] at hwf; cases hwf
    | some fd => exact hftbl f (by simp [hfd]) hs
  | seq a b iha ihb =>
    simp only [Wf.checkStmt, List.append_eq_nil_iff] at hwf
    simp [stmtMayFreeU8, iha hwf.1 hs.1, ihb hwf.2 hs.2]
  | cond _ a b iha ihb =>
    simp only [Wf.checkStmt, List.append_eq_nil_iff] at hwf
    simp [stmtMayFreeU8, iha hwf.1.2 hs.1, ihb hwf.2 hs.2]
  | forN _ _ b ihb =>
    simp only [Wf.checkStmt, List.append_eq_nil_iff] at hwf
    exact ihb hwf.2 hs
  | forW _ _ _ b ihb =>
    simp only [Wf.checkStmt, List.append_eq_nil_iff] at hwf
    exact ihb hwf.2 hs

/-- Helper: `find?` in an appended list `xs ++ ys` returns `xs.find?` when `xs` matches. -/
theorem find?_append_left {α : Type} {p : α → Bool} {xs ys : List α} {a : α}
    (h : xs.find? p = some a) : (xs ++ ys).find? p = some a := by
  induction xs with
  | nil => cases h
  | cons x rest ih =>
    simp only [List.cons_append, List.find?] at h ⊢
    cases hx : p x
    · rw [hx] at h; exact ih h
    · rw [hx] at h; exact h

/-- Helper: `find?` in `xs ++ [(k, v)]` when no element of `xs` has key `k`. -/
theorem find?_append_snoc {α : Type} {k : Ident} {v : α} {xs : List (Ident × α)}
    (h : ∀ x ∈ xs, x.1 ≠ k) : (xs ++ [(k, v)]).find? (·.1 == k) = some (k, v) := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.cons_append, List.find?]
    have hne : x.1 ≠ k := h x (List.mem_cons_self ..)
    simp only [beq_false_of_ne hne]
    exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- `buildU8ArrTbl` computes the exact entry `(sd.name, false)` for any struct in `ss`
whose fields all have `tyHasU8ArrTbl _ fv.2 = false` (such as `Ohash.slotDef`). -/
theorem buildU8ArrTbl_false_of_no_u8 {ss : List StructDef}
    (hpw : (ss.map StructDef.name).Pairwise (· ≠ ·))
    {sd : StructDef} (hmem : sd ∈ ss)
    (hfields : ∀ tbl, sd.fields.any (fun fv => tyHasU8ArrTbl tbl fv.2) = false) :
    ((buildU8ArrTbl ss).find? (·.1 == sd.name)).map Prod.snd = some false := by
  unfold buildU8ArrTbl
  suffices ∀ (acc : List (Ident × Bool)) (rest : List StructDef),
      (∀ x ∈ acc, x.1 ≠ sd.name) →
      (rest.map StructDef.name).Pairwise (· ≠ ·) →
      sd ∈ rest →
      ((rest.foldl (fun tbl s => tbl ++ [(s.name, s.fields.any (fun fv => tyHasU8ArrTbl tbl fv.2))]) acc).find?
        (·.1 == sd.name)).map Prod.snd = some false by
    exact this [] ss (fun _ h => by cases h) hpw hmem
  intro acc rest
  induction rest generalizing acc with
  | nil => intro _ _ h; cases h
  | cons s rs ih =>
    intro hacc hpw' hmem'
    simp only [List.map_cons, List.pairwise_cons] at hpw'
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem' with rfl | hrs
    · have hval : sd.fields.any (fun fv => tyHasU8ArrTbl acc fv.2) = false := hfields acc
      rw [hval]
      have hfindNow : (acc ++ [(sd.name, false)]).find? (·.1 == sd.name) = some (sd.name, false) :=
        find?_append_snoc hacc
      suffices ∀ (xs : List StructDef) (t : List (Ident × Bool)),
          t.find? (·.1 == sd.name) = some (sd.name, false) →
          (xs.foldl (fun tbl s' => tbl ++ [(s'.name, s'.fields.any (fun fv => tyHasU8ArrTbl tbl fv.2))]) t).find?
            (·.1 == sd.name) = some (sd.name, false) by
        rw [this rs (acc ++ [(sd.name, false)]) hfindNow]; rfl
      intro xs
      induction xs with
      | nil => intro t ht; exact ht
      | cons x xs ihx =>
        intro t ht
        simp only [List.foldl_cons]
        exact ihx _ (find?_append_left ht)
    · have hne : s.name ≠ sd.name := hpw'.1 sd.name (List.mem_map_of_mem hrs)
      refine ih (acc ++ [(s.name, s.fields.any (fun fv => tyHasU8ArrTbl acc fv.2))]) ?_ hpw'.2 hrs
      intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hacc x hx
      · exact hne

/-- **Master `freeSpanSafe` reduction theorem**: if `p.wf = true` and `Bad : Ident → Prop`
separates potentially `u8`-array-freeing functions (which hold no `ValTy.span`) from safe
functions (which satisfy `StmtSafeFree`), then `freeSpanSafe p = true`! -/
theorem freeSpanSafe_of_partition {p : Program} (hwf : p.wf = true)
    (Bad : Ident → Prop)
    (hbadNoSpan : ∀ fd ∈ p.funs, Bad fd.name → funHasSpan fd = false)
    (hgoodSafe : ∀ fd ∈ p.funs, ¬ Bad fd.name → StmtSafeFree (buildU8ArrTbl p.structs) Bad fd.body) :
    freeSpanSafe p = true := by
  have ⟨_, _, hpw, hcf⟩ := wf_unpack hwf
  let u8tbl := buildU8ArrTbl p.structs
  let step := fun (ftbl : List (Ident × Bool)) (fd : FunDef) =>
    ftbl ++ [(fd.name, stmtMayFreeU8 u8tbl ftbl fd.body)]
  have hinv : ∀ k ≤ p.funs.length,
      let ftbl := (p.funs.take k).foldl step []
      ftbl.map Prod.fst = (p.funs.take k).map FunDef.name ∧
      ∀ fd ∈ p.funs.take k, ¬ Bad fd.name →
        ((ftbl.find? (·.1 == fd.name)).map Prod.snd).getD true = false := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hkle
      have hklt : k < p.funs.length := Nat.lt_of_succ_le hkle
      obtain ⟨hkeys, hsafe⟩ := ih (Nat.le_of_lt hklt)
      let fd := p.funs[k]
      have htake : p.funs.take (k + 1) = p.funs.take k ++ [fd] :=
        List.take_succ_eq_append_getElem hklt
      let ftbl := (p.funs.take k).foldl step []
      have hfold : (p.funs.take (k + 1)).foldl step [] = ftbl ++ [(fd.name, stmtMayFreeU8 u8tbl ftbl fd.body)] := by
        rw [htake, List.foldl_append]; rfl
      rw [hfold]
      refine ⟨by rw [htake]; simp only [List.map_append, List.map_cons, List.map_nil]; rw [hkeys], ?_⟩
      intro g hg hnb
      rw [htake] at hg
      simp only [List.mem_append, List.mem_singleton] at hg
      rcases hg with hgPrev | rfl
      · have hprev := hsafe g hgPrev hnb
        cases hfnd : ftbl.find? (·.1 == g.name) with
        | none => rw [hfnd] at hprev; cases hprev
        | some kv =>
          rw [find?_append_left hfnd]
          rw [hfnd] at hprev; exact hprev
      · have hget : p.funs[k]? = some fd := List.getElem?_eq_getElem hklt
        have hcfFd := hcf k fd hget
        unfold Wf.checkFun at hcfFd
        simp only [List.append_eq_nil_iff] at hcfFd
        have hwfBody := hcfFd.1.2
        have hfdMem : fd ∈ p.funs := List.getElem_mem hklt
        have hsafeFd := hgoodSafe fd hfdMem hnb
        have hmayFalse : stmtMayFreeU8 u8tbl ftbl fd.body = false := by
          refine stmtMayFreeU8_false_of_safe ?_ hwfBody hsafeFd
          intro f hfSome hfNb
          obtain ⟨g', hg'Eq⟩ := Option.isSome_iff_exists.mp hfSome
          have hmemTake : g' ∈ p.funs.take k := List.mem_of_find?_eq_some hg'Eq
          have hbeq : (g'.name == f) = true := List.find?_some (p := fun x : FunDef => x.name == f) hg'Eq
          have hnameEq : g'.name = f := eq_of_beq hbeq
          subst hnameEq
          exact hsafe g' hmemTake hfNb
        have hfresh : ∀ x ∈ ftbl, x.1 ≠ fd.name := by
          intro x hx hxeq
          have hxKey : x.1 ∈ ftbl.map Prod.fst := List.mem_map_of_mem hx
          rw [hkeys] at hxKey
          obtain ⟨g', hg'Mem, hg'Name⟩ := List.mem_map.mp hxKey
          obtain ⟨j, hj, hjEq⟩ := List.getElem_of_mem hg'Mem
          have hjlt : j < k := by rw [List.length_take] at hj; omega
          have hjk : j < p.funs.length := Nat.lt_trans hjlt hklt
          have hgj : p.funs[j] = g' := List.getElem_take.symm.trans hjEq
          have hne : (p.funs.map FunDef.name)[j]'(by rw [List.length_map]; exact hjk) ≠
              (p.funs.map FunDef.name)[k]'(by rw [List.length_map]; exact hklt) :=
            List.pairwise_iff_getElem.mp hpw j k (by rw [List.length_map]; exact hjk) (by rw [List.length_map]; exact hklt) hjlt
          simp only [List.getElem_map] at hne
          rw [hgj, hg'Name, hxeq] at hne
          exact hne rfl
        rw [hmayFalse, find?_append_snoc hfresh]
        rfl
  obtain ⟨_, hfinal⟩ := hinv p.funs.length (Nat.le_refl _)
  rw [List.take_length] at hfinal
  unfold freeSpanSafe buildFreeU8Tbl
  rw [List.all_eq_true]
  intro fd hfd
  by_cases hb : Bad fd.name
  · simp [hbadNoSpan fd hfd hb]
  · have hf : (((p.funs.foldl (fun ftbl fd => ftbl ++ [(fd.name, stmtMayFreeU8 (buildU8ArrTbl p.structs) ftbl fd.body)]) []).find? (·.1 == fd.name)).map Prod.snd).getD true = false :=
      hfinal fd hfd hb
    simp [hf]

/-! ## 3. Reversed-Tail Suffix Disjointness Helpers -/

/-- Reversed `"_<Op>"` suffixes of the 13 operation names in `genSchema` that may
directly or transitively free a `u8[k]`-containing layout (`Tary` growing ops and
`Delptr.Delete`). Because each suffix starts with `'_'`, it is provably disjoint
from every other `c.fn op` / `s!"{a}_{op}"` regardless of prefix. -/
def badTails : List (List Char) :=
  [ ['e','v','r','e','s','e','R','s','b','A','_']
  , ['e','v','r','e','s','e','R','_']
  , ['e','b','y','a','M','e','v','r','e','s','e','R','s','b','A','_']
  , ['c','o','l','l','A','_']
  , ['N','c','o','l','l','A','_']
  , ['l','a','V','N','c','o','l','l','A','_']
  , ['t','A','N','c','o','l','l','A','_']
  , ['t','A','c','o','l','l','A','_']
  , ['y','r','a','t','e','S','_']
  , ['y','r','a','d','d','A','_']
  , ['y','r','a','s','n','I','_']
  , ['2','y','r','a','t','e','S','_']
  , ['e','t','e','l','e','D','_']
  , ['e','s','a','e','l','e','R','_'] ]

def hasBadTail (s : String) : Bool :=
  badTails.any (fun t => t.isPrefixOf s.toList.reverse)

theorem isPrefixOf_append_of_le {α : Type} [BEq α] :
    ∀ {t xs ys : List α}, t.length ≤ xs.length →
      t.isPrefixOf (xs ++ ys) = t.isPrefixOf xs
  | [], _, _, _ => rfl
  | _ :: _, [], _, h => by simp at h
  | a :: ts, x :: xs, ys, h => by
    simp only [List.cons_append, List.isPrefixOf]
    cases hax : (a == x)
    · rfl
    · simp only [Bool.true_and]
      exact isPrefixOf_append_of_le (by simp at h; omega)

/-- Fast recursive disagreement test on two character lists (terminates at the first
differing character, usually depth 1). -/
def listsDisagree : List Char → List Char → Bool
  | a :: as, b :: bs => if a != b then true else listsDisagree as bs
  | _, _ => false

theorem isPrefixOf_append_false_of_disagree :
    ∀ {t xs ys : List Char}, listsDisagree t xs = true → t.isPrefixOf (xs ++ ys) = false
  | [], _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | a :: ts, x :: xs, ys, h => by
    simp only [listsDisagree] at h
    simp only [List.cons_append, List.isPrefixOf]
    cases hax : (a == x)
    · rfl
    · simp only [bne, hax, Bool.not_true, Bool.false_eq_true, ite_false] at h
      simp only [Bool.true_and]
      exact isPrefixOf_append_false_of_disagree h

theorem hasBadTail_append_true {a suf : String}
    (hbad : badTails.any (fun t => decide (t.length ≤ suf.toList.length) && t.isPrefixOf suf.toList.reverse) = true := by decide) :
    hasBadTail (a ++ suf) = true := by
  unfold hasBadTail
  rw [String.toList_append, List.reverse_append]
  rw [List.any_eq_true] at hbad ⊢
  rcases hbad with ⟨t, ht, hboth⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hboth
  have htl : t.length ≤ suf.toList.reverse.length := by simpa using hboth.1
  exact ⟨t, ht, by rw [isPrefixOf_append_of_le htl]; exact hboth.2⟩

theorem hasBadTail_append_false {a suf : String}
    (hdis : badTails.all (fun t => listsDisagree t suf.toList.reverse) = true := by decide) :
    hasBadTail (a ++ suf) = false := by
  unfold hasBadTail
  rw [String.toList_append, List.reverse_append]
  rw [Bool.eq_false_iff]; intro h
  rw [List.any_eq_true] at h
  rcases h with ⟨t, ht, hpre⟩
  have hd : listsDisagree t suf.toList.reverse = true := List.all_eq_true.mp hdis t ht
  have hf := isPrefixOf_append_false_of_disagree (ys := a.toList.reverse) hd
  rw [hf] at hpre; cases hpre

theorem hasBadTail_fn_true (c : FieldCtx) (op : String)
    (hbad : badTails.any (fun t => decide (t.length ≤ ("_" ++ op).toList.length) && t.isPrefixOf ("_" ++ op).toList.reverse) = true := by decide) :
    hasBadTail (c.fn op) = true := by
  unfold FieldCtx.fn
  change hasBadTail (c.owner ++ "_" ++ c.fld ++ "_" ++ op) = true
  rw [String.append_assoc]; exact hasBadTail_append_true hbad

theorem hasBadTail_fn_false (c : FieldCtx) (op : String)
    (hdis : badTails.all (fun t => listsDisagree t ("_" ++ op).toList.reverse) = true := by decide) :
    hasBadTail (c.fn op) = false := by
  unfold FieldCtx.fn
  change hasBadTail (c.owner ++ "_" ++ c.fld ++ "_" ++ op) = false
  rw [String.append_assoc]; exact hasBadTail_append_false hdis

theorem hasBadTail_tag_false (a op : String)
    (hdis : badTails.all (fun t => listsDisagree t ("_" ++ op).toList.reverse) = true := by decide) :
    hasBadTail s!"{a}_{op}" = false := by
  change hasBadTail (a ++ "_" ++ op) = false
  rw [String.append_assoc]; exact hasBadTail_append_false hdis

/-! ### Tagged-list `Bad` partition helpers -/

def BadOf (tagged : List (FunDef × Bool)) (nm : Ident) : Prop :=
  ∃ fd, (fd, true) ∈ tagged ∧ fd.name = nm

theorem pairwise_mem_eq {α : Type} {f : α → Ident} :
    ∀ {xs : List α}, (xs.map f).Pairwise (· ≠ ·) →
      ∀ {a b : α}, a ∈ xs → b ∈ xs → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by cases ha
  | x :: rest, hpw, a, b, ha, hb, heq => by
    simp only [List.map_cons, List.pairwise_cons] at hpw
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd heq (hpw.1 (f b) (List.mem_map_of_mem hb'))
    · exact absurd heq.symm (hpw.1 (f a) (List.mem_map_of_mem ha'))
    · exact pairwise_mem_eq hpw.2 ha' hb' heq

theorem not_badOf_of_tagged_false {tagged : List (FunDef × Bool)}
    (hpw : (tagged.map (fun x => x.1.name)).Pairwise (· ≠ ·))
    {fd : FunDef} (hf : (fd, false) ∈ tagged) :
    ¬ BadOf tagged fd.name := by
  rintro ⟨g, hg, heq⟩
  have hEq : (g, true) = (fd, false) :=
    pairwise_mem_eq (f := fun x : FunDef × Bool => x.1.name) hpw hg hf heq
  cases hEq

theorem not_badOf_of_tail_false {tagged : List (FunDef × Bool)}
    (htail : ∀ fd, (fd, true) ∈ tagged → hasBadTail fd.name = true)
    {nm : Ident} (hfalse : hasBadTail nm = false) :
    ¬ BadOf tagged nm := by
  rintro ⟨g, hg, rfl⟩
  have ht := htail g hg
  rw [hfalse] at ht; cases ht

theorem badOf_no_span {tagged : List (FunDef × Bool)} {p : Program}
    (hmap : tagged.map Prod.fst = p.funs)
    (hpw : (p.funs.map FunDef.name).Pairwise (· ≠ ·))
    (hnoSpan : ∀ fd, (fd, true) ∈ tagged → funHasSpan fd = false) :
    ∀ fd ∈ p.funs, BadOf tagged fd.name → funHasSpan fd = false := by
  intro fd hfd ⟨g, hg, heq⟩
  have hgMem : g ∈ p.funs := by rw [← hmap]; exact List.mem_map.mpr ⟨(g, true), hg, rfl⟩
  have hEq : g = fd := pairwise_mem_eq hpw hgMem hfd heq
  subst hEq; exact hnoSpan g hg

theorem not_badOf_mem_of_tagged {tagged : List (FunDef × Bool)} {p : Program}
    (hmap : tagged.map Prod.fst = p.funs)
    (hgood : ∀ fd, (fd, false) ∈ tagged → StmtSafeFree (buildU8ArrTbl p.structs) (BadOf tagged) fd.body) :
    ∀ fd ∈ p.funs, ¬ BadOf tagged fd.name → StmtSafeFree (buildU8ArrTbl p.structs) (BadOf tagged) fd.body := by
  intro fd hfd hnb
  rw [← hmap] at hfd
  obtain ⟨⟨g, b⟩, hgb, rfl⟩ := List.mem_map.mp hfd
  cases b with
  | false => exact hgood g hgb
  | true => exact absurd ⟨g, hgb, rfl⟩ hnb

/-! ## 4. Per-Emitter C17 Safety Lemmas -/

/-- A tagged block of functions emitted by one generator: every function satisfies
`funLoopIdxOk`, every `true`-tagged function holds no `ValTy.span` and has a bad tail,
and every `false`-tagged function satisfies `StmtSafeFree`. -/
def BlockOk (u8tbl : List (Ident × Bool)) (Bad : Ident → Prop) (xs : List (FunDef × Bool)) : Prop :=
  ∀ fd b, (fd, b) ∈ xs →
    funLoopIdxOk fd = true ∧
    (b = true → funHasSpan fd = false ∧ hasBadTail fd.name = true) ∧
    (b = false → StmtSafeFree u8tbl Bad fd.body)

theorem blockOk_nil {u8tbl Bad} : BlockOk u8tbl Bad [] := fun _ _ h => by cases h

theorem blockOk_append {u8tbl Bad xs ys}
    (hx : BlockOk u8tbl Bad xs) (hy : BlockOk u8tbl Bad ys) : BlockOk u8tbl Bad (xs ++ ys) := by
  intro fd b h
  rcases List.mem_append.mp h with h | h
  · exact hx fd b h
  · exact hy fd b h

theorem blockOk_flatMap {α : Type} {u8tbl Bad} {xs : List α} {f : α → List (FunDef × Bool)}
    (h : ∀ x ∈ xs, BlockOk u8tbl Bad (f x)) : BlockOk u8tbl Bad (xs.flatMap f) := by
  intro fd b hmem
  rcases List.mem_flatMap.mp hmem with ⟨x, hx, hfd⟩
  exact h x hx fd b hfd

/-- Helper: tag a whole list of safe functions with `false`. -/
def tagSafe (fs : List FunDef) : List (FunDef × Bool) := fs.map (·, false)

@[simp] theorem map_fst_tagSafe (fs : List FunDef) : (tagSafe fs).map Prod.fst = fs := by
  induction fs with
  | nil => rfl
  | cons x xs ih => simp [tagSafe] at ih ⊢; exact ih

theorem mem_tagSafe_iff {fs : List FunDef} {fd : FunDef} {b : Bool} :
    (fd, b) ∈ tagSafe fs ↔ fd ∈ fs ∧ b = false := by
  simp only [tagSafe, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨g, hg, rfl, rfl⟩; exact ⟨hg, rfl⟩
  · rintro ⟨hg, rfl⟩; exact ⟨fd, hg, rfl, rfl⟩

/-- Helper: `tyHasU8ArrTbl u8tbl (.arr (.ptr _) _)` is unconditionally `false`. -/
@[simp] theorem tyHasU8ArrTbl_arr_ptr (u8tbl : List (Ident × Bool)) (t : Ty) (n : Nat) :
    tyHasU8ArrTbl u8tbl (.arr (.ptr t) n) = false := rfl

/-- Helper: `LocalDef.zeroed` always has `exprIdxOk = true`. -/
@[simp] theorem exprIdxOk_zeroed (x : Ident) (t : ScalarTy) :
    exprIdxOk (LocalDef.zeroed x t).init = true := by cases t <;> rfl

/-- Helper: common local helpers from `Amcc.Gen.Basic` have `exprIdxOk = true`. -/
@[simp] theorem exprIdxOk_u32L (x : Ident) : exprIdxOk (u32L x).init = true := rfl
@[simp] theorem exprIdxOk_u64L (x : Ident) : exprIdxOk (u64L x).init = true := rfl
@[simp] theorem exprIdxOk_boolL (x : Ident) : exprIdxOk (boolL x).init = true := rfl
@[simp] theorem exprIdxOk_ptrL (x e : Ident) : exprIdxOk (ptrL x e).init = true := rfl

@[simp] theorem all_parentL_exprIdxOk (c : FieldCtx) :
    c.parentL.all (fun l => exprIdxOk l.init) = true := by
  unfold FieldCtx.parentL
  cases c.glob <;> rfl

@[simp] theorem name_fnP (c : FieldCtx) (op : String) (ps : List (Ident × ValTy))
    (r : Option ValTy) (ls : List LocalDef) (body : List Stmt) :
    (c.fnP op ps r ls body).name = c.fn op := by
  unfold FieldCtx.fnP; split <;> rfl

@[simp] theorem name_fnR (c : FieldCtx) (op : String) (ps : List (Ident × ValTy))
    (r : Option ValTy) (ls : List LocalDef) (body : List Stmt) :
    (c.fnR op ps r ls body).name = c.fn op := rfl

/-- Helper: `c.fnP` satisfies `funLoopIdxOk` iff `ls.all (exprIdxOk ∘ init)` and `body` satisfies `stmtLoopVarOk` and `stmtIdxOk`. -/
@[simp] theorem funLoopIdxOk_fnP (c : FieldCtx) (op : String) (ps : List (Ident × ValTy))
    (r : Option ValTy) (ls : List LocalDef) (body : List Stmt) :
    funLoopIdxOk (c.fnP op ps r ls body) =
      (ls.all (fun l => exprIdxOk l.init) && body.all stmtLoopVarOk && body.all stmtIdxOk) := by
  unfold funLoopIdxOk FieldCtx.fnP
  split <;> simp [all_parentL_exprIdxOk]

@[simp] theorem funLoopIdxOk_fnR (c : FieldCtx) (op : String) (ps : List (Ident × ValTy))
    (r : Option ValTy) (ls : List LocalDef) (body : List Stmt) :
    funLoopIdxOk (c.fnR op ps r ls body) =
      (ls.all (fun l => exprIdxOk l.init) && body.all stmtLoopVarOk && body.all stmtIdxOk) := by
  simp [funLoopIdxOk, FieldCtx.fnR]

@[simp] theorem funLoopIdxOk_mk (name : Ident) (ps : List (Ident × ValTy))
    (r : Option ValTy) (ls : List LocalDef) (body : Stmt) :
    funLoopIdxOk { name := name, params := ps, ret := r, locals := ls, body := body } =
      (ls.all (fun l => exprIdxOk l.init) && stmtLoopVarOk body && stmtIdxOk body) := rfl

/-! ### Local simplification set for emitter safety proofs -/

section Emitters

attribute [local simp]
  stmtLoopVarOk stmtIdxOk exprIdxOk lvalIdxOk Wf.Stmt.assigns
  FieldCtx.enul set ret retv rv rf lv fx nul bl u32l u64l add sub eq ne lt le land lor lnot
  isNull notNull call callTo loopW Stmt.when maxIt
  all_args_exprIdxOk all_args_exprIdxOk_append

/-- Helper: `StmtSafeFree` for a `forN`/`forW` over `blk` or single statement. -/
theorem stmtSafeFree_forN {u8tbl Bad x bd b} (h : StmtSafeFree u8tbl Bad b) :
    StmtSafeFree u8tbl Bad (.forN x bd b) := h

theorem stmtSafeFree_forW {u8tbl Bad x bd g b} (h : StmtSafeFree u8tbl Bad b) :
    StmtSafeFree u8tbl Bad (.forW x bd g b) := h

/-! ### 4A. Field Emitters (`emitField`) -/

/-- Tag `Tary.emit`'s 13 growing/freeing functions as `true` and its 11 non-growing functions as `false`. -/
def isTaryGrowing (c : FieldCtx) (fd : FunDef) : Bool :=
  fd.name == c.fn "AbsReserve" || fd.name == c.fn "Reserve" || fd.name == c.fn "AbsReserveMaybe" ||
  fd.name == c.fn "Alloc" || fd.name == c.fn "Release" ||
  fd.name == c.fn "AllocN" || fd.name == c.fn "AllocNVal" || fd.name == c.fn "AllocNAt" ||
  fd.name == c.fn "AllocAt" || fd.name == c.fn "Setary" || fd.name == c.fn "Addary" ||
  fd.name == c.fn "Insary" || fd.name == c.fn "Setary2"

theorem isTaryGrowing_false_of_tail {c : FieldCtx} {fd : FunDef}
    (h : hasBadTail fd.name = false) : isTaryGrowing c fd = false := by
  by_cases hg : isTaryGrowing c fd = true
  · exfalso
    simp only [isTaryGrowing, Bool.or_eq_true, beq_iff_eq] at hg
    rcases hg with ((((((((((((he|he)|he)|he)|he)|he)|he)|he)|he)|he)|he)|he)|he)
    · have ht := hasBadTail_fn_true c "AbsReserve"; rw [← he, h] at ht; cases ht
    · have ht := hasBadTail_fn_true c "Reserve"; rw [← he, h] at ht; cases ht
    · have ht := hasBadTail_fn_true c "AbsReserveMaybe"; rw [← he, h] at ht; cases ht
    · have ht := hasBadTail_fn_true c "Alloc"; rw [← he, h] at ht; cases ht
    · have ht := hasBadTail_fn_true c "Release"; rw [← he, h] at ht; cases ht
    · have ht := hasBadTail_fn_true c "AllocN"; rw [← he, h] at ht; cases ht
    · have ht := hasBadTail_fn_true c "AllocNVal"; rw [← he, h] at ht; cases ht
    · have ht := hasBadTail_fn_true c "AllocNAt"; rw [← he, h] at ht; cases ht
    · have ht := hasBadTail_fn_true c "AllocAt"; rw [← he, h] at ht; cases ht
    · have ht := hasBadTail_fn_true c "Setary"; rw [← he, h] at ht; cases ht
    · have ht := hasBadTail_fn_true c "Addary"; rw [← he, h] at ht; cases ht
    · have ht := hasBadTail_fn_true c "Insary"; rw [← he, h] at ht; cases ht
    · have ht := hasBadTail_fn_true c "Setary2"; rw [← he, h] at ht; cases ht
  · exact Bool.eq_false_iff.mpr hg

def tagTary (c : FieldCtx) (structs : List StructDef) : List (FunDef × Bool) :=
  (Tary.emit c structs).funs.map fun fd => (fd, isTaryGrowing c fd)

theorem map_fst_tagTary (c : FieldCtx) (structs : List StructDef) :
    (tagTary c structs).map Prod.fst = (Tary.emit c structs).funs := by
  simp [tagTary, Function.comp_def]

def tagDelptr (q : Delptr.Dp) : List (FunDef × Bool) :=
  [(Delptr.accessDef q, false), (Delptr.deleteDef q, true)]

theorem map_fst_tagDelptr (q : Delptr.Dp) :
    (tagDelptr q).map Prod.fst = (Delptr.emit q).funs := rfl

/-- Helper: `c.fnP` has `funHasSpan = false` when params and locals have no `.span`. -/
theorem funHasSpan_fnP_false {c : FieldCtx} {op : String} {ps : List (Ident × ValTy)}
    {r : Option ValTy} {ls : List LocalDef} {body : List Stmt}
    (hp : ps.all (fun p => p.2 != .span) = true)
    (hl : ls.all (fun l => l.ty != .span) = true) :
    funHasSpan (c.fnP op ps r ls body) = false := by
  unfold funHasSpan FieldCtx.fnP FieldCtx.params FieldCtx.parentL
  cases c.glob
  · simp only [Bool.or_eq_false_iff, List.any_eq_false, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, beq_iff_eq, Prod.forall]
    refine ⟨fun a b h => ?_, fun l hl' => ?_⟩
    · rcases h with h | h
      · cases h; simp [ptrT]
      · simpa using List.all_eq_true.mp hp (a, b) h
    · split at hl'
      · cases hl' with
        | inl h => cases h
        | inr h => simpa using List.all_eq_true.mp hl l h
      · cases hl' with
        | inl h => cases h
        | inr h => simpa using List.all_eq_true.mp hl l h
  · simp only [Bool.or_eq_false_iff, List.any_eq_false, Prod.forall, beq_iff_eq]
    refine ⟨fun a b h => by simpa using List.all_eq_true.mp hp (a, b) h, fun l hl' => ?_⟩
    simp only [List.mem_append] at hl'
    rcases hl' with hl' | hl'
    · split at hl'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
        subst hl'; simp [ptrT]
      · cases hl'
    · simpa using List.all_eq_true.mp hl l hl'

/-- 1. `Llist.emit` -/
theorem llist_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop} (c : FieldCtx)
    (hnb : ∀ nm, hasBadTail nm = false → ¬ Bad nm) :
    BlockOk u8tbl Bad (tagSafe (Llist.emit c).funs) := by
  intro fd b hmem
  rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
  simp only [Llist.emit, List.mem_cons, List.not_mem_nil, or_false] at hfd
  refine ⟨?_, (fun h => by cases h), fun _ => ?_⟩
  · repeat' (rcases hfd with rfl | hfd)
    all_goals
      try subst hfd
      simp [Llist.insertDef, Llist.insertBody, Llist.removeDef, Llist.removeBody, Llist.firstDef, Llist.lastDef,
        Llist.nextDef, Llist.prevDef, Llist.removeFirstDef, Llist.inQDef, Llist.nDef,
        Llist.emptyQDef, Llist.removeAllDef, Llist.qLastDef]
  · repeat' (rcases hfd with rfl | hfd)
    all_goals
      try subst hfd
      simp only [Llist.insertDef, Llist.insertBody, Llist.removeDef, Llist.removeBody, Llist.firstDef, Llist.lastDef,
        Llist.nextDef, Llist.prevDef, Llist.removeFirstDef, Llist.inQDef, Llist.nDef,
        Llist.emptyQDef, Llist.removeAllDef, Llist.qLastDef,
        FieldCtx.fnP, FieldCtx.fnR, blk, when, ifte, call, Stmt.when, Stmt.block,
        StmtSafeFree]
      repeat first | constructor | trivial | exact hnb _ (hasBadTail_fn_false c _)

/-- 1b. `Ufind.emit` -/
theorem ufind_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop} (c : FieldCtx)
    (hnb : ∀ nm, hasBadTail nm = false → ¬ Bad nm) :
    BlockOk u8tbl Bad (tagSafe (Ufind.emit c).funs) := by
  intro fd b hmem
  rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
  simp only [Ufind.emit, List.mem_cons, List.not_mem_nil, or_false] at hfd
  refine ⟨?_, (fun h => by cases h), fun _ => ?_⟩
  · repeat' (rcases hfd with rfl | hfd)
    all_goals
      try subst hfd
      simp [Ufind.insertDef, Ufind.rootDef, Ufind.findDef, Ufind.unionDef,
        Ufind.sameQDef, Ufind.classNDef, Ufind.nDef, Ufind.nclassDef, Ufind.u8l]
  · repeat' (rcases hfd with rfl | hfd)
    all_goals
      try subst hfd
      simp only [Ufind.insertDef, Ufind.rootDef, Ufind.findDef, Ufind.unionDef,
        Ufind.sameQDef, Ufind.classNDef, Ufind.nDef, Ufind.nclassDef,
        FieldCtx.fnP, blk, when, ifte, call, callTo, loopW, Stmt.when, Stmt.block,
        StmtSafeFree]
      repeat first | constructor | trivial | exact hnb _ (hasBadTail_fn_false c _)

/-- Helper: `Rbtree.rot c d` never has a bad suffix. -/
theorem hasBadTail_rbtree_rot (c : FieldCtx) (d : Bool) : hasBadTail (Rbtree.rot c d) = false := by
  cases d <;> exact hasBadTail_fn_false c _

/-- 2. `Rbtree.emit` -/
theorem rbtree_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop} (c : FieldCtx) (key : Ident) (kt : ScalarTy)
    (hnb : ∀ nm, hasBadTail nm = false → ¬ Bad nm) :
    BlockOk u8tbl Bad (tagSafe (Rbtree.emit c key kt).funs) := by
  intro fd b hmem
  rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
  simp only [Rbtree.emit, List.mem_cons, List.not_mem_nil, or_false] at hfd
  refine ⟨?_, (fun h => by cases h), fun _ => ?_⟩
  · repeat' (rcases hfd with rfl | hfd)
    all_goals
      try subst hfd
      simp [Rbtree.rotDef, Rbtree.insFixDef, Rbtree.placeDef, Rbtree.transplantDef,
        Rbtree.minDef, Rbtree.delFixDef, Rbtree.treeRemoveDef, Rbtree.lowerBoundDef,
        Rbtree.insertImplDef, Rbtree.insertDef, Rbtree.removeImplDef, Rbtree.removeDef,
        Rbtree.firstDef, Rbtree.lastDef, Rbtree.nextDef, Rbtree.prevDef,
        Rbtree.inTreeQDef, Rbtree.nDef, Rbtree.emptyQDef, Rbtree.firstGeDef,
        Rbtree.findDef, Rbtree.elemLtDef, Rbtree.removeFirstDef, Rbtree.lastLtDef,
        Rbtree.removeAllDef, Rbtree.fnI, Rbtree.locs, Rbtree.counters, Rbtree.ld,
        Rbtree.isN, Rbtree.notN, Rbtree.pa, Rbtree.setBound, Rbtree.rot,
        Rbtree.insFixHand, Rbtree.redOf, Rbtree.delFixHand]
  · repeat' (rcases hfd with rfl | hfd)
    all_goals
      try subst hfd
      simp only [Rbtree.rotDef, Rbtree.insFixDef, Rbtree.placeDef, Rbtree.transplantDef,
        Rbtree.minDef, Rbtree.delFixDef, Rbtree.treeRemoveDef, Rbtree.lowerBoundDef,
        Rbtree.insertImplDef, Rbtree.insertDef, Rbtree.removeImplDef, Rbtree.removeDef,
        Rbtree.firstDef, Rbtree.lastDef, Rbtree.nextDef, Rbtree.prevDef,
        Rbtree.inTreeQDef, Rbtree.nDef, Rbtree.emptyQDef, Rbtree.firstGeDef,
        Rbtree.findDef, Rbtree.elemLtDef, Rbtree.removeFirstDef, Rbtree.lastLtDef,
        Rbtree.removeAllDef, Rbtree.fnI, Rbtree.ld, Rbtree.isN, Rbtree.notN, Rbtree.pa,
        Rbtree.setBound, Rbtree.rot, Rbtree.insFixHand, Rbtree.redOf, Rbtree.delFixHand,
        FieldCtx.fnP, FieldCtx.fnR, blk, when, ifte, call, callTo, set, ret, retv, Stmt.when, Stmt.block,
        StmtSafeFree, List.append_assoc, List.cons_append, List.nil_append,
        Bool.not_true, Bool.not_false, eq_self, ite_true, Bool.false_eq_true, ite_false,
        and_true, true_and]
      try dsimp only
      repeat first | constructor | trivial | (apply hnb; exact hasBadTail_fn_false c _)

/-- 3. `Bheap.emitAll` -/
theorem bheap_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop}
    (c : FieldCtx) (key : Ident) (kt : ScalarTy) (cond : Expr)
    (hcond : exprIdxOk cond = true)
    (hnb : ∀ nm, hasBadTail nm = false → ¬ Bad nm)
    (hnbRes : ¬ Bad (c.fn "Reserve")) :
    BlockOk u8tbl Bad (tagSafe (Bheap.emitAll c key kt cond).funs) := by
  intro fd b hmem
  rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
  simp only [Bheap.emitAll, Bheap.emit, Bheap.restFuns, List.append_assoc, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hfd
  refine ⟨?_, (fun h => by cases h), fun _ => ?_⟩
  · repeat' (rcases hfd with rfl | hfd)
    all_goals
      try subst hfd
      simp [Bheap.reserveDef, Bheap.absReserveMaybeDef, Bheap.releaseDef, Bheap.upheapDef, Bheap.downheapDef, Bheap.insertDef,
        Bheap.removeDef, Bheap.firstDef, Bheap.removeFirstDef, Bheap.inQDef, Bheap.nDef,
        Bheap.elemLtDef, Bheap.elemLtvalDef, Bheap.emptyQDef, Bheap.removeAllDef,
        Bheap.reheapDef, Bheap.reheapInSS, Bheap.reheapFirstDef, Bheap.setDef,
        Bheap.setIfBetterDef, Bheap.deallocDef, Bheap.arrL, Bheap.at_, Bheap.arrTy,
        hcond]
  · repeat' (rcases hfd with rfl | hfd)
    all_goals
      try subst hfd
      simp only [Bheap.reserveDef, Bheap.absReserveMaybeDef, Bheap.releaseDef, Bheap.upheapDef, Bheap.downheapDef, Bheap.insertDef,
        Bheap.removeDef, Bheap.firstDef, Bheap.removeFirstDef, Bheap.inQDef, Bheap.nDef,
        Bheap.elemLtDef, Bheap.elemLtvalDef, Bheap.emptyQDef, Bheap.removeAllDef,
        Bheap.reheapDef, Bheap.reheapInSS, Bheap.reheapFirstDef, Bheap.setDef,
        Bheap.setIfBetterDef, Bheap.deallocDef, Bheap.arrTy,
        FieldCtx.fnP, FieldCtx.fnR, blk, when, ifte, call, callTo, loopW, Stmt.when, Stmt.block,
        StmtSafeFree, tyHasU8ArrTbl_arr_ptr]
      repeat first | constructor | trivial | exact hnbRes | exact hnb _ (hasBadTail_fn_false c _)

/-- 4. `Thash.emit` and `Thash.emitStr` -/
theorem thash_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop}
    (c : FieldCtx) (key : Ident) (kt : ScalarTy) (u : Bool)
    (hnb : ∀ nm, hasBadTail nm = false → ¬ Bad nm)
    (hnbAbs : ¬ Bad (c.fn "AbsReserve")) (hnbRes : ¬ Bad (c.fn "Reserve")) :
    BlockOk u8tbl Bad (tagSafe (Thash.emit c key kt u).funs) := by
  intro fd b hmem
  rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
  cases u <;> simp only [Thash.emit, ite_true, Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hfd
  all_goals
    refine ⟨?_, (fun h => by cases h), fun _ => ?_⟩
    · repeat' (rcases hfd with rfl | hfd)
      all_goals
        try subst hfd
        simp [Thash.hashDef, Thash.hashMixExpr, Thash.hashExpr, Thash.absReserveDef, Thash.reserveDef,
          Thash.absReserveMaybeDef, Thash.releaseDef, Thash.insertMaybeDef, Thash.insertMaybeNuDef, Thash.insertMaybeG,
          Thash.insertMaybeNuG, Thash.dupLoop, Thash.findDef, Thash.findG, Thash.findXG, Thash.findRemoveG,
          Thash.removeDef, Thash.nDef, Thash.inHashQDef, Thash.emptyQDef, Thash.bucketsL, Thash.slot, Thash.arrTy]
    · repeat' (rcases hfd with rfl | hfd)
      all_goals
        try subst hfd
        simp only [Thash.hashDef, Thash.absReserveDef, Thash.reserveDef, Thash.absReserveMaybeDef, Thash.releaseDef,
          Thash.insertMaybeDef, Thash.insertMaybeNuDef, Thash.insertMaybeG, Thash.insertMaybeNuG,
          Thash.dupLoop, Thash.findDef, Thash.findG, Thash.findXG, Thash.findRemoveG, Thash.removeDef,
          Thash.nDef, Thash.inHashQDef, Thash.emptyQDef, Thash.arrTy,
          FieldCtx.fnP, FieldCtx.fnR, blk, when, ifte, call, callTo, loopW, Stmt.when, Stmt.block,
          StmtSafeFree, tyHasU8ArrTbl_arr_ptr, List.append_assoc, List.cons_append, List.nil_append]
        repeat first | constructor | trivial | exact hnbAbs | exact hnbRes | exact hnb _ (hasBadTail_fn_false c _)

theorem thashStr_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop}
    (c : FieldCtx) (key : Ident) (u : Bool)
    (hnb : ∀ nm, hasBadTail nm = false → ¬ Bad nm)
    (hnbAbs : ¬ Bad (c.fn "AbsReserve")) (hnbRes : ¬ Bad (c.fn "Reserve")) :
    BlockOk u8tbl Bad (tagSafe (Thash.emitStr c key u).funs) := by
  intro fd b hmem
  rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
  cases u <;> simp only [Thash.emitStr, ite_true, Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hfd
  all_goals
    refine ⟨?_, (fun h => by cases h), fun _ => ?_⟩
    · repeat' (rcases hfd with rfl | hfd)
      all_goals
        try subst hfd
        simp [Thash.hashStrDef, Thash.absReserveDef, Thash.reserveDef, Thash.absReserveMaybeDef, Thash.releaseDef,
          Thash.insertMaybeStrDef, Thash.insertMaybeNuStrDef, Thash.insertMaybeG, Thash.insertMaybeNuG,
          Thash.dupStr, Thash.findStrDef, Thash.scanStr, Thash.findG, Thash.findXG, Thash.findRemoveG,
          Thash.removeDef, Thash.nDef, Thash.inHashQDef, Thash.emptyQDef, Thash.bucketsL, Thash.slot,
          Thash.arrTy, Thash.keySpan]
    · repeat' (rcases hfd with rfl | hfd)
      all_goals
        try subst hfd
        simp only [Thash.hashStrDef, Thash.absReserveDef, Thash.reserveDef, Thash.absReserveMaybeDef, Thash.releaseDef,
          Thash.insertMaybeStrDef, Thash.insertMaybeNuStrDef, Thash.insertMaybeG, Thash.insertMaybeNuG,
          Thash.dupStr, Thash.findStrDef, Thash.scanStr, Thash.findG, Thash.findXG, Thash.findRemoveG,
          Thash.removeDef, Thash.nDef, Thash.inHashQDef, Thash.emptyQDef, Thash.arrTy,
          FieldCtx.fnP, FieldCtx.fnR, blk, when, ifte, call, callTo, loopW, Stmt.when, Stmt.block,
          StmtSafeFree, tyHasU8ArrTbl_arr_ptr, List.append_assoc, List.cons_append, List.nil_append]
        repeat first | constructor | trivial | exact hnbAbs | exact hnbRes
                     | exact hnb "span_eq" (by decide)
                     | exact hnb _ (hasBadTail_fn_false c _)

/-- 5. `Ohash.emit` -/
theorem ohash_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop}
    (c : FieldCtx) (key : Ident) (kt : ScalarTy)
    (hslot : tyHasU8ArrTbl u8tbl (.strct (Ohash.slotS c)) = false)
    (hnb : ∀ nm, hasBadTail nm = false → ¬ Bad nm)
    (hnbAbs : ¬ Bad (c.fn "AbsReserve")) (hnbRes : ¬ Bad (c.fn "Reserve")) :
    BlockOk u8tbl Bad (tagSafe (Ohash.emit c key kt).funs) := by
  intro fd b hmem
  rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
  simp only [Ohash.emit, List.mem_cons, List.not_mem_nil, or_false] at hfd
  refine ⟨?_, (fun h => by cases h), fun _ => ?_⟩
  · repeat' (rcases hfd with rfl | hfd)
    all_goals
      try subst hfd
      simp [Thash.hashDef, Thash.hashMixExpr, Thash.hashExpr, Ohash.absReserveDef, Ohash.reserveDef,
        Ohash.absReserveMaybeDef, Ohash.releaseDef, Ohash.insertMaybeDef, Ohash.findDef, Ohash.removeDef, Ohash.nDef,
        Ohash.inHashQDef, Ohash.slotsL, Ohash.at_, Ohash.rowAt, Ohash.hcAt, Ohash.nextE, Ohash.probeG,
        Ohash.stepSS, Ohash.arrTy]
  · repeat' (rcases hfd with rfl | hfd)
    all_goals
      try subst hfd
      simp only [Thash.hashDef, Ohash.absReserveDef, Ohash.reserveDef, Ohash.absReserveMaybeDef, Ohash.releaseDef,
        Ohash.insertMaybeDef, Ohash.findDef, Ohash.removeDef, Ohash.nDef, Ohash.inHashQDef,
        Ohash.arrTy, Ohash.stepSS,
        FieldCtx.fnP, FieldCtx.fnR, blk, when, ifte, call, callTo, loopW, Stmt.when, Stmt.block,
        StmtSafeFree, tyHasU8ArrTbl, hslot]
      repeat first | constructor | trivial | exact hnbAbs | exact hnbRes | exact hnb _ (hasBadTail_fn_false c _)

/-- 6. `Tary.emit` (`tagTary`) -/
theorem tary_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop}
    {structs : List StructDef} (hss : StructsSizesOk structs) (c : FieldCtx)
    (hnb : ∀ nm, hasBadTail nm = false → ¬ Bad nm) :
    BlockOk u8tbl Bad (tagTary c structs) := by
  intro fd b hmem
  simp only [tagTary, List.mem_map, Prod.mk.injEq] at hmem
  rcases hmem with ⟨g, hg, rfl, rfl⟩
  have hcp1 := copyAt_props hss (dst := Tary.at_ "_nb" "_i") (src := Tary.at_ "_ob" "_i") (e := c.elem) (fun _ h => by cases h) rfl rfl
  have hcp2 := copyAt_props hss (dst := Tary.at_ "_a" "_d") (src := Tary.at_ "_a" "_s") (e := c.elem) (fun _ h => by cases h) rfl rfl
  have hcp3 := copyAt_props hss (dst := .deref "_r") (src := .deref "val") (e := c.elem) (fun _ h => by cases h) rfl rfl
  have hcp4 := copyAt_props hss (dst := .deref "_r") (src := Tary.at_ "_rb" "_i") (e := c.elem) (fun _ h => by cases h) rfl rfl
  have hcp5 := copyAt_props hss (dst := Tary.at_ "_a" "_d") (src := Tary.at_ "rhs" "_t") (e := c.elem) (fun _ h => by cases h) rfl rfl
  have hzr1 := zeroAt_props hss (l := Tary.at_ "_a" "_i") (e := c.elem) (fun _ h => by cases h) rfl
  have hzr2 := zeroAt_props hss (l := Tary.at_ "_a" "_d") (e := c.elem) (fun _ h => by cases h) rfl
  have hmemSet : g ∈ [Tary.absReserveDef c structs, Tary.reserveDef c, Tary.absReserveMaybeDef c structs,
      Tary.allocDef c structs,
      Tary.nDef c, Tary.qFindDef c, Tary.findDef c, Tary.removeAllDef c, Tary.releaseDef c,
      Tary.emptyQDef c, Tary.maxDef c, Tary.lastDef c, Tary.qLastDef c,
      Tary.removeLastDef c, Tary.removeDef c structs, Tary.allocNDef c,
      Tary.allocNValDef c structs, Tary.allocNAtDef c structs, Tary.allocAtDef c,
      Tary.setaryDef c structs, Tary.getaryDef c, Tary.addaryDef c structs,
      Tary.insaryDef c structs, Tary.setary2Def c] := by
    simp only [Tary.emit, Tary.restFuns, Tary.spanFuns, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hg ⊢
    rcases hg with (hg | hg) | hg
    · rcases hg with h | h | h | h | h | h | h | h | h <;> simp [h]
    · rcases hg with h | h
      · rcases h with h | h | h | h | h | h | h | h | h | h <;> simp [h]
      · split at h <;> simp at h; simp [h]
    · rcases hg with h | h
      · rcases h with h | h | h <;> simp [h]
      · split at h <;> simp at h; simp [h]
  clear hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmemSet
  rcases hmemSet with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show isTaryGrowing c (Tary.absReserveDef c structs) = true by simp [isTaryGrowing, Tary.absReserveDef]]
    exact ⟨by simp [Tary.absReserveDef, Tary.arrL, hcp1.1, hcp1.2.1, hcp1.2.2.1],
      fun _ => ⟨funHasSpan_fnP_false (by decide) (by simp [Tary.arrL, u32L, LocalDef.zeroed]), by simpa [Tary.absReserveDef] using hasBadTail_fn_true c "AbsReserve"⟩,
      fun h => by cases h⟩
  · rw [show isTaryGrowing c (Tary.reserveDef c) = true by simp [isTaryGrowing, Tary.reserveDef]]
    exact ⟨by simp [Tary.reserveDef],
      fun _ => ⟨funHasSpan_fnP_false (by decide) (by decide), by simpa [Tary.reserveDef] using hasBadTail_fn_true c "Reserve"⟩,
      fun h => by cases h⟩
  · rw [show isTaryGrowing c (Tary.absReserveMaybeDef c structs) = true by simp [isTaryGrowing, Tary.absReserveMaybeDef]]
    exact ⟨by simp [Tary.absReserveMaybeDef, Tary.arrL, hcp1.1, hcp1.2.1, hcp1.2.2.1],
      fun _ => ⟨funHasSpan_fnP_false (by decide) (by simp [Tary.arrL, u32L, LocalDef.zeroed]), by simpa [Tary.absReserveMaybeDef] using hasBadTail_fn_true c "AbsReserveMaybe"⟩,
      fun h => by cases h⟩
  · rw [show isTaryGrowing c (Tary.allocDef c structs) = true by simp [isTaryGrowing, Tary.allocDef]]
    exact ⟨by simp [Tary.allocDef, Tary.arrL, hzr1.2.1, hzr1.2.2.1]; simp [Tary.at_],
      fun _ => ⟨funHasSpan_fnP_false (by decide) (by simp [Tary.arrL, u32L, LocalDef.zeroed]), by simpa [Tary.allocDef] using hasBadTail_fn_true c "Alloc"⟩,
      fun h => by cases h⟩
  · rw [isTaryGrowing_false_of_tail (by simpa [Tary.nDef] using hasBadTail_fn_false c "N")]
    exact ⟨by simp [Tary.nDef], (fun h => by cases h), fun _ => by simp [Tary.nDef, FieldCtx.fnP, blk, Stmt.block, StmtSafeFree]⟩
  · rw [isTaryGrowing_false_of_tail (by simpa [Tary.qFindDef] using hasBadTail_fn_false c "qFind")]
    exact ⟨by simp [Tary.qFindDef, Tary.arrL, Tary.at_], (fun h => by cases h),
      fun _ => by simp [Tary.qFindDef, FieldCtx.fnP, blk, Stmt.block, StmtSafeFree]⟩
  · rw [isTaryGrowing_false_of_tail (by simpa [Tary.findDef] using hasBadTail_fn_false c "Find")]
    exact ⟨by simp [Tary.findDef, Tary.arrL, Tary.at_], (fun h => by cases h),
      fun _ => by simp [Tary.findDef, FieldCtx.fnP, blk, when, Stmt.when, Stmt.block, StmtSafeFree]⟩
  · rw [isTaryGrowing_false_of_tail (by simpa [Tary.removeAllDef] using hasBadTail_fn_false c "RemoveAll")]
    exact ⟨by simp [Tary.removeAllDef], (fun h => by cases h), fun _ => by simp [Tary.removeAllDef, FieldCtx.fnP, blk, Stmt.block, StmtSafeFree]⟩
  · rw [show isTaryGrowing c (Tary.releaseDef c) = true by simp [isTaryGrowing, Tary.releaseDef]]
    exact ⟨by simp [Tary.releaseDef, Tary.arrL],
      fun _ => ⟨funHasSpan_fnP_false (by decide) (by simp [Tary.arrL, u32L, LocalDef.zeroed]), by simpa [Tary.releaseDef] using hasBadTail_fn_true c "Release"⟩,
      fun h => by cases h⟩
  · rw [isTaryGrowing_false_of_tail (by simpa [Tary.emptyQDef] using hasBadTail_fn_false c "EmptyQ")]
    exact ⟨by simp [Tary.emptyQDef], (fun h => by cases h), fun _ => by simp [Tary.emptyQDef, FieldCtx.fnP, blk, Stmt.block, StmtSafeFree]⟩
  · rw [isTaryGrowing_false_of_tail (by simpa [Tary.maxDef] using hasBadTail_fn_false c "Max")]
    exact ⟨by simp [Tary.maxDef], (fun h => by cases h), fun _ => by simp [Tary.maxDef, FieldCtx.fnP, blk, Stmt.block, StmtSafeFree]⟩
  · rw [isTaryGrowing_false_of_tail (by simpa [Tary.lastDef] using hasBadTail_fn_false c "Last")]
    exact ⟨by simp [Tary.lastDef], (fun h => by cases h), fun _ => by
      simp only [Tary.lastDef, FieldCtx.fnP, blk, when, callTo, Stmt.when, Stmt.block, StmtSafeFree]
      repeat first | constructor | trivial | exact hnb _ (hasBadTail_fn_false c _)⟩
  · rw [isTaryGrowing_false_of_tail (by simpa [Tary.qLastDef] using hasBadTail_fn_false c "qLast")]
    exact ⟨by simp [Tary.qLastDef], (fun h => by cases h), fun _ => by
      simp only [Tary.qLastDef, FieldCtx.fnP, blk, callTo, Stmt.block, StmtSafeFree]
      repeat first | constructor | trivial | exact hnb _ (hasBadTail_fn_false c _)⟩
  · rw [isTaryGrowing_false_of_tail (by simpa [Tary.removeLastDef] using hasBadTail_fn_false c "RemoveLast")]
    exact ⟨by simp [Tary.removeLastDef], (fun h => by cases h), fun _ => by simp [Tary.removeLastDef, FieldCtx.fnP, blk, when, Stmt.when, Stmt.block, StmtSafeFree]⟩
  · rw [isTaryGrowing_false_of_tail (by simpa [Tary.removeDef] using hasBadTail_fn_false c "Remove")]
    refine ⟨by simp [Tary.removeDef, Tary.removeBody, Tary.arrL, hcp2.1, hcp2.2.1, hcp2.2.2.1],
      (fun h => by cases h), fun _ => ?_⟩
    simp only [Tary.removeDef, FieldCtx.fnP]
    refine stmtSafeFree_blk fun s hs => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · trivial
    · refine stmtSafeFree_when fun s hs => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · trivial
      · trivial
      · refine stmtSafeFree_forN (stmtSafeFree_blk fun t ht => ?_)
        simp only [Tary.removeBody, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with (rfl | rfl) | ht
        · trivial
        · trivial
        · exact stmtSafeFree_of_noFreeNoCall (List.all_eq_true.mp hcp2.2.2.2 t ht)
      · trivial
  · rw [show isTaryGrowing c (Tary.allocNDef c) = true by simp [isTaryGrowing, Tary.allocNDef]]
    exact ⟨by simp [Tary.allocNDef],
      fun _ => ⟨funHasSpan_fnP_false (by decide) (by simp [u32L, ptrL, ptrT, LocalDef.zeroed]), by simpa [Tary.allocNDef] using hasBadTail_fn_true c "AllocN"⟩,
      fun h => by cases h⟩
  · rw [show isTaryGrowing c (Tary.allocNValDef c structs) = true by simp [isTaryGrowing, Tary.allocNValDef]]
    exact ⟨by simp [Tary.allocNValDef, Tary.allocNValBody, hcp3.1, hcp3.2.1, hcp3.2.2.1],
      fun _ => ⟨funHasSpan_fnP_false (by simp [FieldCtx.eT, ptrT]) (by simp [u32L, ptrL, ptrT, LocalDef.zeroed]), by simpa [Tary.allocNValDef] using hasBadTail_fn_true c "AllocNVal"⟩,
      fun h => by cases h⟩
  · rw [show isTaryGrowing c (Tary.allocNAtDef c structs) = true by simp [isTaryGrowing, Tary.allocNAtDef]]
    exact ⟨by simp [Tary.allocNAtDef, Tary.shiftBody, Tary.clearBody, Tary.arrL,
        hcp2.1, hcp2.2.1, hcp2.2.2.1, hzr2.1, hzr2.2.1, hzr2.2.2.1],
      fun _ => ⟨funHasSpan_fnP_false (by decide) (by simp [u32L, ptrL, ptrT, Tary.arrL, LocalDef.zeroed]), by simpa [Tary.allocNAtDef] using hasBadTail_fn_true c "AllocNAt"⟩,
      fun h => by cases h⟩
  · rw [show isTaryGrowing c (Tary.allocAtDef c) = true by simp [isTaryGrowing, Tary.allocAtDef]]
    exact ⟨by simp [Tary.allocAtDef],
      fun _ => ⟨funHasSpan_fnP_false (by decide) (by simp [ptrL, ptrT]), by simpa [Tary.allocAtDef] using hasBadTail_fn_true c "AllocAt"⟩,
      fun h => by cases h⟩
  · rw [show isTaryGrowing c (Tary.setaryDef c structs) = true by simp [isTaryGrowing, Tary.setaryDef]]
    exact ⟨by simp [Tary.setaryDef, Tary.setaryBody, Tary.arrL, hcp4.1, hcp4.2.1, hcp4.2.2.1],
      fun _ => ⟨funHasSpan_fnP_false (by simp [ptrT]) (by simp [u32L, ptrL, ptrT, Tary.arrL, LocalDef.zeroed]), by simpa [Tary.setaryDef] using hasBadTail_fn_true c "Setary"⟩,
      fun h => by cases h⟩
  · rw [isTaryGrowing_false_of_tail (by simpa [Tary.getaryDef] using hasBadTail_fn_false c "Getary")]
    exact ⟨by simp [Tary.getaryDef], (fun h => by cases h), fun _ => by simp [Tary.getaryDef, FieldCtx.fnP, blk, Stmt.block, StmtSafeFree]⟩
  · rw [show isTaryGrowing c (Tary.addaryDef c structs) = true by simp [isTaryGrowing, Tary.addaryDef]]
    exact ⟨by simp [Tary.addaryDef, Tary.spanLs, Tary.aliasChk, Tary.fillBody, Tary.arrL, hcp5.1, hcp5.2.1, hcp5.2.2.1],
      fun _ => ⟨funHasSpan_fnP_false (by simp [Tary.spanT]) (by simp [Tary.spanLs, u32L, ptrL, ptrT, Tary.arrL, LocalDef.zeroed]), by simpa [Tary.addaryDef] using hasBadTail_fn_true c "Addary"⟩,
      fun h => by cases h⟩
  · rw [show isTaryGrowing c (Tary.insaryDef c structs) = true by simp [isTaryGrowing, Tary.insaryDef]]
    exact ⟨by simp [Tary.insaryDef, Tary.insaryLs, Tary.aliasChk, Tary.fillBody, Tary.arrL, hcp5.1, hcp5.2.1, hcp5.2.2.1],
      fun _ => ⟨funHasSpan_fnP_false (by simp [Tary.spanT]) (by simp [Tary.insaryLs, u32L, ptrT, Tary.arrL, LocalDef.zeroed]), by simpa [Tary.insaryDef] using hasBadTail_fn_true c "Insary"⟩,
      fun h => by cases h⟩
  · rw [show isTaryGrowing c (Tary.setary2Def c) = true by simp [isTaryGrowing, Tary.setary2Def]]
    exact ⟨by simp [Tary.setary2Def],
      fun _ => ⟨funHasSpan_fnP_false (by simp [Tary.spanT]) (by decide), by simpa [Tary.setary2Def] using hasBadTail_fn_true c "Setary2"⟩,
      fun h => by cases h⟩

/-- 7. `Ptrary.emit` -/
theorem ptrary_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop}
    (c : FieldCtx) (uniq : Bool)
    (hnb : ∀ nm, hasBadTail nm = false → ¬ Bad nm)
    (hnbRes : ¬ Bad (c.fn "Reserve")) :
    BlockOk u8tbl Bad (tagSafe (Ptrary.emit c uniq).funs) := by
  intro fd b hmem
  rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
  cases uniq <;> simp only [Ptrary.emit, ite_true, Bool.false_eq_true, ite_false,
    List.cons_append, List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hfd
  all_goals
    refine ⟨?_, (fun h => by cases h), fun _ => ?_⟩
    · repeat' (rcases hfd with rfl | hfd)
      all_goals
        try subst hfd
        simp [Ptrary.reserveDef, Ptrary.insertDef, Ptrary.insertMaybeDef, Ptrary.scanInsertMaybeDef,
          Ptrary.removeDef, Ptrary.removeAllDef, Ptrary.findDef, Ptrary.qFindDef, Ptrary.qLastDef,
          Ptrary.nDef, Ptrary.emptyQDef, Ptrary.inAryQDef, Ptrary.appendSS, Ptrary.compactSS,
          Ptrary.arrL, Ptrary.at_, Ptrary.arrTy]
    · repeat' (rcases hfd with rfl | hfd)
      all_goals
        try subst hfd
        simp only [Ptrary.reserveDef, Ptrary.insertDef, Ptrary.insertMaybeDef, Ptrary.scanInsertMaybeDef,
          Ptrary.removeDef, Ptrary.removeAllDef, Ptrary.findDef, Ptrary.qFindDef, Ptrary.qLastDef,
          Ptrary.nDef, Ptrary.emptyQDef, Ptrary.inAryQDef, Ptrary.appendSS, Ptrary.compactSS,
          Ptrary.arrTy, FieldCtx.fnP, FieldCtx.fnR, blk, when, ifte, call, callTo, loopW, Stmt.when,
          Stmt.block, StmtSafeFree, tyHasU8ArrTbl_arr_ptr, List.cons_append, List.nil_append,
          ite_true, Bool.false_eq_true, ite_false]
        repeat first | constructor | trivial | exact hnbRes | exact hnb _ (hasBadTail_fn_false c _)

/-- 8. `PtraryHeap.emit` -/
theorem ptraryHeap_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop}
    (c : FieldCtx)
    (hnb : ∀ nm, hasBadTail nm = false → ¬ Bad nm)
    (hnbRes : ¬ Bad (c.fn "Reserve")) :
    BlockOk u8tbl Bad (tagSafe (PtraryHeap.emit c).funs) := by
  intro fd b hmem
  rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
  simp only [PtraryHeap.emit, List.mem_cons, List.not_mem_nil, or_false] at hfd
  refine ⟨?_, (fun h => by cases h), fun _ => ?_⟩
  · repeat' (rcases hfd with rfl | hfd)
    all_goals
      try subst hfd
      simp [Ptrary.reserveDef, PtraryHeap.insertDef, Ptrary.insertMaybeDef, PtraryHeap.removeDef,
        PtraryHeap.removeSS, Ptrary.removeAllDef, Ptrary.findDef, Ptrary.qFindDef, Ptrary.qLastDef,
        Ptrary.nDef, Ptrary.emptyQDef, Ptrary.inAryQDef, PtraryHeap.firstDef, PtraryHeap.lastDef,
        PtraryHeap.removeFirstDef, PtraryHeap.removeLastDef, PtraryHeap.removeEndDef,
        Ptrary.appendSS, Ptrary.arrL, Ptrary.at_, Ptrary.arrTy]
  · repeat' (rcases hfd with rfl | hfd)
    all_goals
      try subst hfd
      simp only [Ptrary.reserveDef, PtraryHeap.insertDef, Ptrary.insertMaybeDef, PtraryHeap.removeDef,
        PtraryHeap.removeSS, Ptrary.removeAllDef, Ptrary.findDef, Ptrary.qFindDef, Ptrary.qLastDef,
        Ptrary.nDef, Ptrary.emptyQDef, Ptrary.inAryQDef, PtraryHeap.firstDef, PtraryHeap.lastDef,
        PtraryHeap.removeFirstDef, PtraryHeap.removeLastDef, PtraryHeap.removeEndDef,
        Ptrary.appendSS, Ptrary.arrTy, FieldCtx.fnP, FieldCtx.fnR, blk, when, ifte, call, callTo,
        Stmt.when, Stmt.block, StmtSafeFree, tyHasU8ArrTbl_arr_ptr, List.cons_append, List.nil_append,
        ite_true]
      repeat first | constructor | trivial | exact hnbRes | exact hnb _ (hasBadTail_fn_false c _)

/-- 9. `Sort.funs` -/
theorem sort_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop} (s : Sort.St) :
    BlockOk u8tbl Bad (tagSafe (Sort.funs s)) := by
  intro fd b hmem
  rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
  have hmemSet : fd ∈ [Sort.swapDef s, Sort.rotleftDef s, Sort.ltDef s, Sort.sortedQDef s,
      Sort.intInsertionSortDef s, Sort.sortDef s "InsertionSort", Sort.sortDef s "HeapSort",
      Sort.sortDef s "QuickSort"] := by
    simp only [Sort.funs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hfd ⊢
    rcases hfd with (((h | h) | h) | h) | h
    · rcases h with h | h | h | h <;> simp [h]
    · split at h <;> simp at h; simp [h]
    · split at h <;> simp at h; simp [h]
    · split at h <;> simp at h; simp [h]
    · split at h <;> simp at h; simp [h]
  clear hfd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmemSet
  refine ⟨?_, (fun h => by cases h), fun _ => ?_⟩
  · repeat' (rcases hmemSet with rfl | hmemSet)
    all_goals
      try subst hmemSet
      simp [Sort.swapDef, Sort.rotleftDef, Sort.ltDef, Sort.sortedQDef, Sort.sortedBody,
        Sort.intInsertionSortDef, Sort.sortDef, Sort.sortSS, Sort.outerBody, Sort.siftBody,
        Sort.sortLs, Sort.kv, Ccmp.fv, Sort.at_, Ptrary.arrL, Ptrary.at_]
  · repeat' (rcases hmemSet with rfl | hmemSet)
    all_goals
      try subst hmemSet
      simp only [Sort.swapDef, Sort.rotleftDef, Sort.ltDef, Sort.sortedQDef, Sort.sortedBody,
        Sort.intInsertionSortDef, Sort.sortDef, Sort.sortSS, Sort.outerBody, Sort.siftBody,
        FieldCtx.fnP, FieldCtx.fnR, blk, when, ifte, Stmt.when, Stmt.block, StmtSafeFree,
        List.cons_append, List.nil_append]
      repeat first | constructor | trivial

/-- 10. `Ptr.emit` and `Ptr.emitX` -/
theorem ptr_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop} (c : FieldCtx) :
    BlockOk u8tbl Bad (tagSafe (Ptr.emit c).funs) := by
  intro fd b hmem
  rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
  simp only [Ptr.emit, List.mem_cons, List.not_mem_nil, or_false] at hfd
  rcases hfd with rfl | rfl
  · exact ⟨by simp [Ptr.getDef, Ptr.slot], (fun h => by cases h),
      fun _ => by simp [Ptr.getDef, FieldCtx.fnP, blk, Stmt.block, StmtSafeFree]⟩
  · exact ⟨by simp [Ptr.setDef, Ptr.slot], (fun h => by cases h),
      fun _ => by simp [Ptr.setDef, FieldCtx.fnP, blk, Stmt.block, StmtSafeFree]⟩

theorem ptrX_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop} (c : FieldCtx) :
    BlockOk u8tbl Bad (tagSafe (Ptr.emitX c).funs) := by
  intro fd b hmem
  rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
  simp only [Ptr.emitX, List.mem_cons, List.not_mem_nil, or_false] at hfd
  rcases hfd with rfl | rfl | rfl | rfl
  · exact ⟨by simp [Ptr.getDef, Ptr.slot], (fun h => by cases h),
      fun _ => by simp [Ptr.getDef, FieldCtx.fnP, blk, Stmt.block, StmtSafeFree]⟩
  · exact ⟨by simp [Ptr.setDef, Ptr.slot], (fun h => by cases h),
      fun _ => by simp [Ptr.setDef, FieldCtx.fnP, blk, Stmt.block, StmtSafeFree]⟩
  · exact ⟨by simp [Ptr.insertMaybeDef, Ptr.slot], (fun h => by cases h),
      fun _ => by simp [Ptr.insertMaybeDef, FieldCtx.fnP, blk, when, Stmt.when, Stmt.block, StmtSafeFree]⟩
  · exact ⟨by simp [Ptr.removeDef, Ptr.slot], (fun h => by cases h),
      fun _ => by simp [Ptr.removeDef, FieldCtx.fnP, blk, when, Stmt.when, Stmt.block, StmtSafeFree]⟩

/-- 11. `Bitfld.emit` -/
theorem bitfld_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop} (bf : Bitfld.Bf) :
    BlockOk u8tbl Bad (tagSafe (Bitfld.emit bf).funs) := by
  intro fd b hmem
  rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
  simp only [Bitfld.emit, List.mem_cons, List.not_mem_nil, or_false] at hfd
  rcases hfd with rfl | rfl
  · exact ⟨by simp [Bitfld.getDef, Bitfld.Bf.srcL], (fun h => by cases h),
      fun _ => by simp [Bitfld.getDef, FieldCtx.fnP, blk, Stmt.block, StmtSafeFree]⟩
  · exact ⟨by simp [Bitfld.setDef, Bitfld.Bf.srcL], (fun h => by cases h),
      fun _ => by simp [Bitfld.setDef, FieldCtx.fnP, blk, Stmt.block, StmtSafeFree]⟩

/-- 12. `Charset.emit` -/
theorem exprIdxOk_charset_anyE : ∀ rs : List (Nat × Nat), exprIdxOk (Charset.anyE rs) = true
  | [] => rfl
  | r :: rs => by
    simp only [Charset.anyE, Charset.test, lor, eq, land, le, rv, u32l, exprIdxOk, lvalIdxOk,
      exprIdxOk_charset_anyE rs]
    split <;> rfl

theorem charset_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop}
    (c : FieldCtx) (rs : List (Nat × Nat)) :
    BlockOk u8tbl Bad (tagSafe (Charset.emit c rs).funs) := by
  intro fd b hmem
  rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
  simp only [Charset.emit, List.mem_cons, List.not_mem_nil, or_false] at hfd
  subst hfd
  exact ⟨by simp [Charset.matchDef, exprIdxOk_charset_anyE], (fun h => by cases h),
    fun _ => by simp [Charset.matchDef, FieldCtx.fnR, blk, Stmt.block, StmtSafeFree]⟩

/-- 13. `Alias.emit` -/
theorem alias_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop} (a : Alias.Al) :
    BlockOk u8tbl Bad (tagSafe (Alias.emit a).funs) := by
  intro fd b hmem
  rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
  simp only [Alias.emit, List.mem_cons, List.not_mem_nil, or_false] at hfd
  rcases hfd with rfl | rfl
  · exact ⟨by simp [Alias.getDef, Alias.Al.srcL], (fun h => by cases h),
      fun _ => by simp [Alias.getDef, FieldCtx.fnP, blk, Stmt.block, StmtSafeFree]⟩
  · exact ⟨by simp [Alias.setDef, Alias.Al.srcL], (fun h => by cases h),
      fun _ => by simp [Alias.setDef, FieldCtx.fnP, blk, Stmt.block, StmtSafeFree]⟩

/-- 14. `Delptr.emit` (`tagDelptr`) -/
theorem delptr_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop} (q : Delptr.Dp) :
    BlockOk u8tbl Bad (tagDelptr q) := by
  intro fd b hmem
  simp only [tagDelptr, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨by simp [Delptr.accessDef, Delptr.Dp.rL, Delptr.Dp.nl, Delptr.Dp.fL],
      (fun h => by cases h),
      fun _ => by simp [Delptr.accessDef, FieldCtx.fnP, blk, when, Stmt.when, Stmt.block, StmtSafeFree]⟩
  · exact ⟨by simp [Delptr.deleteDef, Delptr.Dp.rL, Delptr.Dp.nl, Delptr.Dp.fL],
      fun _ => ⟨funHasSpan_fnP_false (by decide) (by simp [Delptr.Dp.rL, Delptr.Dp.pT]),
                by simpa [Delptr.deleteDef] using hasBadTail_fn_true q.c "Delete"⟩,
      fun h => by cases h⟩

/-- Helper: `Curs.parentC` always has `exprIdxOk = true`. -/
@[simp] theorem all_parentC_exprIdxOk (c : FieldCtx) :
    (Curs.parentC c).all (fun l => exprIdxOk l.init) = true := by
  unfold Curs.parentC; cases c.glob <;> rfl

@[simp] theorem funLoopIdxOk_curs_resetDef (c : FieldCtx) (k : String) (ls : List LocalDef) (body : List Stmt) :
    funLoopIdxOk (Curs.resetDef c k ls body) =
      (ls.all (fun l => exprIdxOk l.init) && body.all stmtLoopVarOk && body.all stmtIdxOk) := by
  unfold Curs.resetDef funLoopIdxOk
  split <;> simp [all_parentL_exprIdxOk]

@[simp] theorem funLoopIdxOk_curs_fnC (c : FieldCtx) (k op : String) (r : Option ValTy)
    (ls : List LocalDef) (body : List Stmt) :
    funLoopIdxOk (Curs.fnC c k op r ls body) =
      (ls.all (fun l => exprIdxOk l.init) && body.all stmtLoopVarOk && body.all stmtIdxOk) := by
  unfold Curs.fnC funLoopIdxOk
  split <;> simp [all_parentC_exprIdxOk]

/-- 15. `Bitset.emit` + `Bitcurs.funs` -/
theorem bitset_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop}
    (bs : Bitset.Bs) (ms : List Pmask.Pm) :
    BlockOk u8tbl Bad (tagSafe ((Bitset.emit bs ms).funs ++ Bitcurs.funs bs)) := by
  intro fd b hmem
  rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
  simp only [Bitset.emit, List.mem_append, List.mem_flatMap] at hfd
  refine ⟨?_, (fun h => by cases h), fun _ => ?_⟩
  · rcases hfd with (hfd | ⟨q, _, hfd⟩) | hfd
    · have hset : fd ∈ [Bitset.nDef bs, Bitset.nbitsDef bs, Bitset.qGetBitDef bs, Bitset.getBitDef bs,
          Bitset.qSetBitDef bs, Bitset.setBitDef bs, Bitset.qClearBitDef bs, Bitset.clearBitDef bs,
          Bitset.qSetBitValDef bs, Bitset.qOrBitValDef bs, Bitset.bitsEmptyQDef bs, Bitset.clearBitsAllDef bs,
          Bitset.orBitsDef bs, Bitset.clearBitsDef bs, Bitset.sum1sDef bs, Bitset.supDef bs] := by
        simp only [Bitset.funs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hfd ⊢
        rcases hfd with (h | h) | h
        · rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]
        · split at h <;> simp at h; rcases h with h | h <;> simp [h]
        · rcases h with h | h <;> simp [h]
      clear hfd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hset
      repeat' (rcases hset with rfl | hset)
      all_goals
        try subst hset
        simp [Bitset.nDef, Bitset.nbitsDef, Bitset.qGetBitDef, Bitset.getBitDef,
          Bitset.qSetBitDef, Bitset.setBitDef, Bitset.qClearBitDef, Bitset.clearBitDef,
          Bitset.qSetBitValDef, Bitset.qOrBitValDef, Bitset.bitsEmptyQDef, Bitset.clearBitsAllDef,
          Bitset.orBitsDef, Bitset.clearBitsDef, Bitset.sum1sDef, Bitset.supDef,
          Bitset.getE, Bitset.setE, Bitset.clrE, Bitset.valE, Bitset.orvE, Bitset.bitAt,
          Bitset.shE, Bitset.bitE, Bitset.nbitE, Bitset.Bs.lit, Bitset.wL, Bitset.idx]
    · simp only [Pmask.funs, List.mem_cons, List.not_mem_nil, or_false] at hfd
      rcases hfd with rfl | rfl | rfl
      · simp [Pmask.presentQDef, Bitset.getE, Bitset.shE, Bitset.Bs.lit, Bitset.wL]
      · simp [Pmask.setPresentDef, Bitset.setE, Bitset.bitE, Bitset.shE, Bitset.Bs.lit, Bitset.wL]
      · simp [Pmask.getBitDef]
    · simp only [Bitcurs.funs, List.mem_cons, List.not_mem_nil, or_false] at hfd
      rcases hfd with rfl | rfl | rfl | rfl
      · simp [Bitcurs.resetDef, Bitcurs.ls, Bitcurs.scan, Bitcurs.loopS, Bitcurs.testE, Bitset.bitAt,
          Bitset.Bs.lit, Bitset.wL, Curs.cf]
      · simp [Bitcurs.validQDef, Curs.rc]
      · simp [Bitcurs.accessDef, Curs.rc]
      · simp [Bitcurs.nextDef, Bitcurs.ls, Bitcurs.scan, Bitcurs.loopS, Bitcurs.testE, Bitset.bitAt,
          Bitset.Bs.lit, Bitset.wL, Curs.cf, Curs.rc]
  · rcases hfd with (hfd | ⟨q, _, hfd⟩) | hfd
    · have hset : fd ∈ [Bitset.nDef bs, Bitset.nbitsDef bs, Bitset.qGetBitDef bs, Bitset.getBitDef bs,
          Bitset.qSetBitDef bs, Bitset.setBitDef bs, Bitset.qClearBitDef bs, Bitset.clearBitDef bs,
          Bitset.qSetBitValDef bs, Bitset.qOrBitValDef bs, Bitset.bitsEmptyQDef bs, Bitset.clearBitsAllDef bs,
          Bitset.orBitsDef bs, Bitset.clearBitsDef bs, Bitset.sum1sDef bs, Bitset.supDef bs] := by
        simp only [Bitset.funs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hfd ⊢
        rcases hfd with (h | h) | h
        · rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]
        · split at h <;> simp at h; rcases h with h | h <;> simp [h]
        · rcases h with h | h <;> simp [h]
      clear hfd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hset
      repeat' (rcases hset with rfl | hset)
      all_goals
        try subst hset
        simp [Bitset.nDef, Bitset.nbitsDef, Bitset.qGetBitDef, Bitset.getBitDef,
          Bitset.qSetBitDef, Bitset.setBitDef, Bitset.qClearBitDef, Bitset.clearBitDef,
          Bitset.qSetBitValDef, Bitset.qOrBitValDef, Bitset.bitsEmptyQDef, Bitset.clearBitsAllDef,
          Bitset.orBitsDef, Bitset.clearBitsDef, Bitset.sum1sDef, Bitset.supDef,
          FieldCtx.fnP, FieldCtx.fnR, blk, when, Stmt.when, Stmt.block, StmtSafeFree]
    · simp only [Pmask.funs, List.mem_cons, List.not_mem_nil, or_false] at hfd
      rcases hfd with rfl | rfl | rfl <;>
        simp [Pmask.presentQDef, Pmask.setPresentDef, Pmask.getBitDef, FieldCtx.fnP, FieldCtx.fnR, blk, Stmt.block, StmtSafeFree]
    · simp only [Bitcurs.funs, List.mem_cons, List.not_mem_nil, or_false] at hfd
      rcases hfd with rfl | rfl | rfl | rfl <;>
        simp [Bitcurs.resetDef, Bitcurs.validQDef, Bitcurs.accessDef, Bitcurs.nextDef,
          Bitcurs.scan, Bitcurs.loopS, Curs.resetDef, Curs.fnC, blk, when, Stmt.when, Stmt.block, StmtSafeFree]

/-- 16. `Tpool.emit` -/
theorem tpool_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop}
    {structs : List StructDef} (hss : StructsSizesOk structs)
    (c : FieldCtx) (unxref : Option Ident)
    (hnb : ∀ nm, hasBadTail nm = false → ¬ Bad nm)
    (hunx : ∀ u, unxref = some u → ¬ Bad u) :
    BlockOk u8tbl Bad (tagSafe (Tpool.emit c structs unxref).funs) := by
  intro fd b hmem
  rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
  have hzr := zeroAt_props hss (l := .deref "_r") (e := c.elem) (fun _ h => by cases h) rfl
  simp only [Tpool.emit, List.mem_cons, List.not_mem_nil, or_false] at hfd
  refine ⟨?_, (fun h => by cases h), fun _ => ?_⟩
  · rcases hfd with rfl | rfl | rfl | rfl
    · simp [Tpool.allocMaybeDef, hzr.2.1, hzr.2.2.1]
    · simp [Tpool.allocDef]
    · cases unxref <;> simp [Tpool.deleteDef]
    · simp [Tpool.reserveDef]
  · rcases hfd with rfl | rfl | rfl | rfl
    · simp only [Tpool.allocMaybeDef, FieldCtx.fnP]
      refine stmtSafeFree_blk fun s hs => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl
      · trivial
      · refine ⟨stmtSafeFree_blk fun t ht => ?_, stmtSafeFree_blk fun t ht => ?_⟩
        · simp only [List.cons_append, List.mem_cons] at ht
          rcases ht with rfl | ht
          · trivial
          · exact stmtSafeFree_of_noFreeNoCall (List.all_eq_true.mp hzr.2.2.2 t ht)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht; trivial
      · trivial
    · simp only [Tpool.allocDef, FieldCtx.fnP, blk, when, callTo, Stmt.when, Stmt.block, StmtSafeFree]
      exact ⟨hnb _ (hasBadTail_fn_false c "AllocMaybe"), ⟨trivial, trivial⟩, trivial⟩
    · cases hu : unxref with
      | none => simp [Tpool.deleteDef, FieldCtx.fnP, blk, Stmt.block, StmtSafeFree]
      | some u =>
        simp only [Tpool.deleteDef, FieldCtx.fnP, blk, call, Stmt.block, StmtSafeFree, List.cons_append, List.nil_append]
        exact ⟨hunx u hu, trivial, trivial⟩
    · simp [Tpool.reserveDef, FieldCtx.fnP, blk, loopW, ifte, Stmt.block, StmtSafeFree]

/-- 17. `Lary.emit` -/
theorem lary_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop}
    {structs : List StructDef} (hss : StructsSizesOk structs)
    (c : FieldCtx) (unxref : Option Ident)
    (hnb : ∀ nm, hasBadTail nm = false → ¬ Bad nm)
    (hunx : ∀ u, unxref = some u → ¬ Bad u) :
    BlockOk u8tbl Bad (tagSafe (Lary.emit c structs unxref).funs) := by
  intro fd b hmem
  rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
  have hzr := zeroAt_props hss (l := .deref "_r") (e := c.elem) (fun _ h => by cases h) rfl
  simp only [Lary.emit, List.mem_cons, List.not_mem_nil, or_false] at hfd
  refine ⟨?_, (fun h => by cases h), fun _ => ?_⟩
  · repeat' (rcases hfd with rfl | hfd)
    all_goals
      try subst hfd
      cases unxref <;>
        simp [Lary.nDef, Lary.emptyQDef, Lary.qFindDef, Lary.findDef, Lary.lastDef,
          Lary.allocMemDef, Lary.allocMaybeDef, Tpool.allocDef, Lary.removeLastDef, Lary.removeAllDef,
          Lary.levSS, Lary.levLs, Lary.lvl, Tary.arrL, Tary.at_, hzr.2.1, hzr.2.2.1]
  · repeat' (rcases hfd with rfl | hfd)
    all_goals
      try subst hfd
    · simp [Lary.nDef, FieldCtx.fnP, blk, Stmt.block, StmtSafeFree]
    · simp [Lary.emptyQDef, FieldCtx.fnP, blk, Stmt.block, StmtSafeFree]
    · simp [Lary.qFindDef, Lary.levSS, FieldCtx.fnP, blk, loopW, Stmt.block, StmtSafeFree]
    · simp only [Lary.findDef, FieldCtx.fnP, blk, when, callTo, Stmt.when, Stmt.block, StmtSafeFree]
      exact ⟨⟨trivial, trivial⟩, hnb _ (hasBadTail_fn_false c "qFind"), trivial⟩
    · simp only [Lary.lastDef, FieldCtx.fnP, blk, callTo, Stmt.block, StmtSafeFree]
      exact ⟨hnb _ (hasBadTail_fn_false c "Find"), trivial⟩
    · simp [Lary.allocMemDef, Lary.levSS, FieldCtx.fnP, blk, when, loopW, Stmt.when, Stmt.block, StmtSafeFree]
    · simp only [Lary.allocMaybeDef, FieldCtx.fnP]
      refine stmtSafeFree_blk fun s hs => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl
      · exact hnb _ (hasBadTail_fn_false c "AllocMem")
      · exact stmtSafeFree_when fun t ht => stmtSafeFree_of_noFreeNoCall (List.all_eq_true.mp hzr.2.2.2 t ht)
      · trivial
    · simp only [Tpool.allocDef, FieldCtx.fnP, blk, when, callTo, Stmt.when, Stmt.block, StmtSafeFree]
      exact ⟨hnb _ (hasBadTail_fn_false c "AllocMaybe"), ⟨trivial, trivial⟩, trivial⟩
    · cases hu : unxref with
      | none => simp [Lary.removeLastDef, FieldCtx.fnP, blk, when, Stmt.when, Stmt.block, StmtSafeFree]
      | some u =>
        simp only [Lary.removeLastDef, FieldCtx.fnP, blk, when, call, callTo, Stmt.when, Stmt.block,
          StmtSafeFree, List.cons_append, List.nil_append]
        exact ⟨⟨hnb _ (hasBadTail_fn_false c "qFind"), hunx u hu, trivial⟩, trivial⟩
    · cases unxref with
      | none => simp [Lary.removeAllDef, FieldCtx.fnP, blk, Stmt.block, StmtSafeFree]
      | some _ =>
        simp only [Lary.removeAllDef, FieldCtx.fnP, blk, call, Stmt.block, StmtSafeFree]
        exact ⟨trivial, hnb _ (hasBadTail_fn_false c "RemoveLast")⟩

/-- 18. `Inlary.emitF` and `Inlary.emitV` -/
theorem inlaryF_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop} (c : FieldCtx) (n : Nat) :
    BlockOk u8tbl Bad (tagSafe (Inlary.emitF c n).funs) := by
  intro fd b hmem
  rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
  simp only [Inlary.emitF, Inlary.emit, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hfd
  rcases hfd with rfl | rfl | rfl | rfl
  · exact ⟨by simp [Inlary.findDef, Inlary.arr], (fun h => by cases h),
      fun _ => by simp [Inlary.findDef, FieldCtx.fnP, blk, when, Stmt.when, Stmt.block, StmtSafeFree]⟩
  · exact ⟨by simp [Inlary.qFindDef, Inlary.arr], (fun h => by cases h),
      fun _ => by simp [Inlary.qFindDef, FieldCtx.fnP, blk, Stmt.block, StmtSafeFree]⟩
  · exact ⟨by simp [Inlary.nDef], (fun h => by cases h),
      fun _ => by simp [Inlary.nDef, FieldCtx.fnR, blk, Stmt.block, StmtSafeFree]⟩
  · exact ⟨by simp [Inlary.maxDef], (fun h => by cases h),
      fun _ => by simp [Inlary.maxDef, FieldCtx.fnR, blk, Stmt.block, StmtSafeFree]⟩

theorem inlaryV_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop}
    {structs : List StructDef} (hss : StructsSizesOk structs)
    (c : FieldCtx) (n : Nat) (unxref : Option Ident)
    (hnb : ∀ nm, hasBadTail nm = false → ¬ Bad nm)
    (hunx : ∀ u, unxref = some u → ¬ Bad u) :
    BlockOk u8tbl Bad (tagSafe (Inlary.emitV c structs n unxref).funs) := by
  intro fd b hmem
  rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
  have hzr := zeroAt_props hss (l := .deref "_r") (e := c.elem) (fun _ h => by cases h) rfl
  simp only [Inlary.emitV, List.mem_cons, List.not_mem_nil, or_false] at hfd
  refine ⟨?_, (fun h => by cases h), fun _ => ?_⟩
  · repeat' (rcases hfd with rfl | hfd)
    all_goals
      try subst hfd
      cases unxref <;>
        simp [Inlary.maxDef, Inlary.nVDef, Inlary.emptyQDef, Inlary.findVDef, Inlary.qFindDef,
          Inlary.allocMemDef, Inlary.allocMaybeDef, Tpool.allocDef, Inlary.removeLastDef,
          Inlary.removeAllDef, Inlary.rowidGetDef, Inlary.arr,
          Lary.nDef, Lary.emptyQDef, Lary.allocMaybeDef, Lary.removeLastDef, Lary.removeAllDef,
          hzr.2.1, hzr.2.2.1]
  · repeat' (rcases hfd with rfl | hfd)
    all_goals
      try subst hfd
    · simp [Inlary.maxDef, FieldCtx.fnR, blk, Stmt.block, StmtSafeFree]
    · simp [Inlary.nVDef, Lary.nDef, FieldCtx.fnP, blk, Stmt.block, StmtSafeFree]
    · simp [Inlary.emptyQDef, Lary.emptyQDef, FieldCtx.fnP, blk, Stmt.block, StmtSafeFree]
    · simp [Inlary.findVDef, FieldCtx.fnP, blk, when, Stmt.when, Stmt.block, StmtSafeFree]
    · simp [Inlary.qFindDef, FieldCtx.fnP, blk, Stmt.block, StmtSafeFree]
    · simp [Inlary.allocMemDef, FieldCtx.fnP, blk, when, Stmt.when, Stmt.block, StmtSafeFree]
    · simp only [Inlary.allocMaybeDef, Lary.allocMaybeDef, FieldCtx.fnP]
      refine stmtSafeFree_blk fun s hs => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl
      · exact hnb _ (hasBadTail_fn_false c "AllocMem")
      · exact stmtSafeFree_when fun t ht => stmtSafeFree_of_noFreeNoCall (List.all_eq_true.mp hzr.2.2.2 t ht)
      · trivial
    · simp only [Tpool.allocDef, FieldCtx.fnP, blk, when, callTo, Stmt.when, Stmt.block, StmtSafeFree]
      exact ⟨hnb _ (hasBadTail_fn_false c "AllocMaybe"), ⟨trivial, trivial⟩, trivial⟩
    · cases hu : unxref with
      | none => simp [Inlary.removeLastDef, Lary.removeLastDef, FieldCtx.fnP, blk, when, Stmt.when, Stmt.block, StmtSafeFree]
      | some u =>
        simp only [Inlary.removeLastDef, Lary.removeLastDef, FieldCtx.fnP, blk, when, call, callTo, Stmt.when, Stmt.block,
          StmtSafeFree, List.cons_append, List.nil_append]
        exact ⟨⟨hnb _ (hasBadTail_fn_false c "qFind"), hunx u hu, trivial⟩, trivial⟩
    · cases unxref with
      | none => simp [Inlary.removeAllDef, Lary.removeAllDef, FieldCtx.fnP, blk, Stmt.block, StmtSafeFree]
      | some _ =>
        simp only [Inlary.removeAllDef, Lary.removeAllDef, FieldCtx.fnP, blk, call, Stmt.block, StmtSafeFree]
        exact ⟨trivial, hnb _ (hasBadTail_fn_false c "RemoveLast")⟩
    · simp [Inlary.rowidGetDef, FieldCtx.fnP, blk, when, Stmt.when, Stmt.block, StmtSafeFree]

/-- 19. `Templates.Smallstr.defsFor`, `Templates.Varlen.defsFor`, `Templates.Fbuf.defsFor` -/
theorem smallstr_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop}
    (nm : Templates.Smallstr.Names) (owner fld : Ident) (n : Nat) :
    BlockOk u8tbl Bad (tagSafe (Templates.Smallstr.defsFor nm owner fld n)) := by
  intro fd b hmem
  rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
  simp only [Templates.Smallstr.defsFor, List.mem_cons, List.not_mem_nil, or_false] at hfd
  refine ⟨?_, (fun h => by cases h), fun _ => ?_⟩
  · repeat' (rcases hfd with rfl | hfd)
    all_goals
      try subst hfd
      simp [Templates.Smallstr.initDef, Templates.Smallstr.sizeDef, Templates.Smallstr.maxDef,
        Templates.Smallstr.addDef, Templates.Smallstr.getaryDef, Templates.Smallstr.setStrptrDef,
        Templates.Smallstr.addStrptrDef, Templates.Smallstr.rowFld, Templates.Smallstr.rdv,
        Templates.Smallstr.tmpI, Templates.Smallstr.tmpN, Templates.Smallstr.tmpK, Templates.Smallstr.tmpJ]
  · repeat' (rcases hfd with rfl | hfd)
    all_goals
      try subst hfd
      simp [Templates.Smallstr.initDef, Templates.Smallstr.sizeDef, Templates.Smallstr.maxDef,
        Templates.Smallstr.addDef, Templates.Smallstr.getaryDef, Templates.Smallstr.setStrptrDef,
        Templates.Smallstr.addStrptrDef, Stmt.block, StmtSafeFree]

theorem varlen_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop}
    (nm : Templates.Varlen.Names) (owner fld : Ident) (n : Nat) :
    BlockOk u8tbl Bad (tagSafe (Templates.Varlen.defsFor nm owner fld n)) := by
  intro fd b hmem
  rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
  simp only [Templates.Varlen.defsFor, List.mem_cons, List.not_mem_nil, or_false] at hfd
  refine ⟨?_, (fun h => by cases h), fun _ => ?_⟩
  · repeat' (rcases hfd with rfl | hfd)
    all_goals
      try subst hfd
      simp [Templates.Varlen.initDef, Templates.Varlen.sizeDef, Templates.Varlen.addrDef,
        Templates.Varlen.getaryDef, Templates.Varlen.readStrptrDef,
        Templates.Varlen.rowFld, Templates.Varlen.rdv, Templates.Varlen.tmpI, Templates.Varlen.tmpN]
  · repeat' (rcases hfd with rfl | hfd)
    all_goals
      try subst hfd
      simp [Templates.Varlen.initDef, Templates.Varlen.sizeDef, Templates.Varlen.addrDef,
        Templates.Varlen.getaryDef, Templates.Varlen.readStrptrDef, Stmt.block, StmtSafeFree]

theorem fbuf_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop}
    (owner fld : Ident) (k : Templates.Fbuf.Kind) (n : Nat) (input : Bool)
    (hnb : ∀ nm, hasBadTail nm = false → ¬ Bad nm) :
    BlockOk u8tbl Bad (tagSafe (Templates.Fbuf.defsFor (Templates.Fbuf.names owner fld) owner k n input)) := by
  let nm := Templates.Fbuf.names owner fld
  intro fd b hmem
  rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
  have hmemSet : fd ∈ [Templates.Fbuf.initDef nm owner, Templates.Fbuf.maxDef nm n,
      Templates.Fbuf.sizeDef nm owner, Templates.Fbuf.removeAllDef nm owner,
      Templates.Fbuf.shiftDef nm owner, Templates.Fbuf.skipBytesDef nm owner,
      Templates.Fbuf.skipMsgDef nm owner k, Templates.Fbuf.writeAllDef nm owner n,
      Templates.Fbuf.scanMsgDef nm owner k n, Templates.Fbuf.getMsgDef nm owner,
      Templates.Fbuf.msgDef nm owner] := by
    simp only [Templates.Fbuf.defsFor, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hfd ⊢
    rcases hfd with h | h
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [nm]
    · cases input <;> simp only [ite_true, Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> simp [nm]
  clear hfd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmemSet
  refine ⟨?_, (fun h => by cases h), fun _ => ?_⟩
  · repeat' (rcases hmemSet with rfl | hmemSet)
    all_goals
      try subst hmemSet
      cases k <;>
        simp [Templates.Fbuf.initDef, Templates.Fbuf.maxDef, Templates.Fbuf.sizeDef,
          Templates.Fbuf.removeAllDef, Templates.Fbuf.shiftDef, Templates.Fbuf.skipBytesDef,
          Templates.Fbuf.skipMsgDef, Templates.Fbuf.writeAllDef, Templates.Fbuf.scanMsgDef,
          Templates.Fbuf.getMsgDef, Templates.Fbuf.msgDef, Templates.Fbuf.rowFld,
          Templates.Fbuf.rdf, Templates.Fbuf.rdv, Templates.Fbuf.u32l,
          Templates.Fbuf.tmpN, Templates.Fbuf.tmpI, Templates.Fbuf.tmpJ, Templates.Fbuf.tmpS,
          Templates.Fbuf.tmpA, Templates.Fbuf.tmpK, Templates.Fbuf.tmpE, Templates.Fbuf.tmpM]
  · repeat' (rcases hmemSet with rfl | hmemSet)
    all_goals
      try subst hmemSet
      cases k <;>
        (simp only [Templates.Fbuf.initDef, Templates.Fbuf.maxDef, Templates.Fbuf.sizeDef,
          Templates.Fbuf.removeAllDef, Templates.Fbuf.shiftDef, Templates.Fbuf.skipBytesDef,
          Templates.Fbuf.skipMsgDef, Templates.Fbuf.writeAllDef, Templates.Fbuf.scanMsgDef,
          Templates.Fbuf.getMsgDef, Templates.Fbuf.msgDef, Templates.Fbuf.findByteFn,
          Stmt.block, StmtSafeFree]
         repeat first | constructor | trivial
                      | exact hnb "span_find_byte" (by decide)
                      | exact hnb nm.shift (by dsimp only [nm, Templates.Fbuf.names]; exact hasBadTail_append_false (by decide))
                      | exact hnb nm.scanMsg (by dsimp only [nm, Templates.Fbuf.names]; exact hasBadTail_append_false (by decide)))

/-! ### 4B. Post-Field Emitters (`genSchema`) -/

/-- Helper: `StmtSafeFree` for a `Stmt.block` (alias `blk`) of appended lists. -/
theorem stmtSafeFree_blk_append {u8tbl Bad} {xs ys : List Stmt}
    (hx : ∀ s ∈ xs, StmtSafeFree u8tbl Bad s) (hy : ∀ s ∈ ys, StmtSafeFree u8tbl Bad s) :
    StmtSafeFree u8tbl Bad (Stmt.block (xs ++ ys)) :=
  stmtSafeFree_blk fun s hs => by
    rcases List.mem_append.mp hs with h | h
    · exact hx s h
    · exact hy s h

/-- 20. `xrefMaybeDef` and `unxrefDef` -/
theorem exprIdxOk_keyArg (str : Bool) (key : Ident) : exprIdxOk (keyArg str key) = true := by
  cases str <;> simp [keyArg, Thash.keySpan]

theorem all_parArgs_exprIdxOk (x : XrefIx) (k : Nat) : (parArgs x k).all exprIdxOk = true := by
  unfold parArgs; cases x.ix.ctx.glob <;> rfl

theorem xref_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop}
    (elem : Ident) (xs : List XrefIx)
    (hcond : ∀ x ∈ xs, exprIdxOk x.cond = true)
    (hnb : ∀ nm, hasBadTail nm = false → ¬ Bad nm) :
    BlockOk u8tbl Bad (tagSafe [xrefMaybeDef elem xs, unxrefDef elem xs]) := by
  intro fd b hmem
  rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hfd
  rcases hfd with rfl | rfl
  · refine ⟨?_, (fun h => by cases h), fun _ => ?_⟩
    · simp only [xrefMaybeDef, funLoopIdxOk_mk, Bool.and_eq_true, List.all_eq_true,
        List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
        stmtLoopVarOk_blk, stmtIdxOk_blk]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro l hl
        rcases hl with (hl | hl) | hl
        · rcases hl with ⟨⟨x, k⟩, _, hl⟩
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with (rfl | hl) | hl
          · rfl
          · split at hl <;> simp at hl; subst hl; rfl
          · split at hl <;> simp at hl; subst hl; rfl
        · subst hl; rfl
        · split at hl <;> simp at hl; subst hl; rfl
      · intro s hs
        rcases hs with ((((rfl | ⟨⟨x, k⟩, _, rfl⟩) | ⟨⟨x, k⟩, _, hs⟩) | ⟨⟨x, k⟩, _, hs⟩) | ⟨⟨x, k⟩, _, hs⟩) | rfl
        · rfl
        · rfl
        · cases hg : x.ix.ctx.glob <;> cases hv : x.via <;> simp [hg, hv] at hs
          rcases hs with rfl | rfl <;> rfl
        · cases hf : x.fitCall? with
          | none => rw [hf] at hs; cases hs
          | some oa =>
            rw [hf] at hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; subst hs; rfl
        · cases hi : insertOp x.ix.field.reftype with
          | none => rw [hi] at hs; cases hs
          | some ob =>
            rcases ob with ⟨op, bb⟩; rw [hi] at hs
            cases bb <;> (simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; subst hs; rfl)
        · rfl
      · intro s hs
        rcases hs with ((((rfl | ⟨⟨x, k⟩, hxk, rfl⟩) | ⟨⟨x, k⟩, _, hs⟩) | ⟨⟨x, k⟩, _, hs⟩) | ⟨⟨x, k⟩, _, hs⟩) | rfl
        · rfl
        · have hx : x ∈ xs := by
            have h := List.mem_zipIdx hxk
            exact h.2.2 ▸ List.getElem_mem (by omega)
          simp [hcond x hx]
        · cases hg : x.ix.ctx.glob <;> cases hv : x.via <;> simp [hg, hv] at hs
          rcases hs with rfl | rfl <;> simp
        · cases hf : x.fitCall? with
          | none => rw [hf] at hs; cases hs
          | some oa =>
            rcases oa with ⟨op, args⟩
            rw [hf] at hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; subst hs
            have hargs : args.all exprIdxOk = true := by
              unfold XrefIx.fitCall? at hf
              cases hu : x.uniq with
              | some key => rw [hu] at hf; cases hf; simp [exprIdxOk_keyArg]
              | none =>
                rw [hu] at hf
                cases hp : (x.ix.field.reftype == .Ptr) <;> rw [hp] at hf <;> simp at hf
                rcases hf with ⟨_, rfl⟩; rfl
            simp [all_parArgs_exprIdxOk, hargs]
        · cases hi : insertOp x.ix.field.reftype with
          | none => rw [hi] at hs; cases hs
          | some ob =>
            rcases ob with ⟨op, bb⟩; rw [hi] at hs
            cases bb <;> (simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; subst hs; simp [all_parArgs_exprIdxOk])
        · rfl
    · simp only [xrefMaybeDef]
      refine stmtSafeFree_blk fun s hs => ?_
      simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with ((((rfl | ⟨⟨x, k⟩, _, rfl⟩) | ⟨⟨x, k⟩, _, hs⟩) | ⟨⟨x, k⟩, _, hs⟩) | ⟨⟨x, k⟩, _, hs⟩) | rfl
      · trivial
      · trivial
      · cases hg : x.ix.ctx.glob <;> cases hv : x.via <;> simp [hg, hv] at hs
        rcases hs with rfl | rfl <;> simp [when, Stmt.when, Stmt.block, blk, StmtSafeFree]
      · cases hf : x.fitCall? with
        | none => rw [hf] at hs; cases hs
        | some oa =>
          rcases oa with ⟨op, args⟩
          rw [hf] at hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; subst hs
          have hop : hasBadTail (x.ix.ctx.fn op) = false := by
            unfold XrefIx.fitCall? at hf
            cases hu : x.uniq with
            | some key => rw [hu] at hf; cases hf; exact hasBadTail_fn_false _ "Find"
            | none =>
              rw [hu] at hf
              cases hp : (x.ix.field.reftype == .Ptr) <;> rw [hp] at hf <;> simp at hf
              rcases hf with ⟨rfl, _⟩; exact hasBadTail_fn_false _ "Get"
          simp only [when, Stmt.when, blk, Stmt.block, callTo, StmtSafeFree]
          exact ⟨⟨hnb _ hop, trivial, trivial⟩, trivial⟩
      · cases hi : insertOp x.ix.field.reftype with
        | none => rw [hi] at hs; cases hs
        | some ob =>
          rcases ob with ⟨op, bb⟩
          have hop : hasBadTail (x.ix.ctx.fn op) = false := by
            cases hr : x.ix.field.reftype <;> rw [hr] at hi <;> simp [insertOp] at hi
            all_goals (rcases hi with ⟨rfl, rfl⟩; exact hasBadTail_fn_false _ _)
          rw [hi] at hs
          cases bb with
          | false =>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; subst hs
            simp only [when, Stmt.when, blk, Stmt.block, call, StmtSafeFree]
            exact ⟨hnb _ hop, trivial⟩
          | true =>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; subst hs
            simp only [when, Stmt.when, blk, Stmt.block, callTo, StmtSafeFree]
            exact ⟨⟨hnb _ hop, trivial⟩, trivial⟩
      · trivial
  · refine ⟨?_, (fun h => by cases h), fun _ => ?_⟩
    · simp only [unxrefDef, funLoopIdxOk_mk, Bool.and_eq_true, List.all_eq_true,
        List.mem_append, List.mem_flatMap, List.mem_map, stmtLoopVarOk_blk, stmtIdxOk_blk]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro l ⟨⟨x, k⟩, _, hl⟩
        split at hl <;> simp at hl; subst hl; rfl
      · intro s hs
        rcases hs with ⟨⟨x, k⟩, _, hs⟩ | ⟨⟨v, t⟩, _, rfl⟩
        · cases hg : x.ix.ctx.glob <;> cases hv : x.via <;> simp [hg, hv] at hs
          · rcases hs with rfl | rfl <;> rfl
          · subst hs; rfl
          · subst hs; rfl
        · rfl
      · intro s hs
        rcases hs with ⟨⟨x, k⟩, _, hs⟩ | ⟨⟨v, t⟩, _, rfl⟩
        · cases hg : x.ix.ctx.glob <;> cases hv : x.via <;> simp [hg, hv] at hs
          · rcases hs with rfl | rfl <;> simp [all_parArgs_exprIdxOk]
          · subst hs; simp [all_parArgs_exprIdxOk]
          · subst hs; simp [all_parArgs_exprIdxOk]
        · simp
    · simp only [unxrefDef]
      refine stmtSafeFree_blk fun s hs => ?_
      simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hs
      rcases hs with ⟨⟨x, k⟩, _, hs⟩ | ⟨⟨v, t⟩, _, rfl⟩
      · cases hg : x.ix.ctx.glob <;> cases hv : x.via <;> simp [hg, hv] at hs
        · rcases hs with rfl | rfl
          · trivial
          · simp only [when, Stmt.when, blk, Stmt.block, call, StmtSafeFree]
            exact ⟨hnb _ (hasBadTail_fn_false _ "Remove"), trivial⟩
        · subst hs; simp only [when, Stmt.when, blk, Stmt.block, call, StmtSafeFree]
          exact ⟨hnb _ (hasBadTail_fn_false _ "Remove"), trivial⟩
        · subst hs; simp only [when, Stmt.when, blk, Stmt.block, call, StmtSafeFree]
          exact ⟨hnb _ (hasBadTail_fn_false _ "Remove"), trivial⟩
      · trivial

/-- 21. `Cascdel` and `GetOrCreate` -/
theorem cascdel_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop}
    (ix : Indexed) (del : Ident) (fd : FunDef)
    (hcd : cascdelDef ix del = some fd)
    (hnb : ∀ nm, hasBadTail nm = false → ¬ Bad nm)
    (hdel : ¬ Bad del) :
    BlockOk u8tbl Bad (tagSafe [fd]) := by
  intro g b hmem
  rcases mem_tagSafe_iff.mp hmem with ⟨hg, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg
  unfold cascdelDef at hcd
  cases hr : ix.field.reftype with
  | Llist =>
    rw [hr] at hcd; simp only [Option.some.injEq] at hcd; subst hcd
    exact ⟨by simp [Cascdel.llistDef], (fun h => by cases h), fun _ => by
      simp only [Cascdel.llistDef, FieldCtx.fnP, blk, call, callTo, Stmt.block, StmtSafeFree]
      exact ⟨trivial, hnb _ (hasBadTail_fn_false _ "First"), hdel⟩⟩
  | Rbtree =>
    rw [hr] at hcd; simp only [Option.some.injEq] at hcd; subst hcd
    exact ⟨by simp [Cascdel.llistDef], (fun h => by cases h), fun _ => by
      simp only [Cascdel.llistDef, FieldCtx.fnP, blk, call, callTo, Stmt.block, StmtSafeFree]
      exact ⟨trivial, hnb _ (hasBadTail_fn_false _ "First"), hdel⟩⟩
  | Thash =>
    rw [hr] at hcd
    cases ho : ix.openHash <;> rw [ho] at hcd <;> simp at hcd
    subst hcd
    exact ⟨by simp [Cascdel.thashDef, Cascdel.headE, Thash.bucketsL, Thash.slot], (fun h => by cases h), fun _ => by
      simp only [Cascdel.thashDef, FieldCtx.fnP, blk, loopW, call, Stmt.block, StmtSafeFree]
      exact ⟨trivial, trivial, trivial, hdel⟩⟩
  | Bheap =>
    rw [hr] at hcd; simp only [Option.some.injEq] at hcd; subst hcd
    exact ⟨by simp [Cascdel.bheapDef, Cascdel.llistDef], (fun h => by cases h), fun _ => by
      simp only [Cascdel.bheapDef, Cascdel.llistDef, FieldCtx.fnP, blk, call, callTo, Stmt.block, StmtSafeFree]
      exact ⟨trivial, hnb _ (hasBadTail_fn_false _ "First"), hdel⟩⟩
  | Ptr =>
    rw [hr] at hcd; simp only [Option.some.injEq] at hcd; subst hcd
    exact ⟨by simp [Cascdel.ptrDef], (fun h => by cases h), fun _ => by
      simp only [Cascdel.ptrDef, FieldCtx.fnP, blk, when, call, Stmt.when, Stmt.block, StmtSafeFree]
      exact ⟨trivial, hdel, trivial⟩⟩
  | Ptrary =>
    rw [hr] at hcd; simp only [Option.some.injEq] at hcd; subst hcd
    exact ⟨by simp [Cascdel.ptraryDef], (fun h => by cases h), fun _ => by
      simp only [Cascdel.ptraryDef, FieldCtx.fnP, blk, call, callTo, Stmt.block, StmtSafeFree]
      exact ⟨trivial, hnb _ (hasBadTail_fn_false _ "qLast"), hdel⟩⟩
  | _ => rw [hr] at hcd; cases hcd

theorem getOrCreate_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop}
    (c : FieldCtx) (del al xm key : Ident) (kt : ScalarTy)
    (hnb : ∀ nm, hasBadTail nm = false → ¬ Bad nm)
    (hdel : ¬ Bad del) (hal : ¬ Bad al) (hxm : ¬ Bad xm) :
    BlockOk u8tbl Bad (tagSafe [Cascdel.getOrCreateDef c del al xm key kt]) := by
  intro g b hmem
  rcases mem_tagSafe_iff.mp hmem with ⟨hg, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg
  exact ⟨by simp [Cascdel.getOrCreateDef], (fun h => by cases h), fun _ => by
    simp only [Cascdel.getOrCreateDef, FieldCtx.fnR, blk, when, call, callTo, Stmt.when, Stmt.block, StmtSafeFree]
    exact ⟨hnb _ (hasBadTail_fn_false c "Find"), ⟨⟨hal, trivial, hxm, ⟨⟨hdel, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩⟩

/-- 21b. `Lru.funs` -/
theorem lru_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop} (cfg : Lru.Cfg)
    (hnb : ∀ nm, hasBadTail nm = false → ¬ Bad nm)
    (hdel : ∀ d, cfg.del = some d → ¬ Bad d) :
    BlockOk u8tbl Bad (tagSafe (Lru.funs cfg)) := by
  intro fd b hmem
  rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
  simp only [Lru.funs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hfd
  refine ⟨?_, (fun h => by cases h), fun _ => ?_⟩
  · rcases hfd with (rfl | hmr) | hexp
    · cases cfg.agefld <;> simp [Lru.touchDef]
    · cases hm : cfg.maxfld <;> cases hd : cfg.del <;> simp [hm, hd] at hmr
      subst hmr; simp [Lru.makeRoomDef]
    · cases ha : cfg.agefld <;> cases hd : cfg.del <;> simp [ha, hd] at hexp
      subst hexp; simp [Lru.expireDef]
  · rcases hfd with (rfl | hmr) | hexp
    · cases cfg.agefld <;>
        (simp only [Lru.touchDef, FieldCtx.fnP, blk, call, Stmt.block, StmtSafeFree,
          List.cons_append, List.nil_append];
         repeat first | constructor | trivial | exact hnb _ (hasBadTail_fn_false cfg.c _))
    · cases hm : cfg.maxfld <;> cases hd : cfg.del <;> simp [hm, hd] at hmr
      subst hmr
      simp only [Lru.makeRoomDef, FieldCtx.fnP, blk, call, callTo, loopW, Stmt.block, StmtSafeFree]
      repeat first | constructor | trivial | exact hdel _ hd | exact hnb _ (hasBadTail_fn_false cfg.c _)
    · cases ha : cfg.agefld <;> cases hd : cfg.del <;> simp [ha, hd] at hexp
      subst hexp
      simp only [Lru.expireDef, FieldCtx.fnP, blk, call, callTo, loopW, Stmt.block, StmtSafeFree]
      repeat first | constructor | trivial | exact hdel _ hd | exact hnb _ (hasBadTail_fn_false cfg.c _)

/-- 21c. `Winmm.funs` -/
theorem winmm_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop} (cfg : Winmm.Cfg)
    (hnb : ∀ nm, hasBadTail nm = false → ¬ Bad nm) :
    BlockOk u8tbl Bad (tagSafe (Winmm.funs cfg)) := by
  intro fd b hmem
  rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
  simp only [Winmm.funs, List.mem_cons, List.not_mem_nil, or_false] at hfd
  refine ⟨?_, (fun h => by cases h), fun _ => ?_⟩
  · rcases hfd with rfl | rfl | rfl
    · cases hm : cfg.isMax <;> simp [Winmm.pushDef, Winmm.domExpr, hm]
    · simp [Winmm.popDef]
    · simp [Winmm.bestDef]
  · rcases hfd with rfl | rfl | rfl
    · simp only [Winmm.pushDef, FieldCtx.fnP, blk, call, callTo, loopW, Stmt.block, StmtSafeFree]
      repeat first | constructor | trivial | (apply hnb; exact hasBadTail_fn_false _ _)
    · simp only [Winmm.popDef, FieldCtx.fnP, blk, when, call, callTo, Stmt.when, Stmt.block, StmtSafeFree]
      repeat first | constructor | trivial | (apply hnb; exact hasBadTail_fn_false _ _)
    · simp only [Winmm.bestDef, FieldCtx.fnP, blk, callTo, Stmt.block, StmtSafeFree]
      repeat first | constructor | trivial | (apply hnb; exact hasBadTail_fn_false _ _)

/-- 21d. `Wheel.funs` -/
theorem wheel_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop} (cfg : Wheel.Cfg)
    (hnb : ∀ nm, hasBadTail nm = false → ¬ Bad nm) :
    BlockOk u8tbl Bad (tagSafe (Wheel.funs cfg)) := by
  intro fd b hmem
  rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
  simp only [Wheel.funs, List.mem_cons, List.not_mem_nil, or_false] at hfd
  refine ⟨?_, (fun h => by cases h), fun _ => ?_⟩
  · repeat' (rcases hfd with rfl | hfd)
    all_goals
      try subst hfd
      simp [Wheel.addDef, Wheel.cancelDef, Wheel.popDueDef, Wheel.tickDef, Wheel.nextDueDef, Wheel.nDef]
  · repeat' (rcases hfd with rfl | hfd)
    all_goals
      try subst hfd
      simp only [Wheel.addDef, Wheel.cancelDef, Wheel.popDueDef, Wheel.tickDef, Wheel.nextDueDef, Wheel.nDef,
        FieldCtx.fnP, blk, when, call, callTo, Stmt.when, Stmt.block, StmtSafeFree]
      repeat first | constructor | trivial | (apply hnb; exact hasBadTail_fn_false _ _)

/-- 21e. `Rangemap.funs` -/
theorem rangemap_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop} (cfg : Rangemap.Cfg)
    (hnb : ∀ nm, hasBadTail nm = false → ¬ Bad nm)
    (hdel : ∀ d, cfg.del = some d → ¬ Bad d) :
    BlockOk u8tbl Bad (tagSafe (Rangemap.funs cfg)) := by
  intro fd b hmem
  rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
  simp only [Rangemap.funs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hfd
  refine ⟨?_, (fun h => by cases h), fun _ => ?_⟩
  · rcases hfd with (rfl | rfl | rfl) | hmerge
    · simp [Rangemap.findCoverDef]
    · simp [Rangemap.firstOverlapDef]
    · simp [Rangemap.insertMaybeDef]
    · cases hd : cfg.del <;> simp [hd] at hmerge
      subst hmerge; simp [Rangemap.insertMergeDef]
  · rcases hfd with (rfl | rfl | rfl) | hmerge
    · simp only [Rangemap.findCoverDef, FieldCtx.fnP, blk, when, callTo, Stmt.when, Stmt.block, StmtSafeFree]
      repeat first | constructor | trivial | exact hnb _ (hasBadTail_fn_false cfg.c _)
    · simp only [Rangemap.firstOverlapDef, FieldCtx.fnP, blk, when, callTo, Stmt.when, Stmt.block, StmtSafeFree]
      repeat first | constructor | trivial | exact hnb _ (hasBadTail_fn_false cfg.c _)
    · simp only [Rangemap.insertMaybeDef, FieldCtx.fnP, blk, when, call, callTo, Stmt.when, Stmt.block, StmtSafeFree]
      repeat first | constructor | trivial | exact hnb _ (hasBadTail_fn_false cfg.c _)
    · cases hd : cfg.del <;> simp [hd] at hmerge
      subst hmerge
      simp only [Rangemap.insertMergeDef, FieldCtx.fnP, blk, when, call, callTo, loopW, Stmt.when, Stmt.block, StmtSafeFree]
      repeat first | constructor | trivial | exact hdel _ hd | exact hnb _ (hasBadTail_fn_false cfg.c _)

/-- 22. `Curs.CEmit` (`cursEmit`) -/
theorem cursArr_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop}
    (c : FieldCtx) (k : String) (nArgs : List Expr) (hn : nArgs.all exprIdxOk = true)
    (hnb : ∀ nm, hasBadTail nm = false → ¬ Bad nm) :
    BlockOk u8tbl Bad (tagSafe (Curs.arrFuns c k nArgs)) := by
  intro fd b hmem
  rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
  simp only [Curs.arrFuns, List.mem_cons, List.not_mem_nil, or_false] at hfd
  refine ⟨?_, (fun h => by cases h), fun _ => ?_⟩
  · rcases hfd with rfl | rfl | rfl | rfl
    · simp [Curs.aResetDef, Curs.cf]
    · simp [Curs.aValidQDef, Curs.rc, hn]
    · simp [Curs.aAccessDef, Curs.rc]
    · simp [Curs.aNextDef, Curs.cf, Curs.rc]
  · rcases hfd with rfl | rfl | rfl | rfl
    · simp [Curs.aResetDef, Curs.resetDef, blk, Stmt.block, StmtSafeFree]
    · simp only [Curs.aValidQDef, Curs.fnC, blk, callTo, Stmt.block, StmtSafeFree]
      exact ⟨hnb _ (hasBadTail_fn_false c "N"), trivial⟩
    · simp only [Curs.aAccessDef, Curs.fnC, blk, callTo, Stmt.block, StmtSafeFree]
      exact ⟨trivial, hnb _ (hasBadTail_fn_false c "qFind"), trivial⟩
    · simp [Curs.aNextDef, Curs.fnC, blk, Stmt.block, StmtSafeFree]

theorem cursLlist_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop}
    (c : FieldCtx) (k : String) (del : Bool)
    (hnb : ∀ nm, hasBadTail nm = false → ¬ Bad nm) :
    BlockOk u8tbl Bad (tagSafe (Curs.llistFuns c k del)) := by
  intro fd b hmem
  rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
  simp only [Curs.llistFuns, List.mem_cons, List.not_mem_nil, or_false] at hfd
  refine ⟨?_, (fun h => by cases h), fun _ => ?_⟩
  · rcases hfd with rfl | rfl | rfl | rfl
    · cases del <;> simp [Curs.lResetDef, Curs.lPrefetch, Curs.cf]
    · simp [Curs.lValidQDef, Curs.rc]
    · simp [Curs.lAccessDef, Curs.rc]
    · cases del <;> simp [Curs.lNextDef, Curs.lPrefetch, Curs.cf, Curs.rc]
  · rcases hfd with rfl | rfl | rfl | rfl
    · cases del <;> (simp only [Curs.lResetDef, Curs.lPrefetch, Curs.resetDef, blk, when, callTo,
        Stmt.when, Stmt.block, StmtSafeFree, List.cons_append, List.nil_append, ite_true,
        Bool.false_eq_true, ite_false]; repeat first | constructor | trivial | exact hnb _ (hasBadTail_fn_false c _))
    · simp [Curs.lValidQDef, Curs.fnC, blk, Stmt.block, StmtSafeFree]
    · simp [Curs.lAccessDef, Curs.fnC, blk, Stmt.block, StmtSafeFree]
    · cases del <;> (simp only [Curs.lNextDef, Curs.lPrefetch, Curs.fnC, blk, when, callTo,
        Stmt.when, Stmt.block, StmtSafeFree, List.cons_append, List.nil_append, ite_true,
        Bool.false_eq_true, ite_false]; repeat first | constructor | trivial | exact hnb _ (hasBadTail_fn_false c _))

theorem cursThash_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop}
    (c : FieldCtx) (hnb : ∀ nm, hasBadTail nm = false → ¬ Bad nm) :
    BlockOk u8tbl Bad (tagSafe (Curs.thashFuns c "curs")) := by
  intro fd b hmem
  rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
  simp only [Curs.thashFuns, List.mem_cons, List.not_mem_nil, or_false] at hfd
  refine ⟨?_, (fun h => by cases h), fun _ => ?_⟩
  · rcases hfd with rfl | rfl | rfl | rfl | rfl
    · simp [Curs.tScanDef, Thash.bucketsL, Thash.slot]
    · simp [Curs.tResetDef, Curs.tHead, Thash.bucketsL, Thash.slot, Curs.cf]
    · simp [Curs.lValidQDef, Curs.rc]
    · simp [Curs.lAccessDef, Curs.rc]
    · simp [Curs.tNextDef, Curs.tHead, Thash.bucketsL, Thash.slot, Curs.cf, Curs.rc]
  · rcases hfd with rfl | rfl | rfl | rfl | rfl
    · simp [Curs.tScanDef, FieldCtx.fnP, blk, when, loopW, Stmt.when, Stmt.block, StmtSafeFree]
    · simp only [Curs.tResetDef, Curs.tHead, Curs.resetDef, Curs.fnN, blk, when, callTo,
        Stmt.when, Stmt.block, StmtSafeFree]
      repeat first | constructor | trivial | exact hnb _ (hasBadTail_fn_false c "curs_Scan")
    · simp [Curs.lValidQDef, Curs.fnC, blk, Stmt.block, StmtSafeFree]
    · simp [Curs.lAccessDef, Curs.fnC, blk, Stmt.block, StmtSafeFree]
    · simp only [Curs.tNextDef, Curs.tHead, Curs.fnC, Curs.fnN, blk, when, callTo,
        Stmt.when, Stmt.block, StmtSafeFree]
      repeat first | constructor | trivial | exact hnb _ (hasBadTail_fn_false c "curs_Scan")

theorem cursEmit_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop}
    (d : Dmmeta.Db) (ix : Indexed) (ce : Curs.CEmit)
    (hce : cursEmit d ix = some ce)
    (hnb : ∀ nm, hasBadTail nm = false → ¬ Bad nm) :
    BlockOk u8tbl Bad (tagSafe ce.funs) := by
  unfold cursEmit at hce
  cases hr : ix.field.reftype with
  | Llist =>
    rw [hr] at hce; simp only [Option.some.injEq] at hce; subst hce
    simp only [Curs.llistEmit, tagSafe, List.map_append]
    exact blockOk_append (cursLlist_blockOk _ "curs" false hnb) (cursLlist_blockOk _ "delcurs" true hnb)
  | Rbtree =>
    rw [hr] at hce; simp only [Option.some.injEq] at hce; subst hce
    exact cursLlist_blockOk _ "curs" false hnb
  | Thash =>
    rw [hr] at hce
    cases ho : ix.openHash <;> rw [ho] at hce <;> simp at hce
    subst hce
    exact cursThash_blockOk _ hnb
  | Ptrary =>
    rw [hr] at hce; simp only [Option.some.injEq] at hce; subst hce
    exact cursArr_blockOk _ _ _ (all_args_exprIdxOk _) hnb
  | Lary =>
    rw [hr] at hce; simp only [Option.some.injEq] at hce; subst hce
    exact cursArr_blockOk _ _ _ (all_args_exprIdxOk _) hnb
  | Tary =>
    rw [hr] at hce; simp only [Option.some.injEq] at hce; subst hce
    exact cursArr_blockOk _ _ _ (all_args_exprIdxOk _) hnb
  | Inlary =>
    rw [hr] at hce
    cases h1 : (d.find? ix.field.arg).bind Dmmeta.Ctype.scalar with
    | some _ => rw [h1] at hce; cases hce
    | none =>
      cases h2 : d.inlaryMax? ix.ownerName ix.field.name with
      | none => rw [h1, h2] at hce; cases hce
      | some _ =>
        rw [h1, h2] at hce
        cases h3 : Inlary.counted? d ix.ownerName ix.field.name with
        | some _ =>
          rw [h3] at hce; simp only [Option.isSome_some, ite_true, Option.some.injEq] at hce; subst hce
          exact cursArr_blockOk _ _ _ (all_args_exprIdxOk _) hnb
        | none =>
          rw [h3] at hce; simp only [Option.isSome_none, Bool.false_eq_true, ite_false, Option.some.injEq] at hce; subst hce
          exact cursArr_blockOk _ _ _ rfl hnb
  | Bheap =>
    rw [hr] at hce; simp only [Option.some.injEq] at hce; subst hce
    simp only [Curs.bheapEmit, tagSafe, List.map_cons]
    refine blockOk_append (xs := [(Ptrary.qFindDef ix.ctx, false)]) (ys := tagSafe (Curs.arrFuns ix.ctx "unordcurs" ix.ctx.args)) ?_ (cursArr_blockOk _ _ _ (all_args_exprIdxOk _) hnb)
    intro fd b hmem; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact ⟨by simp [Ptrary.qFindDef, Ptrary.arrL, Ptrary.at_], (fun h => by cases h),
      fun _ => by simp [Ptrary.qFindDef, FieldCtx.fnP, blk, Stmt.block, StmtSafeFree]⟩
  | _ => rw [hr] at hce; cases hce

/-- 23. `Ccmp.funs` -/
theorem exprIdxOk_ccmp_cmpE (a b : Ident) : ∀ fs, exprIdxOk (Ccmp.cmpE a b fs) = true
  | [] => rfl
  | (_, _) :: fs => by simp [Ccmp.cmpE, Ccmp.fv, exprIdxOk_ccmp_cmpE a b fs]

theorem exprIdxOk_ccmp_eqE (a b : Ident) : ∀ fs, exprIdxOk (Ccmp.eqE a b fs) = true
  | [] => rfl
  | (_, _) :: fs => by simp [Ccmp.eqE, Ccmp.fv, exprIdxOk_ccmp_eqE a b fs]

theorem exprIdxOk_ccmp_ltE (a b : Ident) : ∀ fs, exprIdxOk (Ccmp.ltE a b fs) = true
  | [] => rfl
  | (_, _) :: fs => by simp [Ccmp.ltE, Ccmp.fv, exprIdxOk_ccmp_ltE a b fs]

theorem ccmp_copySS_props : ∀ fs,
    (Ccmp.copySS fs).all stmtLoopVarOk = true ∧
    (Ccmp.copySS fs).all stmtIdxOk = true ∧
    (Ccmp.copySS fs).all stmtNoFreeNoCall = true
  | [] => ⟨rfl, rfl, rfl⟩
  | (_, _) :: fs => by
    have ih := ccmp_copySS_props fs
    exact ⟨by simp [Ccmp.copySS, ih.1], by simp [Ccmp.copySS, ih.2.1], by simp [Ccmp.copySS, set, stmtNoFreeNoCall, ih.2.2]⟩

theorem ccmp_hashSS_props : ∀ fs,
    (Ccmp.hashSS fs).all stmtLoopVarOk = true ∧
    (Ccmp.hashSS fs).all stmtIdxOk = true ∧
    (Ccmp.hashSS fs).all stmtNoFreeNoCall = true
  | [] => ⟨rfl, rfl, rfl⟩
  | (_, _) :: fs => by
    have ih := ccmp_hashSS_props fs
    exact ⟨by simp [Ccmp.hashSS, ih.1], by simp [Ccmp.hashSS, Ccmp.mixE, Ccmp.fv, ih.2.1],
      by simp [Ccmp.hashSS, set, stmtNoFreeNoCall, ih.2.2]⟩

theorem ccmp_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop} (cc : Ccmp.Cc) :
    BlockOk u8tbl Bad (tagSafe (Ccmp.funs cc)) := by
  intro fd b hmem
  rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
  have hcp := ccmp_copySS_props cc.fs
  have hhs := ccmp_hashSS_props cc.fs
  have hmemSet : fd ∈ [Ccmp.cmpDef cc, Ccmp.eqDef cc, Ccmp.ltDef cc, Ccmp.updateDef cc,
      Ccmp.minDef cc, Ccmp.maxDef cc, Ccmp.updateMinDef cc, Ccmp.updateMaxDef cc, Ccmp.hashDef cc] := by
    simp only [Ccmp.funs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hfd ⊢
    rcases hfd with ((h | h) | h) | h
    · rcases h with h | h <;> simp [h]
    · split at h <;> simp at h; rcases h with h | h <;> simp [h]
    · split at h <;> simp at h; rcases h with h | h | h | h <;> simp [h]
    · split at h <;> simp at h; simp [h]
  clear hfd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmemSet
  refine ⟨?_, (fun h => by cases h), fun _ => ?_⟩
  · repeat' (rcases hmemSet with rfl | hmemSet)
    all_goals
      try subst hmemSet
      simp [Ccmp.cmpDef, Ccmp.eqDef, Ccmp.ltDef, Ccmp.updateDef, Ccmp.minDef, Ccmp.maxDef,
        Ccmp.updateMinDef, Ccmp.updateMaxDef, Ccmp.hashDef, Ccmp.Cc.fn2, Ccmp.updBody,
        exprIdxOk_ccmp_cmpE, exprIdxOk_ccmp_eqE, exprIdxOk_ccmp_ltE, hcp.1, hcp.2.1, hhs.1, hhs.2.1]
  · repeat' (rcases hmemSet with rfl | hmemSet)
    all_goals
      try subst hmemSet
      try (simp [Ccmp.cmpDef, Ccmp.eqDef, Ccmp.ltDef, Ccmp.minDef, Ccmp.maxDef, Ccmp.Cc.fn2, blk, Stmt.block, StmtSafeFree]; done)
    · simp only [Ccmp.updateDef, Ccmp.Cc.fn2, Ccmp.updBody]
      refine stmtSafeFree_blk fun s hs => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl
      · trivial
      · exact stmtSafeFree_when fun t ht => stmtSafeFree_of_noFreeNoCall (List.all_eq_true.mp hcp.2.2 t ht)
      · trivial
    · simp only [Ccmp.updateMinDef, Ccmp.Cc.fn2, Ccmp.updBody]
      refine stmtSafeFree_blk fun s hs => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl
      · trivial
      · exact stmtSafeFree_when fun t ht => stmtSafeFree_of_noFreeNoCall (List.all_eq_true.mp hcp.2.2 t ht)
      · trivial
    · simp only [Ccmp.updateMaxDef, Ccmp.Cc.fn2, Ccmp.updBody]
      refine stmtSafeFree_blk fun s hs => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl
      · trivial
      · exact stmtSafeFree_when fun t ht => stmtSafeFree_of_noFreeNoCall (List.all_eq_true.mp hcp.2.2 t ht)
      · trivial
    · simp only [Ccmp.hashDef]
      refine stmtSafeFree_blk fun s hs => ?_
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | hs | rfl
      · trivial
      · exact stmtSafeFree_of_noFreeNoCall (List.all_eq_true.mp hhs.2.2 s hs)
      · trivial

/-- 24. `Templates.Ssim.defsFor` -/
theorem exprIdxOk_bytesAre {e : Expr} (he : exprIdxOk e = true) :
    ∀ bs k, exprIdxOk (Templates.Ssim.bytesAre e bs k) = true
  | [], _ => rfl
  | b :: bs, k => by
    change exprIdxOk (.bin .land (.bin .eq (.spanAt e (.lit (.u32 (UInt32.ofNat k)))) (.lit (.u8 b)))
      (Templates.Ssim.bytesAre e bs (k + 1))) = true
    simp [he, exprIdxOk_bytesAre he bs (k + 1)]

theorem exprIdxOk_isBytes {e : Expr} (he : exprIdxOk e = true) (bs : List UInt8) :
    exprIdxOk (Templates.Ssim.isBytes e bs) = true := by
  change exprIdxOk (.bin .land (.bin .eq (.spanLen e) (.lit (.u32 (UInt32.ofNat bs.length))))
    (Templates.Ssim.bytesAre e bs 0)) = true
  simp [he, exprIdxOk_bytesAre he bs 0]

theorem ssim_putBytes_props : ∀ bs : List UInt8,
    (Templates.Ssim.putBytes bs).all stmtLoopVarOk = true ∧
    (Templates.Ssim.putBytes bs).all stmtIdxOk = true ∧
    (Templates.Ssim.putBytes bs).all stmtNoFreeNoCall = true
  | [] => ⟨rfl, rfl, rfl⟩
  | b :: bs => by
    have ih := ssim_putBytes_props bs
    have heq : Templates.Ssim.putBytes (b :: bs) =
        [Amcc.Gen.SsimLib.putAt "_p" (.lit (.u8 b)),
         .assign (.var "_p") (.bin .add (.rd (.var "_p")) (.lit (.u32 1)))]
        ++ Templates.Ssim.putBytes bs := rfl
    rw [heq]
    exact ⟨by simp [Amcc.Gen.SsimLib.putAt, ih.1], by simp [Amcc.Gen.SsimLib.putAt, ih.2.1],
      by simp [Amcc.Gen.SsimLib.putAt, stmtNoFreeNoCall, ih.2.2]⟩

theorem hasBadTail_fieldReadName_false (owner : Ident) (f : Templates.Ssim.Fld) :
    hasBadTail (Templates.Ssim.fieldReadName owner f) = false := by
  unfold Templates.Ssim.fieldReadName
  cases f.kind with
  | tail _ => exact hasBadTail_append_false (by decide)
  | _ => exact hasBadTail_append_false (by decide)

theorem ssim_defsFor_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop}
    (owner : Ident) (tag : List UInt8) (fs : List Templates.Ssim.Fld)
    (hnb : ∀ nm, hasBadTail nm = false → ¬ Bad nm) :
    BlockOk u8tbl Bad (tagSafe (Templates.Ssim.defsFor owner tag fs)) := by
  intro fd b hmem
  rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
  simp only [Templates.Ssim.defsFor, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hfd
  refine ⟨?_, (fun h => by cases h), fun _ => ?_⟩
  · rcases hfd with ⟨f, _, rfl⟩ | rfl | rfl | rfl
    · cases hk : f.kind <;>
        (unfold Templates.Ssim.fieldReadDef; rw [hk]; dsimp only;
         simp only [funLoopIdxOk_mk, stmtLoopVarOk_block, stmtIdxOk_block];
         simp [Templates.Ssim.numBody, Templates.Ssim.boolBody,
           Templates.Ssim.strBody, Templates.Ssim.tailBody, Templates.Ssim.fixedBody,
           Templates.Ssim.rowFld, Templates.Ssim.tailCnt, Templates.Varlen.names];
         repeat first | constructor | rfl)
    · simp only [Templates.Ssim.readFieldDef, funLoopIdxOk_mk, Bool.and_eq_true, List.all_eq_true,
        stmtLoopVarOk_block, stmtIdxOk_block, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨⟨by simp, fun s hs => ?_⟩, fun s hs => ?_⟩
      · rcases hs with ⟨f, _, rfl⟩ | rfl <;> rfl
      · rcases hs with ⟨f, _, rfl⟩ | rfl
        · simp only [Templates.Ssim.dispatchArm, stmtIdxOk, stmtIdxOk_block, Bool.and_eq_true, List.all_eq_true,
            List.mem_cons, List.not_mem_nil, or_false]
          refine ⟨⟨exprIdxOk_isBytes (by rfl : exprIdxOk (.rd (.var "name")) = true) f.name, ?_⟩, trivial⟩
          intro t ht; rcases ht with rfl | rfl <;> rfl
        · rfl
    · simp only [Templates.Ssim.readStrptrDef, funLoopIdxOk_mk, Bool.and_eq_true, List.all_eq_true,
        stmtLoopVarOk_block, stmtIdxOk_block, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨⟨fun _ hl => by rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl, fun s hs => ?_⟩, fun s hs => ?_⟩
      · rcases hs with (hs | ⟨f, _, rfl⟩) | hs
        · rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        · cases hk : f.kind <;> simp [Templates.Ssim.resetStmt, hk]
        · rcases hs with rfl | rfl | rfl | rfl | rfl <;> rfl
      · rcases hs with (hs | ⟨f, _, rfl⟩) | hs
        · rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · simp only [stmtIdxOk, Bool.and_eq_true]
            exact ⟨⟨exprIdxOk_isBytes (by rfl : exprIdxOk (.rd (.var "_a")) = true) tag, trivial⟩, rfl⟩
          · rfl
        · cases hk : f.kind <;>
            (simp only [Templates.Ssim.resetStmt, hk, Templates.Ssim.rowFld, Templates.Ssim.tailCnt];
             rfl)
        · rcases hs with rfl | rfl | rfl | rfl | rfl <;> rfl
    · have hpb := ssim_putBytes_props tag
      simp only [Templates.Ssim.printDef, funLoopIdxOk_mk, Bool.and_eq_true, List.all_eq_true,
        stmtLoopVarOk_block, stmtIdxOk_block, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨⟨fun _ hl => by rcases hl with rfl | rfl <;> rfl, fun s hs => ?_⟩, fun s hs => ?_⟩
      · rcases hs with ((⟨f, _, hs⟩ | hs) | ⟨f, _, hs⟩) | rfl
        · cases hk : f.kind with
          | str _ | tail _ | fixed _ =>
            simp only [Templates.Ssim.unsafeCheck, hk, List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with rfl | rfl <;> rfl
          | _ => simp only [Templates.Ssim.unsafeCheck, hk] at hs; cases hs
        · exact List.all_eq_true.mp hpb.1 s hs
        · have hpf := ssim_putBytes_props ([32, 32] ++ f.name ++ [58])
          simp only [Templates.Ssim.printField, List.mem_append] at hs
          rcases hs with hs | hs
          · exact List.all_eq_true.mp hpf.1 s hs
          · cases hk : f.kind with
            | bool =>
              simp only [hk, List.mem_cons, List.not_mem_nil, or_false] at hs
              rcases hs with rfl | rfl <;> rfl
            | _ =>
              simp only [hk, List.mem_cons, List.not_mem_nil, or_false] at hs
              subst hs; rfl
        · rfl
      · rcases hs with ((⟨f, _, hs⟩ | hs) | ⟨f, _, hs⟩) | rfl
        · cases hk : f.kind with
          | str _ | tail _ | fixed _ =>
            simp only [Templates.Ssim.unsafeCheck, hk, List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with rfl | rfl <;> rfl
          | _ => simp only [Templates.Ssim.unsafeCheck, hk] at hs; cases hs
        · exact List.all_eq_true.mp hpb.2.1 s hs
        · have hpf := ssim_putBytes_props ([32, 32] ++ f.name ++ [58])
          simp only [Templates.Ssim.printField, List.mem_append] at hs
          rcases hs with hs | hs
          · exact List.all_eq_true.mp hpf.2.1 s hs
          · cases hk : f.kind with
            | bool =>
              simp only [hk, List.mem_cons, List.not_mem_nil, or_false] at hs
              rcases hs with rfl | rfl <;> rfl
            | _ =>
              simp only [hk, List.mem_cons, List.not_mem_nil, or_false] at hs
              subst hs; rfl
        · rfl
  · rcases hfd with ⟨f, _, rfl⟩ | rfl | rfl | rfl
    · cases hk : f.kind <;>
        (simp only [Templates.Ssim.fieldReadDef, hk, Templates.Ssim.numBody, Templates.Ssim.boolBody,
          Templates.Ssim.strBody, Templates.Ssim.tailBody, Templates.Ssim.fixedBody, Stmt.block, StmtSafeFree];
         repeat first | constructor | trivial
                      | exact hnb "span_parse_u64_ok" (by decide)
                      | exact hnb "span_parse_u64" (by decide)
                      | exact hnb "span_parse_i64_ok" (by decide)
                      | exact hnb "span_parse_i64" (by decide)
                      | exact hnb "ssim_find_unsafe" (by decide)
                      | exact hnb (Templates.Smallstr.names owner f.c).setStrptr (by
                          dsimp only [Templates.Smallstr.names]; exact hasBadTail_append_false (by decide)))
    · simp only [Templates.Ssim.readFieldDef]
      refine stmtSafeFree_blk fun s hs => ?_
      simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with ⟨f, _, rfl⟩ | rfl
      · simp only [Templates.Ssim.dispatchArm, Stmt.block, StmtSafeFree]
        exact ⟨⟨hnb _ (hasBadTail_fieldReadName_false owner f), trivial⟩, trivial⟩
      · trivial
    · simp only [Templates.Ssim.readStrptrDef]
      refine stmtSafeFree_blk fun s hs => ?_
      simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with (hs | ⟨f, _, rfl⟩) | hs
      · rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hnb "ssim_skip_ws" (by decide)
        · trivial
        · exact hnb "ssim_find_ws" (by decide)
        · trivial
        · exact ⟨trivial, trivial⟩
        · trivial
      · cases hk : f.kind with
        | str _ =>
          simp only [Templates.Ssim.resetStmt, hk, StmtSafeFree]
          exact hnb (Templates.Smallstr.names owner f.c).init (by
            dsimp only [Templates.Smallstr.names]; exact hasBadTail_append_false (by decide))
        | fixed _ =>
          simp only [Templates.Ssim.resetStmt, hk, StmtSafeFree]
          exact hnb _ (hasBadTail_fieldReadName_false owner f)
        | _ => simp only [Templates.Ssim.resetStmt, hk, StmtSafeFree]; try trivial
      · rcases hs with rfl | rfl | rfl | rfl | rfl
        · trivial
        · trivial
        · trivial
        · simp only [Templates.Ssim.attrStep, Templates.Ssim.dropT, Templates.Ssim.stop, Stmt.block, StmtSafeFree]
          repeat first | constructor | trivial
                       | exact hnb "ssim_skip_ws" (by decide)
                       | exact hnb "ssim_find_ws" (by decide)
                       | exact hnb "span_find_byte" (by decide)
                       | exact hnb (Templates.Ssim.names owner).readField (by
                           dsimp only [Templates.Ssim.names]; exact hasBadTail_append_false (by decide))
        · trivial
    · have hpb := ssim_putBytes_props tag
      simp only [Templates.Ssim.printDef]
      refine stmtSafeFree_blk fun s hs => ?_
      simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with ((⟨f, _, hs⟩ | hs) | ⟨f, _, hs⟩) | rfl
      · cases hk : f.kind with
        | str _ | tail _ | fixed _ =>
          simp only [Templates.Ssim.unsafeCheck, hk, List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl
          · exact hnb "ssim_find_unsafe" (by decide)
          · exact ⟨trivial, trivial⟩
        | _ => simp only [Templates.Ssim.unsafeCheck, hk] at hs; cases hs
      · exact stmtSafeFree_of_noFreeNoCall (List.all_eq_true.mp hpb.2.2 s hs)
      · have hpf := ssim_putBytes_props ([32, 32] ++ f.name ++ [58])
        simp only [Templates.Ssim.printField, List.mem_append] at hs
        rcases hs with hs | hs
        · exact stmtSafeFree_of_noFreeNoCall (List.all_eq_true.mp hpf.2.2 s hs)
        · cases hk : f.kind with
          | bool =>
            simp only [hk, List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with rfl | rfl <;> trivial
          | u8 | u32 | u64 =>
            simp only [hk, List.mem_cons, List.not_mem_nil, or_false] at hs; subst hs
            exact hnb "ssim_put_u64" (by decide)
          | i64 =>
            simp only [hk, List.mem_cons, List.not_mem_nil, or_false] at hs; subst hs
            exact hnb "ssim_put_i64" (by decide)
          | str _ | tail _ | fixed _ =>
            simp only [hk, List.mem_cons, List.not_mem_nil, or_false] at hs; subst hs
            exact hnb "ssim_put_str" (by decide)
      · trivial

/-- 25. `Fconst.defs` -/
theorem fconst_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop}
    (f : Fconst.Fc) (hnb : ∀ nm, hasBadTail nm = false → ¬ Bad nm) :
    BlockOk u8tbl Bad (tagSafe (Fconst.defs f)) := by
  intro fd b hmem
  rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
  simp only [Fconst.defs, List.mem_cons, List.not_mem_nil, or_false] at hfd
  refine ⟨?_, (fun h => by cases h), fun _ => ?_⟩
  · rcases hfd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [Fconst.getEnumDef, Fconst.Fc.fL]
    · simp [Fconst.setEnumDef, Fconst.Fc.fL]
    · simp only [Fconst.toCstrDef, funLoopIdxOk_mk, Bool.and_eq_true, List.all_eq_true,
        stmtLoopVarOk_blk, stmtIdxOk_blk, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨⟨by simp, fun s hs => ?_⟩, fun s hs => ?_⟩
      · rcases hs with (rfl | ⟨c, _, rfl⟩) | rfl
        · rfl
        · have hpb := ssim_putBytes_props c.1; simp [Fconst.nameArm, hpb.1]
        · rfl
      · rcases hs with (rfl | ⟨c, _, rfl⟩) | rfl
        · rfl
        · have hpb := ssim_putBytes_props c.1; simp [Fconst.nameArm, Fconst.Fc.fL, hpb.2.1]
        · rfl
    · simp [Fconst.printDef, Fconst.printSS, Fconst.Fc.asU64, Fconst.Fc.fL]
      split <;> rfl
    · simp only [Fconst.setStrptrMaybeDef, funLoopIdxOk_mk, Bool.and_eq_true, List.all_eq_true,
        stmtLoopVarOk_blk, stmtIdxOk_blk, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨⟨(fun _ h => by cases h), fun s hs => ?_⟩, fun s hs => ?_⟩
      · rcases hs with ⟨c, _, rfl⟩ | rfl <;> rfl
      · rcases hs with ⟨c, _, rfl⟩ | rfl
        · simp [Fconst.valArm, Fconst.Fc.fL, exprIdxOk_isBytes (by rfl : exprIdxOk (.rd (.var "s")) = true) c.1]
        · rfl
    · simp [Fconst.setStrptrDef, Fconst.setStrptrSS]
    · unfold Fconst.readStrptrMaybeDef
      simp only [funLoopIdxOk_mk, stmtLoopVarOk_blk, stmtIdxOk_blk]
      cases hft : (f.ty == .u64) <;>
        (simp [hft, Templates.Ssim.numBody, Templates.Ssim.rowFld]; repeat first | constructor | rfl)
  · rcases hfd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [Fconst.getEnumDef, blk, Stmt.block, StmtSafeFree]
    · simp [Fconst.setEnumDef, blk, Stmt.block, StmtSafeFree]
    · simp only [Fconst.toCstrDef]
      refine stmtSafeFree_blk fun s hs => ?_
      simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with (rfl | ⟨c, _, rfl⟩) | rfl
      · trivial
      · have hpb := ssim_putBytes_props c.1
        refine stmtSafeFree_when fun t ht => ?_
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with ht | rfl
        · exact stmtSafeFree_of_noFreeNoCall (List.all_eq_true.mp hpb.2.2 t ht)
        · trivial
      · trivial
    · simp only [Fconst.printDef, Fconst.printSS, Fconst.Fc.fn, blk, when, callTo, Stmt.when, Stmt.block, StmtSafeFree]
      exact ⟨hnb _ (hasBadTail_tag_false _ "ToCstr"), ⟨hnb "ssim_put_u64" (by decide), trivial⟩, trivial⟩
    · simp only [Fconst.setStrptrMaybeDef]
      refine stmtSafeFree_blk fun s hs => ?_
      simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with ⟨c, _, rfl⟩ | rfl
      · simp [Fconst.valArm, when, Stmt.when, Stmt.block, blk, StmtSafeFree]
      · trivial
    · simp only [Fconst.setStrptrDef, Fconst.setStrptrSS, Fconst.Fc.fn, blk, when, call, callTo, Stmt.when, Stmt.block, StmtSafeFree]
      exact ⟨hnb _ (hasBadTail_tag_false _ "SetStrptrMaybe"), ⟨hnb _ (hasBadTail_tag_false _ "SetEnum"), trivial⟩⟩
    · simp only [Fconst.readStrptrMaybeDef, Fconst.Fc.fn, Templates.Ssim.numBody, blk, when, callTo, Stmt.when, Stmt.block, StmtSafeFree, List.cons_append, List.nil_append]
      split <;>
        (simp only [Stmt.block, StmtSafeFree];
         repeat first | constructor | trivial
                      | exact hnb "span_parse_u64_ok" (by decide)
                      | exact hnb "span_parse_u64" (by decide)
                      | exact hnb _ (hasBadTail_tag_false _ "SetStrptrMaybe"))

/-- 26. `T5b.funs` (`Fd`, `Ns`, `Sb`) -/
theorem t5b_fd_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop}
    (q : T5b.Fd) (hnb : ∀ nm, hasBadTail nm = false → ¬ Bad nm) :
    BlockOk u8tbl Bad (tagSafe q.funs) := by
  intro fd b hmem
  rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
  simp only [T5b.Fd.funs, List.mem_cons, List.not_mem_nil, or_false] at hfd
  refine ⟨?_, (fun h => by cases h), fun _ => ?_⟩
  · rcases hfd with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [T5b.getScaleDef]
    · cases hs : q.signed <;> simp [T5b.getIntDef, T5b.rowF, hs]
    · cases hs : q.signed <;> cases hf : q.fixed <;>
        (cases ht : (q.t == .u64) <;>
          simp [T5b.printDef, T5b.printLocals, T5b.printSign, T5b.printRest, T5b.putAt, T5b.u8l, T5b.Fd.val, T5b.rowF, hs, hf, ht])
    · simp [T5b.readOkDef, T5b.readLocals, T5b.readScan, T5b.readByte, T5b.addDigit, T5b.u8l]
    · cases hs : q.signed <;> cases ht : (q.t == .u64) <;>
        simp [T5b.readValDef, T5b.readLocals, T5b.readScan, T5b.readByte, T5b.addDigit, T5b.u8l, hs, ht]
    · simp [T5b.readDef, T5b.rowF]
  · rcases hfd with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [T5b.getScaleDef, StmtSafeFree]
    · simp [T5b.getIntDef, StmtSafeFree]
    · cases hs : q.signed <;> cases hf : q.fixed <;>
        (simp only [T5b.printDef, T5b.printSign, T5b.printRest, T5b.putAt, blk, when, callTo,
          Stmt.when, Stmt.block, StmtSafeFree, List.append_assoc, List.cons_append, List.nil_append,
          hs, hf, ite_true, Bool.false_eq_true, ite_false];
         repeat first | constructor | trivial | exact hnb "ssim_put_u64" (by decide))
    · simp [T5b.readOkDef, T5b.readScan, T5b.readByte, T5b.addDigit, blk, when, ifte, Stmt.when, Stmt.block, StmtSafeFree]
    · simp [T5b.readValDef, T5b.readScan, T5b.readByte, T5b.addDigit, blk, when, ifte, Stmt.when, Stmt.block, StmtSafeFree]
    · simp only [T5b.readDef, T5b.Fd.fn, blk, when, callTo, Stmt.when, Stmt.block, StmtSafeFree]
      exact ⟨hnb _ (hasBadTail_tag_false _ "ReadOk"), ⟨⟨hnb _ (hasBadTail_tag_false _ "ReadVal"), trivial⟩, trivial⟩, trivial⟩

theorem t5b_ns_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop}
    (z : T5b.Ns) (hnb : ∀ nm, hasBadTail nm = false → ¬ Bad nm) :
    BlockOk u8tbl Bad (tagSafe z.funs) := by
  intro fd b hmem
  rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
  simp only [T5b.Ns.funs, List.mem_cons, List.not_mem_nil, or_false] at hfd
  refine ⟨?_, (fun h => by cases h), fun _ => ?_⟩
  · rcases hfd with rfl | rfl | rfl | rfl | rfl
    · cases htz : (z.t == .u64) <;>
        (simp [T5b.getnumDef, T5b.Ns.span, T5b.Ns.ofV, Templates.Ssim.strSpan, Templates.Ssim.rowFld, htz];
         repeat first | constructor | rfl)
    · cases htz : (z.t == .u32) <;>
        (simp [T5b.getnumOkDef, htz, T5b.Ns.span, T5b.rowF, T5b.u8l, Templates.Ssim.strSpan, Templates.Ssim.rowFld];
         repeat first | constructor | rfl)
    · cases htz : (z.t == .u64) <;> simp [T5b.geti64Def, htz]
    · simp [T5b.getnumDfltDef]
    · cases hs : z.signed <;> simp [T5b.setnumDef, T5b.rowF, T5b.u8l, hs]
  · rcases hfd with rfl | rfl | rfl | rfl | rfl
    · simp only [T5b.getnumDef, T5b.Ns.parseFn, blk, callTo, Stmt.block, StmtSafeFree]
      cases hs : z.signed <;> simp only [hs, ite_true, Bool.false_eq_true, ite_false]
      · exact ⟨hnb "span_parse_u64" (by decide), trivial⟩
      · exact ⟨hnb "span_parse_i64" (by decide), trivial⟩
    · cases htz : (z.t == .u32) <;>
        (simp only [T5b.getnumOkDef, htz, T5b.Ns.okFn, blk, when, callTo, Stmt.when, Stmt.block,
          StmtSafeFree, List.cons_append, List.nil_append, ite_true, Bool.false_eq_true, ite_false];
         cases hs : z.signed <;> simp only [hs, ite_true, Bool.false_eq_true, ite_false] <;>
           repeat first | constructor | trivial
                        | exact hnb "span_parse_u64_ok" (by decide)
                        | exact hnb "span_parse_i64_ok" (by decide)
                        | exact hnb "span_parse_u64" (by decide))
    · simp only [T5b.geti64Def, T5b.Ns.fn, blk, callTo, Stmt.block, StmtSafeFree]
      exact ⟨hnb _ (hasBadTail_tag_false _ "Getnum"), trivial⟩
    · simp only [T5b.getnumDfltDef, T5b.Ns.fn, blk, callTo, Stmt.block, StmtSafeFree]
      exact ⟨hnb _ (hasBadTail_tag_false _ "GetnumOk"), hnb _ (hasBadTail_tag_false _ "Getnum"), trivial⟩
    · cases hs : z.signed <;> simp [T5b.setnumDef, hs, blk, when, Stmt.when, Stmt.block, StmtSafeFree]

theorem t5b_sb_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop}
    (sb : T5b.Sb) (hnb : ∀ nm, hasBadTail nm = false → ¬ Bad nm) :
    BlockOk u8tbl Bad (tagSafe sb.funs) := by
  intro fd b hmem
  rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
  simp only [T5b.Sb.funs, List.mem_cons, List.not_mem_nil, or_false] at hfd
  rcases hfd with rfl | rfl
  · refine ⟨?_, (fun h => by cases h), fun _ => ?_⟩
    · simp only [T5b.get2Def, T5b.pathLocals, funLoopIdxOk_mk, Bool.and_eq_true, List.all_eq_true,
        stmtLoopVarOk_blk, stmtIdxOk_blk, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨⟨by simp, fun s hs => ?_⟩, fun s hs => ?_⟩
      · rcases hs with ((rfl | rfl) | ⟨⟨c, fr, tr⟩, _, hs⟩) | rfl
        · rfl
        · rfl
        · simp only [T5b.stepS, List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl <;> (cases fr <;> cases tr <;> simp)
        · rfl
      · rcases hs with ((rfl | rfl) | ⟨⟨c, fr, tr⟩, _, hs⟩) | rfl
        · rfl
        · rfl
        · simp only [T5b.stepS, List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl <;> (cases fr <;> cases tr <;> simp [T5b.u8l])
        · rfl
    · simp only [T5b.get2Def]
      refine stmtSafeFree_blk fun s hs => ?_
      simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with ((rfl | rfl) | ⟨⟨c, fr, tr⟩, _, hs⟩) | rfl
      · trivial
      · trivial
      · simp only [T5b.stepS, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl
        · trivial
        · simp [blk, when, Stmt.when, Stmt.block, StmtSafeFree]
        · cases tr <;> trivial
      · trivial
  · exact ⟨by simp [T5b.getDef, Templates.Ssim.strSpan, Templates.Ssim.rowFld]; rfl,
      (fun h => by cases h),
      fun _ => by
        simp only [T5b.getDef, T5b.Sb.fn, blk, callTo, Stmt.block, StmtSafeFree]
        exact ⟨hnb _ (hasBadTail_tag_false _ "Get2"), trivial⟩⟩

theorem t5b_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop}
    (d : Dmmeta.Db) (hnb : ∀ nm, hasBadTail nm = false → ¬ Bad nm) :
    BlockOk u8tbl Bad (tagSafe (T5b.funs d)) := by
  unfold T5b.funs
  simp only [tagSafe, List.map_append]
  refine blockOk_append (blockOk_append ?_ ?_) ?_
  · rw [List.map_flatMap]; exact blockOk_flatMap fun q _ => t5b_fd_blockOk q hnb
  · rw [List.map_flatMap]; exact blockOk_flatMap fun z _ => t5b_ns_blockOk z hnb
  · rw [List.map_flatMap]; exact blockOk_flatMap fun sb _ => t5b_sb_blockOk sb hnb

/-- 27. `Alias.readDef` and `Init.initDef` -/
theorem aliasRead_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop}
    (a : Alias.Al) (hnb : ∀ nm, hasBadTail nm = false → ¬ Bad nm) :
    BlockOk u8tbl Bad (tagSafe [Alias.readDef a]) := by
  intro fd b hmem
  rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hfd; subst hfd
  exact ⟨by simp [Alias.readDef], (fun h => by cases h), fun _ => by
    simp only [Alias.readDef, Alias.srcRead, blk, callTo, Stmt.block, StmtSafeFree]
    exact ⟨hnb _ (hasBadTail_append_false (a := s!"{a.c.owner}_{a.src}") (suf := "_ReadStrptrMaybe") (by decide)), trivial⟩⟩

theorem init_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop} (q : Init.In) :
    BlockOk u8tbl Bad (tagSafe [Init.initDef q]) := by
  intro fd b hmem
  rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hfd; subst hfd
  refine ⟨?_, (fun h => by cases h), fun _ => ?_⟩
  · have hli : funLoopIdxOk (q.c.fnP "Init" [] none [] (Init.body q)) = true := by
      simp only [funLoopIdxOk_fnP, Bool.and_eq_true, List.all_eq_true, Init.body, List.mem_map]
      refine ⟨⟨(fun _ h => by cases h), fun _ h => ?_⟩, fun _ h => ?_⟩
      · rcases h with ⟨⟨_, _, _⟩, _, rfl⟩; rfl
      · rcases h with ⟨⟨_, _, _⟩, _, rfl⟩; simp
    exact hli
  · simp only [Init.initDef, FieldCtx.fnP]
    refine stmtSafeFree_blk fun s hs => ?_
    simp only [Init.body, List.mem_map] at hs
    rcases hs with ⟨⟨_, _, _⟩, _, rfl⟩; trivial

/-- 28. `Msgs.defs` and `Kafka.defs` -/
theorem exprIdxOk_msgs_presentE (g : Msgs.Mg) (op : Msgs.Op) :
    exprIdxOk (Msgs.presentE g op) = true := by
  unfold Msgs.presentE
  cases op.clen <;> simp [Msgs.Lf.wide, Msgs.Op.lv, Msgs.rowL]

theorem msgs_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop}
    (g : Msgs.Mg) (hnb : ∀ nm, hasBadTail nm = false → ¬ Bad nm) :
    BlockOk u8tbl Bad (tagSafe (Msgs.defs g)) := by
  intro fd b hmem
  rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
  simp only [Msgs.defs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hfd
  rcases hfd with rfl | hfd
  · exact ⟨by simp [Msgs.lenDef, Msgs.rowL]; split <;> rfl, (fun h => by cases h),
      fun _ => by simp [Msgs.lenDef, blk, Stmt.block, StmtSafeFree]⟩
  · cases ho : g.opt with
    | none => rw [ho] at hfd; cases hfd
    | some op =>
      rw [ho] at hfd
      have hset : fd ∈ [Msgs.getDef g op, Msgs.printDef g op, Msgs.readDef g op] := by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hfd ⊢
        rcases hfd with (h | h) | h
        · simp [h]
        · split at h <;> simp at h; simp [h]
        · split at h <;> simp at h; simp [h]
      clear hfd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hset
      rcases hset with rfl | rfl | rfl
      · exact ⟨by simp [Msgs.getDef, exprIdxOk_msgs_presentE, Msgs.Op.lv, Msgs.rowL], (fun h => by cases h),
          fun _ => by simp [Msgs.getDef, blk, Stmt.block, StmtSafeFree]⟩
      · exact ⟨by simp [Msgs.printDef, exprIdxOk_msgs_presentE, Msgs.Op.lv, Msgs.rowL], (fun h => by cases h),
          fun _ => by
            simp only [Msgs.printDef, Templates.Ssim.names, blk, when, callTo, Stmt.when, Stmt.block, StmtSafeFree]
            exact ⟨⟨hnb _ (hasBadTail_append_false (by decide)), trivial⟩, trivial⟩⟩
      · exact ⟨by simp [Msgs.readDef, Msgs.Op.lv, Msgs.rowL], (fun h => by cases h),
          fun _ => by
            simp only [Msgs.readDef, Templates.Ssim.names, blk, when, callTo, Stmt.when, Stmt.block, StmtSafeFree]
            exact ⟨hnb _ (hasBadTail_append_false (by decide)), ⟨trivial, trivial⟩, trivial⟩⟩

theorem exprIdxOk_kafka_verE (lo : Nat) (hi : Option Nat) : exprIdxOk (Kafka.verE lo hi) = true := by
  unfold Kafka.verE; cases lo <;> cases hi <;> simp

theorem kafka_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop} (k : Kafka.Kc) :
    BlockOk u8tbl Bad (tagSafe (Kafka.defs k)) := by
  intro fd b hmem
  rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
  simp only [Kafka.defs, List.mem_cons, List.not_mem_nil, or_false] at hfd
  rcases hfd with rfl | rfl
  · refine ⟨?_, (fun h => by cases h), fun _ => ?_⟩
    · simp only [Kafka.encodeDef, Kafka.sizeSS, funLoopIdxOk_mk, Bool.and_eq_true, List.all_eq_true,
        stmtLoopVarOk_blk, stmtIdxOk_blk, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨⟨by simp, fun s hs => ?_⟩, fun s hs => ?_⟩
      · rcases hs with (((rfl | ⟨f, _, rfl⟩) | (rfl | rfl)) | ⟨f, _, rfl⟩) | rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · simp only [Kafka.encF, stmtLoopVarOk_when, List.all_eq_true, List.mem_flatMap]
          intro t ⟨_, _, ht⟩; simp only [Kafka.putB, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl <;> rfl
        · rfl
      · rcases hs with (((rfl | ⟨f, _, rfl⟩) | (rfl | rfl)) | ⟨f, _, rfl⟩) | rfl
        · simp [exprIdxOk_kafka_verE]
        · simp [Kafka.sizeS, exprIdxOk_kafka_verE]
        · simp
        · rfl
        · simp only [Kafka.encF, stmtIdxOk_when, exprIdxOk_kafka_verE, Bool.true_and, List.all_eq_true, List.mem_flatMap]
          intro t ⟨j, _, ht⟩; simp only [Kafka.putB, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · cases ht : f.ty <;> simp [Kafka.byteE, ht]
          · rfl
        · rfl
    · simp only [Kafka.encodeDef, Kafka.sizeSS]
      refine stmtSafeFree_blk fun s hs => ?_
      simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with (((rfl | ⟨f, _, rfl⟩) | (rfl | rfl)) | ⟨f, _, rfl⟩) | rfl
      · exact ⟨trivial, trivial⟩
      · exact ⟨trivial, trivial⟩
      · exact ⟨trivial, trivial⟩
      · trivial
      · refine stmtSafeFree_when fun t ht => ?_
        simp only [List.mem_flatMap] at ht
        rcases ht with ⟨_, _, ht⟩; simp only [Kafka.putB, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl <;> trivial
      · trivial
  · refine ⟨?_, (fun h => by cases h), fun _ => ?_⟩
    · simp only [Kafka.decodeDef, Kafka.sizeSS, funLoopIdxOk_mk, Bool.and_eq_true, List.all_eq_true,
        stmtLoopVarOk_blk, stmtIdxOk_blk, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨⟨by simp, fun s hs => ?_⟩, fun s hs => ?_⟩
      · rcases hs with (((rfl | ⟨f, _, rfl⟩) | rfl) | ⟨f, _, rfl⟩) | rfl
        · rfl
        · rfl
        · rfl
        · simp only [Kafka.decF, stmtLoopVarOk_when, List.all_eq_true, List.mem_append, List.mem_flatMap,
            List.mem_cons, List.not_mem_nil, or_false]
          intro t ht
          rcases ht with (rfl | ⟨_, _, ht⟩) | rfl
          · rfl
          · simp only [Kafka.getB, List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl <;> rfl
          · rfl
        · rfl
      · rcases hs with (((rfl | ⟨f, _, rfl⟩) | rfl) | ⟨f, _, rfl⟩) | rfl
        · simp [exprIdxOk_kafka_verE]
        · simp [Kafka.sizeS, exprIdxOk_kafka_verE]
        · simp
        · simp only [Kafka.decF, stmtIdxOk_when, exprIdxOk_kafka_verE, Bool.true_and, List.all_eq_true,
            List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
          intro t ht
          rcases ht with (rfl | ⟨_, _, ht⟩) | rfl
          · rfl
          · simp only [Kafka.getB, List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl <;> simp
          · simp
        · rfl
    · simp only [Kafka.decodeDef, Kafka.sizeSS]
      refine stmtSafeFree_blk fun s hs => ?_
      simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with (((rfl | ⟨f, _, rfl⟩) | rfl) | ⟨f, _, rfl⟩) | rfl
      · exact ⟨trivial, trivial⟩
      · exact ⟨trivial, trivial⟩
      · exact ⟨trivial, trivial⟩
      · refine stmtSafeFree_when fun t ht => ?_
        simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with (rfl | ⟨_, _, ht⟩) | rfl
        · trivial
        · simp only [Kafka.getB, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl <;> trivial
        · trivial
      · trivial

/-- 29. `SsimLoad.funs` -/
theorem ssimLoad_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop}
    (root : Ident) (ls : List SsimLoad.Ld)
    (hnb : ∀ nm, hasBadTail nm = false → ¬ Bad nm)
    (hld : ∀ l ∈ ls, ¬ Bad l.al ∧ ¬ Bad l.del ∧ (∀ x, l.xm = some x → ¬ Bad x)) :
    BlockOk u8tbl Bad (tagSafe (SsimLoad.funs root ls)) := by
  intro fd b hmem
  rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
  simp only [SsimLoad.funs, List.mem_append, List.mem_filterMap, List.mem_map, List.mem_filter] at hfd
  rcases hfd with (⟨l, hl, hopt⟩ | ⟨l, ⟨hl, _⟩, rfl⟩) | hdisp
  · cases hcp : l.cp with
    | none => rw [hcp] at hopt; cases hopt
    | some fs =>
      rw [hcp] at hopt; simp only [Option.map_some, Option.some.injEq] at hopt; subst hopt
      have hcpP := ccmp_copySS_props fs
      obtain ⟨hal, hdel, hxm⟩ := hld l hl
      refine ⟨?_, (fun h => by cases h), fun _ => ?_⟩
      · cases hx : l.xm <;> simp [SsimLoad.insMDef, SsimLoad.insMSS, SsimLoad.xrefSS, SsimLoad.tailSS, hx, hcpP.1, hcpP.2.1]
      · simp only [SsimLoad.insMDef, SsimLoad.insMSS]
        refine stmtSafeFree_blk fun s hs => ?_
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with (((rfl | hs) | rfl) | hs) | hs
        · exact hal
        · exact stmtSafeFree_of_noFreeNoCall (List.all_eq_true.mp hcpP.2.2 s hs)
        · trivial
        · cases hx : l.xm with
          | none => rw [SsimLoad.xrefSS, hx] at hs; cases hs
          | some x =>
            rw [SsimLoad.xrefSS, hx] at hs
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; subst hs
            exact ⟨hxm x hx, trivial⟩
        · simp only [SsimLoad.tailSS, List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl
          · exact ⟨⟨hdel, trivial⟩, trivial⟩
          · trivial
  · obtain ⟨hal, hdel, hxm⟩ := hld l hl
    refine ⟨?_, (fun h => by cases h), fun _ => ?_⟩
    · cases hx : l.xm <;> simp [SsimLoad.insDef, SsimLoad.insSS, SsimLoad.xrefSS, SsimLoad.tailSS, hx]
    · simp only [SsimLoad.insDef, SsimLoad.insSS]
      refine stmtSafeFree_blk fun s hs => ?_
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with ((rfl | rfl) | hs) | hs
      · exact hal
      · exact hnb _ (by dsimp only [Templates.Ssim.names]; exact hasBadTail_append_false (by decide))
      · cases hx : l.xm with
        | none => rw [SsimLoad.xrefSS, hx] at hs; cases hs
        | some x =>
          rw [SsimLoad.xrefSS, hx] at hs
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; subst hs
          exact ⟨hxm x hx, trivial⟩
      · simp only [SsimLoad.tailSS, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · exact ⟨⟨hdel, trivial⟩, trivial⟩
        · trivial
  · split at hdisp <;> simp at hdisp; subst hdisp
    refine ⟨?_, (fun h => by cases h), fun _ => ?_⟩
    · simp only [SsimLoad.dispDef, funLoopIdxOk_mk, Bool.and_eq_true, List.all_eq_true,
        stmtLoopVarOk_blk, stmtIdxOk_blk, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨⟨fun l hl => ?_, fun s hs => ?_⟩, fun s hs => ?_⟩
      · rcases hl with (rfl | rfl | rfl | rfl) | ⟨_, _, rfl⟩ <;> rfl
      · rcases hs with (hs | ⟨_, _, rfl⟩) | rfl
        · simp only [SsimLoad.headSS, List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl | rfl <;> rfl
        · rfl
        · rfl
      · rcases hs with (hs | ⟨_, _, rfl⟩) | rfl
        · simp only [SsimLoad.headSS, List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl | rfl <;> simp <;> rfl
        · simp [SsimLoad.arm, exprIdxOk_isBytes (by rfl : exprIdxOk (.rd (.var "_a")) = true)]
        · rfl
    · simp only [SsimLoad.dispDef]
      refine stmtSafeFree_blk fun s hs => ?_
      simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with (hs | ⟨l, _, rfl⟩) | rfl
      · simp only [SsimLoad.headSS, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl
        · exact hnb "ssim_skip_ws" (by decide)
        · trivial
        · exact hnb "ssim_find_ws" (by decide)
        · trivial
      · simp only [SsimLoad.arm, SsimLoad.Ld.fn, when, Stmt.when, blk, Stmt.block, callTo, StmtSafeFree]
        exact ⟨⟨hnb _ (hasBadTail_tag_false _ "InsertStrptrMaybe"), trivial⟩, trivial⟩
      · trivial

/-- 30. `Fcmp` and `CcmpS` -/
theorem fcmpFuns_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop}
    (fs : List Fcmp.Fc) (need : Bool)
    (hnb : ∀ nm, hasBadTail nm = false → ¬ Bad nm) :
    BlockOk u8tbl Bad (tagSafe (fcmpFuns fs need)) := by
  intro fd b hmem
  rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
  unfold fcmpFuns at hfd
  split at hfd
  · cases hfd
  · simp only [List.mem_cons, List.mem_flatMap] at hfd
    rcases hfd with rfl | ⟨f, _, hfd⟩
    · exact ⟨by simp [Fcmp.cmpDef, Fcmp.cmpBody, Fcmp.stepSS, Fcmp.foldS, Fcmp.setv, Fcmp.u8l],
        (fun h => by cases h),
        fun _ => by simp [Fcmp.cmpDef, Fcmp.cmpBody, Fcmp.stepSS, Fcmp.foldS, Fcmp.setv, blk, Stmt.block, StmtSafeFree]⟩
    · simp only [Fcmp.defs, List.mem_cons, List.not_mem_nil, or_false] at hfd
      rcases hfd with rfl | rfl
      · exact ⟨by simp [Fcmp.fcmpDef, Fcmp.fieldDef, Fcmp.callS, Fcmp.strOf], (fun h => by cases h),
          fun _ => by
            simp only [Fcmp.fcmpDef, Fcmp.fieldDef, Fcmp.callS, blk, callTo, Stmt.block, StmtSafeFree]
            exact ⟨hnb "span_cmp" (by decide), trivial⟩⟩
      · exact ⟨by simp [Fcmp.fltDef, Fcmp.fieldDef, Fcmp.callS, Fcmp.strOf, Fcmp.u8l], (fun h => by cases h),
          fun _ => by
            simp only [Fcmp.fltDef, Fcmp.fieldDef, Fcmp.callS, blk, callTo, Stmt.block, StmtSafeFree]
            exact ⟨hnb "span_cmp" (by decide), trivial⟩⟩

theorem exprIdxOk_ccmpS_ltF (sw : Bool) (x : Ident × CcmpS.FK) : exprIdxOk (CcmpS.ltF sw x) = true := by
  rcases x with ⟨f, fk⟩; cases fk <;> cases sw <;> simp [CcmpS.ltF, Ccmp.fv, Fcmp.u8l]

theorem exprIdxOk_ccmpS_eqF (x : Ident × CcmpS.FK) : exprIdxOk (CcmpS.eqF x) = true := by
  rcases x with ⟨f, fk⟩; cases fk <;> simp [CcmpS.eqF, Ccmp.fv, Fcmp.u8l]

theorem exprIdxOk_ccmpS_cmpE : ∀ fs, exprIdxOk (CcmpS.cmpE fs) = true
  | [] => rfl
  | x :: fs => by simp [CcmpS.cmpE, Fcmp.u8l, exprIdxOk_ccmpS_ltF, exprIdxOk_ccmpS_cmpE fs]

theorem exprIdxOk_ccmpS_eqE : ∀ fs, exprIdxOk (CcmpS.eqE fs) = true
  | [] => rfl
  | x :: fs => by simp [CcmpS.eqE, exprIdxOk_ccmpS_eqF, exprIdxOk_ccmpS_eqE fs]

theorem exprIdxOk_ccmpS_ltE (sw : Bool) : ∀ fs, exprIdxOk (CcmpS.ltE sw fs) = true
  | [] => rfl
  | x :: fs => by simp [CcmpS.ltE, exprIdxOk_ccmpS_ltF, exprIdxOk_ccmpS_eqF, exprIdxOk_ccmpS_ltE sw fs]

theorem ccmpS_slocals_ok : ∀ fs, (CcmpS.slocals fs).all (fun l => exprIdxOk l.init) = true
  | [] => rfl
  | (_, .val _) :: fs => ccmpS_slocals_ok fs
  | (_, .str _) :: fs => by simp [CcmpS.slocals, ccmpS_slocals_ok fs]

theorem ccmpS_callsSS_props {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop}
    (hcmp : ¬ Bad "span_cmp") : ∀ fs,
    (CcmpS.callsSS fs).all stmtLoopVarOk = true ∧
    (CcmpS.callsSS fs).all stmtIdxOk = true ∧
    (∀ s ∈ CcmpS.callsSS fs, StmtSafeFree u8tbl Bad s)
  | [] => ⟨rfl, rfl, fun _ h => by cases h⟩
  | (_, .val _) :: fs => ccmpS_callsSS_props (u8tbl := u8tbl) hcmp fs
  | (_, .str _) :: fs => by
    have ih := ccmpS_callsSS_props (u8tbl := u8tbl) hcmp fs
    refine ⟨by simp [CcmpS.callsSS, ih.1], by simp [CcmpS.callsSS, Fcmp.strOf, ih.2.1], fun s hs => ?_⟩
    simp only [CcmpS.callsSS, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact hcmp
    · exact ih.2.2 s hs

theorem ccmpS_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop}
    (cs : CcmpS.Cs) (hnb : ∀ nm, hasBadTail nm = false → ¬ Bad nm) :
    BlockOk u8tbl Bad (tagSafe (CcmpS.funs cs)) := by
  intro fd b hmem
  rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
  have hcalls := ccmpS_callsSS_props (u8tbl := u8tbl) (hnb "span_cmp" (by decide)) cs.fs
  have hmemSet : fd ∈ [CcmpS.cmpDef cs, CcmpS.eqDef cs, CcmpS.ltDef cs, CcmpS.minDef cs, CcmpS.maxDef cs] := by
    simp only [CcmpS.funs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hfd ⊢
    rcases hfd with (h | h) | h
    · rcases h with h | h <;> simp [h]
    · split at h <;> simp at h; simp [h]
    · split at h <;> simp at h; rcases h with h | h <;> simp [h]
  clear hfd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmemSet
  refine ⟨?_, (fun h => by cases h), fun _ => ?_⟩
  · repeat' (rcases hmemSet with rfl | hmemSet)
    all_goals
      try subst hmemSet
      simp [CcmpS.cmpDef, CcmpS.eqDef, CcmpS.ltDef, CcmpS.minDef, CcmpS.maxDef, CcmpS.fn2,
        ccmpS_slocals_ok, hcalls.1, hcalls.2.1, exprIdxOk_ccmpS_cmpE, exprIdxOk_ccmpS_eqE, exprIdxOk_ccmpS_ltE]
  · repeat' (rcases hmemSet with rfl | hmemSet)
    all_goals
      try subst hmemSet
      simp only [CcmpS.cmpDef, CcmpS.eqDef, CcmpS.ltDef, CcmpS.minDef, CcmpS.maxDef, CcmpS.fn2]
      refine stmtSafeFree_blk fun s hs => ?_
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with hs | rfl
      · exact hcalls.2.2 s hs
      · trivial

/-- 31. `SpanLib.defs` and `SsimLib.defs` -/
theorem spanLib_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop} :
    BlockOk u8tbl Bad (tagSafe SpanLib.defs) := by
  intro fd b hmem
  rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
  simp only [SpanLib.defs, List.mem_cons, List.not_mem_nil, or_false] at hfd
  rcases hfd with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨by decide, (fun h => by cases h), fun _ => ?_⟩
    simp only [SpanLib.eqDef, SpanLib.eqBody, SpanLib.findByteDef, SpanLib.findBody,
      SpanLib.parseU64OkDef, SpanLib.parseU64Def, SpanLib.parseI64OkDef, SpanLib.parseI64Def,
      SpanLib.digitsLoop, SpanLib.digitBody, SpanLib.failS, SpanLib.signPrefix, Stmt.block, StmtSafeFree]
    repeat first | constructor | trivial

theorem ssimLib_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop}
    (hnb : ∀ nm, hasBadTail nm = false → ¬ Bad nm) :
    BlockOk u8tbl Bad (tagSafe SsimLib.defs) := by
  intro fd b hmem
  rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
  simp only [SsimLib.defs, List.mem_cons, List.not_mem_nil, or_false] at hfd
  rcases hfd with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨by decide, (fun h => by cases h), fun _ => ?_⟩
    simp only [SsimLib.skipWsDef, SsimLib.findWsDef, SsimLib.findUnsafeDef, SsimLib.findPDef,
      SsimLib.findPBody, SsimLib.putU64Def, SsimLib.digitStep, SsimLib.putI64Def, SsimLib.putStrDef,
      SsimLib.put1, SsimLib.putAt, Stmt.block, StmtSafeFree]
    repeat first | constructor | trivial | exact hnb "ssim_put_u64" (by decide)

end Emitters

/-! ## 5. Universal `genSchema` Safety Theorem (`genSchema_c17Ok`) -/

/-- Uniform tagging function for one `(ix, em)` produced by `emitField`. -/
def tagEmit (ix : Indexed) (em : Emit) : List (FunDef × Bool) :=
  if ix.field.reftype == .Tary then
    em.funs.map fun fd => (fd, isTaryGrowing ix.ctx fd)
  else if ix.field.reftype == .Delptr then
    em.funs.map fun fd => (fd, fd.name == ix.ctx.fn "Delete")
  else
    tagSafe em.funs

theorem map_fst_tagEmit (ix : Indexed) (em : Emit) :
    (tagEmit ix em).map Prod.fst = em.funs := by
  unfold tagEmit
  split
  · simp [Function.comp_def]
  · split
    · simp [Function.comp_def]
    · exact map_fst_tagSafe em.funs

/-- Helper: `bheapCond` always satisfies `exprIdxOk = true`. -/
theorem exprIdxOk_bheapCond (d : Dmmeta.Db) (ix : Indexed) : exprIdxOk (bheapCond d ix) = true := by
  unfold bheapCond
  cases ha : d.attr? .xref ix.ownerName ix.field.name with
  | none => rfl
  | some a =>
    cases a with
    | xref ic _ =>
      dsimp only
      cases hc : Dmmeta.Cond.parse ic with
      | ok c => exact exprIdxOk_condExpr d ix.field.arg c
      | error _ => rfl
    | _ => rfl

/-- Generic loop invariant for `forIn` on `List` in the `Except` monad. -/
theorem forIn_loop_except_inv {α β ε : Type} (P : β → Prop)
    (orig : List α) (body : α → β → Except ε (ForInStep β)) :
    ∀ (xs : List α) (init : β) (hsub : ∃ bs, bs ++ xs = orig),
      P init →
      (∀ x b b', x ∈ xs → P b → body x b = .ok (.yield b') → P b') →
      (∀ x b b', x ∈ xs → P b → body x b = .ok (.done b') → P b') →
      ∀ {out : β}, List.forIn'.loop orig (fun a _ b => body a b) xs init hsub = .ok out → P out
  | [], init, _, hinit, _, _, _, hrun => by
    dsimp only [List.forIn'.loop, pure, Except.pure] at hrun
    cases hrun; exact hinit
  | x :: xs, init, hsub, hinit, hstep, hdone, out, hrun => by
    dsimp only [List.forIn'.loop, bind, Except.bind] at hrun
    cases hb : body x init with
    | error e => rw [hb] at hrun; cases hrun
    | ok step =>
      rw [hb] at hrun
      cases step with
      | done b' =>
        dsimp only [pure, Except.pure] at hrun
        cases hrun
        exact hdone x init out (List.mem_cons_self ..) hinit hb
      | yield b' =>
        exact forIn_loop_except_inv P orig body xs b'
          (by rcases hsub with ⟨bs, hbs⟩; exact ⟨bs ++ [x], by simpa [List.append_assoc] using hbs⟩)
          (hstep x init b' (List.mem_cons_self ..) hinit hb)
          (fun y b c hy => hstep y b c (List.mem_cons_of_mem _ hy))
          (fun y b c hy => hdone y b c (List.mem_cons_of_mem _ hy))
          hrun

theorem forIn_except_inv {α β ε : Type} (P : β → Prop)
    (xs : List α) (init : β) (body : α → β → Except ε (ForInStep β))
    (hinit : P init)
    (hstep : ∀ x b b', x ∈ xs → P b → body x b = .ok (.yield b') → P b')
    (hdone : ∀ x b b', x ∈ xs → P b → body x b = .ok (.done b') → P b')
    {out : β} (hrun : forIn xs init body = .ok out) : P out :=
  forIn_loop_except_inv P xs body xs init ⟨[], rfl⟩ hinit hstep hdone hrun

theorem forIn_except_inv_bind {α β γ ε : Type} (P : β → Prop)
    (xs : List α) (init : β) (body : α → β → Except ε (ForInStep β)) (k : β → Except ε γ)
    (hinit : P init)
    (hstep : ∀ x b b', x ∈ xs → P b → body x b = .ok (.yield b') → P b')
    (hdone : ∀ x b b', x ∈ xs → P b → body x b = .ok (.done b') → P b')
    {out : γ} (hrun : (forIn xs init body >>= k) = .ok out) :
    ∃ r, P r ∧ k r = .ok out := by
  dsimp only [bind, Except.bind] at hrun
  cases hf : forIn xs init body with
  | error e => rw [hf] at hrun; cases hrun
  | ok r =>
    rw [hf] at hrun
    exact ⟨r, forIn_except_inv P xs init body hinit hstep hdone hf, hrun⟩

/-- Helper: every `XrefIx` produced by `xrefsByElem` has `exprIdxOk x.cond = true`. -/
theorem xrefsByElem_condOk {d : Dmmeta.Db} {ixs : List Indexed} {out : List (Ident × List XrefIx)}
    (h : xrefsByElem d ixs = .ok out) :
    ∀ p ∈ out, ∀ x ∈ p.2, exprIdxOk x.cond = true := by
  unfold xrefsByElem at h
  have ⟨r, hr, hk⟩ := forIn_except_inv_bind
    (fun acc => ∀ p ∈ acc, ∀ x ∈ p.2, exprIdxOk x.cond = true)
    d.attrs [] _ _ (fun _ h => by cases h)
    (by
      intro a acc b' _ hacc hb
      dsimp only [bind, Except.bind, pure, Except.pure] at hb
      cases hd : a.data with
      | xref ic via =>
        rw [hd] at hb; dsimp only at hb
        cases hf : ixs.find? (fun ix => ix.ownerName == a.ctype && ix.field.name == a.field) with
        | none => rw [hf] at hb; cases hb
        | some ix =>
          rw [hf] at hb; dsimp only at hb
          cases hc : Dmmeta.Cond.parse ic with
          | error e => rw [hc] at hb; cases hb
          | ok c =>
            rw [hc] at hb; dsimp only at hb
            cases hvi : via.isEmpty <;> simp only [hvi, ite_true, Bool.false_eq_true, ite_false] at hb
            all_goals
              split at hb
              · simp only [Except.ok.injEq, ForInStep.yield.injEq] at hb; subst hb; exact hacc
              · simp only [Except.ok.injEq, ForInStep.yield.injEq] at hb; subst hb
                intro p hp y hy
                have hxok : exprIdxOk (condExpr d ix.field.arg c) = true := exprIdxOk_condExpr d ix.field.arg c
                split at hp
                · simp only [List.mem_map] at hp
                  rcases hp with ⟨q, hq, rfl⟩
                  split at hy
                  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
                    rcases hy with hy | rfl
                    · exact hacc q hq y hy
                    · exact hxok
                  · exact hacc q hq y hy
                · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
                  rcases hp with hp | rfl
                  · exact hacc p hp y hy
                  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; subst hy; exact hxok
      | _ =>
        rw [hd] at hb; dsimp only at hb; simp only [Except.ok.injEq, ForInStep.yield.injEq] at hb; subst hb; exact hacc)
    (by
      intro a acc b' _ _ hb
      dsimp only [bind, Except.bind, pure, Except.pure] at hb
      cases hd : a.data with
      | xref ic via =>
        rw [hd] at hb; dsimp only at hb
        cases hf : ixs.find? (fun ix => ix.ownerName == a.ctype && ix.field.name == a.field) with
        | none => rw [hf] at hb; cases hb
        | some ix =>
          rw [hf] at hb; dsimp only at hb
          cases hc : Dmmeta.Cond.parse ic with
          | error e => rw [hc] at hb; cases hb
          | ok c =>
            rw [hc] at hb; dsimp only at hb
            cases hvi : via.isEmpty <;> simp only [hvi, ite_true, Bool.false_eq_true, ite_false] at hb
            all_goals split at hb <;> cases hb
      | _ => rw [hd] at hb; dsimp only at hb; cases hb)
    h
  simp only [pure, Except.pure, Except.ok.injEq] at hk; subst hk; exact hr

/-- Helper: every function produced by `Templates.Ssim.gen` belongs to `defsFor owner tag fs` for some arguments. -/
theorem ssim_gen_mem {d : Dmmeta.Db} {fs : List FunDef}
    (h : Templates.Ssim.gen d = .ok fs) :
    ∀ fd ∈ fs, ∃ owner tag flds, fd ∈ Templates.Ssim.defsFor owner tag flds := by
  unfold Templates.Ssim.gen at h
  have ⟨r, hr, hk⟩ := forIn_except_inv_bind
    (fun acc => ∀ fd ∈ acc, ∃ owner tag flds, fd ∈ Templates.Ssim.defsFor owner tag flds)
    d.cfmts [] _ _ (fun _ h => by cases h)
    (by
      intro cn acc b' _ hacc hb
      dsimp only [bind, Except.bind, pure, Except.pure] at hb
      cases hf : d.find? cn with
      | none => rw [hf] at hb; cases hb
      | some c =>
        rw [hf] at hb; dsimp only at hb
        cases hfo : Templates.Ssim.fieldsOf d c with
        | error e => rw [hfo] at hb; cases hb
        | ok flds =>
          rw [hfo] at hb; dsimp only at hb
          split at hb
          · cases hb
          · simp only [Except.ok.injEq, ForInStep.yield.injEq] at hb; subst hb
            intro fd hfd
            rcases List.mem_append.mp hfd with h1 | h2
            · exact hacc fd h1
            · exact ⟨Dmmeta.mangle cn, cn.toUTF8.toList, flds, h2⟩)
    (by
      intro cn acc b' _ _ hb
      dsimp only [bind, Except.bind, pure, Except.pure] at hb
      cases hf : d.find? cn with
      | none => rw [hf] at hb; cases hb
      | some c =>
        rw [hf] at hb; dsimp only at hb
        cases hfo : Templates.Ssim.fieldsOf d c with
        | error e => rw [hfo] at hb; cases hb
        | ok flds => rw [hfo] at hb; dsimp only at hb; split at hb <;> cases hb)
    h
  simp only [pure, Except.pure, Except.ok.injEq] at hk; subst hk; exact hr

/-- Helper: `List.mapM` over `Except` preserves length and relates every zipped pair. -/
theorem mapM_except_zip {α β : Type} {f : α → Except String β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys →
      ys.length = xs.length ∧ ∀ p ∈ xs.zip ys, f p.1 = .ok p.2
  | [], ys, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact ⟨rfl, fun _ hp => by cases hp⟩
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, bind, Except.bind] at h
    cases hx : f x with
    | error e => rw [hx] at h; cases h
    | ok y =>
      rw [hx] at h
      cases hxs : xs.mapM f with
      | error e => rw [hxs] at h; cases h
      | ok ys' =>
        rw [hxs] at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        obtain ⟨hlen, hall⟩ := mapM_except_zip hxs
        refine ⟨by simp [hlen], fun p hp => ?_⟩
        simp only [List.zip_cons_cons, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact hx
        · exact hall p hp

/-- Helper: given `xs.mapM f = .ok ys` and `x ∈ xs`, there exists `y` with `(x, y) ∈ xs.zip ys` and `f x = .ok y`. -/
theorem mapM_except_exists {α β : Type} {f : α → Except String β}
    {xs : List α} {ys : List β} (hm : xs.mapM f = .ok ys) {x : α} (hx : x ∈ xs) :
    ∃ y, (x, y) ∈ xs.zip ys ∧ f x = .ok y := by
  obtain ⟨hlen, hall⟩ := mapM_except_zip hm
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hiy : i < ys.length := by omega
  have hmem : (xs[i], ys[i]) ∈ xs.zip ys := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [hlen, hi], by simp⟩
  exact ⟨ys[i], hmem, hall _ hmem⟩

/-- Helper: `Ohash.slotDef c` has `tyHasU8ArrTbl = false` in `buildU8ArrTbl p.structs`. -/
theorem ohash_slot_no_u8 {ss : List StructDef} (hpw : (ss.map StructDef.name).Pairwise (· ≠ ·))
    {c : FieldCtx} (hmem : Ohash.slotDef c ∈ ss) :
    tyHasU8ArrTbl (buildU8ArrTbl ss) (.strct (Ohash.slotS c)) = false := by
  have hfind := buildU8ArrTbl_false_of_no_u8 hpw hmem (fun tbl => by simp [Ohash.slotDef, tyHasU8ArrTbl])
  simp only [tyHasU8ArrTbl, Ohash.slotDef] at hfind ⊢
  rw [hfind]; rfl

/-- Helper: `emitField` for every `(ix, em)` yields `BlockOk` for `tagEmit ix em`. -/
theorem emitField_blockOk {u8tbl : List (Ident × Bool)} {Bad : Ident → Prop}
    {full : Dmmeta.Db} {structs : List StructDef} (hss : StructsSizesOk structs)
    {unxrefOf : Ident → Option Ident} {ix : Indexed} {em : Emit}
    (hem : emitField full structs unxrefOf ix = .ok em)
    (hnb : ∀ nm, hasBadTail nm = false → ¬ Bad nm)
    (hunx : ∀ e u, unxrefOf e = some u → ¬ Bad u)
    (hslot : ix.field.reftype = .Thash → ix.openHash = true →
      Dmmeta.thashStrKey? full ix.ownerName ix.field.name = none →
      tyHasU8ArrTbl u8tbl (.strct (Ohash.slotS ix.ctx)) = false)
    (hself : ∀ fd ∈ em.funs, ix.field.reftype ≠ .Tary → ix.field.reftype ≠ .Delptr → ¬ Bad fd.name) :
    BlockOk u8tbl Bad (tagEmit ix em) := by
  cases hr : ix.field.reftype with
  | Llist =>
    simp only [emitField, hr, Except.ok.injEq] at hem; subst hem
    have ht : tagEmit ix (Llist.emit ix.ctx) = tagSafe (Llist.emit ix.ctx).funs := by simp [tagEmit, hr]
    rw [ht]; exact llist_blockOk ix.ctx hnb
  | Ufind =>
    simp only [emitField, hr, Except.ok.injEq] at hem; subst hem
    have ht : tagEmit ix (Ufind.emit ix.ctx) = tagSafe (Ufind.emit ix.ctx).funs := by simp [tagEmit, hr]
    rw [ht]; exact ufind_blockOk ix.ctx hnb
  | Atree =>
    simp only [emitField, hr, bind, Except.bind] at hem
    cases hat : full.attr? .sortfld ix.ownerName ix.field.name with
    | none => simp [hat] at hem
    | some a =>
      cases a with
      | sortfld ct x | thash ct x _ _ =>
        cases hsf : Dmmeta.scalarField full ct x with
        | none => simp [hat, hsf] at hem
        | some t =>
          simp only [hat, hsf, Except.ok.injEq] at hem; subst hem
          have ht : tagEmit ix (Rbtree.emit ix.ctx (Dmmeta.mangle x) t) = tagSafe (Rbtree.emit ix.ctx (Dmmeta.mangle x) t).funs := by simp [tagEmit, hr]
          rw [ht]; exact rbtree_blockOk ix.ctx (Dmmeta.mangle x) t hnb
      | _ => simp [hat] at hem
  | Rbtree =>
    simp only [emitField, hr, bind, Except.bind] at hem
    cases hat : full.attr? .sortfld ix.ownerName ix.field.name with
    | none => simp [hat] at hem
    | some a =>
      cases a with
      | sortfld ct x | thash ct x _ _ =>
        cases hsf : Dmmeta.scalarField full ct x with
        | none => simp [hat, hsf] at hem
        | some t =>
          simp only [hat, hsf, Except.ok.injEq] at hem; subst hem
          have ht : tagEmit ix (Rbtree.emit ix.ctx (Dmmeta.mangle x) t) = tagSafe (Rbtree.emit ix.ctx (Dmmeta.mangle x) t).funs := by simp [tagEmit, hr]
          rw [ht]; exact rbtree_blockOk ix.ctx (Dmmeta.mangle x) t hnb
      | _ => simp [hat] at hem
  | Bheap =>
    simp only [emitField, hr, bind, Except.bind] at hem
    cases hat : full.attr? .sortfld ix.ownerName ix.field.name with
    | none => simp [hat] at hem
    | some a =>
      cases a with
      | sortfld ct x | thash ct x _ _ =>
        cases hsf : Dmmeta.scalarField full ct x with
        | none => simp [hat, hsf] at hem
        | some t =>
          simp only [hat, hsf, Except.ok.injEq] at hem; subst hem
          have ht : tagEmit ix (Bheap.emitAll ix.ctx (Dmmeta.mangle x) t (bheapCond full ix)) =
              tagSafe (Bheap.emitAll ix.ctx (Dmmeta.mangle x) t (bheapCond full ix)).funs := by simp [tagEmit, hr]
          rw [ht]
          have hnbRes : ¬ Bad (ix.ctx.fn "Reserve") := by
            have hmem : Bheap.reserveDef ix.ctx ∈ (Bheap.emitAll ix.ctx (Dmmeta.mangle x) t (bheapCond full ix)).funs := by
              simp [Bheap.emitAll, Bheap.emit]
            simpa [Bheap.reserveDef] using hself _ hmem (by simp [hr]) (by simp [hr])
          exact bheap_blockOk ix.ctx (Dmmeta.mangle x) t (bheapCond full ix) (exprIdxOk_bheapCond full ix) hnb hnbRes
      | _ => simp [hat] at hem
  | Thash =>
    simp only [emitField, hr, bind, Except.bind] at hem
    cases hsk : Dmmeta.thashStrKey? full ix.ownerName ix.field.name with
    | some p =>
      rw [hsk] at hem; simp only [Except.ok.injEq] at hem; subst hem
      have ht : tagEmit ix (Thash.emitStr ix.ctx (Dmmeta.mangle p.1) (full.thashUnique ix.ownerName ix.field.name)) =
          tagSafe (Thash.emitStr ix.ctx (Dmmeta.mangle p.1) (full.thashUnique ix.ownerName ix.field.name)).funs := by simp [tagEmit, hr]
      rw [ht]
      have hnbAbs : ¬ Bad (ix.ctx.fn "AbsReserve") := by
        have hmem : Thash.absReserveDef ix.ctx ∈ (Thash.emitStr ix.ctx (Dmmeta.mangle p.1) (full.thashUnique ix.ownerName ix.field.name)).funs := by
          simp [Thash.emitStr]
        simpa [Thash.absReserveDef] using hself _ hmem (by simp [hr]) (by simp [hr])
      have hnbRes : ¬ Bad (ix.ctx.fn "Reserve") := by
        have hmem : Thash.reserveDef ix.ctx ∈ (Thash.emitStr ix.ctx (Dmmeta.mangle p.1) (full.thashUnique ix.ownerName ix.field.name)).funs := by
          simp [Thash.emitStr]
        simpa [Thash.reserveDef] using hself _ hmem (by simp [hr]) (by simp [hr])
      exact thashStr_blockOk ix.ctx (Dmmeta.mangle p.1) (full.thashUnique ix.ownerName ix.field.name) hnb hnbAbs hnbRes
    | none =>
      rw [hsk] at hem
      cases hat : full.attr? .thash ix.ownerName ix.field.name with
      | none => simp [hat] at hem
      | some a =>
        cases a with
        | sortfld ct x | thash ct x _ _ =>
          cases hsf : Dmmeta.scalarField full ct x with
          | none => simp [hat, hsf] at hem
          | some t =>
            simp only [hat, hsf] at hem
            cases ho : ix.openHash with
            | true =>
              rw [ho] at hem; simp only [ite_true, Except.ok.injEq] at hem; subst hem
              have ht : tagEmit ix (Ohash.emit ix.ctx (Dmmeta.mangle x) t) = tagSafe (Ohash.emit ix.ctx (Dmmeta.mangle x) t).funs := by simp [tagEmit, hr]
              rw [ht]
              have hnbAbs : ¬ Bad (ix.ctx.fn "AbsReserve") := by
                have hmem : Ohash.absReserveDef ix.ctx ∈ (Ohash.emit ix.ctx (Dmmeta.mangle x) t).funs := by simp [Ohash.emit]
                simpa [Ohash.absReserveDef] using hself _ hmem (by simp [hr]) (by simp [hr])
              have hnbRes : ¬ Bad (ix.ctx.fn "Reserve") := by
                have hmem : Ohash.reserveDef ix.ctx ∈ (Ohash.emit ix.ctx (Dmmeta.mangle x) t).funs := by simp [Ohash.emit]
                simpa [Ohash.reserveDef] using hself _ hmem (by simp [hr]) (by simp [hr])
              exact ohash_blockOk ix.ctx (Dmmeta.mangle x) t (hslot hr ho hsk) hnb hnbAbs hnbRes
            | false =>
              rw [ho] at hem; simp only [Bool.false_eq_true, ite_false, Except.ok.injEq] at hem; subst hem
              have ht : tagEmit ix (Thash.emit ix.ctx (Dmmeta.mangle x) t (full.thashUnique ix.ownerName ix.field.name)) =
                  tagSafe (Thash.emit ix.ctx (Dmmeta.mangle x) t (full.thashUnique ix.ownerName ix.field.name)).funs := by simp [tagEmit, hr]
              rw [ht]
              have hnbAbs : ¬ Bad (ix.ctx.fn "AbsReserve") := by
                have hmem : Thash.absReserveDef ix.ctx ∈ (Thash.emit ix.ctx (Dmmeta.mangle x) t (full.thashUnique ix.ownerName ix.field.name)).funs := by
                  simp [Thash.emit]
                simpa [Thash.absReserveDef] using hself _ hmem (by simp [hr]) (by simp [hr])
              have hnbRes : ¬ Bad (ix.ctx.fn "Reserve") := by
                have hmem : Thash.reserveDef ix.ctx ∈ (Thash.emit ix.ctx (Dmmeta.mangle x) t (full.thashUnique ix.ownerName ix.field.name)).funs := by
                  simp [Thash.emit]
                simpa [Thash.reserveDef] using hself _ hmem (by simp [hr]) (by simp [hr])
              exact thash_blockOk ix.ctx (Dmmeta.mangle x) t (full.thashUnique ix.ownerName ix.field.name) hnb hnbAbs hnbRes
        | _ => simp [hat] at hem
  | Tary =>
    simp only [emitField, hr, Except.ok.injEq] at hem; subst hem
    have ht : tagEmit ix (Tary.emit ix.ctx structs) = tagTary ix.ctx structs := by simp [tagEmit, tagTary, hr]
    rw [ht]; exact tary_blockOk hss ix.ctx hnb
  | Ptrary =>
    simp only [emitField, hr] at hem
    cases hh : full.ptraryHeap ix.ownerName ix.field.name with
    | true =>
      rw [hh] at hem; simp only [ite_true, Except.ok.injEq] at hem; subst hem
      have ht : tagEmit ix (PtraryHeap.emit ix.ctx) = tagSafe (PtraryHeap.emit ix.ctx).funs := by simp [tagEmit, hr]
      rw [ht]
      have hnbRes : ¬ Bad (ix.ctx.fn "Reserve") := by
        have hmem : Ptrary.reserveDef ix.ctx ∈ (PtraryHeap.emit ix.ctx).funs := by simp [PtraryHeap.emit]
        simpa [Ptrary.reserveDef] using hself _ hmem (by simp [hr]) (by simp [hr])
      exact ptraryHeap_blockOk ix.ctx hnb hnbRes
    | false =>
      rw [hh] at hem; simp only [Bool.false_eq_true, ite_false] at hem
      cases hs : sortOf full ix with
      | none =>
        rw [hs] at hem; simp only [Except.ok.injEq] at hem; subst hem
        have ht : tagEmit ix (Ptrary.emit ix.ctx (full.ptraryUnique ix.ownerName ix.field.name)) =
            tagSafe (Ptrary.emit ix.ctx (full.ptraryUnique ix.ownerName ix.field.name)).funs := by simp [tagEmit, hr]
        rw [ht]
        have hnbRes : ¬ Bad (ix.ctx.fn "Reserve") := by
          have hmem : Ptrary.reserveDef ix.ctx ∈ (Ptrary.emit ix.ctx (full.ptraryUnique ix.ownerName ix.field.name)).funs := by
            simp [Ptrary.emit]
          simpa [Ptrary.reserveDef] using hself _ hmem (by simp [hr]) (by simp [hr])
        exact ptrary_blockOk ix.ctx (full.ptraryUnique ix.ownerName ix.field.name) hnb hnbRes
      | some st =>
        rw [hs] at hem; simp only [Except.ok.injEq] at hem; subst hem
        have ht : tagEmit ix { Ptrary.emit ix.ctx (full.ptraryUnique ix.ownerName ix.field.name) with
            funs := (Ptrary.emit ix.ctx (full.ptraryUnique ix.ownerName ix.field.name)).funs ++ Sort.funs st } =
            tagSafe ((Ptrary.emit ix.ctx (full.ptraryUnique ix.ownerName ix.field.name)).funs ++ Sort.funs st) := by simp [tagEmit, hr]
        rw [ht]; simp only [tagSafe, List.map_append]
        have hnbRes : ¬ Bad (ix.ctx.fn "Reserve") := by
          have hmem : Ptrary.reserveDef ix.ctx ∈ (Ptrary.emit ix.ctx (full.ptraryUnique ix.ownerName ix.field.name)).funs ++ Sort.funs st := by
            simp [Ptrary.emit]
          simpa [Ptrary.reserveDef] using hself _ hmem (by simp [hr]) (by simp [hr])
        exact blockOk_append (ptrary_blockOk ix.ctx (full.ptraryUnique ix.ownerName ix.field.name) hnb hnbRes) (sort_blockOk st)
  | Ptr =>
    simp only [emitField, hr, Except.ok.injEq] at hem; subst hem
    split
    · have ht : tagEmit ix (Ptr.emitX ix.ctx) = tagSafe (Ptr.emitX ix.ctx).funs := by simp [tagEmit, hr]
      rw [ht]; exact ptrX_blockOk ix.ctx
    · have ht : tagEmit ix (Ptr.emit ix.ctx) = tagSafe (Ptr.emit ix.ctx).funs := by simp [tagEmit, hr]
      rw [ht]; exact ptr_blockOk ix.ctx
  | Bitfld =>
    simp only [emitField, hr] at hem
    cases hb : bitfldOf full ix with
    | none => rw [hb] at hem; cases hem
    | some bf =>
      rw [hb] at hem; simp only [Except.ok.injEq] at hem; subst hem
      have ht : tagEmit ix (Bitfld.emit bf) = tagSafe (Bitfld.emit bf).funs := by simp [tagEmit, hr]
      rw [ht]; exact bitfld_blockOk bf
  | Charset =>
    simp only [emitField, hr] at hem
    cases hc : charsetOf full ix with
    | none => rw [hc] at hem; cases hem
    | some crs =>
      rw [hc] at hem; simp only [Except.ok.injEq] at hem; subst hem
      have ht : tagEmit ix (Charset.emit ix.ctx crs.2.2) = tagSafe (Charset.emit ix.ctx crs.2.2).funs := by simp [tagEmit, hr]
      rw [ht]; exact charset_blockOk ix.ctx crs.2.2
  | Alias =>
    simp only [emitField, hr] at hem
    cases ha : aliasOf full ix with
    | none => rw [ha] at hem; cases hem
    | some al =>
      rw [ha] at hem; simp only [Except.ok.injEq] at hem; subst hem
      have ht : tagEmit ix (Alias.emit al) = tagSafe (Alias.emit al).funs := by simp [tagEmit, hr]
      rw [ht]; exact alias_blockOk al
  | Delptr =>
    simp only [emitField, hr] at hem
    cases hd : delptrOf full ix with
    | none => rw [hd] at hem; cases hem
    | some q =>
      rw [hd] at hem; simp only [Except.ok.injEq] at hem; subst hem
      have hq : q.c = ix.ctx := by
        unfold delptrOf at hd
        cases hf : full.find? ix.field.arg with
        | none => rw [hf] at hd; cases hd
        | some ct => rw [hf] at hd; simp at hd; rw [← hd]
      have ht : tagEmit ix (Delptr.emit q) = tagDelptr q := by
        have hneT : (Dmmeta.Reftype.Delptr == Dmmeta.Reftype.Tary) = false := rfl
        simp only [tagEmit, tagDelptr, Delptr.emit, hr, hneT, beq_self_eq_true, ite_true,
          Bool.false_eq_true, ite_false, List.map_cons, List.map_nil, hq]
        have h1 : (Delptr.accessDef q).name = q.c.fn "Access" := by simp [Delptr.accessDef]
        have h2 : (Delptr.deleteDef q).name = q.c.fn "Delete" := by simp [Delptr.deleteDef]
        have hne : (q.c.fn "Access" == q.c.fn "Delete") = false := by
          rw [beq_eq_false_iff_ne]
          intro heq
          have ha := hasBadTail_fn_false q.c "Access"
          have hd' := hasBadTail_fn_true q.c "Delete"
          rw [heq, hd'] at ha; cases ha
        rw [← hq, h1, h2, hne, beq_self_eq_true]
      rw [ht]; exact delptr_blockOk q
  | Val =>
    simp only [emitField, hr] at hem
    cases hbs : bitsetOf full ix with
    | none => rw [hbs] at hem; cases hem
    | some bms =>
      rw [hbs] at hem; simp only [Except.ok.injEq] at hem; subst hem
      have ht : tagEmit ix { Bitset.emit bms.1 bms.2 with
          structs := (Bitset.emit bms.1 bms.2).structs ++ [Bitcurs.struct bms.1],
          funs := (Bitset.emit bms.1 bms.2).funs ++ Bitcurs.funs bms.1 } =
          tagSafe ((Bitset.emit bms.1 bms.2).funs ++ Bitcurs.funs bms.1) := by simp [tagEmit, hr]
      rw [ht]; exact bitset_blockOk bms.1 bms.2
  | Tpool =>
    simp only [emitField, hr, Except.ok.injEq] at hem; subst hem
    have ht : tagEmit ix (Tpool.emit ix.ctx structs (unxrefOf ix.ctx.elem)) =
        tagSafe (Tpool.emit ix.ctx structs (unxrefOf ix.ctx.elem)).funs := by simp [tagEmit, hr]
    rw [ht]; exact tpool_blockOk hss ix.ctx (unxrefOf ix.ctx.elem) hnb (hunx ix.ctx.elem)
  | Lary =>
    simp only [emitField, hr, Except.ok.injEq] at hem; subst hem
    have ht : tagEmit ix (Lary.emit ix.ctx structs (unxrefOf ix.ctx.elem)) =
        tagSafe (Lary.emit ix.ctx structs (unxrefOf ix.ctx.elem)).funs := by simp [tagEmit, hr]
    rw [ht]; exact lary_blockOk hss ix.ctx (unxrefOf ix.ctx.elem) hnb (hunx ix.ctx.elem)
  | Inlary =>
    simp only [emitField, hr] at hem
    cases h1 : (full.find? ix.field.arg).bind Dmmeta.Ctype.scalar with
    | some _ =>
      cases h2 : full.inlaryMax? ix.ownerName ix.field.name <;>
        (rw [h1, h2] at hem; simp only [Except.ok.injEq] at hem; subst hem; simp [tagEmit, tagSafe, hr, blockOk_nil])
    | none =>
      cases h2 : full.inlaryMax? ix.ownerName ix.field.name with
      | none => rw [h1, h2] at hem; cases hem
      | some n =>
        rw [h1, h2] at hem
        cases h3 : Inlary.counted? full ix.ownerName ix.field.name with
        | none =>
          rw [h3] at hem; simp only [Except.ok.injEq] at hem; subst hem
          have ht : tagEmit ix (Inlary.emitF ix.ctx n) = tagSafe (Inlary.emitF ix.ctx n).funs := by simp [tagEmit, hr]
          rw [ht]; exact inlaryF_blockOk ix.ctx n
        | some k =>
          cases k with
          | zero =>
            rw [h3] at hem; simp only [Except.ok.injEq] at hem; subst hem
            have ht : tagEmit ix (Inlary.emitV ix.ctx structs n (unxrefOf ix.ctx.elem)) =
                tagSafe (Inlary.emitV ix.ctx structs n (unxrefOf ix.ctx.elem)).funs := by simp [tagEmit, hr]
            rw [ht]; exact inlaryV_blockOk hss ix.ctx n (unxrefOf ix.ctx.elem) hnb (hunx ix.ctx.elem)
          | succ _ => rw [h3] at hem; cases hem
  | Smallstr =>
    simp only [emitField, hr] at hem
    cases hs : full.withBuiltins.smallstr? ix.ownerName ix.field.name with
    | none => rw [hs] at hem; cases hem
    | some r =>
      rcases r with ⟨n, st, pad, strict⟩
      cases st with
      | rpascal =>
        rw [hs] at hem; simp only [Except.ok.injEq] at hem; subst hem
        have h1 : (Dmmeta.Reftype.Smallstr == Dmmeta.Reftype.Tary) = false := rfl
        have h2 : (Dmmeta.Reftype.Smallstr == Dmmeta.Reftype.Delptr) = false := rfl
        simp only [tagEmit, hr, h1, h2, Bool.false_eq_true, ite_false]
        exact smallstr_blockOk _ ix.ctx.owner ix.ctx.fld n
      | _ =>
        rw [hs] at hem; simp only [Except.ok.injEq] at hem; subst hem
        simp [tagEmit, tagSafe, hr, blockOk_nil]
  | Varlen =>
    simp only [emitField, hr] at hem
    cases hrej : Templates.Varlen.reject? full ix.ownerName ix.field with
    | some _ => rw [hrej] at hem; cases hem
    | none =>
      rw [hrej] at hem; simp only [Except.ok.injEq] at hem; subst hem
      have h1 : (Dmmeta.Reftype.Varlen == Dmmeta.Reftype.Tary) = false := rfl
      have h2 : (Dmmeta.Reftype.Varlen == Dmmeta.Reftype.Delptr) = false := rfl
      simp only [tagEmit, hr, h1, h2, Bool.false_eq_true, ite_false]
      exact varlen_blockOk _ ix.ctx.owner ix.ctx.fld _
  | Fbuf =>
    simp only [emitField, hr, bind, Except.bind] at hem
    cases hres : Templates.Fbuf.resolve full ix.ownerName ix.field with
    | error _ => rw [hres] at hem; cases hem
    | ok kni =>
      rw [hres] at hem; simp only [Except.ok.injEq] at hem; subst hem
      have h1 : (Dmmeta.Reftype.Fbuf == Dmmeta.Reftype.Tary) = false := rfl
      have h2 : (Dmmeta.Reftype.Fbuf == Dmmeta.Reftype.Delptr) = false := rfl
      simp only [tagEmit, hr, h1, h2, Bool.false_eq_true, ite_false]
      exact fbuf_blockOk ix.ctx.owner ix.ctx.fld kni.1 kni.2.1 kni.2.2 hnb
  | Opt =>
    simp only [emitField, hr, Except.ok.injEq] at hem; subst hem
    simp [tagEmit, tagSafe, hr, blockOk_nil]
  | _ => simp only [emitField, hr] at hem; cases hem

theorem spanLib_withLib_funs (q : Program) :
    ∃ libFuns : List FunDef, (SpanLib.withLib q).funs = libFuns ++ q.funs ∧
      ∀ fd ∈ libFuns, fd ∈ SpanLib.defs ∨ fd ∈ SsimLib.defs :=
  ⟨_, rfl, fun _ h => Or.inl (List.mem_filter.mp h).1⟩

theorem ssimLib_withLib_funs (q : Program) :
    ∃ libFuns : List FunDef, (SsimLib.withLib q).funs = libFuns ++ q.funs ∧
      ∀ fd ∈ libFuns, fd ∈ SpanLib.defs ∨ fd ∈ SsimLib.defs := by
  unfold SsimLib.withLib
  dsimp only
  obtain ⟨l1, h1, hm1⟩ := spanLib_withLib_funs _
  refine ⟨l1 ++ (SpanLib.defs.filter _ ++ SsimLib.defs.filter _),
    by rw [h1]; simp only [List.append_assoc]; rfl, fun fd hfd => ?_⟩
  simp only [List.mem_append] at hfd
  rcases hfd with h | h | h
  · exact hm1 fd h
  · exact Or.inl (List.mem_filter.mp h).1
  · exact Or.inr (List.mem_filter.mp h).1

set_option maxHeartbeats 800000 in
/-- Helper: `genSchema` decomposes into its `tagged` list with `tagged.map Prod.fst = p.funs` and `BlockOk`. -/
theorem genSchema_blockOk {d0 : Dmmeta.Db} {p : Program}
    (hgen : genSchema d0 = .ok p) (hwf : p.wf = true) :
    ∃ tagged : List (FunDef × Bool),
      tagged.map Prod.fst = p.funs ∧
      BlockOk (buildU8ArrTbl p.structs) (BadOf tagged) tagged := by
  have ⟨hcs, hpwS, hpwF, _⟩ := wf_unpack hwf
  have hssAll : StructsSizesOk p.structs := structsSizesOk_of_checkStructs hcs
  unfold genSchema at hgen
  -- Unpack all early checks and monadic binds in `genSchema`
  simp only [bind, Except.bind, pure, Except.pure] at hgen
  let d := (atreeAsRbtree d0).layoutSorted
  cases hchk : Dmmeta.check d with
  | cons _ _ => rw [hchk] at hgen; cases hgen
  | nil =>
  rw [hchk] at hgen; dsimp only at hgen
  cases hfc : Dmmeta.checkFconsts d.withBuiltins with
  | cons _ _ => rw [hfc] at hgen; cases hgen
  | nil =>
  rw [hfc] at hgen; dsimp only at hgen
  cases hroot : d.root with
  | none => rw [hroot] at hgen; cases hgen
  | some r =>
  rw [hroot] at hgen; dsimp only at hgen
  let full := d.withBuiltins
  generalize hfor1 : (forIn d.ctypes PUnit.unit _ : Except String PUnit) = f1 at hgen
  cases f1 with
  | error _ => cases hgen
  | ok _ =>
  dsimp only at hgen
  let ixs := indexedFields full
  cases hxrefs : xrefsByElem full ixs with
  | error _ => rw [hxrefs] at hgen; cases hgen
  | ok xrefs =>
  rw [hxrefs] at hgen; dsimp only at hgen
  let unxrefOf : Ident → Option Ident := fun e =>
    if xrefs.any (fun p => p.1 == e) then some s!"{e}_Unxref" else none
  let base := Dmmeta.genStructs d
  cases hem0 : ixs.mapM (emitField full base unxrefOf) with
  | error _ => rw [hem0] at hgen; cases hgen
  | ok emits0 =>
  rw [hem0] at hgen; dsimp only at hgen
  let rawStructs := (ixs.zip emits0).foldl (fun ss (ix, em) =>
      Templates.Layout.addFields ix.ctx.elem em.elemFields (Templates.Layout.addFields ix.ctx.owner em.ownerFields ss)) base
  let structs := emits0.flatMap (·.structs) ++ packRowStructs full ixs emits0 base rawStructs
  cases hem : ixs.mapM (emitField full structs unxrefOf) with
  | error _ => rw [hem] at hgen; cases hgen
  | ok emits =>
  rw [hem] at hgen; dsimp only at hgen
  let isPool (ix : Indexed) : Bool := ix.field.reftype == .Tpool || ix.field.reftype == .Lary ||
    (ix.field.reftype == .Inlary && (Inlary.counted? full ix.ownerName ix.field.name).isSome)
  let pools := (ixs.zip emits).filter (fun (ix, _) => isPool ix)
  let rest := (ixs.zip emits).filter (fun (ix, _) => !isPool ix)
  let xfuns := xrefs.flatMap (fun (e, xs) => [xrefMaybeDef e xs, unxrefDef e xs])
  generalize hfor2 : (forIn full.attrs PUnit.unit _ : Except String PUnit) = f2 at hgen
  cases f2 with
  | error _ => cases hgen
  | ok _ =>
  dsimp only at hgen
  cases hssim : Templates.Ssim.gen full with
  | error _ => rw [hssim] at hgen; cases hgen
  | ok ssim =>
  rw [hssim] at hgen; dsimp only at hgen
  let curs := ixs.filterMap (cursEmit full)
  cases hccs : ccmps full with
  | error _ => rw [hccs] at hgen; cases hgen
  | ok ccs =>
  rw [hccs] at hgen; dsimp only at hgen
  let fcs := fconstFields full
  cases hmgs : Msgs.resolve full with
  | error _ => rw [hmgs] at hgen; cases hgen
  | ok mgs =>
  rw [hmgs] at hgen; dsimp only at hgen
  cases hkfs : Kafka.resolve full with
  | error _ => rw [hkfs] at hgen; cases hgen
  | ok kfs =>
  rw [hkfs] at hgen; dsimp only at hgen
  cases hkss : ccmpSs full with
  | error _ => rw [hkss] at hgen; cases hgen
  | ok kss =>
  rw [hkss] at hgen; dsimp only at hgen
  let p0 : Program :=
    { structs := structs ++ curs.flatMap (·.structs)
    , globals := [{ name := rootGlobal r, ty := .strct (Dmmeta.mangle r) }]
    , funs := rest.flatMap (·.2.funs) ++ xfuns ++ pools.flatMap (·.2.funs)
        ++ (cascdels full ixs).filterMap (fun (ix, del) => cascdelDef ix del)
        ++ getOrCreates full ixs
        ++ (lrusOf full ixs).flatMap (fun (_, cfg) => Lru.funs cfg)
        ++ (winmmsOf full ixs).flatMap (fun (_, _, cfg) => Winmm.funs cfg)
        ++ (wheelsOf full ixs).flatMap (fun (_, _, cfg) => Wheel.funs cfg)
        ++ (rangemapsOf full ixs).flatMap (fun (_, cfg) => Rangemap.funs cfg)
        ++ curs.flatMap (·.funs)
        ++ ccs.flatMap Ccmp.funs
        ++ ssim
        ++ fcs.flatMap Fconst.defs
        ++ T5b.funs full
        ++ aliasReaders full ixs
        ++ (inits full).map Init.initDef
        ++ mgs.flatMap Msgs.defs ++ kfs.flatMap Kafka.defs
        ++ SsimLoad.funs (Dmmeta.mangle r) (loadsOf full ixs (xrefs.map (·.1)))
        ++ fcmpFuns (fcmpFields full) (!kss.isEmpty)
        ++ kss.flatMap CcmpS.funs
    , consts := fcs.flatMap Fconst.consts }
  generalize hfor3 : (forIn (p0.consts.map (·.name)) PUnit.unit _ : Except String PUnit) = f3 at hgen
  cases f3 with
  | error _ => cases hgen
  | ok _ =>
  dsimp only at hgen
  cases hdups : Dmmeta.dups (p0.consts.map (·.name)) with
  | cons _ _ => rw [hdups] at hgen; cases hgen
  | nil =>
  rw [hdups] at hgen; dsimp only at hgen
  simp only [Except.ok.injEq] at hgen
  -- Now p is either `SpanLib.withLib p0` or `SsimLib.withLib p0`
  have hpStructs : p.structs = p0.structs := by
    rw [← hgen]; split <;> rfl
  have hss : StructsSizesOk structs :=
    structsSizesOk_subset (fun sd hsd => by rw [hpStructs]; exact List.mem_append_left _ hsd) hssAll
  -- Build the tagged list mirroring `p0.funs`
  let tagged0 : List (FunDef × Bool) :=
    rest.flatMap (fun p => tagEmit p.1 p.2)
    ++ tagSafe xfuns
    ++ pools.flatMap (fun p => tagEmit p.1 p.2)
    ++ tagSafe ((cascdels full ixs).filterMap (fun (ix, del) => cascdelDef ix del))
    ++ tagSafe (getOrCreates full ixs)
    ++ tagSafe ((lrusOf full ixs).flatMap (fun (_, cfg) => Lru.funs cfg))
    ++ tagSafe ((winmmsOf full ixs).flatMap (fun (_, _, cfg) => Winmm.funs cfg))
    ++ tagSafe ((wheelsOf full ixs).flatMap (fun (_, _, cfg) => Wheel.funs cfg))
    ++ tagSafe ((rangemapsOf full ixs).flatMap (fun (_, cfg) => Rangemap.funs cfg))
    ++ tagSafe (curs.flatMap (·.funs))
    ++ tagSafe (ccs.flatMap Ccmp.funs)
    ++ tagSafe ssim
    ++ tagSafe (fcs.flatMap Fconst.defs)
    ++ tagSafe (T5b.funs full)
    ++ tagSafe (aliasReaders full ixs)
    ++ tagSafe ((inits full).map Init.initDef)
    ++ tagSafe (mgs.flatMap Msgs.defs)
    ++ tagSafe (kfs.flatMap Kafka.defs)
    ++ tagSafe (SsimLoad.funs (Dmmeta.mangle r) (loadsOf full ixs (xrefs.map (·.1))))
    ++ tagSafe (fcmpFuns (fcmpFields full) (!kss.isEmpty))
    ++ tagSafe (kss.flatMap CcmpS.funs)
  have hmap0 : tagged0.map Prod.fst = p0.funs := by
    simp only [tagged0, p0, List.map_append, map_fst_tagSafe, List.map_flatMap, map_fst_tagEmit]
  -- Build `libFuns` such that `p.funs = libFuns ++ p0.funs` and `libFuns ⊆ SpanLib.defs ++ SsimLib.defs`
  have hlib : ∃ libFuns : List FunDef,
      p.funs = libFuns ++ p0.funs ∧ ∀ fd ∈ libFuns, fd ∈ SpanLib.defs ∨ fd ∈ SsimLib.defs := by
    rw [← hgen]
    split
    · exact spanLib_withLib_funs p0
    · exact ssimLib_withLib_funs p0
  obtain ⟨libFuns, hpfuns, hlibMem⟩ := hlib
  let tagged := tagSafe libFuns ++ tagged0
  have hmap : tagged.map Prod.fst = p.funs := by
    simp only [tagged, List.map_append, map_fst_tagSafe, hmap0, hpfuns]
  have hpwT : (tagged.map (fun x => x.1.name)).Pairwise (· ≠ ·) := by
    have h1 : tagged.map (fun x => x.1.name) = (tagged.map Prod.fst).map FunDef.name := by
      simp [List.map_map, Function.comp_def]
    rw [h1, hmap]; exact hpwF
  refine ⟨tagged, hmap, ?_⟩
  -- Key property 1: every `true`-tagged function in `tagged` has `hasBadTail = true`
  have htrueBadTail : ∀ fd, (fd, true) ∈ tagged → hasBadTail fd.name = true := by
    intro fd hmem
    simp only [tagged, tagged0, List.mem_append, mem_tagSafe_iff, Bool.true_eq_false, and_false, or_false, false_or] at hmem
    have hin : (fd, true) ∈ rest.flatMap (fun p => tagEmit p.1 p.2) ∨
        (fd, true) ∈ pools.flatMap (fun p => tagEmit p.1 p.2) := hmem
    have hex : ∃ ix em, (ix, em) ∈ ixs.zip emits ∧ (fd, true) ∈ tagEmit ix em := by
      rcases hin with h | h <;>
        (rcases List.mem_flatMap.mp h with ⟨⟨ix, em⟩, hmemP, htag⟩;
         exact ⟨ix, em, (List.mem_filter.mp hmemP).1, htag⟩)
    rcases hex with ⟨ix, em, hzip, htag⟩
    unfold tagEmit at htag
    split at htag
    · simp only [List.mem_map, Prod.mk.injEq] at htag
      rcases htag with ⟨g, _, rfl, hg⟩
      cases hbt : hasBadTail g.name with
      | true => rfl
      | false => rw [isTaryGrowing_false_of_tail hbt] at hg; cases hg
    · split at htag
      · simp only [List.mem_map, Prod.mk.injEq] at htag
        rcases htag with ⟨g, _, rfl, hg⟩
        have heq : g.name = ix.ctx.fn "Delete" := eq_of_beq hg
        rw [heq]; exact hasBadTail_fn_true ix.ctx "Delete"
      · rw [mem_tagSafe_iff] at htag; cases htag.2
  have hnb : ∀ nm, hasBadTail nm = false → ¬ BadOf tagged nm :=
    fun nm h => not_badOf_of_tail_false htrueBadTail h
  -- Key property 2: every `Tpool` field in `ixs` has `Alloc` and `Delete` tagged `false` in `tagged`
  have htpoolSafe : ∀ j ∈ ixs, j.field.reftype = .Tpool →
      ¬ BadOf tagged (j.ctx.fn "Alloc") ∧ ¬ BadOf tagged (j.ctx.fn "Delete") := by
    intro j hj hrt
    obtain ⟨em, hzip, hemj⟩ := mapM_except_exists hem hj
    have hpoolMem : (j, em) ∈ pools := List.mem_filter.mpr ⟨hzip, by simp [isPool, hrt]⟩
    have hemEq : em = Tpool.emit j.ctx structs (unxrefOf j.ctx.elem) := by
      unfold emitField at hemj; rw [hrt] at hemj; simpa using hemj.symm
    subst hemEq
    have htagEq : tagEmit j (Tpool.emit j.ctx structs (unxrefOf j.ctx.elem)) =
        tagSafe (Tpool.emit j.ctx structs (unxrefOf j.ctx.elem)).funs := by simp [tagEmit, hrt]
    have hmemTag : ∀ fd ∈ (Tpool.emit j.ctx structs (unxrefOf j.ctx.elem)).funs, (fd, false) ∈ tagged := by
      intro fd hfd
      have h1 : (fd, false) ∈ pools.flatMap (fun p => tagEmit p.1 p.2) :=
        List.mem_flatMap.mpr ⟨(j, _), hpoolMem, by rw [htagEq]; exact mem_tagSafe_iff.mpr ⟨hfd, rfl⟩⟩
      simp only [tagged, tagged0, List.mem_append]; right; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; right; exact h1
    refine ⟨?_, ?_⟩
    · have h1 := not_badOf_of_tagged_false hpwT (hmemTag (Tpool.allocDef j.ctx) (by simp [Tpool.emit]))
      simpa [Tpool.allocDef] using h1
    · have h2 := not_badOf_of_tagged_false hpwT (hmemTag (Tpool.deleteDef j.ctx (unxrefOf j.ctx.elem)) (by simp [Tpool.emit]))
      simpa [Tpool.deleteDef] using h2
  -- Key property 2b: any root `Tpool` `Delete` resolved via `cascdelPool?` is not in `BadOf tagged`
  have hcascdelSafe : ∀ arg d,
      ((full.cascdelPool? arg).bind fun pf =>
        (ixs.find? (fun j => j.field.reftype == .Tpool && j.ctx.glob.isSome && j.field.name == pf)).map
          fun j => j.ctx.fn "Delete") = some d → ¬ BadOf tagged d := by
    intro arg d hopt
    cases hpf : full.cascdelPool? arg with
    | none => simp [hpf] at hopt
    | some pf =>
      simp only [hpf, Option.bind_some] at hopt
      cases hj : ixs.find? (fun j => j.field.reftype == .Tpool && j.ctx.glob.isSome && j.field.name == pf) with
      | none => simp [hj] at hopt
      | some j =>
        simp only [hj, Option.map_some, Option.some.injEq] at hopt; subst hopt
        have hjMem : j ∈ ixs := List.mem_of_find?_eq_some hj
        have hjPred := List.find?_some (p := fun j : Indexed => j.field.reftype == .Tpool && j.ctx.glob.isSome && j.field.name == pf) hj
        simp only [Bool.and_eq_true, beq_iff_eq] at hjPred
        exact (htpoolSafe j hjMem hjPred.1.1).2
  -- Key property 3: `unxrefOf e = some u → ¬ BadOf tagged u`
  have hunx : ∀ e u, unxrefOf e = some u → ¬ BadOf tagged u := by
    intro e u hu
    dsimp only [unxrefOf] at hu
    split at hu
    · cases hu; exact hnb _ (hasBadTail_append_false (a := e) (suf := "_Unxref") (by decide))
    · cases hu
  -- Key property 4: `Ohash.slotDef` has `tyHasU8ArrTbl = false`
  have hslot : ∀ ix ∈ ixs, ix.field.reftype = .Thash → ix.openHash = true →
      Dmmeta.thashStrKey? full ix.ownerName ix.field.name = none →
      tyHasU8ArrTbl (buildU8ArrTbl p.structs) (.strct (Ohash.slotS ix.ctx)) = false := by
    intro ix hix hrt ho hsk
    obtain ⟨em0, hzip0, hem0i⟩ := mapM_except_exists hem0 hix
    have hslotMem : Ohash.slotDef ix.ctx ∈ em0.structs := by
      simp only [emitField, hrt, hsk, bind, Except.bind] at hem0i
      cases hat : full.attr? .thash ix.ownerName ix.field.name with
      | none => simp [hat] at hem0i
      | some a =>
        cases a with
        | sortfld ct x | thash ct x _ _ =>
          cases hsf : Dmmeta.scalarField full ct x with
          | none => simp [hat, hsf] at hem0i
          | some t =>
            simp only [hat, hsf, ho, ite_true, Except.ok.injEq] at hem0i; subst hem0i
            simp [Ohash.emit]
        | _ => simp [hat] at hem0i
    have hmemP : Ohash.slotDef ix.ctx ∈ p.structs := by
      rw [hpStructs]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨em0, (List.of_mem_zip hzip0).2, hslotMem⟩))
    exact ohash_slot_no_u8 (checkStructs_distinct hcs) hmemP
  -- Helper for both `rest` and `pools` blocks
  have hfieldBlock : ∀ p_ie ∈ ixs.zip emits,
      (∀ fd ∈ p_ie.2.funs, p_ie.1.field.reftype ≠ .Tary → p_ie.1.field.reftype ≠ .Delptr → (fd, false) ∈ tagged) →
      BlockOk (buildU8ArrTbl p.structs) (BadOf tagged) (tagEmit p_ie.1 p_ie.2) := by
    intro ⟨ix, em⟩ hzip hmemF
    have hix : ix ∈ ixs := (List.of_mem_zip hzip).1
    have hemi : emitField full structs unxrefOf ix = .ok em := (mapM_except_zip hem).2 _ hzip
    exact emitField_blockOk hss hemi hnb hunx (hslot ix hix)
      (fun fd hfd hnt hnd => not_badOf_of_tagged_false hpwT (hmemF fd hfd hnt hnd))
  -- Assemble all 18 blocks of `tagged`!
  refine blockOk_append ?_ ?_
  · -- Library functions (`SpanLib` + `SsimLib`)
    intro fd b hmem
    rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
    rcases hlibMem fd hfd with hs | hs
    · exact spanLib_blockOk fd false (mem_tagSafe_iff.mpr ⟨hs, rfl⟩)
    · exact ssimLib_blockOk hnb fd false (mem_tagSafe_iff.mpr ⟨hs, rfl⟩)
  · -- `tagged0`: 17 blocks
    repeat apply blockOk_append
    · -- 1. `rest`
      refine blockOk_flatMap fun p_ie hp => hfieldBlock p_ie (List.mem_filter.mp hp).1 fun fd hfd hnt hnd => ?_
      have htag : (fd, false) ∈ tagEmit p_ie.1 p_ie.2 := by
        simp [tagEmit, beq_eq_false_iff_ne.mpr hnt, beq_eq_false_iff_ne.mpr hnd, mem_tagSafe_iff, hfd]
      have h1 : (fd, false) ∈ rest.flatMap (fun p => tagEmit p.1 p.2) := List.mem_flatMap.mpr ⟨p_ie, hp, htag⟩
      simp only [tagged, tagged0, List.mem_append]; right; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; exact h1
    · -- 2. `xfuns`
      simp only [xfuns, tagSafe, List.map_flatMap]
      exact blockOk_flatMap fun ⟨e, xs⟩ hmem =>
        xref_blockOk e xs (xrefsByElem_condOk hxrefs (e, xs) hmem) hnb
    · -- 3. `pools`
      refine blockOk_flatMap fun p_ie hp => hfieldBlock p_ie (List.mem_filter.mp hp).1 fun fd hfd hnt hnd => ?_
      have htag : (fd, false) ∈ tagEmit p_ie.1 p_ie.2 := by
        simp [tagEmit, beq_eq_false_iff_ne.mpr hnt, beq_eq_false_iff_ne.mpr hnd, mem_tagSafe_iff, hfd]
      have h1 : (fd, false) ∈ pools.flatMap (fun p => tagEmit p.1 p.2) := List.mem_flatMap.mpr ⟨p_ie, hp, htag⟩
      simp only [tagged, tagged0, List.mem_append]; right; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; left; right; exact h1
    · -- 4. `cascdels`
      intro fd b hmem
      rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
      rcases List.mem_filterMap.mp hfd with ⟨⟨ix, del⟩, hcdMem, hcdDef⟩
      simp only [cascdels, List.mem_filterMap] at hcdMem
      rcases hcdMem with ⟨ix', _, hfm⟩
      split at hfm
      · cases hfm
      · simp only [bind, Option.bind, pure] at hfm
        cases hpf : full.cascdelPool? ix'.field.arg with
        | none => simp [hpf] at hfm
        | some pf =>
          simp only [hpf] at hfm
          cases hj : ixs.find? (fun j => j.field.reftype == .Tpool && j.ctx.glob.isSome && j.field.name == pf) with
          | none => simp [hj] at hfm
          | some j =>
            simp only [hj, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfm
            rcases hfm with ⟨rfl, rfl⟩
            have hjMem : j ∈ ixs := List.mem_of_find?_eq_some hj
            have hjPred := List.find?_some (p := fun j : Indexed => j.field.reftype == .Tpool && j.ctx.glob.isSome && j.field.name == pf) hj
            simp only [Bool.and_eq_true, beq_iff_eq] at hjPred
            exact cascdel_blockOk ix' (j.ctx.fn "Delete") fd hcdDef hnb (htpoolSafe j hjMem hjPred.1.1).2 fd false (mem_tagSafe_iff.mpr ⟨List.mem_singleton_self _, rfl⟩)
    · -- 5. `getOrCreates`
      intro fd b hmem
      rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
      simp only [getOrCreates, List.mem_filterMap] at hfd
      rcases hfd with ⟨ix, _, hopt⟩
      cases hgo : getOrCreateOf full ixs ix with
      | none => rw [hgo] at hopt; cases hopt
      | some tup =>
        rw [hgo] at hopt; simp only [Option.map_some, Option.some.injEq] at hopt; subst hopt
        rcases tup with ⟨del, al, xm, k, kt⟩
        unfold getOrCreateOf at hgo
        split at hgo
        · cases hgo
        · cases hat : full.attr? .thash ix.ownerName ix.field.name with
          | none => simp [hat] at hgo
          | some a =>
            cases a with
            | thash ct x _ _ =>
              simp only [hat] at hgo
              cases hsf : Dmmeta.scalarField full ct x with
              | none => simp [hsf] at hgo
              | some t =>
                simp only [hsf] at hgo
                cases hcp : full.cascdelPool? ix.field.arg with
                | none => simp [hcp] at hgo
                | some pf =>
                  simp only [hcp] at hgo
                  cases hj : ixs.find? (fun j => j.field.reftype == .Tpool && j.ctx.glob.isSome && j.field.name == pf) with
                  | none => simp [hj] at hgo
                  | some j =>
                    simp only [hj, Option.some.injEq, Prod.mk.injEq] at hgo
                    rcases hgo with ⟨rfl, rfl, rfl, rfl, rfl⟩
                    have hjMem : j ∈ ixs := List.mem_of_find?_eq_some hj
                    have hjPred := List.find?_some (p := fun j : Indexed => j.field.reftype == .Tpool && j.ctx.glob.isSome && j.field.name == pf) hj
                    simp only [Bool.and_eq_true, beq_iff_eq] at hjPred
                    have htp := htpoolSafe j hjMem hjPred.1.1
                    exact getOrCreate_blockOk ix.ctx (j.ctx.fn "Delete") (j.ctx.fn "Alloc") s!"{ix.ctx.elem}_XrefMaybe" (Dmmeta.mangle x) kt hnb htp.2 htp.1 (hnb _ (hasBadTail_append_false (a := ix.ctx.elem) (suf := "_XrefMaybe") (by decide))) _ false (mem_tagSafe_iff.mpr ⟨List.mem_singleton_self _, rfl⟩)
            | _ => simp [hat] at hgo
    · -- 5b. `lrusOf` (`Lru`)
      simp only [tagSafe, List.map_flatMap]
      refine blockOk_flatMap fun ⟨ix, cfg⟩ hmem => lru_blockOk cfg hnb fun d hd => ?_
      simp only [lrusOf, List.mem_filterMap] at hmem
      rcases hmem with ⟨a, _, hopt⟩
      cases ha : a.data with
      | lru ageOpt maxOpt =>
        simp only [ha] at hopt
        cases hix : ixs.find? (fun ix => ix.ownerName == a.ctype && ix.field.name == a.field && ix.field.reftype == .Llist) with
        | none => simp [hix] at hopt
        | some ix' =>
          simp only [hix, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hopt
          rcases hopt with ⟨rfl, rfl⟩
          exact hcascdelSafe ix'.field.arg d hd
      | _ => simp [ha] at hopt
    · -- 5c. `winmmsOf` (`Winmm`)
      simp only [tagSafe, List.map_flatMap]
      exact blockOk_flatMap fun ⟨_, _, cfg⟩ _ => winmm_blockOk cfg hnb
    · -- 5d. `wheelsOf` (`Wheel`)
      simp only [tagSafe, List.map_flatMap]
      exact blockOk_flatMap fun ⟨_, _, cfg⟩ _ => wheel_blockOk cfg hnb
    · -- 5e. `rangemapsOf` (`Rangemap`)
      simp only [tagSafe, List.map_flatMap]
      refine blockOk_flatMap fun ⟨ix, cfg⟩ hmem => rangemap_blockOk cfg hnb fun d hd => ?_
      simp only [rangemapsOf, List.mem_filterMap] at hmem
      rcases hmem with ⟨a, _, hopt⟩
      cases ha : a.data with
      | rangemap lp hp =>
        simp only [ha, bind, Option.bind, pure] at hopt
        cases hix : ixs.find? (fun i => i.ownerName == a.ctype && i.field.name == a.field && i.field.reftype == .Rbtree) with
        | none => simp [hix] at hopt
        | some ix' =>
          simp only [hix] at hopt
          cases hsf : Dmmeta.scalarField full lp.1 lp.2 with
          | none => simp [hsf] at hopt
          | some vt =>
            simp only [hsf, Option.some.injEq, Prod.mk.injEq] at hopt
            rcases hopt with ⟨rfl, rfl⟩
            dsimp only at hd
            split at hd
            · exact hcascdelSafe ix'.field.arg d hd
            · cases hd
      | _ => simp [ha] at hopt
    · -- 6. `curs`
      simp only [tagSafe, List.map_flatMap]
      refine blockOk_flatMap fun ce hce => ?_
      rcases List.mem_filterMap.mp hce with ⟨ix, _, hceEq⟩
      exact cursEmit_blockOk full ix ce hceEq hnb
    · -- 7. `ccs` (`Ccmp`)
      simp only [tagSafe, List.map_flatMap]
      exact blockOk_flatMap fun cc _ => ccmp_blockOk cc
    · -- 8. `ssim`
      intro fd b hmem
      rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
      obtain ⟨owner, tag, flds, hmemS⟩ := ssim_gen_mem hssim fd hfd
      exact ssim_defsFor_blockOk owner tag flds hnb fd false (mem_tagSafe_iff.mpr ⟨hmemS, rfl⟩)
    · -- 9. `fcs` (`Fconst`)
      simp only [tagSafe, List.map_flatMap]
      exact blockOk_flatMap fun fc _ => fconst_blockOk fc hnb
    · -- 10. `T5b.funs`
      exact t5b_blockOk full hnb
    · -- 11. `aliasReaders`
      intro fd b hmem
      rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
      simp only [aliasReaders, List.mem_filterMap] at hfd
      rcases hfd with ⟨ix, _, hopt⟩
      split at hopt
      · cases ha : aliasOf full ix with
        | none => rw [ha] at hopt; cases hopt
        | some al =>
          rw [ha] at hopt; simp only [Option.map_some, Option.some.injEq] at hopt; subst hopt
          exact aliasRead_blockOk al hnb _ false (mem_tagSafe_iff.mpr ⟨List.mem_singleton_self _, rfl⟩)
      · cases hopt
    · -- 12. `inits`
      intro fd b hmem
      rcases mem_tagSafe_iff.mp hmem with ⟨hfd, rfl⟩
      rcases List.mem_map.mp hfd with ⟨q, _, rfl⟩
      exact init_blockOk q _ false (mem_tagSafe_iff.mpr ⟨List.mem_singleton_self _, rfl⟩)
    · -- 13. `mgs` (`Msgs`)
      simp only [tagSafe, List.map_flatMap]
      exact blockOk_flatMap fun g _ => msgs_blockOk g hnb
    · -- 14. `kfs` (`Kafka`)
      simp only [tagSafe, List.map_flatMap]
      exact blockOk_flatMap fun k _ => kafka_blockOk k
    · -- 15. `SsimLoad`
      refine ssimLoad_blockOk (Dmmeta.mangle r) _ hnb fun l hl => ?_
      unfold loadsOf at hl
      split at hl
      · cases hl
      · rcases List.mem_filterMap.mp hl with ⟨c, _, hopt⟩
        simp only [bind, Option.bind, pure] at hopt
        cases hpf : full.cascdelPool? c.name with
        | none => simp [hpf] at hopt
        | some pf =>
          simp only [hpf] at hopt
          cases hj : ixs.find? (fun j => j.field.reftype == .Tpool && j.ctx.glob.isSome && j.field.name == pf) with
          | none => simp [hj] at hopt
          | some j =>
            simp only [hj] at hopt
            split at hopt
            · cases hopt
            · simp only [Option.some.injEq] at hopt; subst hopt
              have hjMem : j ∈ ixs := List.mem_of_find?_eq_some hj
              have hjPred := List.find?_some (p := fun j : Indexed => j.field.reftype == .Tpool && j.ctx.glob.isSome && j.field.name == pf) hj
              simp only [Bool.and_eq_true, beq_iff_eq] at hjPred
              have htp := htpoolSafe j hjMem hjPred.1.1
              refine ⟨htp.1, htp.2, fun x hx => ?_⟩
              dsimp only at hx; split at hx
              · cases hx; exact hnb _ (hasBadTail_append_false (a := Dmmeta.mangle c.name) (suf := "_XrefMaybe") (by decide))
              · cases hx
    · -- 16. `fcmpFuns`
      exact fcmpFuns_blockOk _ _ hnb
    · -- 17. `kss` (`CcmpS`)
      simp only [tagSafe, List.map_flatMap]
      exact blockOk_flatMap fun cs _ => ccmpS_blockOk cs hnb

/-- **Universal loop & index safety for every `.ssim` schema accepted by `genSchema`.** -/
theorem genSchema_funC17Ok {d0 : Dmmeta.Db} {p : Program}
    (hgen : genSchema d0 = .ok p) (hwf : p.wf = true) :
    p.funs.all (fun fd => fd.locals.all (fun l => exprIdxOk l.init) &&
      stmtLoopOk fd.body && stmtIdxOk fd.body) = true := by
  obtain ⟨tagged, hmap, hblk⟩ := genSchema_blockOk hgen hwf
  rw [List.all_eq_true]
  intro fd hfd
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hfd
  have hget : p.funs[i]? = some p.funs[i] := List.getElem?_eq_getElem hi
  have hmemT : p.funs[i] ∈ tagged.map Prod.fst := by rw [hmap]; exact List.getElem_mem hi
  obtain ⟨⟨g, b⟩, hgb, hgEq⟩ := List.mem_map.mp hmemT
  dsimp only at hgEq; subst hgEq
  exact funC17Ok_of_wf hwf hget (hblk _ b hgb).1

/-- **Universal span-free safety for every `.ssim` schema accepted by `genSchema`.** -/
theorem genSchema_freeSpanSafe {d0 : Dmmeta.Db} {p : Program}
    (hgen : genSchema d0 = .ok p) (hwf : p.wf = true) :
    freeSpanSafe p = true := by
  obtain ⟨tagged, hmap, hblk⟩ := genSchema_blockOk hgen hwf
  have ⟨_, _, hpwF, _⟩ := wf_unpack hwf
  refine freeSpanSafe_of_partition hwf (BadOf tagged) ?_ ?_
  · exact badOf_no_span hmap hpwF fun fd h => (hblk fd true h).2.1 rfl |>.1
  · exact not_badOf_mem_of_tagged hmap fun fd h => (hblk fd false h).2.2 rfl

/-- **Master universal C17 safety theorem for `genSchema`**:
every program produced by `Amcc.Gen.genSchema` that passes `p.wf = true`
automatically satisfies `Codegen.CCompileProof.C17Ok p = true` — no per-schema
`C17Ok` hypothesis or `#guard` is ever needed! -/
theorem genSchema_c17Ok {d0 : Dmmeta.Db} {p : Program}
    (hgen : genSchema d0 = .ok p) (hwf : p.wf = true) :
    C17Ok p = true := by
  unfold C17Ok
  rw [Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨⟨hwf, genSchema_freeSpanSafe hgen hwf⟩, genSchema_funC17Ok hgen hwf⟩

end Amcc.Gen.C17Safety
