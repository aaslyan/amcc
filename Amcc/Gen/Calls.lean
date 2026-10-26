import Amcc.Gen.Basic
import Amcc.Logic.Path

/-!
# Calling a generated function of a field

What every reftype's call specifications share (`docs/METHODOLOGY.md` §3):
the owner path a call works on (`OwnerAt`: the root global under the root,
any path otherwise), the arguments it passes (`argsV`: none under the root,
the owner otherwise), and the frame a function `FieldCtx.fnP` builds, in
which `parent` names the owner (`frame_fnP`, `reader_frame`, `row_frame`).
Moved from `Amcc/Gen/LlistProof.lean` when `Rbtree` came to need them.
-/

namespace Amcc.Gen

open CSubset Amcc.Logic

variable {c : FieldCtx} {o : Path}

/-- The owner's argument: none under the root (the body takes `&g_Root`),
the owner's pointer otherwise. -/
def argsV (c : FieldCtx) (o : Path) : List Value := match c.glob with
  | some _ => []
  | none => [.ptr o]

/-- The owner path a call works on: the root global under the root. -/
def OwnerAt (c : FieldCtx) (o : Path) : Prop := match c.glob with
  | some g => o = ⟨.glob g, []⟩
  | none => True

/-- A readable field of a global's object says the global exists. -/
theorem glob_of_rdP {m : Mem} {g f : Ident} {w : Value} (h : rdP m ⟨.glob g, []⟩ f = some w) :
    ∃ v, Env.get? m.glb g = some v := by
  simp only [rdP, readMem, Store.readPath, fldPath, Mem.toStore, Store.rootVal] at h
  cases e : Env.get? m.glb g with
  | none => simp [e] at h
  | some v => exact ⟨v, rfl⟩

theorem ev_addr_glob {m : Mem} {loc : Env} {g : Ident} {v : Value} (h : Env.get? m.glb g = some v) :
    evalExpr (m.toStore loc) (.addr (.glob g)) = .ok (.ptr ⟨.glob g, []⟩) := by
  simp only [evalExpr, resolve, Mem.toStore, h, bind, Except.bind]

/-! ## The frame of any field function -/

/-- The parameters bound to the arguments. -/
def bp (ps : List (Ident × ValTy)) (vs : List Value) : Env := (ps.zip vs).map (fun (x, v) => (x.1, v))

theorem bindParams_ok : ∀ (ps : List (Ident × ValTy)) (vs : List Value), ps.length = vs.length →
    bindParams ps vs = .ok (bp ps vs)
  | [], [], _ => rfl
  | (x, t) :: ps, v :: vs, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [bindParams, bindParams_ok ps vs h, bind, Except.bind, bp, List.zip_cons_cons, List.map_cons]
  | [], _ :: _, h | _ :: _, [], h => by simp at h

/-- The locals, each initialised to `NULL`. -/
def nl (ls : List LocalDef) : Env := ls.map (fun ld => (ld.name, .null))

theorem foldlM_nulls {f : Env → LocalDef → Except Err Env}
    (hf : ∀ acc ld, (∃ t, ld.init = .null t) → f acc ld = .ok (acc ++ [(ld.name, .null)])) :
    ∀ (ls : List LocalDef) (acc : Env), (∀ ld ∈ ls, ∃ t, ld.init = .null t) →
      ls.foldlM f acc = .ok (acc ++ nl ls)
  | [], acc, _ => by simp [nl]; rfl
  | ld :: ls, acc, h => by
    simp only [List.foldlM_cons, hf acc ld (h ld (by simp)), bind, Except.bind]
    rw [foldlM_nulls hf ls _ (fun l hl => h l (by simp [hl]))]
    simp [nl]

/-- The frame of a field function: under the root, the parameters, then
`parent = &g_Root`, then the locals; otherwise `parent` first. -/
def frameOf (c : FieldCtx) (o : Path) (ps : List (Ident × ValTy)) (vs : List Value) (ls : List LocalDef) : Env :=
  match c.glob with
  | some g => bp ps vs ++ [("parent", .ptr ⟨.glob g, []⟩)] ++ nl ls
  | none => ("parent", .ptr o) :: (bp ps vs ++ nl ls)

/-- **The frame of any function `fnP` builds** whose body uses `parent` and
whose locals start `NULL`: under the root, the parameters, then
`parent = &g_Root`, then the locals; otherwise `parent` first. Either way
`parent` names the owner. -/
theorem frame_fnP {m : Mem} {o : Path} (hown : OwnerAt c o)
    (hg : ∀ g, c.glob = some g → ∃ v, Env.get? m.glb g = some v)
    {op : String} {ps : List (Ident × ValTy)} {r : Option ValTy} {ls : List LocalDef} {body : List Stmt}
    (hm : stmtMentions "parent" (blk body) = true) (hls : ∀ ld ∈ ls, ∃ t, ld.init = .null t)
    {vs : List Value} (hlen : ps.length = vs.length) :
    buildFrame m (c.fnP op ps r ls body) (argsV c o ++ vs) =
      .ok (frameOf c o ps vs ls) := by
  unfold OwnerAt at hown
  unfold argsV frameOf
  cases hc : c.glob with
  | none =>
    simp only [buildFrame, FieldCtx.fnP, FieldCtx.params, FieldCtx.parentL, hc, hm, if_true, List.nil_append,
      List.singleton_append, List.cons_append]
    rw [show bindParams (("parent", ptrT c.owner) :: ps) (.ptr o :: vs) = .ok (("parent", .ptr o) :: bp ps vs) by
      simp only [bindParams, bindParams_ok ps vs hlen, bind, Except.bind]]
    simp only [bind, Except.bind]
    refine (foldlM_nulls (fun acc ld ⟨t, ht⟩ => by simp [ht]) ls _ hls).trans ?_
    simp
  | some g =>
    rw [hc] at hown
    subst hown
    obtain ⟨v, hv⟩ := hg g hc
    simp only [buildFrame, FieldCtx.fnP, FieldCtx.params, FieldCtx.parentL, hc, hm, if_true, List.nil_append,
      bindParams_ok ps vs hlen, bind, Except.bind, List.singleton_append, List.foldlM_cons, ptrT]
    rw [ev_addr_glob hv]
    simp only
    refine (foldlM_nulls (fun acc ld ⟨t, ht⟩ => by simp [ht]) ls _ hls).trans ?_
    simp

/-- The value a constant initialiser (a literal, or `NULL`) evaluates to. -/
def initV : Expr → Value
  | .lit (.u8 a) => .u8 a
  | .lit (.u32 a) => .u32 a
  | .lit (.u64 a) => .u64 a
  | .lit (.bool b) => .bool b
  | _ => .null

/-- A constant initialiser. -/
def ConstInit (e : Expr) : Prop := (∃ l, e = .lit l) ∨ (∃ t, e = .null t)

theorem ev_initV {σ : Store} {e : Expr} (h : ConstInit e) : evalExpr σ e = .ok (initV e) := by
  rcases h with ⟨l, rfl⟩ | ⟨t, rfl⟩
  · cases l <;> rfl
  · rfl

/-- The locals, each at its constant initial value. -/
def nlv (ls : List LocalDef) : Env := ls.map (fun ld => (ld.name, initV ld.init))

theorem foldlM_consts {f : Env → LocalDef → Except Err Env}
    (hf : ∀ acc ld, ConstInit ld.init → f acc ld = .ok (acc ++ [(ld.name, initV ld.init)])) :
    ∀ (ls : List LocalDef) (acc : Env), (∀ ld ∈ ls, ConstInit ld.init) →
      ls.foldlM f acc = .ok (acc ++ nlv ls)
  | [], acc, _ => by simp [nlv]; rfl
  | ld :: ls, acc, h => by
    simp only [List.foldlM_cons, hf acc ld (h ld (by simp)), bind, Except.bind]
    rw [foldlM_consts hf ls _ (fun l hl => h l (by simp [hl]))]
    simp [nlv]

/-- The frame of a field function whose locals start at constants. -/
def frameOfV (c : FieldCtx) (o : Path) (ps : List (Ident × ValTy)) (vs : List Value) (ls : List LocalDef) : Env :=
  match c.glob with
  | some g => bp ps vs ++ [("parent", .ptr ⟨.glob g, []⟩)] ++ nlv ls
  | none => ("parent", .ptr o) :: (bp ps vs ++ nlv ls)

/-- **The frame of any function `fnP` builds** whose body uses `parent` and
whose locals start at constants (`frame_fnP`, for literal locals too). -/
theorem frame_fnPV {m : Mem} {o : Path} (hown : OwnerAt c o)
    (hg : ∀ g, c.glob = some g → ∃ v, Env.get? m.glb g = some v)
    {op : String} {ps : List (Ident × ValTy)} {r : Option ValTy} {ls : List LocalDef} {body : List Stmt}
    (hm : stmtMentions "parent" (blk body) = true) (hls : ∀ ld ∈ ls, ConstInit ld.init)
    {vs : List Value} (hlen : ps.length = vs.length) :
    buildFrame m (c.fnP op ps r ls body) (argsV c o ++ vs) = .ok (frameOfV c o ps vs ls) := by
  unfold OwnerAt at hown
  unfold argsV frameOfV
  cases hc : c.glob with
  | none =>
    simp only [buildFrame, FieldCtx.fnP, FieldCtx.params, FieldCtx.parentL, hc, hm, if_true, List.nil_append,
      List.singleton_append, List.cons_append]
    rw [show bindParams (("parent", ptrT c.owner) :: ps) (.ptr o :: vs) = .ok (("parent", .ptr o) :: bp ps vs) by
      simp only [bindParams, bindParams_ok ps vs hlen, bind, Except.bind]]
    simp only [bind, Except.bind]
    refine (foldlM_consts (fun acc ld h => by simp [ev_initV h]) ls _ hls).trans ?_
    simp
  | some g =>
    rw [hc] at hown
    subst hown
    obtain ⟨v, hv⟩ := hg g hc
    simp only [buildFrame, FieldCtx.fnP, FieldCtx.params, FieldCtx.parentL, hc, hm, if_true, List.nil_append,
      bindParams_ok ps vs hlen, bind, Except.bind, List.singleton_append, List.foldlM_cons, ptrT]
    rw [ev_addr_glob hv]
    simp only
    refine (foldlM_consts (fun acc ld h => by simp [ev_initV h]) ls _ hls).trans ?_
    simp

/-- The frame of a field function, looked up: `parent` is the owner; a
parameter is its argument; a local is `NULL`. `simp` decides the names. -/
macro "frame_get" hown:term : tactic => `(tactic| (
  revert $hown; unfold OwnerAt; (try unfold frameOf); (try unfold frameOfV);
    cases (FieldCtx.glob _) <;> intro hh <;> (try subst hh) <;>
    simp [Env.get?, bp, nl, nlv, initV, ptrL, u32L, u64L, boolL, nul, LocalDef.zeroed]))

/-- A function that returns `e` without writing: the call hands back the
memory it was given. -/
theorem callAt_ret_read {p : Program} {m : Mem} {f : Ident} {args : List Value} {fd : FunDef} {loc : Env}
    {e : Expr} {v : Value} (hlk : lookupFun p f = .ok fd) (hfr : buildFrame m fd args = .ok loc)
    (hb : fd.body = .ret (some e)) (he : evalExpr (m.toStore loc) e = .ok v) (d : Nat) :
    callAt p d m f args = .ok (m, some v) := by
  have : ∀ cc, execAt p cc fd.body (m.toStore loc) = .ok (m.toStore loc, .ret (some v)) := fun cc => by
    rw [hb]; exact x_ret_some he
  simp only [callAt, hlk, hfr, execStmt_of_forall this d, bind, Except.bind]; rfl

/-- An owner reader's frame: `parent` is the owner. -/
theorem reader_frame {m : Mem} {o : Path} (hown : OwnerAt c o)
    (hg : ∀ g, c.glob = some g → ∃ v, Env.get? m.glb g = some v) {op : String} {r : Option ValTy}
    {body : List Stmt} (hm : stmtMentions "parent" (blk body) = true) :
    ∃ loc, buildFrame m (c.fnP op [] r [] body) (argsV c o) = .ok loc ∧ loc.get? "parent" = some (.ptr o) := by
  have h := frame_fnP (ps := []) (vs := []) hown hg (op := op) (r := r) (ls := []) hm (by simp) rfl
  rw [List.append_nil] at h
  exact ⟨_, h, by frame_get hown⟩

/-- A row reader's frame: `row` is the row. -/
theorem row_frame {m : Mem} {q : Path} {op : String} {r : Option ValTy} {body : List Stmt} :
    buildFrame m (c.fnR op [("row", c.eT)] r [] body) [.ptr q] = .ok [("row", .ptr q)] := rfl

/-- The owner argument, evaluated in a frame where `parent` is the owner. -/
theorem args_eval {m : Mem} {loc : Env} (hown : OwnerAt c o) (hpar : loc.get? "parent" = some (.ptr o))
    {x : Ident} {v : Value} (hx : loc.get? x = some v) :
    (c.args ++ [rv x]).mapM (evalExpr (m.toStore loc)) = .ok (argsV c o ++ [v]) := by
  unfold FieldCtx.args argsV
  cases c.glob with
  | none => exact mapM_evalExpr_cons (ev_var hpar) (mapM_evalExpr_cons (ev_var hx) rfl)
  | some _ => exact mapM_evalExpr_cons (ev_var hx) rfl

end Amcc.Gen
