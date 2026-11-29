import VLang.CompileEntry
import Amcc.View.GStore
import Amcc.Codegen.CCompileProof
import Amcc.Codegen.FastCheck

/-!
# Standalone `VLang` Wrapper for `Amcc.View.GStore`

Bridges AMCC's schema-generic verified store (`Amcc.View.GStore`) to `VLang`:

1. **`amccSig V cfg : VLang.Sig`** — `Srt := Fin V.np`, `Op := GOp V cfg`,
   `lo := 0`, `hi := 2^64 - 1`.
2. **`amccStore V cfg : VLang.Store (amccSig V cfg) (WfState V)`** — view-level
   preconditions (`pre`), allocator-free relational specs (`spec`, including
   freshness of `poolAllocMaybe` and unique-owner lookup of `ixNext`/`rbPrev`),
   deterministic `run` preserving `GWf`, unconditional `Store.law`, plus
   exported `amccStore_dbInv` and `amccStore_frame`.
3. **`amccEnc` / `amccTarget` / `amccIface`** — instantiates `VLang.Compile.Iface`
   via the trap-free (`Or.inl`) branch of `Iface.opSpec` from `op_shim_callAt`,
   valid in any program `q` extending `storeProg V cfg` (`ExtOf (storeProg V cfg) q`).
4. **`liftExt`** — generic lifting of any `VLang.Compile.Iface` along `ExtOf p q`
   (handling both `.ok` and `.error (.trap k)`).
5. **`compile_correct_c17`** — end-to-end VLang → AMCC CSubset → printed ISO C17
   transfer via `VLang.Compile.compile_correct`, `FastCheck.program2_print_roundtrip_fast`,
   and `Codegen.CCompileProof.printed_c_refines_callAt`.
-/

namespace VLang.AmccStore

open Amcc.Logic Amcc.View Amcc.View.GStore VLang VLang.Compile
  Codegen Codegen.CSem Codegen.CRep Codegen.CCompileProof Codegen.FastCheck

/-! ## 1. Value and Type Isomorphism (`VLang` ↔ `GStore`) -/

def ofGTy {np : Nat} : GTy np → VLang.Ty (Fin np)
  | .int  => .int
  | .bool => .bool
  | .h t  => .h t

def toGTy {np : Nat} : VLang.Ty (Fin np) → GTy np
  | .int  => .int
  | .bool => .bool
  | .h t  => .h t

def ofGVal {np : Nat} : GVal np → VLang.Val (Fin np)
  | .int x   => .int x
  | .bool b  => .bool b
  | .h t mb  => .h t mb

def toGVal {np : Nat} : VLang.Val (Fin np) → GVal np
  | .int x   => .int x
  | .bool b  => .bool b
  | .h t mb  => .h t mb

theorem toGTy_ofGTy {np : Nat} (t : GTy np) : toGTy (ofGTy t) = t := by
  cases t <;> rfl

theorem ofGTy_toGTy {np : Nat} (t : VLang.Ty (Fin np)) : ofGTy (toGTy t) = t := by
  cases t <;> rfl

theorem toGVal_ofGVal {np : Nat} (v : GVal np) : toGVal (ofGVal v) = v := by
  cases v <;> rfl

theorem ofGVal_toGVal {np : Nat} (v : VLang.Val (Fin np)) : ofGVal (toGVal v) = v := by
  cases v <;> rfl

theorem ofGVal_ty {np : Nat} (v : GVal np) : (ofGVal v).ty = ofGTy v.ty := by
  cases v <;> rfl

theorem toGVal_ty {np : Nat} (v : VLang.Val (Fin np)) : (toGVal v).ty = toGTy v.ty := by
  cases v <;> rfl

theorem toGVal_ofGVal_opt {np : Nat} (mv : Option (GVal np)) :
    (mv.map ofGVal).map toGVal = mv := by
  cases mv with
  | none => rfl
  | some v => simp [toGVal_ofGVal]

/-! ## 2. `VLang.Sig` and `VLang.Store` for Any Schema View -/

/-- VLang signature for any AMCC schema view `V` and store configuration `cfg`. -/
def amccSig {p : CSubset.Program} (V : VSch p) (cfg : StoreCfg V) : VLang.Sig where
  Srt  := Fin V.np
  Op   := GOp V cfg
  args := fun op => (op.args V cfg).map ofGTy
  res  := fun op => (op.res V cfg).map ofGTy
  lo   := 0
  hi   := 2 ^ 64 - 1

/-- Generic `VLang.Store` instance over well-formed store states `WfState V`. -/
instance amccStore {p : CSubset.Program} (V : VSch p) (cfg : StoreCfg V) :
    VLang.Store (amccSig V cfg) (WfState V) where
  View := Amcc.View.State V.np V.ni
  view := WfState.view
  pre  := fun db op vs => GStore.pre V cfg db op (vs.map toGVal)
  spec := fun db op vs db' res => GStore.spec V cfg db op (vs.map toGVal) db' (res.map toGVal)
  run  := fun s op vs =>
    let r := GStore.run V cfg s op (vs.map toGVal)
    (r.1, r.2.map ofGVal)
  law  := fun s op vs hpre => by
    dsimp only
    rw [toGVal_ofGVal_opt]
    exact GStore.law V cfg s op (vs.map toGVal) hpre

/-- Every store state exposes the view-level invariant `DbInv V`. -/
theorem amccStore_dbInv {p : CSubset.Program} (V : VSch p) (cfg : StoreCfg V) (s : WfState V) :
    DbInv V (Store.view (G := amccSig V cfg) s) :=
  s.dbInv

/-- Every store operation preserves all slots outside its footprint `GStore.fp`. -/
theorem amccStore_frame {p : CSubset.Program} (V : VSch p) (cfg : StoreCfg V)
    (s : WfState V) (op : GOp V cfg) (vs : List (VLang.Val (Fin V.np))) :
    SameOutside V (GStore.fp V cfg s.1 op (vs.map toGVal)) s.1
      (Store.run (G := amccSig V cfg) s op vs).1.1 :=
  GStore.frame V cfg s op (vs.map toGVal)

/-! ## 3. `Enc`, `Target`, and Trap-Free `Iface` -/

/-- Canonical handle encoding: every pool handle `b` lives at `Tpool.rowP b`. -/
def amccEnc {p : CSubset.Program} (V : VSch p) (cfg : StoreCfg V) :
    VLang.Compile.Enc (amccSig V cfg) where
  hptr := fun _ b => Amcc.Gen.Tpool.rowP b
  inj  := fun _ _ _ h => by simp [Amcc.Gen.Tpool.rowP] at h; exact h

theorem encV_amccEnc_eq_toAbi {p : CSubset.Program} (V : VSch p) (cfg : StoreCfg V)
    (v : VLang.Val (Fin V.np)) :
    encV (amccEnc V cfg) v = (toGVal v).toAbi := by
  cases v with
  | int x => rfl
  | bool b => rfl
  | h t mb => cases mb <;> rfl

theorem encV_amccEnc_ofGVal {p : CSubset.Program} (V : VSch p) (cfg : StoreCfg V)
    (v : GVal V.np) :
    encV (amccEnc V cfg) (ofGVal v) = v.toAbi := by
  rw [encV_amccEnc_eq_toAbi, toGVal_ofGVal]

theorem gResOk_to_resOk {p : CSubset.Program} (V : VSch p) (cfg : StoreCfg V)
    {rt : Option (GTy V.np)} {rv : Option (GVal V.np)}
    (h : gResOk rt rv) :
    ResOk (G := amccSig V cfg) (rt.map ofGTy) (rv.map ofGVal) := by
  cases rt with
  | none =>
    cases rv with
    | none => trivial
    | some _ => cases h
  | some t =>
    cases rv with
    | none => cases h
    | some v =>
      obtain ⟨hty, hok⟩ := h
      refine ⟨by rw [ofGVal_ty, hty], ?_⟩
      cases v with
      | int x => exact hok
      | bool _ => trivial
      | h _ _ => trivial

/-- Compiler target mapping every generic-store op to its `gs_*` shim function. -/
def amccTarget {p : CSubset.Program} (V : VSch p) (cfg : StoreCfg V) (pfx : String := "vl_") :
    VLang.Compile.Target (amccSig V cfg) where
  instName := "_inst"
  instTy   := cfg.instTy
  srtTy    := fun t => .strct (V.pool t).elem
  opFn     := GOp.shimName V cfg
  pfx      := pfx

/-- **Generic trap-free `VLang.Compile.Iface`** for any schema view `V`, config `cfg`,
proof bundle `pr : StoreProofs V cfg`, and linked C program `q` extending `storeProg V cfg`. -/
def amccIface {p q : CSubset.Program} (V : VSch p) (cfg : StoreCfg V)
    (pr : StoreProofs V cfg) (hE : ExtOf (storeProg V cfg) q)
    (instV : CSubset.Value) (pfx : String := "vl_") :
    VLang.Compile.Iface (amccEnc V cfg) (amccTarget V cfg pfx) q (WfState V) where
  Coup  := fun m s => GAbs V m s.1
  instV := instV
  K     := storeK V
  opSpec := fun op vals s m d hA _ _ hpre => by
    obtain ⟨m', hc, hA', hres⟩ :=
      op_shim_callAt V cfg pr hE instV op (vals.map toGVal) s m d hA hpre
    refine Or.inl ⟨m', ?_, hA', gResOk_to_resOk V cfg hres⟩
    have hmap : vals.map (encV (amccEnc V cfg)) = (vals.map toGVal).map GVal.toAbi := by
      rw [List.map_map]
      exact List.map_congr_left fun v _ => encV_amccEnc_eq_toAbi V cfg v
    have hopt : ((GStore.run V cfg s op (vals.map toGVal)).2.map ofGVal).map
        (encV (amccEnc V cfg)) =
        (GStore.run V cfg s op (vals.map toGVal)).2.map GVal.toAbi := by
      rw [Option.map_map]
      cases (GStore.run V cfg s op (vals.map toGVal)).2 with
      | none => rfl
      | some v => exact congrArg some (encV_amccEnc_ofGVal V cfg v)
    simpa only [amccTarget, Store.run, hmap, hopt] using hc

/-! ## 4. Generic `Iface.liftExt` (for Any `VLang.Store` / `Iface`) -/

private theorem forLoop_extOf_err
    {B₁ B₂ : CSubset.Store → Except CSubset.Err (CSubset.Store × CSubset.Outcome)}
    {x : CSubset.Ident} {e : CSubset.Err}
    (hOk : ∀ σ r, B₁ σ = .ok r → B₂ σ = .ok r)
    (hErr : ∀ σ, B₁ σ = .error e → B₂ σ = .error e) :
    ∀ (n i : Nat) (σ : CSubset.Store),
      CSubset.forLoop B₁ x i n σ = .error e → CSubset.forLoop B₂ x i n σ = .error e
  | 0, _, _, h => by cases h
  | n + 1, i, σ, h => by
    simp only [CSubset.forLoop, bind, Except.bind] at h ⊢
    cases h1 : B₁ (σ.setLocal x (.u32 (UInt32.ofNat i))) with
    | error e' =>
      rw [h1] at h; cases h
      rw [hErr _ h1]
    | ok r1 =>
      rw [h1] at h
      rw [hOk _ _ h1]
      obtain ⟨σ1, o⟩ := r1
      cases o with
      | normal => exact forLoop_extOf_err hOk hErr n (i + 1) σ1 h
      | ret _ => cases h

private theorem forLoopW_extOf_err
    {B₁ B₂ : CSubset.Store → Except CSubset.Err (CSubset.Store × CSubset.Outcome)}
    {g : CSubset.Expr} {x : CSubset.Ident} {e : CSubset.Err}
    (hOk : ∀ σ r, B₁ σ = .ok r → B₂ σ = .ok r)
    (hErr : ∀ σ, B₁ σ = .error e → B₂ σ = .error e) :
    ∀ (n i : Nat) (σ : CSubset.Store),
      CSubset.forLoopW B₁ g x i n σ = .error e → CSubset.forLoopW B₂ g x i n σ = .error e
  | 0, _, _, h => by cases h
  | n + 1, i, σ, h => by
    simp only [CSubset.forLoopW, bind, Except.bind] at h ⊢
    cases hg : CSubset.evalExpr (σ.setLocal x (.u32 (UInt32.ofNat i))) g with
    | error e' => rw [hg] at h; exact h
    | ok v =>
      rw [hg] at h
      cases v with
      | bool b =>
        cases b with
        | false => cases h
        | true =>
          simp only at h ⊢
          cases h1 : B₁ (σ.setLocal x (.u32 (UInt32.ofNat i))) with
          | error e' =>
            rw [h1] at h; cases h
            rw [hErr _ h1]
          | ok r1 =>
            rw [h1] at h
            rw [hOk _ _ h1]
            obtain ⟨σ1, o⟩ := r1
            cases o with
            | normal => exact forLoopW_extOf_err hOk hErr n (i + 1) σ1 h
            | ret _ => cases h
      | _ => exact h

private theorem execAt_extOf_trap {p p' : CSubset.Program} (hE : ExtOf p p') {k : Nat}
    {c₁ c₂ : CSubset.Stmt → CSubset.Store → Except CSubset.Err (CSubset.Store × CSubset.Outcome)}
    (hcOk : ∀ s σ r, c₁ s σ = .ok r → c₂ s σ = .ok r)
    (hcTrap : ∀ s σ, c₁ s σ = .error (.trap k) → c₂ s σ = .error (.trap k)) :
    ∀ (s : CSubset.Stmt) (σ : CSubset.Store),
      CSubset.execAt p c₁ s σ = .error (.trap k) → CSubset.execAt p' c₂ s σ = .error (.trap k)
  | .skip, _, h => h
  | .assign _ _, _, h => h
  | .ret none, _, h => h
  | .ret (some _), _, h => h
  | .host _ _ _, _, h => h
  | .trap _, _, h => h
  | .alloc x t n, σ, h => by
    have e : CSubset.allocReq p' σ t n = CSubset.allocReq p σ t n := by
      cases n <;> simp only [CSubset.allocReq, hE.1]
    rw [show CSubset.execAt p' c₂ (.alloc x t n) σ = CSubset.execAt p c₁ (.alloc x t n) σ by
      simp only [CSubset.execAt, e]]
    exact h
  | .free _ _, _, h => h
  | .seq a b, σ, h => by
    rw [CSubset.execAt_seq'] at h ⊢
    cases h1 : CSubset.execAt p c₁ a σ with
    | error e =>
      rw [h1] at h; cases h
      rw [execAt_extOf_trap hE hcOk hcTrap a σ h1]; rfl
    | ok r1 =>
      rw [h1] at h
      rw [execAt_extOf hE hcOk a σ r1 h1]
      obtain ⟨σ1, o⟩ := r1
      cases o with
      | normal => exact execAt_extOf_trap hE hcOk hcTrap b σ1 h
      | ret _ => cases h
  | .cond e a b, σ, h => by
    rw [CSubset.execAt_cond'] at h ⊢
    cases h1 : CSubset.evalExpr σ e with
    | error _ => rw [h1] at h; exact h
    | ok v =>
      rw [h1] at h
      simp only [bind, Except.bind] at h ⊢
      cases v with
      | bool y => cases y with
        | true => exact execAt_extOf_trap hE hcOk hcTrap a σ h
        | false => exact execAt_extOf_trap hE hcOk hcTrap b σ h
      | _ => exact h
  | .forN x b body, σ, h => by
    simp only [CSubset.execAt, bind, Except.bind] at h ⊢
    cases h1 : CSubset.evalIndex σ b with
    | error _ => rw [h1] at h; exact h
    | ok n =>
      rw [h1] at h
      exact forLoop_extOf_err (execAt_extOf hE hcOk body) (execAt_extOf_trap hE hcOk hcTrap body) n 0 σ h
  | .forW x b g body, σ, h => by
    simp only [CSubset.execAt, bind, Except.bind] at h ⊢
    cases h1 : CSubset.evalIndex σ b with
    | error _ => rw [h1] at h; exact h
    | ok n =>
      rw [h1] at h
      exact forLoopW_extOf_err (execAt_extOf hE hcOk body) (execAt_extOf_trap hE hcOk hcTrap body) n 0 σ h
  | .call dst f args, σ, h => by
    simp only [CSubset.execAt, bind, Except.bind] at h ⊢
    cases h1 : CSubset.lookupFun p f with
    | error e =>
      rw [h1] at h
      unfold CSubset.lookupFun at h1
      cases hfind : p.funs.find? (·.name == f) <;> simp [hfind] at h1
      subst h1; cases h
    | ok fd =>
      rw [h1] at h
      rw [hE.2 f fd h1]
      simp only at h ⊢
      cases h2 : List.mapM (CSubset.evalExpr σ) args with
      | error _ => rw [h2] at h; exact h
      | ok vs =>
        rw [h2] at h
        simp only at h ⊢
        cases h3 : CSubset.buildFrame σ.toMem fd vs with
        | error _ => rw [h3] at h; exact h
        | ok fr =>
          rw [h3] at h
          simp only at h ⊢
          cases h4 : c₁ fd.body (σ.toMem.toStore fr) with
          | error e =>
            rw [h4] at h; cases h
            rw [hcTrap _ _ h4]
          | ok r4 =>
            rw [h4] at h
            rw [hcOk _ _ _ h4]
            exact h

theorem execStmt_extOf_trap {p p' : CSubset.Program} (hE : ExtOf p p') {k : Nat} :
    ∀ (d : Nat) (s : CSubset.Stmt) (σ : CSubset.Store),
      CSubset.execStmt p d s σ = .error (.trap k) → CSubset.execStmt p' d s σ = .error (.trap k)
  | 0, s, σ, h => execAt_extOf_trap hE (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) s σ h
  | d + 1, s, σ, h => execAt_extOf_trap hE (execStmt_extOf hE d) (execStmt_extOf_trap hE d) s σ h

/-- Extension lifting for trapping calls: a `.trap k` in `p` is the same `.trap k` in `p'`. -/
theorem callAt_extOf_trap {p p' : CSubset.Program} (hE : ExtOf p p') {d k : Nat} {m : CSubset.Mem}
    {f : CSubset.Ident} {args : List CSubset.Value}
    (h : Amcc.Logic.callAt p d m f args = .error (.trap k)) :
    Amcc.Logic.callAt p' d m f args = .error (.trap k) := by
  simp only [Amcc.Logic.callAt, bind, Except.bind] at h ⊢
  cases h1 : CSubset.lookupFun p f with
  | error e =>
    rw [h1] at h
    unfold CSubset.lookupFun at h1
    cases hfind : p.funs.find? (·.name == f) <;> simp [hfind] at h1
    subst h1; cases h
  | ok fd =>
    rw [h1] at h
    rw [hE.2 f fd h1]
    simp only at h ⊢
    cases h2 : CSubset.buildFrame m fd args with
    | error _ => rw [h2] at h; exact h
    | ok fr =>
      rw [h2] at h
      simp only at h ⊢
      cases h3 : CSubset.execStmt p d fd.body (m.toStore fr) with
      | error e =>
        rw [h3] at h; cases h
        rw [execStmt_extOf_trap hE d _ _ h3]
      | ok r3 =>
        rw [h3] at h
        rw [execStmt_extOf hE d _ _ _ h3]
        exact h

/-- **Generic `Iface.liftExt`**: lift any `VLang.Compile.Iface` along `ExtOf p q`
(e.g., when appending compiled VLang functions onto a store program). -/
def liftExt {G : Sig} {S : Type} [Store G S] {E : Enc G} {T : Target G}
    {p q : CSubset.Program} (hE : ExtOf p q) (I : Iface E T p S) : Iface E T q S where
  Coup  := I.Coup
  instV := I.instV
  K     := I.K
  opSpec := fun o vals s m d hc htm hok hpre => by
    rcases I.opSpec o vals s m d hc htm hok hpre with ⟨m', hcall, hc', hres⟩ | ⟨k, htrap, hsoft⟩
    · exact Or.inl ⟨m', callAt_extOf hE hcall, hc', hres⟩
    · exact Or.inr ⟨k, callAt_extOf_trap hE htrap, hsoft⟩

/-! ## 5. Linking Compiled VLang Functions and End-to-End ISO C17 Transfer -/

/-- Append a list of compiled VLang functions onto a base CSubset program. -/
def linkProg (base : CSubset.Program) (funs : List CSubset.FunDef) : CSubset.Program :=
  withShims base funs

theorem extOf_linkProg (base : CSubset.Program) (funs : List CSubset.FunDef) :
    ExtOf base (linkProg base funs) :=
  extOf_withShims base funs

/-- **End-to-end VLang → AMCC → printed ISO C17 theorem** for any VLang program `P`
running on `amccStore V cfg` and linked into a CSubset program `q` extending `storeProg V cfg`.

Given:
- `hwf : q.wf = true`, `hc17 : C17Ok q = true`, `hpr : PrintableOkFast q = true`,
- `hL : ProgLinked (amccTarget V cfg pfx) P q`,
- a VLang run `runEntry P f fname args s = .ok (v, s')` starting from coupled C17 memory `cm`/`m`,

parsing the printed C header/implementation `(Codegen.header q, Codegen.impl q)` succeeds
with a C17 program `cp` that executes `pfx ++ fname` with **zero ISO C17 undefined behavior**,
either returning the exact encoded value `v` in C17 memory coupled to `s'` (preserving `GAbs`,
`MemRep`, `MemTyped`, `AllSizesOk`), or trapping cleanly with a non-compiler `Soft` trap code. -/
theorem compile_correct_c17 {p q : CSubset.Program}
    (V : VSch p) (cfg : StoreCfg V) (pr : StoreProofs V cfg)
    (hE : ExtOf (storeProg V cfg) q) (instV : CSubset.Value) (pfx : String := "vl_")
    (hwf : q.wf = true) (hc17 : C17Ok q = true) (hpr : PrintableOkFast q = true)
    {P : VLang.Program (amccSig V cfg)}
    (hL : ProgLinked (amccTarget V cfg pfx) P q)
    {fname : VLang.Ident} {fd : VLang.FunDef (amccSig V cfg)}
    (hl : VLang.lookupFun P fname = .ok fd)
    {args : List (VLang.Val (Fin V.np))} (hargs : ∀ v ∈ args, VOk (G := amccSig V cfg) v)
    {penv : List (VLang.Ident × VLang.Val (Fin V.np))}
    (hp : VLang.bindParams fd.params args = .ok penv)
    {s s' : WfState V} {v : VLang.Val (Fin V.np)}
    {m : CSubset.Mem} (hA : GAbs V m s.1)
    {f c d : Nat} (hD : DepthOk P c f fd.body)
    (hrun : VLang.runEntry P f fname args s = .ok (v, s'))
    {ht : HeapTypes} {cm : CMem} {cargs : List CSem.Val} {cfd : CSubset.FunDef}
    (hlk : CSubset.lookupFun q (pfx ++ fname) = .ok cfd)
    (hht : HostTyped q m.host)
    (hmr : MemRep cm m) (hmt : MemTyped q ht m) (has : AllSizesOk q ht)
    (hrargs : Forall₂ ValRep cargs (instV :: args.map (encV (amccEnc V cfg))))
    (htyargs : Forall₂ (fun v vt => ValHasTy q ht v vt.toTy ∧ (vt = .span → CSubset.SpanIn (m.toStore []) v))
      (instV :: args.map (encV (amccEnc V cfg))) (cfd.params.map Prod.snd)) :
    ∃ cp, parseC q.hosts (Parse.headerBody (Codegen.header q)) (Parse.implBody q.structs (Codegen.impl q)) = some cp ∧
      ((∃ m' cm' cr ht',
          CCallFun cp cm (pfx ++ fname) cargs (.ok cm' cr) ∧
          HtLe ht ht' ∧ MemRep cm' m' ∧
          OptValRep cr (some (encV (amccEnc V cfg) v)) ∧
          MemTyped q ht' m' ∧ AllSizesOk q ht' ∧
          GAbs V m' s'.1 ∧ VOk (G := amccSig V cfg) v) ∨
       (∃ k, CCallFun cp cm (pfx ++ fname) cargs (.trap k) ∧ Soft k)) := by
  have hparse := program2_print_roundtrip_fast hwf hpr
  let I := amccIface V cfg pr hE instV pfx
  have hcc := VLang.Compile.compile_correct I rfl rfl hL hl hargs hp hA f c d hD
  rw [hrun] at hcc
  simp only [EntryRel] at hcc
  obtain ⟨cp, hpc, hokRef, htrapRef⟩ :=
    printed_c_refines_callAt (d := d + I.K + c + 1) hparse hc17 hlk hht hmr hmt has hrargs htyargs
  refine ⟨cp, hpc, ?_⟩
  rcases hcc with ⟨m', hcall, hA', hvok⟩ | ⟨k, htrap, hsoft⟩
  · obtain ⟨cm', cr, ht', hcc17, htle, hmr', hvr', hmt', has'⟩ := hokRef m' _ hcall
    exact Or.inl ⟨m', cm', cr, ht', hcc17, htle, hmr', hvr', hmt', has', hA', hvok⟩
  · exact Or.inr ⟨k, htrapRef k htrap, hsoft⟩

end VLang.AmccStore
