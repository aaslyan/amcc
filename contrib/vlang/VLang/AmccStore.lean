import VLang.CompileEntry
import Amcc.View.GStore
import Amcc.View.Start
import Amcc.Codegen.CCompileProof
import Amcc.Codegen.CStart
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
5. **`compile_correct_c17` & `compile_correct_c17_normPrint`** — end-to-end
   VLang → AMCC CSubset → printed ISO C17 transfer via
   `VLang.Compile.compile_correct`, `FastCheck.program2_print_roundtrip_fast` /
   `program2_print_normPrint_roundtrip_fast`, and
   `Codegen.CCompileProof.printed_c_refines_callAt`.
-/

namespace VLang.AmccStore

open Amcc.Logic Amcc.View Amcc.View.GStore VLang VLang.Compile
  Codegen Codegen.CSem Codegen.CRep Codegen.CCompileProof Codegen.CStart Codegen.FastCheck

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

private theorem pathTy_same_layout {p₁ p₂ : CSubset.Program} {ht : HeapTypes}
    (hs : p₁.structs = p₂.structs) (hg : p₁.globals = p₂.globals) (hr : p₁.ro = p₂.ro)
    (q : CSubset.Path) :
    pathTy p₁ ht q = pathTy p₂ ht q := by
  unfold pathTy rootTy
  cases q.root <;> simp [hs, hg, hr]

private theorem forall₂_imp {α β : Type} {P Q : α → β → Prop}
    (hPQ : ∀ a b, P a b → Q a b) : ∀ {xs ys}, Forall₂ P xs ys → Forall₂ Q xs ys
  | _, _, .nil => .nil
  | _, _, .cons h tl => .cons (hPQ _ _ h) (forall₂_imp hPQ tl)

mutual
private theorem valHasTy_same_layout {p₁ p₂ : CSubset.Program} {ht : HeapTypes}
    (hs : p₁.structs = p₂.structs) (hg : p₁.globals = p₂.globals) (hr : p₁.ro = p₂.ro) :
    ∀ (v : CSubset.Value) (t : CSubset.Ty), ValHasTy p₁ ht v t → ValHasTy p₂ ht v t
  | .u8 _, .scalar .u8, h => h
  | .u32 _, .scalar .u32, h => h
  | .u64 _, .scalar .u64, h => h
  | .bool _, .scalar .bool, h => h
  | .null, .ptr _, h => h
  | .ptr q, .ptr t, h => by simpa [CRep.ValHasTy, pathTy_same_layout hs hg hr] using h
  | .span q _ _, .span, h => by simpa [CRep.ValHasTy, pathTy_same_layout hs hg hr] using h
  | .strct fs, .strct nm, h => by
    obtain ⟨sd, hsd, hfs⟩ := h
    exact ⟨sd, hs ▸ hsd, valFieldsHasTy_same_layout hs hg hr fs sd.fields hfs⟩
  | .arr vs, .arr elem _, h => valListHasTy_same_layout hs hg hr vs elem h
  | .u8 _, .scalar .u32, h | .u8 _, .scalar .u64, h | .u8 _, .scalar .bool, h
  | .u8 _, .ptr _, h | .u8 _, .strct _, h | .u8 _, .arr _ _, h | .u8 _, .span, h
  | .u32 _, .scalar .u8, h | .u32 _, .scalar .u64, h | .u32 _, .scalar .bool, h
  | .u32 _, .ptr _, h | .u32 _, .strct _, h | .u32 _, .arr _ _, h | .u32 _, .span, h
  | .u64 _, .scalar .u8, h | .u64 _, .scalar .u32, h | .u64 _, .scalar .bool, h
  | .u64 _, .ptr _, h | .u64 _, .strct _, h | .u64 _, .arr _ _, h | .u64 _, .span, h
  | .bool _, .scalar .u8, h | .bool _, .scalar .u32, h | .bool _, .scalar .u64, h
  | .bool _, .ptr _, h | .bool _, .strct _, h | .bool _, .arr _ _, h | .bool _, .span, h
  | .null, .scalar _, h | .null, .strct _, h | .null, .arr _ _, h | .null, .span, h
  | .ptr _, .scalar _, h | .ptr _, .strct _, h | .ptr _, .arr _ _, h | .ptr _, .span, h
  | .span _ _ _, .scalar _, h | .span _ _ _, .ptr _, h | .span _ _ _, .strct _, h | .span _ _ _, .arr _ _, h
  | .strct _, .scalar _, h | .strct _, .ptr _, h | .strct _, .arr _ _, h | .strct _, .span, h
  | .arr _, .scalar _, h | .arr _, .ptr _, h | .arr _, .strct _, h | .arr _, .span, h =>
    False.elim h

private theorem valFieldsHasTy_same_layout {p₁ p₂ : CSubset.Program} {ht : HeapTypes}
    (hs : p₁.structs = p₂.structs) (hg : p₁.globals = p₂.globals) (hr : p₁.ro = p₂.ro) :
    ∀ (fs : List (CSubset.Ident × CSubset.Value)) (fts : List (CSubset.Ident × CSubset.Ty)),
      ValFieldsHasTy p₁ ht fs fts → ValFieldsHasTy p₂ ht fs fts
  | [], [], _ => trivial
  | (_, v) :: r₁, (_, t) :: r₂, ⟨hk, hv, hr'⟩ =>
    ⟨hk, valHasTy_same_layout hs hg hr v t hv, valFieldsHasTy_same_layout hs hg hr r₁ r₂ hr'⟩
  | [], _ :: _, h | _ :: _, [], h => False.elim h

private theorem valListHasTy_same_layout {p₁ p₂ : CSubset.Program} {ht : HeapTypes}
    (hs : p₁.structs = p₂.structs) (hg : p₁.globals = p₂.globals) (hr : p₁.ro = p₂.ro) :
    ∀ (vs : List CSubset.Value) (t : CSubset.Ty),
      ValListHasTy p₁ ht vs t → ValListHasTy p₂ ht vs t
  | [], _, _ => trivial
  | v :: rest, t, ⟨hv, hr'⟩ =>
    ⟨valHasTy_same_layout hs hg hr v t hv, valListHasTy_same_layout hs hg hr rest t hr'⟩
end

private theorem envTyped_same_layout {p₁ p₂ : CSubset.Program} {ht : HeapTypes}
    (hs : p₁.structs = p₂.structs) (hg : p₁.globals = p₂.globals) (hr : p₁.ro = p₂.ro)
    {e : CSubset.Env} {ds : List (CSubset.Ident × CSubset.Ty)}
    (h : EnvTyped p₁ ht e ds) : EnvTyped p₂ ht e ds :=
  forall₂_imp (fun _ _ hkv => ⟨hkv.1, valHasTy_same_layout hs hg hr _ _ hkv.2⟩) h

private theorem memTyped_same_layout {p₁ p₂ : CSubset.Program} {ht : HeapTypes} {m : CSubset.Mem}
    (hs : p₁.structs = p₂.structs) (hg : p₁.globals = p₂.globals) (hr : p₁.ro = p₂.ro)
    (h : MemTyped p₁ ht m) : MemTyped p₂ ht m where
  glb := by
    rw [← hg]
    exact envTyped_same_layout hs hg hr h.glb
  ro := by
    rw [← hr]
    exact envTyped_same_layout hs hg hr h.ro
  hp := fun b v hbv => by
    obtain ⟨tb, htb, hvt⟩ := h.hp b v hbv
    exact ⟨tb, htb, valHasTy_same_layout hs hg hr v tb hvt⟩
  fresh := h.fresh

private theorem allSizesOk_same_layout {p₁ p₂ : CSubset.Program} {ht : HeapTypes}
    (hs : p₁.structs = p₂.structs) (hg : p₁.globals = p₂.globals) (hr : p₁.ro = p₂.ro)
    (h : AllSizesOk p₁ ht) : AllSizesOk p₂ ht where
  structs := hs ▸ h.structs
  globals := hs ▸ hg ▸ hr ▸ h.globals
  hp := h.hp

private theorem hostTyped_same_layout {p₁ p₂ : CSubset.Program} {h : CSubset.Host}
    (hs : p₁.structs = p₂.structs) (hg : p₁.globals = p₂.globals) (hr : p₁.ro = p₂.ro)
    (hh : p₁.hosts = p₂.hosts)
    (hht : HostTyped p₁ h) : HostTyped p₂ h := by
  intro ht σ hd vs v rt hmt has hfind hret hrep
  obtain ⟨hv, hsp⟩ := hht ht σ hd vs v rt
    (memTyped_same_layout hs.symm hg.symm hr.symm hmt)
    (allSizesOk_same_layout hs.symm hg.symm hr.symm has)
    (hh ▸ hfind) hret hrep
  exact ⟨valHasTy_same_layout hs hg hr v rt.toTy hv, hsp⟩

/-- **End-to-end VLang → AMCC → printed ISO C17 theorem modulo `normPrint`**
(`normSeq ∘ normU8Band`). Use this whenever a compiled VLang function contains
left-nested `.seq` or `u8` band casts so `PrintableOkFast (normPrint q) = true`
holds while the printed C text is byte-for-byte identical to `q`. -/
theorem compile_correct_c17_normPrint {p q : CSubset.Program}
    (V : VSch p) (cfg : StoreCfg V) (pr : StoreProofs V cfg)
    (hE : ExtOf (storeProg V cfg) q) (instV : CSubset.Value) (pfx : String := "vl_")
    (hwf : q.wf = true) (hc17 : C17Ok q = true)
    (hpr : PrintableOkFast (Codegen.PrintParseProof.normPrint q) = true)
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
  let qn := Codegen.PrintParseProof.normPrint q
  have hst : q.structs = qn.structs := rfl
  have hgl : q.globals = qn.globals := rfl
  have hro : q.ro = qn.ro := rfl
  have hho : q.hosts = qn.hosts := rfl
  have hhb : Parse.headerBody (Codegen.header qn) = Parse.headerBody (Codegen.header q) :=
    Codegen.PrintParseProof.normPrint_headerBody q
  have hib : Parse.implBody qn.structs (Codegen.impl qn) =
      Parse.implBody q.structs (Codegen.impl q) :=
    Codegen.PrintParseProof.normPrint_implBody q.structs q
  have hparse : Parse.program2 qn.hosts (Parse.headerBody (Codegen.header qn))
      (Parse.implBody qn.structs (Codegen.impl qn)) = some qn := by
    rw [hhb, hib]
    exact program2_print_normPrint_roundtrip_fast hwf hpr
  have hc17n : C17Ok qn = true := Codegen.PrintParseProof.normPrint_c17Ok hc17
  have hlkn : CSubset.lookupFun qn (pfx ++ fname) =
      .ok (Codegen.PrintParseProof.normSeqFun (Codegen.PrintParseProof.normU8BandFun cfd)) := by
    simp only [qn, Codegen.PrintParseProof.normPrint, Codegen.PrintParseProof.normSeq_lookupFun,
      Codegen.PrintParseProof.normU8Band_lookupFun, hlk]
  have htyargsn : Forall₂ (fun v vt => ValHasTy qn ht v vt.toTy ∧ (vt = .span → CSubset.SpanIn (m.toStore []) v))
      (instV :: args.map (encV (amccEnc V cfg)))
      ((Codegen.PrintParseProof.normSeqFun (Codegen.PrintParseProof.normU8BandFun cfd)).params.map Prod.snd) :=
    forall₂_imp (fun v vt h => ⟨valHasTy_same_layout hst hgl hro v vt.toTy h.1, h.2⟩) htyargs
  let I := amccIface V cfg pr hE instV pfx
  have hcc := VLang.Compile.compile_correct I rfl rfl hL hl hargs hp hA f c d hD
  rw [hrun] at hcc
  simp only [EntryRel] at hcc
  obtain ⟨cp, hpc, hokRef, htrapRef⟩ :=
    printed_c_refines_callAt (p := qn) (d := d + I.K + c + 1) hparse hc17n hlkn
      (hostTyped_same_layout hst hgl hro hho hht) hmr
      (memTyped_same_layout hst hgl hro hmt) (allSizesOk_same_layout hst hgl hro has)
      hrargs htyargsn
  rw [hhb, hib] at hpc
  refine ⟨cp, hpc, ?_⟩
  rcases hcc with ⟨m', hcall, hA', hvok⟩ | ⟨k, htrap, hsoft⟩
  · have hcalln : Amcc.Logic.callAt qn (d + I.K + c + 1) m (pfx ++ fname)
        (instV :: args.map (encV (amccEnc V cfg))) = .ok (m', some (encV (amccEnc V cfg) v)) := by
      rw [Codegen.PrintParseProof.normPrint_callAt]; exact hcall
    obtain ⟨cm', cr, ht', hcc17, htle, hmr', hvr', hmt', has'⟩ := hokRef m' _ hcalln
    exact Or.inl ⟨m', cm', cr, ht', hcc17, htle, hmr', hvr',
      memTyped_same_layout hst.symm hgl.symm hro.symm hmt',
      allSizesOk_same_layout hst.symm hgl.symm hro.symm has', hA', hvok⟩
  · have htrapn : Amcc.Logic.callAt qn (d + I.K + c + 1) m (pfx ++ fname)
        (instV :: args.map (encV (amccEnc V cfg))) = .error (.trap k) := by
      rw [Codegen.PrintParseProof.normPrint_callAt]; exact htrap
    exact Or.inr ⟨k, htrapRef k htrapn, hsoft⟩

/-! ## 6. Start-State Corollary (`compile_correct_c17_normPrint_start`) -/

/-- The address of the root global (`&g_Root` / `&g_Db`) is well-typed as
`ValTy.ptr cfg.instTy` at the empty start heap typing `startHeapTypes`. -/
theorem rootPtr_valHasTy_start {p q : CSubset.Program} (V : VSch p) (cfg : StoreCfg V)
    (hglob : (q.globals.find? (·.name == V.g)).map CSubset.GlobalDef.ty = some cfg.instTy) :
    CRep.ValHasTy q startHeapTypes (.ptr ⟨.glob V.g, []⟩) (.ptr cfg.instTy) := by
  simp only [CRep.ValHasTy, pathTy, rootTy, stepsTy]
  cases hf : q.globals.find? (·.name == V.g) with
  | none => simp [hf] at hglob
  | some gd =>
    simp only [hf, Option.map_some, Option.some.injEq] at hglob
    simp [hglob]

private theorem bindParams_start_htyargs {p q : CSubset.Program} (V : VSch p) (cfg : StoreCfg V)
    (pfx : String) (m : CSubset.Mem) :
    ∀ {ps : List (VLang.Ident × VLang.Ty (Fin V.np))} {args : List (VLang.Val (Fin V.np))}
      {penv : List (VLang.Ident × VLang.Val (Fin V.np))},
      VLang.bindParams (G := amccSig V cfg) ps args = .ok penv →
      (∀ v ∈ args, ∀ t b, v ≠ .h t (some b)) →
      Forall₂ (fun v vt => CRep.ValHasTy q startHeapTypes v vt.toTy ∧
          (vt = .span → CSubset.SpanIn (m.toStore []) v))
        (args.map (encV (amccEnc V cfg)))
        ((ps.map fun x => (x.1, VLang.Compile.valTy (amccTarget V cfg pfx) x.2)).map Prod.snd)
  | [], [], _, _, _ => .nil
  | [], _ :: _, _, hp, _ => by simp [VLang.bindParams] at hp
  | _ :: _, [], _, hp, _ => by simp [VLang.bindParams] at hp
  | (x, t) :: ps, v :: args, penv, hp, hnoH => by
    simp only [VLang.bindParams] at hp
    split at hp
    · rename_i hty
      cases hrest : VLang.bindParams (G := amccSig V cfg) ps args with
      | error _ => rw [hrest] at hp; cases hp
      | ok penv' =>
        simp only [List.map_cons]
        refine .cons ?_ (bindParams_start_htyargs V cfg pfx m hrest
          (fun w hw => hnoH w (List.mem_cons_of_mem _ hw)))
        cases v with
        | int n =>
          cases t <;> simp only [VLang.Val.ty, reduceCtorEq] at hty
          exact ⟨trivial, fun h => by cases h⟩
        | bool b =>
          cases t <;> simp only [VLang.Val.ty, reduceCtorEq] at hty
          exact ⟨trivial, fun h => by cases h⟩
        | h s mb =>
          cases mb with
          | none =>
            cases t <;> simp only [VLang.Val.ty, reduceCtorEq] at hty
            exact ⟨trivial, fun h => by cases h⟩
          | some b =>
            exact False.elim (hnoH (.h s (some b)) (List.mem_cons_self ..) s b rfl)
    · cases hp

private theorem cFun_params_eq {p : CSubset.Program} (V : VSch p) (cfg : StoreCfg V) (pfx : String)
    {F : VLang.Compile.Sigs (G := amccSig V cfg)} {fd : VLang.FunDef (amccSig V cfg)}
    {cfd : CSubset.FunDef}
    (hcf : VLang.Compile.cFun (amccTarget V cfg pfx) F fd = some cfd) :
    cfd.params = (("_inst", .ptr cfg.instTy) ::
      fd.params.map fun x => (x.1, VLang.Compile.valTy (amccTarget V cfg pfx) x.2)) := by
  unfold VLang.Compile.cFun at hcf
  simp only [bind, Option.bind] at hcf
  cases hcs : VLang.Compile.cStmt (amccTarget V cfg pfx) F fd.ret (fd.params ++ fd.locals) 0 fd.body with
  | none => rw [hcs] at hcf; cases hcf
  | some body =>
    rw [hcs] at hcf
    dsimp only at hcf
    split at hcf
    · cases hcf
    · simp only [Option.some.injEq] at hcf
      subst hcf
      rfl

/-- **Start-state corollary of `compile_correct_c17_normPrint`**:
executes a compiled VLang entry function directly from the parsed ISO C17 program's
start memory `cStartMem cp al CHost.none []` with **no memory hypotheses**
(`hA`, `hht`, `hmr`, `hmt`, `has`, and `htyargs` are all discharged at start).

What remains as hypotheses:
- static schema/program checks (`storeBase_wf`, `view_startOk`, `q.wf`, `C17Ok`,
  `PrintableOkFast (normPrint q)`, `q.globals = p.globals`, `q.ro = []`);
- the VLang execution from `wfStartState … al`;
- `hinst` (the `_inst` pointer is well-typed at start, e.g. `&g_Db` via `rootPtr_valHasTy_start`),
  `hnoH` (no non-null heap handle is passed before any block exists), and
  `hrargs` (representation of the caller's C17 arguments `cargs`). -/
theorem compile_correct_c17_normPrint_start {p q : CSubset.Program}
    (V : VSch p) (cfg : StoreCfg V) (pr : StoreProofs V cfg)
    (hE : ExtOf (storeProg V cfg) q)
    (hgl : q.globals = p.globals) (hro : q.ro = [])
    (hwfP : p.wf = true) (hsok : V.startOkB = true)
    (instV : CSubset.Value) (pfx : String := "vl_")
    (al : CSubset.Alloc := CSubset.Alloc.always)
    (hwf : q.wf = true) (hc17 : C17Ok q = true)
    (hpr : PrintableOkFast (Codegen.PrintParseProof.normPrint q) = true)
    {P : VLang.Program (amccSig V cfg)}
    (hL : ProgLinked (amccTarget V cfg pfx) P q)
    {fname : VLang.Ident} {fd : VLang.FunDef (amccSig V cfg)}
    (hl : VLang.lookupFun P fname = .ok fd)
    {args : List (VLang.Val (Fin V.np))} (hargs : ∀ v ∈ args, VOk (G := amccSig V cfg) v)
    (hnoH : ∀ v ∈ args, ∀ t b, v ≠ .h t (some b))
    {penv : List (VLang.Ident × VLang.Val (Fin V.np))}
    (hp : VLang.bindParams fd.params args = .ok penv)
    {s' : WfState V} {v : VLang.Val (Fin V.np)}
    {f c : Nat} (hD : DepthOk P c f fd.body)
    (hrun : VLang.runEntry P f fname args
      (wfStartState V pr.hN.poolOrd hwfP hsok al) = .ok (v, s'))
    {cargs : List CSem.Val} {cfd : CSubset.FunDef}
    (hlk : CSubset.lookupFun q (pfx ++ fname) = .ok cfd)
    (hinst : CRep.ValHasTy q startHeapTypes instV (.ptr cfg.instTy))
    (hrargs : Forall₂ ValRep cargs (instV :: args.map (encV (amccEnc V cfg)))) :
    ∃ cp, parseC q.hosts (Parse.headerBody (Codegen.header q))
            (Parse.implBody q.structs (Codegen.impl q)) = some cp ∧
      cStartMem? cp al CHost.none [] = some (cStartMem cp al CHost.none []) ∧
      ((∃ m' cm' cr ht',
          CCallFun cp (cStartMem cp al CHost.none []) (pfx ++ fname) cargs (.ok cm' cr) ∧
          HtLe startHeapTypes ht' ∧ MemRep cm' m' ∧
          OptValRep cr (some (encV (amccEnc V cfg) v)) ∧
          MemTyped q ht' m' ∧ AllSizesOk q ht' ∧
          GAbs V m' s'.1 ∧ VOk (G := amccSig V cfg) v) ∨
       (∃ k, CCallFun cp (cStartMem cp al CHost.none []) (pfx ++ fname) cargs (.trap k) ∧ Soft k)) := by
  obtain ⟨cp, hpc, _⟩ := parseC_of_printed_normPrint hwf hpr
  obtain ⟨hcst, _, hmr, hmt, has, hht⟩ := cStartMem_of_printed_normPrint hwf hc17 hpr hpc hro al
  have hstEq : q.structs = p.structs := hE.1
  have hA : GAbs V (startMem q al CSubset.Host.none [])
      (wfStartState V pr.hN.poolOrd hwfP hsok al).1 :=
    gAbs_startMem_ext V hstEq hgl hwfP hsok al CSubset.Host.none []
  have htyargs : Forall₂ (fun v vt => CRep.ValHasTy q startHeapTypes v vt.toTy ∧
      (vt = .span → CSubset.SpanIn ((startMem q al CSubset.Host.none []).toStore []) v))
      (instV :: args.map (encV (amccEnc V cfg))) (cfd.params.map Prod.snd) := by
    obtain ⟨hmem, hname⟩ := lookupFun_mem_name hl
    obtain ⟨cfd', hcf, hlk'⟩ := hL fd hmem
    simp only [amccTarget] at hlk'
    rw [hname, hlk] at hlk'
    cases hlk'
    rw [cFun_params_eq V cfg pfx hcf, List.map_cons]
    exact .cons ⟨hinst, fun h => by cases h⟩
      (bindParams_start_htyargs V cfg pfx (startMem q al CSubset.Host.none []) hp hnoH)
  obtain ⟨cp', hpc', hres⟩ :=
    compile_correct_c17_normPrint V cfg pr hE instV pfx hwf hc17 hpr hL hl hargs hp hA (d := 0) hD hrun
      hlk hht hmr hmt has hrargs htyargs
  rw [hpc] at hpc'; cases hpc'
  exact ⟨cp, hpc, hcst, hres⟩

end VLang.AmccStore
