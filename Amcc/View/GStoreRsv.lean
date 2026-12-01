import Amcc.View.GStoreIx

/-!
# Generic Store — Non-Trapping Index Reserve (`Amcc.View.GStoreRsv`)

Implements `ixReserveMaybe (k : Fin V.ni)` for all growing index kinds
(`Ohash`, chained unique `Thash`, chained non-unique `ThashNu`, and `Bheap`,
analogous to `aryReserveMaybe` for `Tary`), without touching any generated
C emitter files:

- Pure growth arithmetic (`nextPow2Ge4`, `ixGrowthCap`, `ixGrowthReq`, `ixGrowthAh`)
  matching `Thash`, `Ohash`, and `Bheap` doubling rules exactly;
- Self-contained non-trapping VLang-ABI C-subset shims (`gs_<Ix>_AbsReserveMaybe`)
  returning `bool` (`false` on allocator refusal instead of trapping) with
  `shimC17Ok = true`;
- Computable `Bool` precondition `ixReserveMaybe_pre`, deterministic transition
  `ixReserveMaybe_run` on `GState V`, `GWf` preservation, allocator-free
  `ixReserveMaybe_spec` + `ixReserveMaybe_spec_holds`, `SameOutside` footprint
  `{.ix k o, .alloc}`, and exact run-level progress laws;
- `HasIxReserve V k rk` capability bundle and `ExtOf`-lifted trap-free `callAt`
  soundness theorem `ixReserveMaybe_shim_callAt` reusing the verified rehash
  and copy invariants from `ThashGrow`, `OhashRehash`/`OhashGrow`, and `BheapGrow`.
-/

set_option maxHeartbeats 1600000

namespace Amcc.View.GStore

open CSubset Amcc.Logic Amcc.Gen Amcc.Exec Amcc.View Amcc.View.ExactAlloc Amcc.Containers
open Amcc.Gen.Tpool (rowP encR)
open Amcc.Gen.ThashC (allocM freeM readMem_free_ne readMem_alloc_ne readMem_alloc_root allocM_fresh free_fresh)
open Codegen.CRep Codegen.CCompileProof

/-! ## 1. Growth discipline and pure arithmetic (`IxRsvKind`, `nextPow2Ge4`) -/

/-- Growth discipline for an index that supports `ixReserveMaybe`. -/
inductive IxRsvKind where
  /-- Chained `Thash` / `ThashNu` (capacity = `buckets_n = nextPow2Ge4 n`). -/
  | thash
  /-- Open-addressing `Ohash` (capacity = `slots_n / 2`, `slots_n = nextPow2Ge4 (2 * n)`). -/
  | ohash
  /-- Binary heap `Bheap` (capacity = `max = max (max (2 * old) n) 4`). -/
  | bheap
  deriving DecidableEq, Repr

/-- Fuel-bounded doubling from `cur` until `cur ≥ n`, matching `loopW "_it" (.lit 32)`. -/
def nextPow2From : Nat → Nat → Nat → Nat
  | 0, cur, _ => cur
  | fuel + 1, cur, n => if cur < n then nextPow2From fuel (cur + cur) n else cur

/-- Smallest power of two `≥ max 4 n` (for `n ≤ 2^30`). -/
def nextPow2Ge4 (n : Nat) : Nat := nextPow2From 32 4 n

private theorem nextPow2From_spec :
    ∀ (fuel j n : Nat), 2 ≤ j → j ≤ 30 → 30 - j < fuel → n ≤ 2 ^ 30 →
      ∃ kk, j ≤ kk ∧ kk ≤ 30 ∧ n ≤ 2 ^ kk ∧ (j < kk → 2 ^ (kk - 1) < n) ∧
        nextPow2From fuel (2 ^ j) n = 2 ^ kk
  | 0, _, _, _, _, hfuel, _ => by omega
  | fuel + 1, j, n, hj2, hj30, hfuel, hn30 => by
    unfold nextPow2From
    by_cases hlt : 2 ^ j < n
    · rw [if_pos hlt]
      have hj1 : j + 1 ≤ 30 := by
        rcases Nat.lt_or_ge j 30 with h | h
        · omega
        · have : j = 30 := by omega
          subst this; omega
      have heq : 2 ^ j + 2 ^ j = 2 ^ (j + 1) := by rw [Nat.pow_succ]; omega
      rw [heq]
      obtain ⟨kk, hjk, hk30, hnk, hmin, hres⟩ :=
        nextPow2From_spec fuel (j + 1) n (by omega) hj1 (by omega) hn30
      refine ⟨kk, by omega, hk30, hnk, fun hgt => ?_, hres⟩
      by_cases h1 : j + 1 < kk
      · exact hmin h1
      · have : kk = j + 1 := by omega
        subst this; simpa using hlt
    · rw [if_neg hlt]
      exact ⟨j, Nat.le_refl _, hj30, by omega, fun h => by omega, rfl⟩

theorem nextPow2Ge4_spec {n : Nat} (hn : n ≤ 2 ^ 30) :
    ∃ kk, 2 ≤ kk ∧ kk ≤ 30 ∧ n ≤ 2 ^ kk ∧ (2 < kk → 2 ^ (kk - 1) < n) ∧
      nextPow2Ge4 n = 2 ^ kk :=
  nextPow2From_spec 32 2 n (Nat.le_refl _) (by decide) (by decide) hn

theorem nextPow2Ge4_ge {n : Nat} (hn : n ≤ 2 ^ 30) : n ≤ nextPow2Ge4 n := by
  obtain ⟨_, _, _, hle, _, heq⟩ := nextPow2Ge4_spec hn
  rw [heq]; exact hle

theorem nextPow2Ge4_ge_4 {n : Nat} (hn : n ≤ 2 ^ 30) : 4 ≤ nextPow2Ge4 n := by
  obtain ⟨kk, hk2, _, _, _, heq⟩ := nextPow2Ge4_spec hn
  rw [heq]
  exact Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hk2)

theorem nextPow2Ge4_le_30 {n : Nat} (hn : n ≤ 2 ^ 30) : nextPow2Ge4 n ≤ 2 ^ 30 := by
  obtain ⟨kk, _, hk30, _, _, heq⟩ := nextPow2Ge4_spec hn
  rw [heq]
  exact Nat.pow_le_pow_right (by decide) hk30

private theorem nextPow2From_double_step {fuel j n : Nat}
    (hlt : 2 ^ j < n) :
    nextPow2From (fuel + 1) (2 ^ j) n = nextPow2From fuel (2 ^ (j + 1)) n := by
  rw [nextPow2From, if_pos hlt, show 2 ^ j + 2 ^ j = 2 ^ (j + 1) by rw [Nat.pow_succ]; omega]

/-- Exact doubling loop lemma: running `loopW "_it" (.lit 32) (lt (rv "_nb") (rv "n")) ...`
from `_nb = 4` computes the exact power of two `2^kk = nextPow2Ge4 n.toNat`
(so the allocator request size is deterministic and matches `ixGrowthReq`). -/
theorem double_loop_exact {p : Program} {c : Cl} {Q : CSubset.Store → Outcome → Prop}
    {as : List Stmt} {M : Mem} {loc : Env} {n : UInt32}
    (hn : n.toNat ≤ 2 ^ 30)
    (hnb : loc.get? "_nb" = some (.u32 (UInt32.ofNat (2 ^ 2))))
    (hnl : loc.get? "n" = some (.u32 n))
    (hit : (loc.get? "_it").isSome)
    (k : ∀ (kk : Nat) loc', 2 ≤ kk → kk ≤ 30 → n.toNat ≤ 2 ^ kk →
      nextPow2Ge4 n.toNat = 2 ^ kk →
      loc'.get? "_nb" = some (.u32 (UInt32.ofNat (2 ^ kk))) →
      (∀ y, y ≠ "_nb" → y ≠ "_it" → loc'.get? y = loc.get? y) →
      (loc'.get? "_it").isSome →
      Ex p c as (M.toStore loc') Q) :
    Ex p c (loopW "_it" (.lit 32) (lt (rv "_nb") (rv "n")) [set (lv "_nb") (add (rv "_nb") (rv "_nb"))] :: as)
      (M.toStore loc) Q := by
  let I : Nat → CSubset.Store → Prop := fun j σ => ∃ loc', σ = M.toStore loc' ∧ 2 + j ≤ 30 ∧
    nextPow2Ge4 n.toNat = nextPow2From (32 - j) (2 ^ (2 + j)) n.toNat ∧
    loc'.get? "_nb" = some (.u32 (UInt32.ofNat (2 ^ (2 + j)))) ∧
    (∀ y, y ≠ "_nb" → y ≠ "_it" → loc'.get? y = loc.get? y) ∧ (loc'.get? "_it").isSome
  let E : CSubset.Store → Prop := fun σ => ∃ kk loc', σ = M.toStore loc' ∧ 2 ≤ kk ∧ kk ≤ 30 ∧ n.toNat ≤ 2 ^ kk ∧
    nextPow2Ge4 n.toNat = 2 ^ kk ∧
    loc'.get? "_nb" = some (.u32 (UInt32.ofNat (2 ^ kk))) ∧
    (∀ y, y ≠ "_nb" → y ≠ "_it" → loc'.get? y = loc.get? y) ∧ (loc'.get? "_it").isSome
  refine ex_forW_inv (n := 32) rfl I E ?_ ?_ ⟨loc, rfl, by omega, rfl, hnb, fun _ _ _ => rfl, hit⟩
    (fun σ' ⟨kk, loc', h1, h2, h3, h4, h5, h6, h7, h8⟩ => h1 ▸ k kk loc' h2 h3 h4 h5 h6 h7 h8)
  · rintro j σ hj ⟨loc', rfl, hj30, hnp, hnb', hfr, hit'⟩
    rw [toStore_setLocal]
    have hnb'' : (loc'.set "_it" (.u32 (UInt32.ofNat j))).get? "_nb" =
        some (.u32 (UInt32.ofNat (2 ^ (2 + j)))) := by
      rw [Env.get?_set_ne _ (by decide)]; exact hnb'
    have hnl' : (loc'.set "_it" (.u32 (UInt32.ofNat j))).get? "n" = some (.u32 n) := by
      rw [Env.get?_set_ne _ (by decide), hfr _ (by decide) (by decide)]; exact hnl
    have hp2 : 2 ^ (2 + j) ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hj30
    have hofn : (UInt32.ofNat (2 ^ (2 + j))).toNat = 2 ^ (2 + j) := by
      rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have hg : evalExpr (M.toStore (loc'.set "_it" (.u32 (UInt32.ofNat j)))) (lt (rv "_nb") (rv "n")) =
        .ok (.bool (decide (2 ^ (2 + j) < n.toNat))) := by
      refine (ev_bin_ok (by decide) (by decide) (ev_var hnb'') (ev_var hnl') rfl).trans ?_
      simp [UInt32.lt_iff_toNat_lt, hofn]
    have hfuel : 32 - j = (32 - (j + 1)) + 1 := by omega
    by_cases hlt : 2 ^ (2 + j) < n.toNat
    · have hj' : 2 + (j + 1) ≤ 30 := by
        rcases Nat.lt_or_ge (2 + j) 30 with h | h
        · omega
        · have : 2 + j = 30 := by omega
          rw [this] at hlt; omega
      have hnp' : nextPow2Ge4 n.toNat = nextPow2From (32 - (j + 1)) (2 ^ (2 + (j + 1))) n.toNat := by
        rw [hnp, hfuel, nextPow2From_double_step hlt, show 2 + j + 1 = 2 + (j + 1) by omega]
      refine Or.inr ⟨by rw [hg]; simp [hlt], ?_⟩
      have hsum : UInt32.ofNat (2 ^ (2 + j)) + UInt32.ofNat (2 ^ (2 + j)) =
          UInt32.ofNat (2 ^ (2 + (j + 1))) := by
        apply UInt32.toNat_inj.mp
        have hp3 : 2 ^ (2 + (j + 1)) ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hj'
        rw [UInt32.toNat_add, hofn, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        rw [show 2 + (j + 1) = (2 + j) + 1 by omega, Nat.pow_succ]
        rw [Nat.mod_eq_of_lt (by rw [show 2 + (j + 1) = (2 + j) + 1 by omega, Nat.pow_succ] at hp3; omega)]
        omega
      refine s_var (by rw [hnb'']; rfl)
        (ev_bin_ok (by decide) (by decide) (ev_var hnb'') (ev_var hnb'') rfl) (ex_nil ⟨rfl, ?_⟩)
      refine ⟨_, rfl, hj', hnp', by rw [Env.get?_set_self, hnb'']; simp [hsum], fun y h1 h2 => ?_, ?_⟩
      · rw [Env.get?_set_ne _ h1, Env.get?_set_ne _ h2]; exact hfr y h1 h2
      · rw [Env.isSome_get?_set, Env.isSome_get?_set]; exact hit'
    · have hnp' : nextPow2Ge4 n.toNat = 2 ^ (2 + j) := by
        rw [hnp, hfuel]; unfold nextPow2From; rw [if_neg hlt]
      refine Or.inl ⟨by rw [hg]; simp [hlt], 2 + j, _, rfl, by omega, hj30, by omega, hnp', hnb'',
        fun y h1 h2 => by rw [Env.get?_set_ne _ h2]; exact hfr y h1 h2,
        by rw [Env.isSome_get?_set]; exact hit'⟩
  · rintro σ ⟨loc', -, h, -⟩
    omega

/-- Exact grown capacity (`View.State.cap`) on a granted `ixReserveMaybe` growth. -/
def ixGrowthCap (rk : IxRsvKind) (old n : Nat) : Nat :=
  match rk with
  | .thash => nextPow2Ge4 n
  | .ohash => nextPow2Ge4 (2 * n) / 2
  | .bheap => max (max (2 * old) n) 4

/-- Exact allocator request on an `ixReserveMaybe` growth. -/
def ixGrowthReq (c : FieldCtx) (rk : IxRsvKind) (old n : Nat) : AllocReq :=
  match rk with
  | .thash => ⟨.ptr (.strct c.elem), some (nextPow2Ge4 n)⟩
  | .ohash => ⟨.strct (Ohash.slotS c), some (nextPow2Ge4 (2 * n))⟩
  | .bheap => ⟨.ptr (.strct c.elem), some (max (max (2 * old) n) 4)⟩

/-- Exact allocator-history update on a granted `ixReserveMaybe` growth. -/
def ixGrowthAh (req : AllocReq) (B : Option Nat) (next : Nat) (ah : List AllocEv) : List AllocEv :=
  match B with
  | some ob => .free ob :: .alloc req next :: ah
  | none    => .alloc req next :: ah

theorem ixGrowthCap_ge (rk : IxRsvKind) {old n : Nat} (hn : n ≤ 2 ^ 29) :
    n ≤ ixGrowthCap rk old n := by
  cases rk with
  | thash => exact nextPow2Ge4_ge (by omega)
  | ohash =>
    have h2 := nextPow2Ge4_ge (n := 2 * n) (by omega)
    simp only [ixGrowthCap]; omega
  | bheap => simp only [ixGrowthCap]; omega

theorem ixGrowthCap_ge_old (rk : IxRsvKind) {old n : Nat} (hn : n ≤ 2 ^ 29) (hlt : old < n) :
    old ≤ ixGrowthCap rk old n :=
  Nat.le_trans (Nat.le_of_lt hlt) (ixGrowthCap_ge rk hn)

/-! ## 2. Non-trapping VLang-ABI shims and `shimC17Ok` -/

section Shims

variable {p : Program} (V : VSch p)

/-- Owner pointer expression inside a shim frame built by `ownParams V w` and `ownLocals V w`.
Works uniformly for all 6 `Own` kinds (`.root` takes `&g_Root`). -/
def ownPtrExpr : Own V.np → Expr
  | .root         => .addr (.glob V.g)
  | .rootInl f _  => .addr (.idx (.fld (.glob V.g) f) (.var "_oi"))
  | .rootSub f fs => .addr (foldFld (.glob V.g) (f :: fs))
  | .rows _       => rv "own"
  | .inl _ f _    => .addr (.idx (.fld (.deref "own") f) (.var "_oi"))
  | .sub _ f fs   => .addr (foldFld (.deref "own") (f :: fs))

theorem ownPtrExpr_idxOk (w : Own V.np) : exprIdxOk (ownPtrExpr V w) = true := by
  cases w with
  | root | rootInl _ _ | rows _ | inl _ _ _ => rfl
  | rootSub f fs => exact lvalIdxOk_foldFld (.glob V.g) (f :: fs) rfl
  | sub _ f fs => exact lvalIdxOk_foldFld (.deref "own") (f :: fs) rfl

/-- Evaluate `ownPtrExpr V w` to `.ptr o.path` in any shim frame for owner `(w, oa)`. -/
theorem eval_ownPtrExpr {c : FieldCtx} {w : Own V.np} {oa : OwnArg} {o : Obj}
    {m : Mem} {instV : Value} {extraE extraInit : Env}
    (hgl : ownGlobOk V c w = true)
    (ho : ownObj V w oa = some o)
    (hnoOi : extraE.get? "_oi" = none)
    (hrd : ∃ g, (rdP m o.path g).isSome = true) :
    evalExpr (m.toStore (("_inst", instV) :: ownEnv V w oa ++ extraE ++ ownLocEnv V w oa ++ extraInit))
      (ownPtrExpr V w) = .ok (.ptr o.path) := by
  cases w with
  | root =>
    cases oa <;> simp [ownObj] at ho
    subst ho
    obtain ⟨g, hg⟩ := hrd
    have hmem : ((m.toStore []).readPath ⟨.glob V.g, [.fld g]⟩).isSome = true := by
      simpa [rdP, readMem, fldPath, Obj.path] using hg
    simp only [Store.readPath, Store.rootVal, Mem.toStore] at hmem
    cases hglb : m.glb.get? V.g with
    | none => simp [hglb] at hmem
    | some rv =>
      simp [ownPtrExpr, evalExpr, resolve, Mem.toStore, hglb, Obj.path, bind, Except.bind]
  | rootInl _ _ | rootSub _ _ | rows _ | inl _ _ _ | sub _ _ _ =>
    have hev := eval_ownCallExprs_gen V (c := c) (instV := instV) (extraE := extraE) (extraInit := extraInit)
      hgl ho hnoOi hrd
    rw [ownGlobOk_argsV V hgl] at hev
    dsimp only [ownCallExprs, ownPtrExpr] at hev ⊢
    simp only [List.mapM_cons, List.mapM_nil, bind, Except.bind, pure, Except.pure] at hev
    cases he : evalExpr _ _ with
    | error e => rw [he] at hev; cases hev
    | ok v =>
      rw [he] at hev
      simp only [Except.ok.injEq, List.cons.injEq, and_true] at hev
      exact congrArg Except.ok hev

/-- Chained `Thash` rehash inner step (definitionally equal to `ThashC.G.moveSS`). -/
def thashMoveSS (c : FieldCtx) : List Stmt :=
  [ set (lv "_nx") (rf "_e" (Thash.nextF c))
  , set (lv "_idx") (.bin .band (rf "_e" (Thash.hashF c)) (sub (rv "_nb") (u32l 1)))
  , set (fx "_e" (Thash.nextF c)) (.rd (Thash.slot "_nbk" "_idx"))
  , set (Thash.slot "_nbk" "_idx") (rv "_e")
  , set (lv "_e") (rv "_nx") ]

/-- Chained `Thash` rehash per-bucket statements (definitionally equal to `ThashC.G.bucketSS`). -/
def thashBucketSS (c : FieldCtx) : List Stmt :=
  [ set (lv "_e") (.rd (Thash.slot "_ob" "_i"))
  , loopW "_j" (.var "_bd") (notNull "_e" c.elem) (thashMoveSS c) ]

/-- Non-trapping chained `Thash` / `ThashNu` reserve body (assuming `"parent"` and `"n"` bound). -/
def thashReserveMaybeSS (c : FieldCtx) : List Stmt :=
  [ set (lv "_old") (c.rpf "buckets_n")
  , when (lt (rv "_old") (rv "n"))
    [ set (lv "_nb") (u32l 4)
    , loopW "_it" (.lit 32) (lt (rv "_nb") (rv "n")) [set (lv "_nb") (add (rv "_nb") (rv "_nb"))]
    , .alloc "_nbk" (Thash.arrTy c) (some (.var "_nb"))
    , when (eq (rv "_nbk") (.null (Thash.arrTy c))) [.ret (some (bl false))]
    , set (lv "_ob") (c.rpf "buckets_elems")
    , set (lv "_bd") (add (c.rpf "n") (u32l 1))
    , .forN "_i" (.var "_old") (Stmt.block (thashBucketSS c))
    , when (lt (u32l 0) (rv "_old")) [.free "_ob" (Thash.arrTy c)]
    , set (c.pf "buckets_elems") (rv "_nbk")
    , set (c.pf "buckets_n") (rv "_nb") ]
  , .ret (some (bl true)) ]

/-- Open `Ohash` rehash per-slot statements (definitionally equal to `OhashC.Oh.moveSS`). -/
def ohashMoveSS (c : FieldCtx) : List Stmt :=
  [ set (lv "_e") (.rd (Ohash.rowAt "_os" "_i"))
  , when (notNull "_e" c.elem)
    [ set (lv "_h") (.rd (Ohash.hcAt "_os" "_i"))
    , set (lv "_j") (.bin .band (rv "_h") (rv "_m"))
    , loopW "_it" (.var "_bd") (ne (.rd (Ohash.rowAt "_ns" "_j")) (nul c.elem))
      [ set (lv "_j") (Ohash.nextE "_j") ]
    , set (Ohash.rowAt "_ns" "_j") (rv "_e")
    , set (Ohash.hcAt "_ns" "_j") (rv "_h") ] ]

/-- Non-trapping open `Ohash` reserve body (assuming `"parent"` and `"n"` bound). -/
def ohashReserveMaybeSS (c : FieldCtx) : List Stmt :=
  [ set (lv "n") (add (rv "n") (rv "n"))
  , set (lv "_old") (c.rpf "slots_n")
  , when (lt (rv "_old") (rv "n"))
    [ set (lv "_nb") (u32l 4)
    , loopW "_it" (.lit 32) (lt (rv "_nb") (rv "n")) [set (lv "_nb") (add (rv "_nb") (rv "_nb"))]
    , .alloc "_ns" (Ohash.arrTy c) (some (.var "_nb"))
    , when (eq (rv "_ns") (.null (Ohash.arrTy c))) [.ret (some (bl false))]
    , set (lv "_os") (c.rpf "slots")
    , set (lv "_m") (sub (rv "_nb") (u32l 1))
    , set (lv "_bd") (add (c.rpf "n") (u32l 1))
    , .forN "_i" (.var "_old") (Stmt.block (ohashMoveSS c))
    , when (lt (u32l 0) (rv "_old")) [.free "_os" (Ohash.arrTy c)]
    , set (c.pf "slots") (rv "_ns")
    , set (c.pf "slots_n") (rv "_nb") ]
  , .ret (some (bl true)) ]

/-- Non-trapping `Bheap` absolute reserve body (`max (max (2 * old) n) 4`, assuming `"parent"` and `"n"` bound). -/
def bheapReserveMaybeSS (c : FieldCtx) : List Stmt :=
  [ set (lv "_old") (c.rpf "max")
  , when (lt (rv "_old") (rv "n"))
    [ set (lv "_nm") (add (rv "_old") (rv "_old"))
    , when (lt (rv "_nm") (rv "n")) [set (lv "_nm") (rv "n")]
    , when (lt (rv "_nm") (u32l 4)) [set (lv "_nm") (u32l 4)]
    , .alloc "_nb" (Bheap.arrTy c) (some (.var "_nm"))
    , when (eq (rv "_nb") (.null (Bheap.arrTy c))) [.ret (some (bl false))]
    , set (lv "_ob") (c.rpf "elems")
    , set (lv "_cnt") (c.rpf "n")
    , .forN "_i" (.var "_cnt") (set (Bheap.at_ "_nb" "_i") (.rd (Bheap.at_ "_ob" "_i")))
    , when (lt (u32l 0) (rv "_old")) [.free "_ob" (Bheap.arrTy c)]
    , set (c.pf "elems") (rv "_nb")
    , set (c.pf "max") (rv "_nm") ]
  , .ret (some (bl true)) ]

/-- Locals for each `IxRsvKind` (all pure zero/null initializers). -/
def ixRsvLocals (c : FieldCtx) : IxRsvKind → List LocalDef
  | .thash =>
    [ ptrL "parent" c.owner, u32L "n"
    , u32L "_old", u32L "_nb", u32L "_i", u32L "_j", u32L "_idx", u32L "_it", u32L "_bd"
    , Thash.bucketsL c "_ob", Thash.bucketsL c "_nbk", ptrL "_e" c.elem, ptrL "_nx" c.elem ]
  | .ohash =>
    [ ptrL "parent" c.owner, u32L "n"
    , u32L "_old", u32L "_nb", u32L "_i", u32L "_j", u32L "_m", u32L "_h", u32L "_it", u32L "_bd"
    , Ohash.slotsL c "_os", Ohash.slotsL c "_ns", ptrL "_e" c.elem ]
  | .bheap =>
    [ ptrL "parent" c.owner, u32L "n"
    , u32L "_old", u32L "_nm", u32L "_i", u32L "_cnt", Bheap.arrL c "_ob", Bheap.arrL c "_nb" ]

/-- Initial local environment produced by evaluating `ixRsvLocals c rk`. -/
def ixRsvInitEnv : IxRsvKind → Env
  | .thash =>
    [ ("parent", .null), ("n", .u32 0)
    , ("_old", .u32 0), ("_nb", .u32 0), ("_i", .u32 0), ("_j", .u32 0), ("_idx", .u32 0)
    , ("_it", .u32 0), ("_bd", .u32 0), ("_ob", .null), ("_nbk", .null), ("_e", .null), ("_nx", .null) ]
  | .ohash =>
    [ ("parent", .null), ("n", .u32 0)
    , ("_old", .u32 0), ("_nb", .u32 0), ("_i", .u32 0), ("_j", .u32 0), ("_m", .u32 0)
    , ("_h", .u32 0), ("_it", .u32 0), ("_bd", .u32 0), ("_os", .null), ("_ns", .null), ("_e", .null) ]
  | .bheap =>
    [ ("parent", .null), ("n", .u32 0)
    , ("_old", .u32 0), ("_nm", .u32 0), ("_i", .u32 0), ("_cnt", .u32 0), ("_ob", .null), ("_nb", .null) ]

/-- Body statements for `ixReserveMaybeShim` after binding `"parent"` and `"n"`. -/
def ixRsvBodySS (c : FieldCtx) : IxRsvKind → List Stmt
  | .thash => thashReserveMaybeSS c
  | .ohash => ohashReserveMaybeSS c
  | .bheap => bheapReserveMaybeSS c

/-- Shim function name for `ixReserveMaybe k`. -/
def ixReserveMaybeShimName (k : Fin V.ni) : Ident :=
  s!"gs_{(V.ixc k).fn "AbsReserveMaybe"}"

/-- Self-contained non-trapping VLang-ABI shim for `ixReserveMaybe k`. -/
def ixReserveMaybeShim (instTy : Ty) (k : Fin V.ni) (rk : IxRsvKind) : FunDef :=
  let c := V.ixc k
  let w := V.own k
  { name   := ixReserveMaybeShimName V k
    params := ("_inst", .ptr instTy) :: ownParams V w ++ [("n64", .scalar .u64)]
    ret    := some (.scalar .bool)
    locals := ownLocals V w ++ ixRsvLocals c rk
    body   := Stmt.block (
      [ set (lv "parent") (ownPtrExpr V w)
      , set (lv "n") (.cast .u32 (rv "n64")) ] ++ ixRsvBodySS c rk) }

theorem ixReserveMaybeShim_c17Ok (instTy : Ty) (k : Fin V.ni) (rk : IxRsvKind) :
    shimC17Ok (ixReserveMaybeShim V instTy k rk) = true := by
  cases rk <;>
  · simp [shimC17Ok, ixReserveMaybeShim, funHasSpan,
      ownParams_noSpan, ownLocals_noSpan, ownLocals_idxOk,
      ixRsvLocals, ixRsvBodySS, thashReserveMaybeSS, thashBucketSS, thashMoveSS,
      ohashReserveMaybeSS, ohashMoveSS, bheapReserveMaybeSS,
      ownPtrExpr_idxOk,
      Stmt.block, Amcc.Gen.blk, stmtLoopOk, stmtIdxOk, exprIdxOk, lvalIdxOk, Wf.Stmt.assigns,
      ptrT, ptrL, u32L, Thash.bucketsL, Ohash.slotsL, Bheap.arrL,
      Thash.arrTy, Ohash.arrTy, Bheap.arrTy, LocalDef.zeroed,
      Amcc.Gen.set, lv, rv, fx, rf, when, Stmt.when, loopW, add, sub, lt, eq, ne, notNull, nul, u32l, bl,
      FieldCtx.pf, FieldCtx.rpf, Thash.slot, Ohash.at_, Ohash.rowAt, Ohash.hcAt, Ohash.nextE, Bheap.at_]

end Shims

/-! ## 3. Store-level specification, deterministic `run`, `GWf`, frame, and progress laws -/

section StoreSpec

variable {p : Program} (V : VSch p)

/-- Computable precondition for `ixReserveMaybe`: valid live owner and `n ≤ 2^29`. -/
def ixReserveMaybe_pre (k : Fin V.ni) (db : View.State V.np V.ni)
    (oa : OwnArg) (n : Nat) : Bool :=
  match ownObj V (V.own k) oa with
  | some o => isOwnerB V db (V.own k) o && decide (n ≤ 2 ^ 29)
  | none   => false

/-- Deterministic state transition for `ixReserveMaybe` on `GState V`. -/
def ixReserveMaybe_run (k : Fin V.ni) (rk : IxRsvKind) (st : GState V)
    (oa : OwnArg) (n : Nat) : GState V × Bool :=
  match ownObj V (V.own k) oa with
  | none => (st, false)
  | some o =>
    if n ≤ st.db.cap k o then
      (st, true)
    else
      let req  := ixGrowthReq (V.ixc k) rk (st.db.cap k o) n
      let cap' := ixGrowthCap rk (st.db.cap k o) n
      if st.al.grant st.ah req then
        ({ db   := st.db.setIxCB k o (st.db.ix k o) cap' (some st.next)
           al   := st.al
           ah   := ixGrowthAh req (st.db.iblk k o) st.next st.ah
           next := st.next + 1 },
         true)
      else
        ({ st with ah := .refuse req :: st.ah }, false)

/-- Allocator-free relational specification of `ixReserveMaybe` on `View.State`. -/
def ixReserveMaybe_spec (k : Fin V.ni) (db db' : View.State V.np V.ni)
    (oa : OwnArg) (n : Nat) (res : Bool) : Prop :=
  ∃ o, ownObj V (V.own k) oa = some o ∧
    ((res = true ∧ ∃ cap' blk', db' = db.setIxCB k o (db.ix k o) cap' blk' ∧
        n ≤ cap' ∧ db.cap k o ≤ cap') ∨
     (res = false ∧ db' = db ∧ db.cap k o < n))

/-- Footprint of `ixReserveMaybe`: `{.ix k o, .alloc}`. -/
def ixReserveMaybe_fp (k : Fin V.ni) (oa : OwnArg) (sl : Slot V) : Prop :=
  ixOnly_fp V k oa sl ∨ sl = .alloc

theorem ixReserveMaybe_spec_holds (k : Fin V.ni) (rk : IxRsvKind) (st : GState V)
    {oa : OwnArg} {n : Nat} (hpre : ixReserveMaybe_pre V k st.db oa n = true) :
    ixReserveMaybe_spec V k st.db (ixReserveMaybe_run V k rk st oa n).1.db oa n
      (ixReserveMaybe_run V k rk st oa n).2 := by
  unfold ixReserveMaybe_pre at hpre
  unfold ixReserveMaybe_run ixReserveMaybe_spec
  cases ho : ownObj V (V.own k) oa with
  | none => simp [ho] at hpre
  | some o =>
    simp only [ho, Bool.and_eq_true, decide_eq_true_eq] at hpre
    obtain ⟨_, hn29⟩ := hpre
    refine ⟨o, rfl, ?_⟩
    dsimp only
    split
    · rename_i hle
      left
      refine ⟨rfl, st.db.cap k o, st.db.iblk k o, ?_, hle, Nat.le_refl _⟩
      cases hdb : st.db
      simp only [State.setIxCB, State.mk.injEq, true_and, and_true]
      refine ⟨funext fun k' => funext fun o' => by split <;> simp_all,
              funext fun k' => funext fun o' => by split <;> simp_all,
              funext fun k' => funext fun o' => by split <;> simp_all⟩
    · rename_i hgt
      have hlt : st.db.cap k o < n := by omega
      split
      · left
        exact ⟨rfl, ixGrowthCap rk (st.db.cap k o) n, some st.next, rfl,
          ixGrowthCap_ge rk hn29, ixGrowthCap_ge_old rk hn29 hlt⟩
      · right
        exact ⟨rfl, rfl, hlt⟩

/-- `GWf` preservation for `ixReserveMaybe_run`. -/
theorem ixReserveMaybe_run_gWf (k : Fin V.ni) (rk : IxRsvKind) {st : GState V}
    {oa : OwnArg} {n : Nat} (hwf : GWf V st)
    (hpre : ixReserveMaybe_pre V k st.db oa n = true) :
    GWf V (ixReserveMaybe_run V k rk st oa n).1 := by
  unfold ixReserveMaybe_pre at hpre
  unfold ixReserveMaybe_run
  cases ho : ownObj V (V.own k) oa with
  | none => simp [ho] at hpre
  | some o =>
    dsimp only
    split
    · exact hwf
    · split
      · refine ⟨dbInv_setIxCB_cap V hwf.dbInv k o _ _, fun t o' b hb => ?_⟩
        exact Nat.lt_trans (hwf.ltNext t o' b hb) (Nat.lt_succ_self _)
      · exact ⟨hwf.dbInv, hwf.ltNext⟩

/-- Frame law for `ixReserveMaybe_run`: touches only `{.ix k o, .alloc}`. -/
theorem ixReserveMaybe_frame (k : Fin V.ni) (rk : IxRsvKind) (st : GState V)
    (oa : OwnArg) (n : Nat) :
    SameOutside V (ixReserveMaybe_fp V k oa) st (ixReserveMaybe_run V k rk st oa n).1 := by
  unfold ixReserveMaybe_run
  cases ho : ownObj V (V.own k) oa with
  | none => exact SameOutside.refl _ _
  | some o =>
    dsimp only
    split
    · exact SameOutside.refl _ _
    · split
      · intro sl hnot
        have hnotIx : ¬ ixOnly_fp V k oa sl := fun h => hnot (Or.inl h)
        have hnotAl : sl ≠ .alloc := fun h => hnot (Or.inr h)
        cases sl with
        | ix k' o' =>
          have hne : ¬ (k' = k ∧ o' = o) := by
            rintro ⟨rfl, rfl⟩
            exact hnotIx (by simp [ixOnly_fp, ho])
          simp [read, State.setIxCB, hne]
        | alloc => exact absurd rfl hnotAl
        | pool _ _ | val _ _ | sval _ _ | ary _ _ | oracle => rfl
      · intro sl hnot
        have hnotAl : sl ≠ .alloc := fun h => hnot (Or.inr h)
        cases sl with
        | alloc => exact absurd rfl hnotAl
        | pool _ _ | val _ _ | sval _ _ | ix _ _ | ary _ _ | oracle => rfl

/-- Exact run-level law: if `n ≤ cap`, `ixReserveMaybe_run` returns `(st, true)`. -/
theorem ixReserveMaybe_run_room (k : Fin V.ni) (rk : IxRsvKind) (st : GState V)
    {oa : OwnArg} {o : Obj} {n : Nat}
    (ho : ownObj V (V.own k) oa = some o) (hle : n ≤ st.db.cap k o) :
    ixReserveMaybe_run V k rk st oa n = (st, true) := by
  simp [ixReserveMaybe_run, ho, hle]

/-- Exact run-level law: if `cap < n` and allocator grants, returns grown state and `true`. -/
theorem ixReserveMaybe_run_grow_grant (k : Fin V.ni) (rk : IxRsvKind) (st : GState V)
    {oa : OwnArg} {o : Obj} {n : Nat}
    (ho : ownObj V (V.own k) oa = some o) (hlt : st.db.cap k o < n)
    (hgr : st.al.grant st.ah (ixGrowthReq (V.ixc k) rk (st.db.cap k o) n) = true) :
    ixReserveMaybe_run V k rk st oa n =
      ({ db   := st.db.setIxCB k o (st.db.ix k o) (ixGrowthCap rk (st.db.cap k o) n) (some st.next)
         al   := st.al
         ah   := ixGrowthAh (ixGrowthReq (V.ixc k) rk (st.db.cap k o) n) (st.db.iblk k o) st.next st.ah
         next := st.next + 1 },
       true) := by
  simp [ixReserveMaybe_run, ho, Nat.not_le.mpr hlt, hgr]

/-- Exact run-level law: if `cap < n` and allocator refuses, pushes `.refuse` and returns `false`. -/
theorem ixReserveMaybe_run_grow_refuse (k : Fin V.ni) (rk : IxRsvKind) (st : GState V)
    {oa : OwnArg} {o : Obj} {n : Nat}
    (ho : ownObj V (V.own k) oa = some o) (hlt : st.db.cap k o < n)
    (hgr : st.al.grant st.ah (ixGrowthReq (V.ixc k) rk (st.db.cap k o) n) = false) :
    ixReserveMaybe_run V k rk st oa n =
      ({ st with ah := .refuse (ixGrowthReq (V.ixc k) rk (st.db.cap k o) n) :: st.ah }, false) := by
  simp [ixReserveMaybe_run, ho, Nat.not_le.mpr hlt, hgr]

/-- Exact progress equivalence for `ixReserveMaybe_run`: succeeds iff room suffices or allocator grants. -/
theorem ixReserveMaybe_granted_iff (k : Fin V.ni) (rk : IxRsvKind) (st : GState V)
    {oa : OwnArg} {o : Obj} {n : Nat} (ho : ownObj V (V.own k) oa = some o) :
    (ixReserveMaybe_run V k rk st oa n).2 = true ↔
      (n ≤ st.db.cap k o ∨ st.al.grant st.ah (ixGrowthReq (V.ixc k) rk (st.db.cap k o) n) = true) := by
  unfold ixReserveMaybe_run
  simp only [ho]
  by_cases hle : n ≤ st.db.cap k o
  · simp [hle]
  · simp only [hle, if_false]
    cases st.al.grant st.ah (ixGrowthReq (V.ixc k) rk (st.db.cap k o) n) <;> simp

end StoreSpec

/-! ## 4. Low-level exact execution theorems for the three reserve bodies -/

section LowLevel

/-- Chained `Thash` / `ThashNu` non-trapping reserve body execution, tracking exact
`(al, ah, next)`, `Rep`, `PWrites`, `room`, and `blk`. -/
theorem thash_rsvMaybe_exec {p : Program} {c : Cl} {t : ThashC.G} (hv : t.Valid)
    {m : Mem} {o : Path} {rs : List Path} {loc0 : Env} {n : UInt32}
    (hr : t.Rep m o rs) (hfresh : m.Fresh) (hn : n.toNat ≤ 2 ^ 29)
    (hpar : loc0.get? "parent" = some (.ptr o))
    (hnl : loc0.get? "n" = some (.u32 n))
    (hsome : ∀ y ∈ ["_old", "_nb", "_i", "_j", "_idx", "_it", "_bd", "_ob", "_nbk", "_e", "_nx"],
      (loc0.get? y).isSome) :
    let old := match rdP m o t.bN with | some (.u32 nb) => nb.toNat | _ => 0
    let obOpt := match rdP m o t.bE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none
    let req : AllocReq := ⟨.ptr (.strct t.c.elem), some (nextPow2Ge4 n.toNat)⟩
    (n.toNat ≤ old →
      Ex p c (thashReserveMaybeSS t.c) (m.toStore loc0)
        (fun σ out => out = .ret (some (.bool true)) ∧ σ.toMem = m)) ∧
    (old < n.toNat →
      (m.al.grant m.ah req = false →
        Ex p c (thashReserveMaybeSS t.c) (m.toStore loc0)
          (fun σ out => out = .ret (some (.bool false)) ∧
            σ.toMem = { m with ah := .refuse req :: m.ah })) ∧
      (m.al.grant m.ah req = true →
        Ex p c (thashReserveMaybeSS t.c) (m.toStore loc0)
          (fun σ out => out = .ret (some (.bool true)) ∧
            t.Rep σ.toMem o rs ∧
            rdP σ.toMem o t.bN = some (.u32 (UInt32.ofNat (nextPow2Ge4 n.toNat))) ∧
            rdP σ.toMem o t.bE = some (.ptr ⟨.blk m.next, []⟩) ∧
            PWrites (t.opW m o (· ∈ rs)) m σ.toMem ∧
            σ.toMem.Fresh ∧
            (∀ b', rdP σ.toMem o t.bE = some (.ptr ⟨.blk b', []⟩) →
              t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
            σ.al = m.al ∧ σ.ah = ixGrowthAh req obOpt m.next m.ah ∧ σ.next = m.next + 1))) := by
  have hd := hv.distinct
  obtain ⟨nb, chs, hbN, hcnt, hcase, hperm, hnd, hfl, hkeys, hsep, hlen⟩ := hr
  have hnb30 : nb ≤ 2 ^ 30 := by
    rcases hcase with ⟨rfl, -⟩ | ⟨⟨j, -, hj, rfl⟩, -⟩
    · omega
    · exact Nat.pow_le_pow_right (by decide) hj
  have hofnb : (UInt32.ofNat nb).toNat = nb := by
    rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have holdEq : (match rdP m o t.bN with | some (.u32 x) => x.toNat | _ => 0) = nb := by
    simp [hbN, hofnb]
  have hchl : chs.length = nb := by
    rcases hcase with ⟨rfl, -, rfl⟩ | ⟨-, b, -, ⟨-, h, -⟩, -⟩
    · rfl
    · exact h
  have ho : t.Old m rs nb chs o := by
    refine ⟨fun i hi => ?_, fun i hi => ?_, hperm, hnd, hsep, hfresh⟩
    · rcases hcase with ⟨-, -, rfl⟩ | ⟨-, b, -, ⟨-, -, h⟩, -⟩
      · simp at hi
      · exact (h i hi).1
    · rcases hcase with ⟨-, -, rfl⟩ | ⟨-, b, -, ⟨-, -, h⟩, -⟩
      · simp at hi
      · exact (h i hi).2
  have hoN : o.root ≠ .blk m.next :=
    Tpool.root_ne_next hfresh (P := fldPath o t.bN) (by rw [show readMem m (fldPath o t.bN) = rdP m o t.bN from rfl, hbN]; rfl)
      |> fun h => by simpa [fldPath] using h
  have hlen32 : rs.length + 1 < 2 ^ 32 := by omega
  -- Step 1: `_old = buckets_n`
  have hx1 : execAt p c (set (lv "_old") (t.c.rpf "buckets_n")) (m.toStore loc0) =
      .ok (m.toStore (loc0.set "_old" (.u32 (UInt32.ofNat nb))), .normal) :=
    x_set_var (Option.isSome_iff_exists.mp (hsome "_old" (by simp))).choose_spec (ev_pq hpar hbN)
  generalize hl1 : loc0.set "_old" (.u32 (UInt32.ofNat nb)) = loc1 at hx1
  have h1 : ∀ y, y ≠ "_old" → loc1.get? y = loc0.get? y := fun y hy => by rw [← hl1, Env.get?_set_ne _ hy]
  have h1old : loc1.get? "_old" = some (.u32 (UInt32.ofNat nb)) := by
    rw [← hl1, Env.get?_set_self]
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_old" (by simp)); rw [hw]; rfl
  have h1n : loc1.get? "n" = some (.u32 n) := by rw [h1 _ (by decide)]; exact hnl
  have hlt : evalExpr (m.toStore loc1) (lt (rv "_old") (rv "n")) = .ok (.bool (decide (nb < n.toNat))) := by
    refine (ev_bin_ok (by decide) (by decide) (ev_var h1old) (ev_var h1n) rfl).trans ?_
    simp [UInt32.lt_iff_toNat_lt, hofnb]
  dsimp only
  rw [holdEq]
  refine ⟨fun hle => ?_, fun hgrow => ?_⟩
  · -- Branch 1: room suffices (`n ≤ nb`)
    have hng : ¬ nb < n.toNat := by omega
    simp only [thashReserveMaybeSS]
    refine ex_cons hx1 (ex_when hlt ?_)
    simp only [hng, decide_false, Bool.false_eq_true, if_false, List.nil_append]
    exact ex_ret (x_ret_some rfl) ⟨rfl, rfl⟩
  · -- Growth needed (`nb < n`): compute `_nb = nextPow2Ge4 n.toNat`
    have hsome1 : ∀ y ∈ ["_nb", "_i", "_j", "_idx", "_it", "_bd", "_ob", "_nbk", "_e", "_nx"], (loc1.get? y).isSome := by
      intro y hy
      have hy' : y ≠ "_old" := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [h1 _ hy']; exact hsome y (List.mem_cons_of_mem _ hy)
    have hx2 : execAt p c (set (lv "_nb") (u32l 4)) (m.toStore loc1) =
        .ok (m.toStore (loc1.set "_nb" (.u32 (Nat.toUInt32 4))), .normal) :=
      x_set_var (Option.isSome_iff_exists.mp (hsome1 "_nb" (by simp))).choose_spec rfl
    generalize hl2 : loc1.set "_nb" (.u32 (Nat.toUInt32 4)) = loc2 at hx2
    have h2 : ∀ y, y ≠ "_nb" → loc2.get? y = loc1.get? y := fun y hy => by rw [← hl2, Env.get?_set_ne _ hy]
    have h2nb : loc2.get? "_nb" = some (.u32 (UInt32.ofNat (2 ^ 2))) := by
      rw [← hl2, Env.get?_set_self]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome1 "_nb" (by simp)); rw [hw]; rfl
    have hdl := double_loop_exact (p := p) (c := c) (M := m) (loc := loc2) (as := [])
      (Q := fun σ o' => o' = .normal ∧ ∃ kk loc', σ = m.toStore loc' ∧ 2 ≤ kk ∧ kk ≤ 30 ∧ n.toNat ≤ 2 ^ kk ∧
        nextPow2Ge4 n.toNat = 2 ^ kk ∧
        loc'.get? "_nb" = some (.u32 (UInt32.ofNat (2 ^ kk))) ∧
        (∀ y, y ≠ "_nb" → y ≠ "_it" → loc'.get? y = loc2.get? y) ∧ (loc'.get? "_it").isSome)
      (by omega) h2nb (by rw [h2 _ (by decide)]; exact h1n)
      (by rw [h2 _ (by decide)]; exact hsome1 "_it" (by simp))
      (fun kk loc' a b c' d' e f g => ex_nil ⟨rfl, kk, loc', rfl, a, b, c', d', e, f, g⟩)
    obtain ⟨σ3, o3, hx3, ho3, kk, loc3, rfl, hk2, hk30, hnk, hnpEq, h3nb, h3fr, -⟩ := ThashC.Th.ex_single hdl
    subst ho3
    have h3 : ∀ y, y ≠ "_nb" → y ≠ "_it" → y ≠ "_old" → loc3.get? y = loc0.get? y := fun y a b c' => by
      rw [h3fr y a b, h2 y a, h1 y c']
    have hpk : 2 ^ kk ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hk30
    have hofk : (UInt32.ofNat (2 ^ kk)).toNat = 2 ^ kk := by
      rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have hreq : allocReq p (m.toStore loc3) (Thash.arrTy t.c) (some (.var "_nb")) =
        .ok (⟨.ptr (.strct t.c.elem), some (2 ^ kk)⟩, Value.arrOf (2 ^ kk) .null) := by
      have hle : 2 ^ kk ≤ heapBound := by unfold heapBound; omega
      simp only [allocReq, evalIndex, Store.getLocal, Mem.toStore, h3nb, hofk, Thash.arrTy, hle, if_true,
        zeroOfTy, bind, Except.bind]
    have hnbk3 := (Option.isSome_iff_exists.mp (show (loc3.get? "_nbk").isSome by
      rw [h3 _ (by decide) (by decide) (by decide)]; exact hsome "_nbk" (by simp))).choose_spec
    refine ⟨fun hgr => ?_, fun hgr => ?_⟩
    · -- Branch 2: refused -> return `false`
      have hgrk : m.al.grant m.ah ⟨.ptr (.strct t.c.elem), some (2 ^ kk)⟩ = false := by
        rw [← hnpEq]; exact hgr
      have hx4 := x_alloc_none (p := p) (c := c) hnbk3 hreq hgrk
      have h4nbk : (loc3.set "_nbk" .null).get? "_nbk" = some .null := by
        rw [Env.get?_set_self, hnbk3]; rfl
      simp only [thashReserveMaybeSS]
      refine ex_cons hx1 (ex_when hlt ?_)
      simp only [hgrow, decide_true, if_true, List.cons_append]
      refine ex_cons hx2 (ex_cons hx3 (ex_cons hx4 (ex_when (β := true)
        (ev_bin_ok (by decide) (by decide) (ev_var h4nbk) rfl rfl) ?_)))
      simp only [if_true, List.cons_append]
      refine ex_ret (x_ret_some rfl) ⟨rfl, ?_⟩
      simp only [Store.toMem, Mem.toStore, hnpEq]
    · -- Branch 3: granted -> rehash, free old, update owner, return `true`
      have hgrk : m.al.grant m.ah ⟨.ptr (.strct t.c.elem), some (2 ^ kk)⟩ = true := by
        rw [← hnpEq]; exact hgr
      have hx4 := x_alloc_some (p := p) (c := c) hnbk3 hreq hgrk
      change execAt p c _ (m.toStore loc3) =
        .ok ((allocM m (Value.arrOf (2 ^ kk) .null) ⟨.ptr (.strct t.c.elem), some (2 ^ kk)⟩).toStore
          (loc3.set "_nbk" (.ptr ⟨.blk m.next, []⟩)), .normal) at hx4
      generalize hmA : allocM m (Value.arrOf (2 ^ kk) .null) ⟨.ptr (.strct t.c.elem), some (2 ^ kk)⟩ = mA at hx4
      generalize hl4 : loc3.set "_nbk" (.ptr ⟨.blk m.next, []⟩) = loc4 at hx4
      have h4nbk : loc4.get? "_nbk" = some (.ptr ⟨.blk m.next, []⟩) := by rw [← hl4, Env.get?_set_self, hnbk3]; rfl
      have h4 : ∀ y, y ≠ "_nbk" → y ≠ "_nb" → y ≠ "_it" → y ≠ "_old" → loc4.get? y = loc0.get? y :=
        fun y a b c' d' => by rw [← hl4, Env.get?_set_ne _ a, h3 y b c' d']
      have hkeepA : ∀ P, (readMem m P).isSome → readMem mA P = readMem m P := fun P hs => by
        rw [← hmA]; exact readMem_alloc_ne (Tpool.root_ne_next hfresh hs)
      have hcntA : rdP mA o t.cnt = some (.u32 (UInt32.ofNat rs.length)) := by
        rw [show rdP mA o t.cnt = readMem mA (fldPath o t.cnt) from rfl, hkeepA _ (by rw [show readMem m (fldPath o t.cnt) = rdP m o t.cnt from rfl, hcnt]; rfl)]
        exact hcnt
      obtain ⟨vE, hvE⟩ := Option.isSome_iff_exists.mp (show (rdP m o t.bE).isSome by
        rcases hcase with ⟨-, h, -⟩ | ⟨-, b, h, -⟩ <;> rw [h] <;> rfl)
      have hmA_al : mA.al = m.al := by rw [← hmA]; rfl
      have hmA_ah : mA.ah = .alloc ⟨.ptr (.strct t.c.elem), some (2 ^ kk)⟩ m.next :: m.ah := by rw [← hmA]; rfl
      have hmA_nx : mA.next = m.next + 1 := by rw [← hmA]; rfl
      simp only [thashReserveMaybeSS]
      refine ex_cons hx1 (ex_when hlt ?_)
      simp only [hgrow, decide_true, if_true, List.cons_append]
      refine ex_cons hx2 (ex_cons hx3 (ex_cons hx4 ?_))
      refine ex_when (β := false) (ev_bin_ok (by decide) (by decide) (ev_var h4nbk) rfl rfl) ?_
      simp only [Bool.false_eq_true, if_false, List.nil_append]
      -- `_ob = buckets_elems`, `_bd = n + 1`
      refine s_var (w := vE) (by rw [h4 _ (by decide) (by decide) (by decide) (by decide)]; exact hsome "_ob" (by simp))
        (ev_pq (by rw [h4 _ (by decide) (by decide) (by decide) (by decide)]; exact hpar)
          (by rw [show rdP mA o t.bE = readMem mA (fldPath o t.bE) from rfl, hkeepA _ (by rw [show readMem m (fldPath o t.bE) = rdP m o t.bE from rfl, hvE]; rfl)]; exact hvE)) ?_
      generalize hl5 : loc4.set "_ob" vE = loc5
      have h5 : ∀ y, y ≠ "_ob" → loc5.get? y = loc4.get? y := fun y hy => by rw [← hl5, Env.get?_set_ne _ hy]
      have h5ob : loc5.get? "_ob" = some vE := by
        rw [← hl5, Env.get?_set_self, h4 _ (by decide) (by decide) (by decide) (by decide)]
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_ob" (by simp)); rw [hw]; rfl
      refine s_var (w := .u32 (UInt32.ofNat rs.length + 1))
        (by rw [h5 _ (by decide), h4 _ (by decide) (by decide) (by decide) (by decide)]; exact hsome "_bd" (by simp))
        (ev_bin_ok (by decide) (by decide)
          (ev_pq (by rw [h5 _ (by decide), h4 _ (by decide) (by decide) (by decide) (by decide)]; exact hpar) hcntA)
          rfl rfl) ?_
      generalize hl6 : loc5.set "_bd" (.u32 (UInt32.ofNat rs.length + 1)) = loc6
      have h6 : ∀ y, y ≠ "_bd" → loc6.get? y = loc5.get? y := fun y hy => by rw [← hl6, Env.get?_set_ne _ hy]
      have h6bd : loc6.get? "_bd" = some (.u32 (UInt32.ofNat rs.length + 1)) := by
        rw [← hl6, Env.get?_set_self, h5 _ (by decide), h4 _ (by decide) (by decide) (by decide) (by decide)]
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_bd" (by simp)); rw [hw]; rfl
      have h6old : loc6.get? "_old" = some (.u32 (UInt32.ofNat nb)) := by
        rw [h6 _ (by decide), h5 _ (by decide), ← hl4, Env.get?_set_ne _ (by decide),
          h3fr _ (by decide) (by decide), h2 _ (by decide)]; exact h1old
      have h6nb : loc6.get? "_nb" = some (.u32 (UInt32.ofNat (2 ^ kk))) := by
        rw [h6 _ (by decide), h5 _ (by decide), ← hl4, Env.get?_set_ne _ (by decide)]; exact h3nb
      have h6nbk : loc6.get? "_nbk" = some (.ptr ⟨.blk m.next, []⟩) := by
        rw [h6 _ (by decide), h5 _ (by decide)]; exact h4nbk
      have h6par : loc6.get? "parent" = some (.ptr o) := by
        rw [h6 _ (by decide), h5 _ (by decide), h4 _ (by decide) (by decide) (by decide) (by decide)]; exact hpar
      have h6s : ∀ y ∈ ["_e", "_nx", "_idx", "_j", "_i"], (loc6.get? y).isSome := by
        intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl <;>
        · rw [h6 _ (by decide), h5 _ (by decide), h4 _ (by decide) (by decide) (by decide) (by decide)]
          exact hsome _ (by simp)
      have hRH0 : t.RH m chs kk m.next 0 [] mA (List.replicate (2 ^ kk) []) := by
        refine ⟨⟨?_, fun i h => ?_⟩, by simp, fun kk' h r hr => by simp at hr, by simp,
          ⟨by rw [← hmA]; simp [allocM], fun P _ hs => hkeepA P hs⟩, by rw [← hmA]; rfl,
          by rw [← hmA]; exact allocM_fresh hfresh _ _⟩
        · rw [← hmA, readMem_alloc_root]; simp [Value.arrOf, List.map_replicate]; rfl
        · simp only [List.getElem_replicate]; rfl
      have hkO : ∀ M nchs i, t.RH m chs kk m.next i [] M nchs → ∀ f, f ≠ t.nx → (rdP m o f).isSome →
          rdP M o f = rdP m o f := by
        intro M nchs i hrh f hf hs
        refine ThashC.keep_fld hrh.2.2.2.2.1 hs (fun w ⟨y, hy, ew⟩ => ?_)
        subst ew
        have hyr : y ∈ rs := by
          rcases List.mem_append.mp hy with hy | hy
          · obtain ⟨ch, hch', hyc⟩ := List.mem_flatten.mp hy
            exact ho.mem t (List.mem_flatten.mpr ⟨ch, List.mem_of_mem_take hch', hyc⟩)
          · simp at hy
        exact ThashC.fld_nov (hsep y o (Or.inr hyr) (Or.inl rfl)) (fun _ e => hf e.symm)
      have hbuckNoAF : stmtNoAF (fun _ => false) (Stmt.block (thashBucketSS t.c)) = true := by
        simp [thashBucketSS, thashMoveSS, Stmt.block, loopW, Amcc.Gen.set, stmtNoAF]
      let I : Nat → CSubset.Store → Prop := fun i σ => ∃ M nchs loc', σ = M.toStore loc' ∧
        t.RH m chs kk m.next i [] M nchs ∧
        M.al = mA.al ∧ M.ah = mA.ah ∧
        (∀ y, y ≠ "_e" → y ≠ "_nx" → y ≠ "_idx" → y ≠ "_j" → y ≠ "_i" → loc'.get? y = loc6.get? y) ∧
        (loc'.get? "_e").isSome ∧ (loc'.get? "_nx").isSome ∧ (loc'.get? "_idx").isSome ∧ (loc'.get? "_j").isSome ∧
        (loc'.get? "_i").isSome
      refine ex_forN_inv (n := nb) (by rw [evalIndex_var h6old, hofnb]) I ?_
        ⟨mA, _, loc6, rfl, hRH0, rfl, rfl, fun _ _ _ _ _ _ => rfl, h6s "_e" (by simp), h6s "_nx" (by simp),
          h6s "_idx" (by simp), h6s "_j" (by simp), h6s "_i" (by simp)⟩ ?_
      · -- One old bucket
        rintro i σ hi ⟨M, nchs, loc', rfl, hrh, hMal, hMah, hfr', he', hnx', hidx', hj', hi'⟩
        rw [toStore_setLocal]
        rcases hcase with ⟨rfl, -⟩ | ⟨-, b, hbEb, ⟨hblk, -, -⟩, -, hrb⟩
        · omega
        have hvb : vE = .ptr ⟨.blk b, []⟩ := by rw [hbEb] at hvE; exact (Option.some.inj hvE).symm
        have hl : ∀ y, y ≠ "_e" → y ≠ "_nx" → y ≠ "_idx" → y ≠ "_j" → y ≠ "_i" →
            (loc'.set "_i" (.u32 (UInt32.ofNat i))).get? y = loc6.get? y := fun y a b' c' e f => by
          rw [Env.get?_set_ne _ f]; exact hfr' y a b' c' e f
        have hbs := t.bucket_step hd ho hk30 hblk hrb (by rw [hchl]; exact hi) hrh
          (by rw [hl _ (by decide) (by decide) (by decide) (by decide) (by decide), h6 _ (by decide), h5ob, hvb])
          (by rw [Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hi'; rw [hw]; rfl)
          (by omega) (by rw [hl _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h6bd) hlen32
          (by rw [hl _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h6nbk)
          (by rw [hl _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h6nb)
          (by rw [Env.get?_set_ne _ (by decide)]; exact he') (by rw [Env.get?_set_ne _ (by decide)]; exact hnx')
          (by rw [Env.get?_set_ne _ (by decide)]; exact hidx') (by rw [Env.get?_set_ne _ (by decide)]; exact hj')
          (p := p) (c := c)
        obtain ⟨σ₁, o₁, hx₁, ho₁, M', nchs', loc'', hσ, hrh', hfr'', he'', hnx'', hidx'', hj''⟩ := hbs
        have hno := execAt_noAF (fun _ _ h => by cases h) hbuckNoAF hx₁
        subst hσ
        refine ⟨M'.toStore loc'', o₁, hx₁, ho₁, M', nchs', loc'', rfl, hrh',
          hno.1.trans hMal, hno.2.1.trans hMah,
          fun y a b' c' e f => by rw [hfr'' y a b' c' e]; exact hl y a b' c' e f,
          he'', hnx'', hidx'', hj'',
          by rw [hfr'' _ (by decide) (by decide) (by decide) (by decide), Env.isSome_get?_set]; exact hi'⟩
      · -- Free old block if allocated, update owner fields, return `true`
        rintro σ' ⟨M, nchs, loc', rfl, hrh, hMal, hMah, hfr', -, -, -, -, -⟩
        rw [toStore_setLocal]
        have hl : ∀ y, y ≠ "_e" → y ≠ "_nx" → y ≠ "_idx" → y ≠ "_j" → y ≠ "_i" →
            (loc'.set "_i" (.u32 (UInt32.ofNat nb))).get? y = loc6.get? y := fun y a b' c' e f => by
          rw [Env.get?_set_ne _ f]; exact hfr' y a b' c' e f
        have hlpar := hl "parent" (by decide) (by decide) (by decide) (by decide) (by decide)
        have hlold := hl "_old" (by decide) (by decide) (by decide) (by decide) (by decide)
        have hlnbk := hl "_nbk" (by decide) (by decide) (by decide) (by decide) (by decide)
        have hlnb := hl "_nb" (by decide) (by decide) (by decide) (by decide) (by decide)
        have hlob := hl "_ob" (by decide) (by decide) (by decide) (by decide) (by decide)
        have hlt0 : evalExpr (M.toStore (loc'.set "_i" (.u32 (UInt32.ofNat nb)))) (lt (u32l 0) (rv "_old")) =
            .ok (.bool (decide (0 < nb))) := by
          refine (ev_bin_ok (by decide) (by decide) rfl (ev_var (by rw [hlold]; exact h6old)) rfl).trans ?_
          simp [UInt32.lt_iff_toNat_lt, hofnb]
        have hbEM : rdP M o t.bE = some vE := by rw [hkO M nchs nb hrh t.bE hd.bE_nx (by rw [hvE]; rfl)]; exact hvE
        have hbNM : rdP M o t.bN = some (.u32 (UInt32.ofNat nb)) := by
          rw [hkO M nchs nb hrh t.bN hd.bN_nx (by rw [hbN]; rfl)]; exact hbN
        have hMfr : M.Fresh := hrh.2.2.2.2.2.2
        have hfin : ∀ MF, (MF = M ∨ ∃ b, rdP m o t.bE = some (.ptr ⟨.blk b, []⟩) ∧ o.root ≠ .blk b ∧
            (∀ x ∈ rs, x.root ≠ .blk b) ∧ b ≠ m.next ∧ MF = freeM M b) →
            rdP MF o t.bE = some vE → rdP MF o t.bN = some (.u32 (UInt32.ofNat nb)) →
            MF.Fresh → MF.al = m.al →
            MF.ah = ixGrowthAh ⟨.ptr (.strct t.c.elem), some (nextPow2Ge4 n.toNat)⟩
              (match rdP m o t.bE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none) m.next m.ah →
            MF.next = m.next + 1 →
            Ex p c [set (t.c.pf "buckets_elems") (rv "_nbk"), set (t.c.pf "buckets_n") (rv "_nb"),
                    .ret (some (bl true))]
              (MF.toStore (loc'.set "_i" (.u32 (UInt32.ofNat nb))))
              (fun σ out => out = .ret (some (.bool true)) ∧
                t.Rep σ.toMem o rs ∧
                rdP σ.toMem o t.bN = some (.u32 (UInt32.ofNat (nextPow2Ge4 n.toNat))) ∧
                rdP σ.toMem o t.bE = some (.ptr ⟨.blk m.next, []⟩) ∧
                PWrites (t.opW m o (· ∈ rs)) m σ.toMem ∧
                σ.toMem.Fresh ∧
                (∀ b', rdP σ.toMem o t.bE = some (.ptr ⟨.blk b', []⟩) →
                  t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
                σ.al = m.al ∧
                σ.ah = ixGrowthAh ⟨.ptr (.strct t.c.elem), some (nextPow2Ge4 n.toNat)⟩
                  (match rdP m o t.bE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none) m.next m.ah ∧
                σ.next = m.next + 1) := by
          intro MF hMF hbEF hbNF hMFf hMFal hMFah hMFnx
          refine ex_cons (x_set_pq (by rw [hlpar]; exact h6par) hbEF (ev_var (by rw [hlnbk]; exact h6nbk))) ?_
          refine ex_cons (x_set_pq (by rw [hlpar]; exact h6par)
            (by rw [rdP_wrP_fld _ _ hd.bE_bN.symm]; exact hbNF) (ev_var (by rw [hlnb]; exact h6nb))) ?_
          obtain ⟨hrep, hbNf, hpwf⟩ := t.grow_final hd ho hchl hk2 hk30 hoN hrh hbN hcnt (by rw [hvE]; rfl)
            hfl hkeys hlen hMF
          have hbEf : rdP (wrP (wrP MF o t.bE (.ptr ⟨.blk m.next, []⟩)) o t.bN (.u32 (UInt32.ofNat (2 ^ kk)))) o t.bE =
              some (.ptr ⟨.blk m.next, []⟩) := by
            rw [rdP_wrP_fld _ _ hd.bE_bN]; exact rdP_wrP_self (by rw [hbEF]; rfl) _
          have hfrf : (wrP (wrP MF o t.bE (.ptr ⟨.blk m.next, []⟩)) o t.bN (.u32 (UInt32.ofNat (2 ^ kk)))).Fresh :=
            ThashC.wrP_fresh (ThashC.wrP_fresh hMFf _ _ _) _ _ _
          have half : (wrP (wrP MF o t.bE (.ptr ⟨.blk m.next, []⟩)) o t.bN (.u32 (UInt32.ofNat (2 ^ kk)))).al = m.al := by
            rw [(ThashC.G.wrP_al_ah _ _ _ _).1, (ThashC.G.wrP_al_ah _ _ _ _).1]; exact hMFal
          have hahf : (wrP (wrP MF o t.bE (.ptr ⟨.blk m.next, []⟩)) o t.bN (.u32 (UInt32.ofNat (2 ^ kk)))).ah =
              ixGrowthAh ⟨.ptr (.strct t.c.elem), some (nextPow2Ge4 n.toNat)⟩
                (match rdP m o t.bE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none) m.next m.ah := by
            rw [(ThashC.G.wrP_al_ah _ _ _ _).2, (ThashC.G.wrP_al_ah _ _ _ _).2]; exact hMFah
          have hnxf : (wrP (wrP MF o t.bE (.ptr ⟨.blk m.next, []⟩)) o t.bN (.u32 (UInt32.ofNat (2 ^ kk)))).next = m.next + 1 := by
            rw [wrP_next_eq, wrP_next_eq]; exact hMFnx
          refine ex_ret (x_ret_some rfl) ⟨rfl, hrep, ?_, hbEf, hpwf, hfrf, fun b' hb' => ?_, half, hahf, hnxf⟩
          · rw [hnpEq]; exact hbNf
          · simp only [Store.toMem, Mem.toStore] at hb'
            rw [hbEf] at hb'; cases hb'; exact Or.inr (Nat.le_refl _)
        rcases hcase with ⟨rfl, hbEnull, -⟩ | ⟨⟨j, -, -, hj⟩, b, hbEb, ⟨hblk, -, -⟩, hob, hrb⟩
        · refine ex_when hlt0 ?_
          simp only [Nat.lt_irrefl, decide_false, Bool.false_eq_true, if_false, List.nil_append]
          refine hfin M (Or.inl rfl) hbEM hbNM hMfr (hMal.trans hmA_al) ?_ hrh.2.2.2.2.2.1
          rw [hMah, hmA_ah, hbEnull, hnpEq]; rfl
        · have hvb : vE = .ptr ⟨.blk b, []⟩ := by rw [hbEb] at hvE; exact (Option.some.inj hvE).symm
          have hpos : 0 < nb := by rw [hj]; exact Nat.two_pow_pos j
          refine ex_when hlt0 ?_
          simp only [hpos, decide_true, if_true, List.cons_append]
          have hbm : (readMem m ⟨.blk b, []⟩).isSome := by rw [hblk]; rfl
          have hbM : readMem M ⟨.blk b, []⟩ = readMem m ⟨.blk b, []⟩ := by
            refine hrh.2.2.2.2.1.2 _ (fun w ⟨x, hx, ew⟩ => ?_) hbm
            subst ew
            have hxr : x ∈ rs := by
              rcases List.mem_append.mp hx with hx | hx
              · obtain ⟨ch, hch', hxc⟩ := List.mem_flatten.mp hx
                exact ho.mem t (List.mem_flatten.mpr ⟨ch, List.mem_of_mem_take hch', hxc⟩)
              · simp at hx
            rw [overlaps_symm]; exact ThashC.root_nov (hrb x hxr)
          have hbget : M.hp.get? b = some (.arr (chs.map (fun ch => RbtreeC.encPtr ch.head?))) := by
            rw [← ThashC.readMem_root, hbM]; exact hblk
          have hbne : b ≠ m.next := by
            have := hfresh.lt (show (m.hp.get? b).isSome by rw [← ThashC.readMem_root]; exact hbm); omega
          refine ex_cons (x_free (by rw [hlob, h6 _ (by decide), h5ob, hvb]) hbget) ?_
          have hkF : ∀ f, rdP (freeM M b) o f = rdP M o f := fun f => readMem_free_ne (by simpa [fldPath] using hob)
          refine hfin (freeM M b) (Or.inr ⟨b, hbEb, hob, hrb, hbne, rfl⟩)
            (by rw [hkF]; exact hbEM) (by rw [hkF]; exact hbNM)
            (free_fresh hMfr b) (hMal.trans hmA_al) ?_ hrh.2.2.2.2.2.1
          simp only [freeM, hMah, hmA_ah, hbEb, hnpEq, ixGrowthAh]

/-- Open `Ohash` non-trapping reserve body execution, tracking exact `(al, ah, next)`,
`Rep`, `PWrites`, `room`, and `blk`. Note: `2 * rs.length ≤ 2 ^ kk` holds automatically
on the growth branch from `HashOK.len` (`rs.length < S = 2^j < 2^kk`). -/
theorem ohash_rsvMaybe_exec {p : Program} {c : Cl} {t : OhashC.Oh}
    (hv : t.Valid) (hz : t.SlotZero p)
    {m : Mem} {o : Path} {rs : List Path} {loc0 : Env} {n : UInt32}
    (hr : t.Rep m o rs) (hfresh : m.Fresh) (hn : n.toNat ≤ 2 ^ 29)
    (hpar : loc0.get? "parent" = some (.ptr o))
    (hnl : loc0.get? "n" = some (.u32 n))
    (hsome : ∀ y ∈ ["_old", "_nb", "_i", "_j", "_m", "_h", "_it", "_bd", "_os", "_ns", "_e"],
      (loc0.get? y).isSome) :
    let oldCap := match rdP m o t.sN with | some (.u32 S) => S.toNat / 2 | _ => 0
    let obOpt := match rdP m o t.sE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none
    let req : AllocReq := ⟨.strct (Ohash.slotS t.c), some (nextPow2Ge4 (2 * n.toNat))⟩
    (n.toNat ≤ oldCap →
      Ex p c (ohashReserveMaybeSS t.c) (m.toStore loc0)
        (fun σ out => out = .ret (some (.bool true)) ∧ σ.toMem = m)) ∧
    (oldCap < n.toNat →
      (m.al.grant m.ah req = false →
        Ex p c (ohashReserveMaybeSS t.c) (m.toStore loc0)
          (fun σ out => out = .ret (some (.bool false)) ∧
            σ.toMem = { m with ah := .refuse req :: m.ah })) ∧
      (m.al.grant m.ah req = true →
        Ex p c (ohashReserveMaybeSS t.c) (m.toStore loc0)
          (fun σ out => out = .ret (some (.bool true)) ∧
            t.Rep σ.toMem o rs ∧
            rdP σ.toMem o t.sN = some (.u32 (UInt32.ofNat (nextPow2Ge4 (2 * n.toNat)))) ∧
            rdP σ.toMem o t.sE = some (.ptr ⟨.blk m.next, []⟩) ∧
            PWrites (t.opW m o (· ∈ rs)) m σ.toMem ∧
            σ.toMem.Fresh ∧
            (∀ b', rdP σ.toMem o t.sE = some (.ptr ⟨.blk b', []⟩) →
              t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
            σ.al = m.al ∧ σ.ah = ixGrowthAh req obOpt m.next m.ah ∧ σ.next = m.next + 1))) := by
  obtain ⟨S, T, hsN, hcnt, hcase, hrow, hkeys, hsep, hlen⟩ := hr
  have hS30 : S ≤ 2 ^ 30 := by
    rcases hcase with ⟨rfl, -⟩ | ⟨⟨j, -, hj, rfl⟩, -⟩
    · omega
    · exact Nat.pow_le_pow_right (by decide) hj
  have hSeven : S = 2 * (S / 2) := by
    rcases hcase with ⟨rfl, -⟩ | ⟨⟨j, hj2, -, rfl⟩, -⟩
    · rfl
    · cases j with
      | zero => omega
      | succ j' => rw [Nat.pow_succ]; omega
  have hofS : (UInt32.ofNat S).toNat = S := by
    rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have holdCapEq : (match rdP m o t.sN with | some (.u32 x) => x.toNat / 2 | _ => 0) = S / 2 := by
    simp [hsN, hofS]
  have hsE : (rdP m o t.sE).isSome := by
    rcases hcase with ⟨-, h, -⟩ | ⟨-, b, h, -⟩ <;> rw [h] <;> rfl
  have hn2 : (n + n).toNat = 2 * n.toNat := by
    rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
  -- `n = n + n`
  have hx0 : execAt p c (set (lv "n") (add (rv "n") (rv "n"))) (m.toStore loc0) =
      .ok (m.toStore (loc0.set "n" (.u32 (n + n))), .normal) :=
    x_set_var hnl (ev_bin_ok (by decide) (by decide) (ev_var hnl) (ev_var hnl) rfl)
  generalize hl0 : loc0.set "n" (.u32 (n + n)) = loc0' at hx0
  have h0 : ∀ y, y ≠ "n" → loc0'.get? y = loc0.get? y := fun y hy => by rw [← hl0, Env.get?_set_ne _ hy]
  have h0n : loc0'.get? "n" = some (.u32 (n + n)) := by rw [← hl0, Env.get?_set_self, hnl]; rfl
  -- `_old = slots_n`
  have hx1 : execAt p c (set (lv "_old") (t.c.rpf "slots_n")) (m.toStore loc0') =
      .ok (m.toStore (loc0'.set "_old" (.u32 (UInt32.ofNat S))), .normal) :=
    x_set_var (by rw [h0 "_old" (by decide)]; exact (Option.isSome_iff_exists.mp (hsome "_old" (by simp))).choose_spec)
      (ev_pq (by rw [h0 "parent" (by decide)]; exact hpar) hsN)
  generalize hl1 : loc0'.set "_old" (.u32 (UInt32.ofNat S)) = loc1 at hx1
  have h1 : ∀ y, y ≠ "_old" → y ≠ "n" → loc1.get? y = loc0.get? y := fun y hy hy' => by
    rw [← hl1, Env.get?_set_ne _ hy, h0 _ hy']
  have h1old : loc1.get? "_old" = some (.u32 (UInt32.ofNat S)) := by
    rw [← hl1, Env.get?_set_self, h0 _ (by decide)]
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_old" (by simp)); rw [hw]; rfl
  have h1n : loc1.get? "n" = some (.u32 (n + n)) := by rw [← hl1, Env.get?_set_ne _ (by decide)]; exact h0n
  have hlt : evalExpr (m.toStore loc1) (lt (rv "_old") (rv "n")) =
      .ok (.bool (decide (S < 2 * n.toNat))) := by
    refine (ev_bin_ok (by decide) (by decide) (ev_var h1old) (ev_var h1n) rfl).trans ?_
    simp [UInt32.lt_iff_toNat_lt, hofS, hn2]
  dsimp only
  rw [holdCapEq]
  refine ⟨fun hle => ?_, fun hgrowCap => ?_⟩
  · have hng : ¬ S < 2 * n.toNat := by omega
    simp only [ohashReserveMaybeSS]
    refine ex_cons hx0 (ex_cons hx1 (ex_when hlt ?_))
    simp only [hng, decide_false, Bool.false_eq_true, if_false, List.nil_append]
    exact ex_ret (x_ret_some rfl) ⟨rfl, rfl⟩
  · have hgrow : S < 2 * n.toNat := by omega
    have hsome1 : ∀ y ∈ ["_nb", "_i", "_j", "_m", "_h", "_it", "_bd", "_os", "_ns", "_e"], (loc1.get? y).isSome := by
      intro y hy
      have hy' : y ≠ "_old" ∧ y ≠ "n" := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [h1 _ hy'.1 hy'.2]; exact hsome y (List.mem_cons_of_mem _ hy)
    have hx2 : execAt p c (set (lv "_nb") (u32l 4)) (m.toStore loc1) =
        .ok (m.toStore (loc1.set "_nb" (.u32 (Nat.toUInt32 4))), .normal) :=
      x_set_var (Option.isSome_iff_exists.mp (hsome1 "_nb" (by simp))).choose_spec rfl
    generalize hl2 : loc1.set "_nb" (.u32 (Nat.toUInt32 4)) = loc2 at hx2
    have h2 : ∀ y, y ≠ "_nb" → loc2.get? y = loc1.get? y := fun y hy => by rw [← hl2, Env.get?_set_ne _ hy]
    have h2nb : loc2.get? "_nb" = some (.u32 (UInt32.ofNat (2 ^ 2))) := by
      rw [← hl2, Env.get?_set_self]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome1 "_nb" (by simp)); rw [hw]; rfl
    have hdl := double_loop_exact (p := p) (c := c) (M := m) (loc := loc2) (as := [])
      (Q := fun σ o' => o' = .normal ∧ ∃ kk loc', σ = m.toStore loc' ∧ 2 ≤ kk ∧ kk ≤ 30 ∧
        (n + n).toNat ≤ 2 ^ kk ∧ nextPow2Ge4 (n + n).toNat = 2 ^ kk ∧
        loc'.get? "_nb" = some (.u32 (UInt32.ofNat (2 ^ kk))) ∧
        (∀ y, y ≠ "_nb" → y ≠ "_it" → loc'.get? y = loc2.get? y) ∧ (loc'.get? "_it").isSome)
      (by rw [hn2]; omega) h2nb (by rw [h2 _ (by decide)]; exact h1n)
      (by rw [h2 _ (by decide)]; exact hsome1 "_it" (by simp))
      (fun kk loc' a b c' d' e f g => ex_nil ⟨rfl, kk, loc', rfl, a, b, c', d', e, f, g⟩)
    obtain ⟨σ3, o3, hx3, ho3, kk, loc3, rfl, hk2, hk30, hnk, hnpEq, h3nb, h3fr, h3it⟩ := ThashC.Th.ex_single hdl
    subst ho3
    rw [hn2] at hnk hnpEq
    have h3 : ∀ y, y ≠ "_nb" → y ≠ "_it" → y ≠ "_old" → y ≠ "n" → loc3.get? y = loc0.get? y :=
      fun y a b c' e => by rw [h3fr y a b, h2 y a, h1 y c' e]
    have h3old : loc3.get? "_old" = some (.u32 (UInt32.ofNat S)) := by
      rw [h3fr _ (by decide) (by decide), h2 _ (by decide)]; exact h1old
    have hpk : 2 ^ kk ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hk30
    have hofk : (UInt32.ofNat (2 ^ kk)).toNat = 2 ^ kk := by
      rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have hreq : allocReq p (m.toStore loc3) (Ohash.arrTy t.c) (some (.var "_nb")) =
        .ok (⟨.strct (Ohash.slotS t.c), some (2 ^ kk)⟩, Value.arrOf (2 ^ kk) OhashC.Grow.zSlot) := by
      have hle : 2 ^ kk ≤ heapBound := by unfold heapBound; omega
      unfold OhashC.Oh.SlotZero at hz
      simp only [allocReq, evalIndex, Store.getLocal, Mem.toStore, h3nb, hofk, Ohash.arrTy, hle, if_true,
        hz, bind, Except.bind, OhashC.Grow.zSlot]
    have hns3 := (Option.isSome_iff_exists.mp (show (loc3.get? "_ns").isSome by
      rw [h3 _ (by decide) (by decide) (by decide) (by decide)]; exact hsome "_ns" (by simp))).choose_spec
    refine ⟨fun hgr => ?_, fun hgr => ?_⟩
    · -- Refused -> return `false`
      have hgrk : m.al.grant m.ah ⟨.strct (Ohash.slotS t.c), some (2 ^ kk)⟩ = false := by
        rw [← hnpEq]; exact hgr
      have hx4 := x_alloc_none (p := p) (c := c) hns3 hreq hgrk
      have h4ns : (loc3.set "_ns" .null).get? "_ns" = some .null := by
        rw [Env.get?_set_self, hns3]; rfl
      simp only [ohashReserveMaybeSS]
      refine ex_cons hx0 (ex_cons hx1 (ex_when hlt ?_))
      simp only [hgrow, decide_true, if_true, List.cons_append]
      refine ex_cons hx2 (ex_cons hx3 (ex_cons hx4 (ex_when (β := true)
        (ev_bin_ok (by decide) (by decide) (ev_var h4ns) rfl rfl) ?_)))
      simp only [if_true, List.cons_append]
      refine ex_ret (x_ret_some rfl) ⟨rfl, ?_⟩
      simp only [Store.toMem, Mem.toStore, hnpEq]
    · -- Granted -> rehash, free old, update owner, return `true`
      have hgrk : m.al.grant m.ah ⟨.strct (Ohash.slotS t.c), some (2 ^ kk)⟩ = true := by
        rw [← hnpEq]; exact hgr
      have hx4 := x_alloc_some (p := p) (c := c) hns3 hreq hgrk
      change execAt p c _ (m.toStore loc3) =
        .ok ((allocM m (Value.arrOf (2 ^ kk) OhashC.Grow.zSlot) ⟨.strct (Ohash.slotS t.c), some (2 ^ kk)⟩).toStore
          (loc3.set "_ns" (.ptr ⟨.blk m.next, []⟩)), .normal) at hx4
      generalize hmA : allocM m (Value.arrOf (2 ^ kk) OhashC.Grow.zSlot) ⟨.strct (Ohash.slotS t.c), some (2 ^ kk)⟩ = mA at hx4
      generalize hl4 : loc3.set "_ns" (.ptr ⟨.blk m.next, []⟩) = loc4 at hx4
      have h4ns : loc4.get? "_ns" = some (.ptr ⟨.blk m.next, []⟩) := by rw [← hl4, Env.get?_set_self, hns3]; rfl
      have h4 : ∀ y, y ≠ "_ns" → y ≠ "_nb" → y ≠ "_it" → y ≠ "_old" → y ≠ "n" → loc4.get? y = loc0.get? y :=
        fun y a b c' e f => by rw [← hl4, Env.get?_set_ne _ a, h3 y b c' e f]
      have houtA : OhashC.Grow.Out m.next m mA := fun P hP => by rw [← hmA]; exact readMem_alloc_ne hP
      have hrN : ∀ x f, (rdP m x f).isSome → x.root ≠ .blk m.next := fun x f hs => by
        have := Tpool.root_ne_next hfresh (P := fldPath x f) hs; simpa [fldPath] using this
      have hoN : o.root ≠ .blk m.next := hrN o _ (by rw [hsN]; rfl)
      obtain ⟨vE, hvE⟩ := Option.isSome_iff_exists.mp hsE
      have hcntA : rdP mA o t.cnt = some (.u32 (UInt32.ofNat rs.length)) := by rw [houtA.rdP hoN]; exact hcnt
      have hmA_al : mA.al = m.al := by rw [← hmA]; rfl
      have hmA_ah : mA.ah = .alloc ⟨.strct (Ohash.slotS t.c), some (2 ^ kk)⟩ m.next :: m.ah := by rw [← hmA]; rfl
      have hmA_nx : mA.next = m.next + 1 := by rw [← hmA]; rfl
      -- Crucial automatic room bound: `2 * rs.length ≤ 2 ^ kk` from `HashOK.len` + `S < 2^kk`
      have h2rs : 2 * rs.length ≤ 2 ^ kk := by
        rcases hcase with ⟨rfl, -, rfl⟩ | ⟨⟨j, -, -, rfl⟩, -, -, hTl, -, -, -, -, hokO⟩
        · simp
        · have hrsLt : rs.length < 2 ^ j := by rw [← hTl]; exact hokO.len
          have hpowLt : 2 ^ j < 2 ^ kk := by omega
          have hjLt : j < kk := Nat.lt_of_not_ge fun hge => by
            have : 2 ^ kk ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hge
            omega
          have h2j : 2 * 2 ^ j ≤ 2 ^ kk := by
            rw [Nat.mul_comm, ← Nat.pow_succ]
            exact Nat.pow_le_pow_right (by decide) hjLt
          omega
      simp only [ohashReserveMaybeSS]
      refine ex_cons hx0 (ex_cons hx1 (ex_when hlt ?_))
      simp only [hgrow, decide_true, if_true, List.cons_append]
      refine ex_cons hx2 (ex_cons hx3 (ex_cons hx4 ?_))
      refine ex_when (β := false) (ev_bin_ok (by decide) (by decide) (ev_var h4ns) rfl rfl) ?_
      simp only [Bool.false_eq_true, if_false, List.nil_append]
      -- `_os`, `_m`, `_bd`
      refine s_var (w := vE) (by rw [h4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hsome "_os" (by simp))
        (ev_pq (by rw [h4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hpar)
          (by rw [houtA.rdP hoN]; exact hvE)) ?_
      generalize hl5 : loc4.set "_os" vE = loc5
      have h5 : ∀ y, y ≠ "_os" → loc5.get? y = loc4.get? y := fun y hy => by rw [← hl5, Env.get?_set_ne _ hy]
      have h5os : loc5.get? "_os" = some vE := by
        rw [← hl5, Env.get?_set_self, h4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_os" (by simp)); rw [hw]; rfl
      have h5nb : loc5.get? "_nb" = some (.u32 (UInt32.ofNat (2 ^ kk))) := by
        rw [h5 _ (by decide), ← hl4, Env.get?_set_ne _ (by decide)]; exact h3nb
      refine s_var (w := .u32 (UInt32.ofNat (2 ^ kk) - 1))
        (by rw [h5 _ (by decide), h4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hsome "_m" (by simp))
        (ev_bin_ok (by decide) (by decide) (ev_var h5nb) rfl rfl) ?_
      generalize hl6 : loc5.set "_m" (.u32 (UInt32.ofNat (2 ^ kk) - 1)) = loc6
      have h6 : ∀ y, y ≠ "_m" → loc6.get? y = loc5.get? y := fun y hy => by rw [← hl6, Env.get?_set_ne _ hy]
      refine s_var (w := .u32 (UInt32.ofNat rs.length + 1))
        (by rw [h6 _ (by decide), h5 _ (by decide), h4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
            exact hsome "_bd" (by simp))
        (ev_bin_ok (by decide) (by decide)
          (ev_pq (by rw [h6 _ (by decide), h5 _ (by decide), h4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
                     exact hpar) hcntA) rfl rfl) ?_
      generalize hl7 : loc6.set "_bd" (.u32 (UInt32.ofNat rs.length + 1)) = loc7
      have h7 : ∀ y, y ≠ "_bd" → loc7.get? y = loc6.get? y := fun y hy => by rw [← hl7, Env.get?_set_ne _ hy]
      have h7bd : loc7.get? "_bd" = some (.u32 (UInt32.ofNat rs.length + 1)) := by
        rw [← hl7, Env.get?_set_self, h6 _ (by decide), h5 _ (by decide),
          h4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_bd" (by simp)); rw [hw]; rfl
      have hbdN : (UInt32.ofNat rs.length + 1).toNat = rs.length + 1 := by
        rw [UInt32.toNat_add, UInt32.toNat_ofNat', show (1 : UInt32).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have h7m : loc7.get? "_m" = some (.u32 (UInt32.ofNat (2 ^ kk) - 1)) := by
        rw [h7 _ (by decide), ← hl6, Env.get?_set_self, h5 _ (by decide), h4 _ (by decide) (by decide) (by decide)
          (by decide) (by decide)]
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_m" (by simp)); rw [hw]; rfl
      have h7get : ∀ y, y ≠ "_bd" → y ≠ "_m" → y ≠ "_os" → loc7.get? y = loc4.get? y := fun y a b c' => by
        rw [h7 y a, h6 y b, h5 y c']
      have h7old : loc7.get? "_old" = some (.u32 (UInt32.ofNat S)) := by
        rw [h7get _ (by decide) (by decide) (by decide), ← hl4, Env.get?_set_ne _ (by decide)]; exact h3old
      have h7par : loc7.get? "parent" = some (.ptr o) := by
        rw [h7get _ (by decide) (by decide) (by decide), h4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact hpar
      have h7ns : loc7.get? "_ns" = some (.ptr ⟨.blk m.next, []⟩) := by
        rw [h7get _ (by decide) (by decide) (by decide)]; exact h4ns
      have h7nb : loc7.get? "_nb" = some (.u32 (UInt32.ofNat (2 ^ kk))) := by
        rw [h7 _ (by decide), h6 _ (by decide)]; exact h5nb
      have h7os : loc7.get? "_os" = some vE := by rw [h7 _ (by decide), h6 _ (by decide)]; exact h5os
      have h7s : ∀ y ∈ ["_e", "_h", "_j", "_it", "_i"], (loc7.get? y).isSome := by
        intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl
        · rw [h7get _ (by decide) (by decide) (by decide), h4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
          exact hsome _ (by simp)
        · rw [h7get _ (by decide) (by decide) (by decide), h4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
          exact hsome _ (by simp)
        · rw [h7get _ (by decide) (by decide) (by decide), h4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
          exact hsome _ (by simp)
        · rw [h7get _ (by decide) (by decide) (by decide), ← hl4, Env.get?_set_ne _ (by decide)]; exact h3it
        · rw [h7get _ (by decide) (by decide) (by decide), h4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
          exact hsome _ (by simp)
      have hRI0 : t.RI m rs T m.next kk 0 mA (List.replicate (2 ^ kk) none) := by
        refine ⟨houtA, by rw [← hmA]; rfl, by rw [← hmA]; exact allocM_fresh hfresh _ _, by simp,
          by rw [← hmA]; exact t.tab_new hz m _ _, by rw [← hmA]; exact OhashC.Grow.slots_new m _ _, ?_,
          fun j b hb => by rw [OhashC.Grow.slot_replicate] at hb; cases hb⟩
        simpa using Ohash.hashOK_empty (Nat.two_pow_pos kk) (t.hvN m)
      have hmoveNoAF : stmtNoAF (fun _ => false) (Stmt.block (ohashMoveSS t.c)) = true := by
        simp [ohashMoveSS, Stmt.block, when, Stmt.when, loopW, Amcc.Gen.set, stmtNoAF]
      let I : Nat → CSubset.Store → Prop := fun i σ => ∃ M T' loc', σ = M.toStore loc' ∧
        t.RI m rs T m.next kk i M T' ∧
        M.al = mA.al ∧ M.ah = mA.ah ∧
        (∀ y, y ≠ "_e" → y ≠ "_h" → y ≠ "_j" → y ≠ "_it" → y ≠ "_i" → loc'.get? y = loc7.get? y) ∧
        (loc'.get? "_e").isSome ∧ (loc'.get? "_h").isSome ∧ (loc'.get? "_j").isSome ∧ (loc'.get? "_it").isSome ∧
        (loc'.get? "_i").isSome
      refine ex_forN_inv (n := S) (by rw [evalIndex_var h7old, hofS]) I ?_
        ⟨mA, _, loc7, rfl, hRI0, rfl, rfl, fun _ _ _ _ _ _ => rfl, h7s "_e" (by simp), h7s "_h" (by simp),
          h7s "_j" (by simp), h7s "_it" (by simp), h7s "_i" (by simp)⟩ ?_
      · -- One old slot
        rintro i σ hi ⟨M, T', loc', rfl, hri, hMal, hMah, hfr', he', hh', hj', hit', hi'⟩
        rw [toStore_setLocal]
        rcases hcase with ⟨rfl, -⟩ | ⟨-, b, hsEb, hTl, htabO, -, hob, hrb, hokO⟩
        · omega
        have hvb : vE = .ptr ⟨.blk b, []⟩ := by rw [hsEb] at hvE; exact (Option.some.inj hvE).symm
        have hbN : b ≠ m.next := by
          intro e; subst e
          have := (htabO 0 (by omega)).1
          exact Tpool.root_ne_next hfresh this rfl
        have hold : t.OldT m rs b T m.next := ⟨htabO, hokO, hbN, fun r hr => by
          obtain ⟨hin, -⟩ := hrow r hr; exact hrN r _ (by rw [hin]; rfl)⟩
        have hl : ∀ y, y ≠ "_e" → y ≠ "_h" → y ≠ "_j" → y ≠ "_it" → y ≠ "_i" →
            (loc'.set "_i" (.u32 (UInt32.ofNat i))).get? y = loc7.get? y := fun y a b' c' e f => by
          rw [Env.get?_set_ne _ f]; exact hfr' y a b' c' e f
        have hms := t.move_slot (p := p) (c := c) hold hk2 hk30 h2rs (i := i) (by omega) (by omega) hri
          (B := UInt32.ofNat rs.length + 1) (by omega)
          (by rw [hl _ (by decide) (by decide) (by decide) (by decide) (by decide), h7os, hvb])
          (by rw [hl _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h7ns)
          (by rw [hl _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h7m)
          (by rw [hl _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h7bd)
          (by rw [Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hi'; rw [hw]; rfl)
          (by rw [Env.get?_set_ne _ (by decide)]; exact he') (by rw [Env.get?_set_ne _ (by decide)]; exact hh')
          (by rw [Env.get?_set_ne _ (by decide)]; exact hj') (by rw [Env.get?_set_ne _ (by decide)]; exact hit')
        obtain ⟨σ₁, o₁, hx₁, ho₁, M', T'', loc'', hσ, hri', hfr'', he'', hh'', hj'', hit''⟩ := hms
        have hno := execAt_noAF (fun _ _ h => by cases h) hmoveNoAF hx₁
        subst hσ
        exact ⟨M'.toStore loc'', o₁, hx₁, ho₁, M', T'', loc'', rfl, hri',
          hno.1.trans hMal, hno.2.1.trans hMah,
          (fun y a b' c' e f => by rw [hfr'' y a b' c' e]; exact hl y a b' c' e f),
          he'', hh'', hj'', hit'',
          (by rw [hfr'' _ (by decide) (by decide) (by decide) (by decide), Env.isSome_get?_set]; exact hi')⟩
      · -- Free old array, update owner, return `true`
        rintro σ' ⟨M, T', loc', rfl, hri, hMal, hMah, hfr', -, -, -, -, -⟩
        obtain ⟨hout, hnext, hfrM, hlen', htab', hsl', hok', hrows'⟩ := hri
        rw [toStore_setLocal]
        have hl : ∀ y, y ≠ "_e" → y ≠ "_h" → y ≠ "_j" → y ≠ "_it" → y ≠ "_i" →
            (loc'.set "_i" (.u32 (UInt32.ofNat S))).get? y = loc7.get? y := fun y a b' c' e f => by
          rw [Env.get?_set_ne _ f]; exact hfr' y a b' c' e f
        have hlpar := hl "parent" (by decide) (by decide) (by decide) (by decide) (by decide)
        have hlold := hl "_old" (by decide) (by decide) (by decide) (by decide) (by decide)
        have hlns := hl "_ns" (by decide) (by decide) (by decide) (by decide) (by decide)
        have hlnb := hl "_nb" (by decide) (by decide) (by decide) (by decide) (by decide)
        have hlos := hl "_os" (by decide) (by decide) (by decide) (by decide) (by decide)
        have hlt0 : evalExpr (M.toStore (loc'.set "_i" (.u32 (UInt32.ofNat S)))) (lt (u32l 0) (rv "_old")) =
            .ok (.bool (decide (0 < S))) := by
          refine (ev_bin_ok (by decide) (by decide) rfl (ev_var (by rw [hlold]; exact h7old)) rfl).trans ?_
          simp [UInt32.lt_iff_toNat_lt, hofS]
        have hokF : Ohash.HashOK T' rs.length (t.hvN m) rs := by
          rcases hcase with ⟨rfl, -, rfl⟩ | ⟨-, b, -, hTl, -, -, -, -, hokO⟩
          · simpa using hok'
          · rw [← hTl, List.take_length] at hok'
            exact OhashC.Grow.hashOK_perm hok' hokO.perm
        have hsEM : rdP M o t.sE = some vE := by rw [hout.rdP hoN]; exact hvE
        have hsNM : rdP M o t.sN = some (.u32 (UInt32.ofNat S)) := by rw [hout.rdP hoN]; exact hsN
        have hfin : ∀ MF, (MF = M ∨ ∃ b, rdP m o t.sE = some (.ptr ⟨.blk b, []⟩) ∧ o.root ≠ .blk b ∧
            (∀ x ∈ rs, x.root ≠ .blk b) ∧ b ≠ m.next ∧ MF = freeM M b) →
            rdP MF o t.sE = some vE → rdP MF o t.sN = some (.u32 (UInt32.ofNat S)) →
            MF.al = m.al →
            MF.ah = ixGrowthAh ⟨.strct (Ohash.slotS t.c), some (nextPow2Ge4 (2 * n.toNat))⟩
              (match rdP m o t.sE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none) m.next m.ah →
            MF.next = m.next + 1 →
            Ex p c [set (t.c.pf "slots") (rv "_ns"), set (t.c.pf "slots_n") (rv "_nb"), .ret (some (bl true))]
              (MF.toStore (loc'.set "_i" (.u32 (UInt32.ofNat S))))
              (fun σ out => out = .ret (some (.bool true)) ∧
                t.Rep σ.toMem o rs ∧
                rdP σ.toMem o t.sN = some (.u32 (UInt32.ofNat (nextPow2Ge4 (2 * n.toNat)))) ∧
                rdP σ.toMem o t.sE = some (.ptr ⟨.blk m.next, []⟩) ∧
                PWrites (t.opW m o (· ∈ rs)) m σ.toMem ∧
                σ.toMem.Fresh ∧
                (∀ b', rdP σ.toMem o t.sE = some (.ptr ⟨.blk b', []⟩) →
                  t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
                σ.al = m.al ∧
                σ.ah = ixGrowthAh ⟨.strct (Ohash.slotS t.c), some (nextPow2Ge4 (2 * n.toNat))⟩
                  (match rdP m o t.sE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none) m.next m.ah ∧
                σ.next = m.next + 1) := by
          intro MF hMF hsEF hsNF hMFal hMFah hMFnx
          refine ex_cons (x_set_pq (by rw [hlpar]; exact h7par) hsEF (ev_var (by rw [hlns]; exact h7ns))) ?_
          refine ex_cons (x_set_pq (by rw [hlpar]; exact h7par)
            (by rw [rdP_wrP_fld _ _ (t.sE_ne_sN).symm]; exact hsNF) (ev_var (by rw [hlnb]; exact h7nb))) ?_
          obtain ⟨hrep, hsNf, hsEf, hpwf, hff⟩ := t.grow_final hv hk2 hk30 hfresh rfl hcnt
            (by rw [hsN]; rfl) hsE hrow hkeys hsep hlen hout hnext hfrM hlen' htab' hsl' hokF hrows' hMF
          have half : (wrP (wrP MF o t.sE (.ptr ⟨.blk m.next, []⟩)) o t.sN (.u32 (UInt32.ofNat (2 ^ kk)))).al = m.al := by
            rw [(OhashC.Ins.wrP_al_ah _ _ _ _).1, (OhashC.Ins.wrP_al_ah _ _ _ _).1]; exact hMFal
          have hahf : (wrP (wrP MF o t.sE (.ptr ⟨.blk m.next, []⟩)) o t.sN (.u32 (UInt32.ofNat (2 ^ kk)))).ah =
              ixGrowthAh ⟨.strct (Ohash.slotS t.c), some (nextPow2Ge4 (2 * n.toNat))⟩
                (match rdP m o t.sE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none) m.next m.ah := by
            rw [(OhashC.Ins.wrP_al_ah _ _ _ _).2, (OhashC.Ins.wrP_al_ah _ _ _ _).2]; exact hMFah
          have hnxf : (wrP (wrP MF o t.sE (.ptr ⟨.blk m.next, []⟩)) o t.sN (.u32 (UInt32.ofNat (2 ^ kk)))).next = m.next + 1 := by
            rw [wrP_next_eq, wrP_next_eq]; exact hMFnx
          refine ex_ret (x_ret_some rfl) ⟨rfl, hrep, ?_, hsEf, hpwf, hff, fun b' hb' => ?_, half, hahf, hnxf⟩
          · rw [hnpEq]; exact hsNf
          · simp only [Store.toMem, Mem.toStore] at hb'
            rw [hsEf] at hb'; cases hb'; exact Or.inr (Nat.le_refl _)
        rcases hcase with ⟨rfl, hsEnull, -⟩ | ⟨⟨j, -, -, hj⟩, b, hsEb, hTl, htabO, hslO, hob, hrb, -⟩
        · refine ex_when hlt0 ?_
          simp only [Nat.lt_irrefl, decide_false, Bool.false_eq_true, if_false, List.nil_append]
          refine hfin M (Or.inl rfl) hsEM hsNM (hMal.trans hmA_al) ?_ hnext
          rw [hMah, hmA_ah, hsEnull, hnpEq]; rfl
        · have hvb : vE = .ptr ⟨.blk b, []⟩ := by rw [hsEb] at hvE; exact (Option.some.inj hvE).symm
          have hpos : 0 < S := by rw [hj]; exact Nat.two_pow_pos j
          refine ex_when hlt0 ?_
          simp only [hpos, decide_true, if_true, List.cons_append]
          obtain ⟨vs, hvs, -, -⟩ := hslO
          have hbN : b ≠ m.next := by
            intro e; subst e
            exact Tpool.root_ne_next hfresh (P := ⟨.blk m.next, []⟩) (by rw [hvs]; rfl) rfl
          have hbget : M.hp.get? b = some (.arr vs) := by
            rw [← ThashC.readMem_root, hout _ (by simpa using hbN)]; exact hvs
          refine ex_cons (x_free (by rw [hlos, h7os, hvb]) hbget) ?_
          have hkF : ∀ f, rdP (freeM M b) o f = rdP M o f := fun f => readMem_free_ne (by simpa [fldPath] using hob)
          refine hfin (freeM M b) (Or.inr ⟨b, hsEb, hob, hrb, hbN, rfl⟩)
            (by rw [hkF]; exact hsEM) (by rw [hkF]; exact hsNM)
            (hMal.trans hmA_al) ?_ hnext
          simp only [freeM, hMah, hmA_ah, hsEb, hnpEq, ixGrowthAh]

/-- Binary heap `Bheap` non-trapping absolute reserve body execution (`max (max (2 * old) n) 4`),
tracking exact `(al, ah, next)`, `Rep`, `PWrites`, `room`, and `blk`. -/
theorem bheap_rsvMaybe_exec {p : Program} {c : Cl} {t : BheapC.Bh} (hv : t.Valid)
    {m : Mem} {o : Path} {rs : List Path} {loc0 : Env} {n : UInt32}
    (hr : t.Rep m o rs) (hfresh : m.Fresh) (hn : n.toNat ≤ 2 ^ 29)
    (hpar : loc0.get? "parent" = some (.ptr o))
    (hnl : loc0.get? "n" = some (.u32 n))
    (hsome : ∀ y ∈ ["_old", "_nm", "_i", "_cnt", "_ob", "_nb"], (loc0.get? y).isSome) :
    let old := match rdP m o t.mX with | some (.u32 x) => x.toNat | _ => 0
    let obOpt := match rdP m o t.eE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none
    let nm := max (max (2 * old) n.toNat) 4
    let req : AllocReq := ⟨.ptr (.strct t.c.elem), some nm⟩
    (n.toNat ≤ old →
      Ex p c (bheapReserveMaybeSS t.c) (m.toStore loc0)
        (fun σ out => out = .ret (some (.bool true)) ∧ σ.toMem = m)) ∧
    (old < n.toNat →
      (m.al.grant m.ah req = false →
        Ex p c (bheapReserveMaybeSS t.c) (m.toStore loc0)
          (fun σ out => out = .ret (some (.bool false)) ∧
            σ.toMem = { m with ah := .refuse req :: m.ah })) ∧
      (m.al.grant m.ah req = true →
        Ex p c (bheapReserveMaybeSS t.c) (m.toStore loc0)
          (fun σ out => out = .ret (some (.bool true)) ∧
            t.Rep σ.toMem o rs ∧
            rdP σ.toMem o t.mX = some (.u32 (UInt32.ofNat nm)) ∧
            rdP σ.toMem o t.eE = some (.ptr ⟨.blk m.next, []⟩) ∧
            PWrites (t.opW m o (· ∈ rs)) m σ.toMem ∧
            σ.toMem.Fresh ∧
            (∀ b', rdP σ.toMem o t.eE = some (.ptr ⟨.blk b', []⟩) →
              t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
            σ.al = m.al ∧ σ.ah = ixGrowthAh req obOpt m.next m.ah ∧ σ.next = m.next + 1))) := by
  obtain ⟨hs, mx, hnN, hmX, hcase, hle, hmx30, hperm, hnd, hfl, hkey, hheap, hsep, hlen⟩ := hr
  have hlrs : hs.length = rs.length := hperm.length_eq
  have hofmx : (UInt32.ofNat mx).toNat = mx := by
    rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have holdEq : (match rdP m o t.mX with | some (.u32 x) => x.toNat | _ => 0) = mx := by
    simp [hmX, hofmx]
  -- `_old = max`
  have hx1 : execAt p c (set (lv "_old") (t.c.rpf "max")) (m.toStore loc0) =
      .ok (m.toStore (loc0.set "_old" (.u32 (UInt32.ofNat mx))), .normal) :=
    x_set_var (Option.isSome_iff_exists.mp (hsome "_old" (by simp))).choose_spec (ev_pq hpar hmX)
  generalize hl1 : loc0.set "_old" (.u32 (UInt32.ofNat mx)) = loc1 at hx1
  have h1 : ∀ y, y ≠ "_old" → loc1.get? y = loc0.get? y := fun y hy => by rw [← hl1, Env.get?_set_ne _ hy]
  have h1old : loc1.get? "_old" = some (.u32 (UInt32.ofNat mx)) := by
    rw [← hl1, Env.get?_set_self]
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_old" (by simp)); rw [hw]; rfl
  have h1n : loc1.get? "n" = some (.u32 n) := by rw [h1 _ (by decide)]; exact hnl
  have hlt : evalExpr (m.toStore loc1) (lt (rv "_old") (rv "n")) =
      .ok (.bool (decide (mx < n.toNat))) := by
    refine (ev_bin_ok (by decide) (by decide) (ev_var h1old) (ev_var h1n) rfl).trans ?_
    simp [UInt32.lt_iff_toNat_lt, hofmx]
  dsimp only
  rw [holdEq]
  refine ⟨fun hle0 => ?_, fun hgrow => ?_⟩
  · have hng : ¬ mx < n.toNat := by omega
    simp only [bheapReserveMaybeSS]
    refine ex_cons hx1 (ex_when hlt ?_)
    simp only [hng, decide_false, Bool.false_eq_true, if_false, List.nil_append]
    exact ex_ret (x_ret_some rfl) ⟨rfl, rfl⟩
  · have hmx29 : mx < 2 ^ 29 := by omega
    let nm1 := max (2 * mx) n.toNat
    let nm := max nm1 4
    have hnm30 : nm ≤ 2 ^ 30 := by omega
    have hofnm : (UInt32.ofNat nm).toNat = nm := by
      rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    -- `_nm = _old + _old`
    obtain ⟨wnm, hwnm⟩ := Option.isSome_iff_exists.mp (hsome "_nm" (by simp))
    have hx2 : execAt p c (set (lv "_nm") (add (rv "_old") (rv "_old"))) (m.toStore loc1) =
        .ok (m.toStore (loc1.set "_nm" (.u32 (UInt32.ofNat mx + UInt32.ofNat mx))), .normal) :=
      x_set_var (by rw [h1 _ (by decide)]; exact hwnm) (ev_bin_ok (by decide) (by decide) (ev_var h1old) (ev_var h1old) rfl)
    generalize hl2 : loc1.set "_nm" (.u32 (UInt32.ofNat mx + UInt32.ofNat mx)) = loc2 at hx2
    have h2nm : loc2.get? "_nm" = some (.u32 (UInt32.ofNat (2 * mx))) := by
      rw [← hl2, Env.get?_set_self, h1 _ (by decide), hwnm]
      simp only [Option.map_some, Option.some.injEq, Value.u32.injEq]
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_add, hofmx, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega
    have h2 : ∀ y, y ≠ "_nm" → loc2.get? y = loc1.get? y := fun y hy => by rw [← hl2, Env.get?_set_ne _ hy]
    -- `when (_nm < n) [_nm = n]`
    obtain ⟨loc2b, hx2b, h2bnm, h2b⟩ : ∃ loc2b,
        execAt p c (when (lt (rv "_nm") (rv "n")) [set (lv "_nm") (rv "n")]) (m.toStore loc2) =
          .ok (m.toStore loc2b, .normal) ∧
        loc2b.get? "_nm" = some (.u32 (UInt32.ofNat nm1)) ∧
        ∀ y, y ≠ "_nm" → loc2b.get? y = loc2.get? y := by
      have he : evalExpr (m.toStore loc2) (lt (rv "_nm") (rv "n")) = .ok (.bool (decide (2 * mx < n.toNat))) := by
        refine (ev_bin_ok (by decide) (by decide) (ev_var h2nm) (ev_var (by rw [h2 _ (by decide)]; exact h1n)) rfl).trans ?_
        simp [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (show 2 * mx < 2 ^ 32 by omega)]
      by_cases hltN : 2 * mx < n.toNat
      · rw [show decide (2 * mx < n.toNat) = true by simpa using hltN] at he
        have heqN : nm1 = n.toNat := by simp only [nm1]; omega
        refine ⟨loc2.set "_nm" (.u32 n),
          (x_when_true he).trans (x_set_var h2nm (ev_var (by rw [h2 _ (by decide)]; exact h1n))),
          by rw [Env.get?_set_self, h2nm, heqN, UInt32.ofNat_toNat]; rfl,
          fun y hy => Env.get?_set_ne _ hy _⟩
      · rw [show decide (2 * mx < n.toNat) = false by simpa using hltN] at he
        have heqN : nm1 = 2 * mx := by simp only [nm1]; omega
        exact ⟨loc2, x_when_false he, by rw [h2nm, heqN], fun _ _ => rfl⟩
    -- `when (_nm < 4) [_nm = 4]`
    obtain ⟨loc3, hx3, h3nm, h3⟩ : ∃ loc3,
        execAt p c (when (lt (rv "_nm") (u32l 4)) [set (lv "_nm") (u32l 4)]) (m.toStore loc2b) =
          .ok (m.toStore loc3, .normal) ∧
        loc3.get? "_nm" = some (.u32 (UInt32.ofNat nm)) ∧
        ∀ y, y ≠ "_nm" → loc3.get? y = loc2b.get? y := by
      have he : evalExpr (m.toStore loc2b) (lt (rv "_nm") (u32l 4)) = .ok (.bool (decide (nm1 < 4))) := by
        refine (ev_bin_ok (by decide) (by decide) (ev_var h2bnm) rfl rfl).trans ?_
        simp [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (show nm1 < 2 ^ 32 by omega)]
      by_cases h4 : nm1 < 4
      · rw [show decide (nm1 < 4) = true by simpa using h4] at he
        have hn4 : nm = 4 := by simp only [nm]; omega
        refine ⟨loc2b.set "_nm" (.u32 (UInt32.ofNat 4)),
          (x_when_true he).trans (x_set_var h2bnm rfl),
          by rw [Env.get?_set_self, h2bnm, hn4]; rfl,
          fun y hy => Env.get?_set_ne _ hy _⟩
      · rw [show decide (nm1 < 4) = false by simpa using h4] at he
        have hn2 : nm = nm1 := by simp only [nm]; omega
        exact ⟨loc2b, x_when_false he, by rw [h2bnm, hn2], fun _ _ => rfl⟩
    have h3l : ∀ y, y ≠ "_nm" → y ≠ "_old" → loc3.get? y = loc0.get? y := fun y a b => by
      rw [h3 y a, h2b y a, h2 y a, h1 y b]
    have hreq : allocReq p (m.toStore loc3) (Bheap.arrTy t.c) (some (.var "_nm")) =
        .ok (⟨.ptr (.strct t.c.elem), some nm⟩, Value.arrOf nm .null) := by
      have hle' : nm ≤ heapBound := by unfold heapBound; omega
      simp only [allocReq, evalIndex, Store.getLocal, Mem.toStore, h3nm, hofnm,
        Bheap.arrTy, hle', if_true, zeroOfTy, bind, Except.bind]
    have hnb3 := (Option.isSome_iff_exists.mp (show (loc3.get? "_nb").isSome by
      rw [h3l _ (by decide) (by decide)]; exact hsome "_nb" (by simp))).choose_spec
    refine ⟨fun hgr => ?_, fun hgr => ?_⟩
    · -- Refused -> return `false`
      have hx4 := x_alloc_none (p := p) (c := c) hnb3 hreq hgr
      have h4nb : (loc3.set "_nb" .null).get? "_nb" = some .null := by
        rw [Env.get?_set_self, hnb3]; rfl
      simp only [bheapReserveMaybeSS]
      refine ex_cons hx1 (ex_when hlt ?_)
      simp only [hgrow, decide_true, if_true, List.cons_append]
      refine ex_cons hx2 (ex_cons hx2b (ex_cons hx3 (ex_cons hx4 (ex_when (β := true)
        (ev_bin_ok (by decide) (by decide) (ev_var h4nb) rfl rfl) ?_))))
      simp only [if_true, List.cons_append]
      exact ex_ret (x_ret_some rfl) ⟨rfl, rfl⟩
    · -- Granted -> copy, free old, update owner, return `true`
      have hx4 := x_alloc_some (p := p) (c := c) hnb3 hreq hgr
      change execAt p c _ (m.toStore loc3) =
        .ok ((allocM m (Value.arrOf nm .null) ⟨.ptr (.strct t.c.elem), some nm⟩).toStore
          (loc3.set "_nb" (.ptr ⟨.blk m.next, []⟩)), .normal) at hx4
      generalize hmA : allocM m (Value.arrOf nm .null) ⟨.ptr (.strct t.c.elem), some nm⟩ = mA at hx4
      generalize hl4 : loc3.set "_nb" (.ptr ⟨.blk m.next, []⟩) = loc4 at hx4
      have h4nb : loc4.get? "_nb" = some (.ptr ⟨.blk m.next, []⟩) := by rw [← hl4, Env.get?_set_self, hnb3]; rfl
      have h4 : ∀ y, y ≠ "_nb" → y ≠ "_nm" → y ≠ "_old" → loc4.get? y = loc0.get? y := fun y a b c' => by
        rw [← hl4, Env.get?_set_ne _ a, h3l y b c']
      have hkeepA : ∀ P, (readMem m P).isSome → readMem mA P = readMem m P := fun P hs' => by
        rw [← hmA]; exact readMem_alloc_ne (Tpool.root_ne_next hfresh hs')
      have hfA : mA.Fresh := by rw [← hmA]; exact allocM_fresh hfresh _ _
      have hnA : mA.next = m.next + 1 := by rw [← hmA]; rfl
      have hmA_al : mA.al = m.al := by rw [← hmA]; rfl
      have hmA_ah : mA.ah = .alloc ⟨.ptr (.strct t.c.elem), some nm⟩ m.next :: m.ah := by rw [← hmA]; rfl
      have hblkA : readMem mA ⟨.blk m.next, []⟩ = some (.arr (List.replicate nm .null)) := by
        rw [← hmA, readMem_alloc_root]; rfl
      have hoN : o.root ≠ .blk m.next := by
        have := Tpool.root_ne_next hfresh (P := fldPath o t.nN) (by
          rw [show readMem m (fldPath o t.nN) = rdP m o t.nN from rfl, hnN]; rfl)
        simpa [fldPath] using this
      have rdA : ∀ f, (rdP m o f).isSome → rdP mA o f = rdP m o f := fun f h => hkeepA _ h
      obtain ⟨vE, hvE⟩ := Option.isSome_iff_exists.mp (show (rdP m o t.eE).isSome by
        rcases hcase with ⟨-, h⟩ | ⟨-, b, h, -⟩ <;> rw [h] <;> rfl)
      obtain ⟨vs, hold⟩ : ∃ vs : List Value, hs.length ≤ vs.length ∧ (∀ v ∈ vs, IsPtrV v) ∧
          (∀ i (h : i < hs.length), vs[i]? = some (.ptr hs[i])) ∧
          ((mx = 0 ∧ vE = .null ∧ hs = []) ∨
           (0 < mx ∧ ∃ b, vE = .ptr ⟨.blk b, []⟩ ∧ readMem m ⟨.blk b, []⟩ = some (.arr vs) ∧
            o.root ≠ .blk b ∧ (∀ x ∈ hs, x.root ≠ .blk b) ∧ t.Cons m b mx hs hs.length)) := by
        rcases hcase with ⟨h0, h1⟩ | ⟨hpos, b, hb, hc, hob⟩
        · have : hs = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst this
          exact ⟨[], Nat.le_refl _, (fun _ h => by cases h), (fun i h => by simp at h),
            Or.inl ⟨h0, by rw [h1] at hvE; exact (Option.some.inj hvE).symm, rfl⟩⟩
        · obtain ⟨vs, hvs, hvl, hvp, hAL, hcs⟩ := id hc
          exact ⟨vs, by omega, hvp, fun i h => (hcs i h (by omega)).1,
            Or.inr ⟨hpos, b, by rw [hb] at hvE; exact (Option.some.inj hvE).symm, hvs, hob,
              fun x hx => t.rep_root hc hx, hc⟩⟩
      obtain ⟨hvl, hvp, hvget, hold⟩ := hold
      simp only [bheapReserveMaybeSS]
      refine ex_cons hx1 (ex_when hlt ?_)
      simp only [hgrow, decide_true, if_true, List.cons_append]
      refine ex_cons hx2 (ex_cons hx2b (ex_cons hx3 (ex_cons hx4 ?_)))
      refine ex_when (β := false) (ev_bin_ok (by decide) (by decide) (ev_var h4nb) rfl rfl) ?_
      simp only [Bool.false_eq_true, if_false, List.nil_append]
      refine s_var (w := vE) (by rw [h4 _ (by decide) (by decide) (by decide)]; exact hsome "_ob" (by simp))
        (ev_pq (by rw [h4 _ (by decide) (by decide) (by decide)]; exact hpar)
          (by rw [rdA _ (by rw [hvE]; rfl)]; exact hvE)) ?_
      generalize hl5 : loc4.set "_ob" vE = loc5
      have h5ob : loc5.get? "_ob" = some vE := by
        rw [← hl5, Env.get?_set_self, h4 _ (by decide) (by decide) (by decide)]
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_ob" (by simp)); rw [hw]; rfl
      have h5 : ∀ y, y ≠ "_ob" → loc5.get? y = loc4.get? y := fun y hy => by rw [← hl5, Env.get?_set_ne _ hy]
      refine s_var (by rw [h5 _ (by decide), h4 _ (by decide) (by decide) (by decide)]; exact hsome "_cnt" (by simp))
        (ev_pq (by rw [h5 _ (by decide), h4 _ (by decide) (by decide) (by decide)]; exact hpar)
          (by rw [rdA _ (by rw [hnN]; rfl)]; exact hnN)) ?_
      generalize hl6 : loc5.set "_cnt" (.u32 (UInt32.ofNat hs.length)) = loc6
      have h6cnt : loc6.get? "_cnt" = some (.u32 (UInt32.ofNat hs.length)) := by
        rw [← hl6, Env.get?_set_self, h5 _ (by decide), h4 _ (by decide) (by decide) (by decide)]
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_cnt" (by simp)); rw [hw]; rfl
      have h6 : ∀ y, y ≠ "_cnt" → loc6.get? y = loc5.get? y := fun y hy => by rw [← hl6, Env.get?_set_ne _ hy]
      have h6nb : loc6.get? "_nb" = some (.ptr ⟨.blk m.next, []⟩) := by rw [h6 _ (by decide), h5 _ (by decide)]; exact h4nb
      have h6ob : loc6.get? "_ob" = some vE := by rw [h6 _ (by decide)]; exact h5ob
      let I : Nat → CSubset.Store → Prop := fun k σ => ∃ M loc, σ = M.toStore loc ∧
        readMem M ⟨.blk m.next, []⟩ = some (.arr (BheapC.Bh.vsC vs nm k)) ∧
        (∀ P, P.root ≠ .blk m.next → readMem M P = readMem mA P) ∧ M.next = mA.next ∧ M.Fresh ∧
        M.al = mA.al ∧ M.ah = mA.ah ∧
        (∀ y, y ≠ "_i" → loc.get? y = loc6.get? y) ∧ (loc.get? "_i").isSome
      refine ex_forN_inv (ss := [set (Bheap.at_ "_nb" "_i") (.rd (Bheap.at_ "_ob" "_i"))]) (n := hs.length)
        (by rw [evalIndex_var h6cnt, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]) I ?_
        ⟨mA, loc6, rfl, by rw [hblkA, BheapC.Bh.vsC_zero], fun _ _ => rfl, rfl, hfA, rfl, rfl, fun _ _ => rfl,
          by rw [h6 _ (by decide), h5 _ (by decide), h4 _ (by decide) (by decide) (by decide)]; exact hsome "_i" (by simp)⟩ ?_
      · rintro k σ hk ⟨M, loc, rfl, hMb, hMk, hMn, hMf, hMal, hMah, hloc', hli⟩
        rw [toStore_setLocal]
        rcases hold with ⟨-, -, rfl⟩ | ⟨-, b, rfl, hbm, -, -, -⟩
        · simp at hk
        have hbne : b ≠ m.next := by
          have := hfresh.lt (show (m.hp.get? b).isSome by rw [← ThashC.readMem_root, hbm]; rfl); omega
        have hbM : M.hp.get? b = some (.arr vs) := by
          rw [← ThashC.readMem_root, hMk _ (by simpa using hbne), hkeepA _ (by rw [hbm]; rfl), hbm]
        have hkv : k < vs.length := by omega
        have hli' : (loc.set "_i" (.u32 (UInt32.ofNat k))).get? "_i" = some (.u32 (UInt32.ofNat k)) := by
          rw [Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hli; rw [hw]; rfl
        have hkN : (UInt32.ofNat k).toNat = k := by
          rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
        have hx := x_set_idx (p := p) (c := c) (m := M) (loc := loc.set "_i" (.u32 (UInt32.ofNat k))) (t := "_nb") (i := "_i")
          (by rw [Env.get?_set_ne _ (by decide), hloc' _ (by decide)]; exact h6nb) hli'
          (by rw [← ThashC.readMem_root]; exact hMb) (by rw [hkN, BheapC.Bh.vsC_length]; omega)
          (ev_idx (t := "_ob") (i := "_i") (by rw [Env.get?_set_ne _ (by decide), hloc' _ (by decide)]; exact h6ob) hli' hbM
            (by rw [hkN]; exact List.getElem?_eq_getElem hkv))
        rw [hkN] at hx
        refine ex_cons hx (ex_nil ⟨rfl, _, _, rfl, ?_, fun P hP => ?_, by rw [wrA_next, hMn], ?_,
          hMal, hMah, fun y hy => by rw [Env.get?_set_ne _ hy]; exact hloc' y hy, by rw [hli']; rfl⟩)
        · rw [BheapC.Bh.readMem_wrA_self hMb, BheapC.Bh.vsC_succ hkv (by omega)]
        · rw [ThashC.readMem_wrA_ne hP]; exact hMk P hP
        · exact ThashC.wrA_fresh hMf (by rw [← ThashC.readMem_root, hMb]; rfl) _ _ _
      · rintro σ' ⟨M, loc, rfl, hMb, hMk, hMn, hMf, hMal, hMah, hloc', -⟩
        rw [toStore_setLocal]
        have gl : ∀ y, y ≠ "_i" → (loc.set "_i" (.u32 (UInt32.ofNat hs.length))).get? y = loc6.get? y :=
          fun y hy => by rw [Env.get?_set_ne _ hy]; exact hloc' y hy
        have glpar : (loc.set "_i" (.u32 (UInt32.ofNat hs.length))).get? "parent" = some (.ptr o) := by
          rw [gl _ (by decide), h6 _ (by decide), h5 _ (by decide), h4 _ (by decide) (by decide) (by decide)]; exact hpar
        have glold : (loc.set "_i" (.u32 (UInt32.ofNat hs.length))).get? "_old" = some (.u32 (UInt32.ofNat mx)) := by
          rw [gl _ (by decide), h6 _ (by decide), h5 _ (by decide), ← hl4, Env.get?_set_ne _ (by decide),
            h3 _ (by decide), h2b _ (by decide), h2 _ (by decide)]; exact h1old
        have glnm : (loc.set "_i" (.u32 (UInt32.ofNat hs.length))).get? "_nm" = some (.u32 (UInt32.ofNat nm)) := by
          rw [gl _ (by decide), h6 _ (by decide), h5 _ (by decide), ← hl4, Env.get?_set_ne _ (by decide)]; exact h3nm
        have glnb : (loc.set "_i" (.u32 (UInt32.ofNat hs.length))).get? "_nb" = some (.ptr ⟨.blk m.next, []⟩) := by
          rw [gl _ (by decide)]; exact h6nb
        have hlt0 : evalExpr (M.toStore (loc.set "_i" (.u32 (UInt32.ofNat hs.length)))) (lt (u32l 0) (rv "_old")) =
            .ok (.bool (decide (0 < mx))) := by
          refine (ev_bin_ok (by decide) (by decide) rfl (ev_var glold) rfl).trans ?_
          simp [UInt32.lt_iff_toNat_lt, hofmx]
        have hMo : ∀ f, (rdP m o f).isSome → rdP M o f = rdP m o f := fun f h => by
          rw [show rdP M o f = readMem M (fldPath o f) from rfl, hMk _ (by simpa [fldPath] using hoN)]; exact rdA f h
        have hfin : ∀ MF, (∀ P, (readMem m P).isSome → P.root ≠ .blk m.next →
              (∀ b, vE = .ptr ⟨.blk b, []⟩ → P.root ≠ .blk b) → readMem MF P = readMem M P) →
            readMem MF ⟨.blk m.next, []⟩ = some (.arr (BheapC.Bh.vsC vs nm hs.length)) →
            MF.next = m.next + 1 → MF.Fresh → PWrites (t.opW m o (· ∈ rs)) m MF →
            MF.al = m.al →
            MF.ah = ixGrowthAh ⟨.ptr (.strct t.c.elem), some nm⟩
              (match rdP m o t.eE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none) m.next m.ah →
            Ex p c [set (t.c.pf "elems") (rv "_nb"), set (t.c.pf "max") (rv "_nm"), .ret (some (bl true))]
              (MF.toStore (loc.set "_i" (.u32 (UInt32.ofNat hs.length))))
              (fun σ out => out = .ret (some (.bool true)) ∧
                t.Rep σ.toMem o rs ∧
                rdP σ.toMem o t.mX = some (.u32 (UInt32.ofNat nm)) ∧
                rdP σ.toMem o t.eE = some (.ptr ⟨.blk m.next, []⟩) ∧
                PWrites (t.opW m o (· ∈ rs)) m σ.toMem ∧
                σ.toMem.Fresh ∧
                (∀ b', rdP σ.toMem o t.eE = some (.ptr ⟨.blk b', []⟩) →
                  t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
                σ.al = m.al ∧
                σ.ah = ixGrowthAh ⟨.ptr (.strct t.c.elem), some nm⟩
                  (match rdP m o t.eE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none) m.next m.ah ∧
                σ.next = m.next + 1) := by
          intro MF hMF hMFb hMFn hMFf hpwF hMFal hMFah
          have hroots : ∀ x ∈ hs, x.root ≠ .blk m.next ∧ ∀ b, vE = .ptr ⟨.blk b, []⟩ → x.root ≠ .blk b := by
            intro x hx
            refine ⟨?_, fun b hb => ?_⟩
            · have := Tpool.root_ne_next hfresh (P := fldPath x t.inl) (by
                rw [show readMem m (fldPath x t.inl) = rdP m x t.inl from rfl, hfl x hx]; rfl)
              simpa [fldPath] using this
            · rcases hold with ⟨-, h, -⟩ | ⟨-, b', h, -, -, hrb, -⟩
              · rw [h] at hb; cases hb
              · rw [h] at hb; cases hb; exact hrb x hx
          have hob : ∀ b, vE = .ptr ⟨.blk b, []⟩ → o.root ≠ .blk b := by
            intro b hb
            rcases hold with ⟨-, h, -⟩ | ⟨-, b', h, -, hob', -⟩
            · rw [h] at hb; cases hb
            · rw [h] at hb; cases hb; exact hob'
          have hFo : ∀ f, (rdP m o f).isSome → rdP MF o f = rdP m o f := fun f h => by
            rw [show rdP MF o f = readMem MF (fldPath o f) from rfl,
              hMF _ h (by simpa [fldPath] using hoN) (fun b hb => by simpa [fldPath] using hob b hb)]
            exact hMo f h
          have hFr : ∀ x ∈ hs, ∀ f, (rdP m x f).isSome → rdP MF x f = rdP m x f := fun x hx f h => by
            rw [show rdP MF x f = readMem MF (fldPath x f) from rfl,
              hMF _ h (by simpa [fldPath] using (hroots x hx).1) (fun b hb => by simpa [fldPath] using (hroots x hx).2 b hb),
              show readMem M (fldPath x f) = rdP M x f from rfl, show rdP M x f = readMem M (fldPath x f) from rfl,
              hMk _ (by simpa [fldPath] using (hroots x hx).1)]
            exact hkeepA _ h
          refine ex_cons (x_set_pq (w0 := vE) glpar (by rw [hFo _ (by rw [hvE]; rfl)]; exact hvE) (ev_var glnb)) ?_
          refine ex_cons (x_set_pq (w0 := .u32 (UInt32.ofNat mx)) glpar
            (by rw [rdP_wrP_fld _ _ (hv.eE_mX).symm, hFo _ (by rw [hmX]; rfl)]; exact hmX)
            (ev_var glnm)) ?_
          let M' : Mem := wrP (wrP MF o t.eE (.ptr ⟨.blk m.next, []⟩)) o t.mX (.u32 (UInt32.ofNat nm))
          have hM'o : ∀ f, f ≠ t.eE → f ≠ t.mX → rdP M' o f = rdP MF o f := fun f a b => by
            dsimp only [M']; rw [rdP_wrP_fld _ _ b, rdP_wrP_fld _ _ a]
          have hM'x : ∀ x ∈ hs, ∀ f ∈ t.rowFields, rdP M' x f = rdP MF x f := fun x hx f hf => by
            have hs' : Sep o x := hsep o x (Or.inl rfl) (Or.inr (hperm.mem_iff.mp hx))
            dsimp only [M']
            rw [BheapC.Bh.rdP_wrP_other hs' (Or.inr (BheapC.Bh.Valid.row_par t hv hf (by simp [BheapC.Bh.parFields]))),
              BheapC.Bh.rdP_wrP_other hs' (Or.inr (BheapC.Bh.Valid.row_par t hv hf (by simp [BheapC.Bh.parFields])))]
          have hM'b : readMem M' ⟨.blk m.next, []⟩ = some (.arr (BheapC.Bh.vsC vs nm hs.length)) := by
            dsimp only [M']; rw [BheapC.Bh.readMem_blk_wrP hoN, BheapC.Bh.readMem_blk_wrP hoN]; exact hMFb
          have hE' : rdP M' o t.eE = some (.ptr ⟨.blk m.next, []⟩) := by
            dsimp only [M']; rw [rdP_wrP_fld _ _ hv.eE_mX]; exact rdP_wrP_self (by rw [hFo _ (by rw [hvE]; rfl), hvE]; rfl) _
          have hX' : rdP M' o t.mX = some (.u32 (UInt32.ofNat nm)) := by
            dsimp only [M']; exact rdP_wrP_self (by rw [rdP_wrP_fld _ _ hv.eE_mX.symm, hFo _ (by rw [hmX]; rfl), hmX]; rfl) _
          have hkeyX : ∀ x ∈ hs, t.keyN M' x = t.keyN m x := fun x hx => by
            unfold BheapC.Bh.keyN
            rw [hM'x x hx t.key (by simp [BheapC.Bh.rowFields]),
              hFr x hx t.key (by have := hkey x hx; unfold BheapC.Bh.keyN at this; cases h : rdP m x t.key <;> simp_all [RbtreeC.decKey])]
          have hM'al : M'.al = m.al := by
            dsimp only [M']; rw [(ThashC.G.wrP_al_ah _ _ _ _).1, (ThashC.G.wrP_al_ah _ _ _ _).1]; exact hMFal
          have hM'ah : M'.ah =
              ixGrowthAh ⟨.ptr (.strct t.c.elem), some nm⟩
                (match rdP m o t.eE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none) m.next m.ah := by
            dsimp only [M']; rw [(ThashC.G.wrP_al_ah _ _ _ _).2, (ThashC.G.wrP_al_ah _ _ _ _).2]; exact hMFah
          have hM'nx : M'.next = m.next + 1 := by
            dsimp only [M']; rw [wrP_next_eq, wrP_next_eq]; exact hMFn
          have hRep' : t.Rep M' o rs := by
            refine ⟨hs, nm, ?_, hX', Or.inr ⟨by omega, m.next, hE',
              ⟨BheapC.Bh.vsC vs nm hs.length, hM'b, BheapC.Bh.vsC_length _ _ _,
                BheapC.Bh.vsC_ptr hvp _ _, by omega, fun i hi _ =>
                  ⟨(BheapC.Bh.vsC_get hi (by omega) (by omega)).trans
                    ((List.getElem?_eq_getElem (by omega)).symm.trans (hvget i hi)), ?_⟩⟩, hoN⟩,
              by omega, hnm30, hperm, hnd, fun x hx => ?_, fun x hx => by rw [hkeyX x hx]; exact hkey x hx,
              BheapModel.heap_congr _ hheap (fun x hx => by unfold BheapC.Bh.kf; rw [hkeyX x hx]), hsep, hlen⟩
            · rw [hM'o _ hv.eE_nN.symm hv.nN_mX, hFo _ (by rw [hnN]; rfl)]; exact hnN
            · rw [hM'x _ (List.getElem_mem hi) t.ix (by simp [BheapC.Bh.rowFields]),
                hFr _ (List.getElem_mem hi) t.ix (by
                  rcases hold with ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, hc⟩
                  · subst h; simp at hi
                  · obtain ⟨_, _, _, _, _, hcs'⟩ := hc; rw [(hcs' i hi (by omega)).2]; rfl)]
              rcases hold with ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, hc⟩
              · subst h; simp at hi
              · obtain ⟨_, _, _, _, _, hcs'⟩ := hc; exact (hcs' i hi (by omega)).2
            · rw [hM'x x hx t.inl (by simp [BheapC.Bh.rowFields]), hFr x hx t.inl (by rw [hfl x hx]; rfl)]; exact hfl x hx
          refine ex_ret (x_ret_some rfl) ⟨rfl, hRep', hX', hE', ?_, ?_, fun b' hb' => Or.inr ?_, hM'al, hM'ah, hM'nx⟩
          · exact (hpwF.wrP (Or.inl ⟨t.eE, by simp [BheapC.Bh.parFields], rfl⟩) _).wrP
              (Or.inl ⟨t.mX, by simp [BheapC.Bh.parFields], rfl⟩) _
          · exact ThashC.wrP_fresh (ThashC.wrP_fresh hMFf _ _ _) _ _ _
          · simp only [Store.toMem, Mem.toStore] at hb'
            rw [hE'] at hb'; cases hb'; exact Nat.le_refl _
        have hpwM : PWrites (t.opW m o (· ∈ rs)) m M := by
          refine ⟨by rw [hMn, hnA]; omega, fun P _ hs' => ?_⟩
          rw [hMk _ (Tpool.root_ne_next hfresh hs')]; exact hkeepA P hs'
        rcases hold with ⟨rfl, rfl, rfl⟩ | ⟨hpos, b, rfl, hbm, hob, hrb, -⟩
        · refine ex_when hlt0 ?_
          simp only [Nat.lt_irrefl, decide_false, Bool.false_eq_true, if_false, List.nil_append]
          refine hfin M (fun _ _ _ _ => rfl) hMb (hMn.trans hnA) hMf hpwM (hMal.trans hmA_al) ?_
          rw [hMah, hmA_ah, hvE]; rfl
        · refine ex_when hlt0 ?_
          simp only [hpos, decide_true, if_true, List.cons_append]
          have hbne : b ≠ m.next := by
            have := hfresh.lt (show (m.hp.get? b).isSome by rw [← ThashC.readMem_root, hbm]; rfl); omega
          have hbM : M.hp.get? b = some (.arr vs) := by
            rw [← ThashC.readMem_root, hMk _ (by simpa using hbne), hkeepA _ (by rw [hbm]; rfl), hbm]
          have glob : (loc.set "_i" (.u32 (UInt32.ofNat hs.length))).get? "_ob" = some (.ptr ⟨.blk b, []⟩) := by
            rw [gl _ (by decide)]; exact h6ob
          refine ex_cons (x_free glob hbM) ?_
          refine hfin (freeM M b) (fun P _ _ hPb => readMem_free_ne (hPb b rfl))
            (by rw [readMem_free_ne (by simpa using Ne.symm hbne)]; exact hMb)
            (hMn.trans hnA) (free_fresh hMf b) (ThashC.PWrites.free hpwM (Or.inr (Or.inr ⟨b, hvE, rfl⟩)))
            (hMal.trans hmA_al) ?_
          simp only [freeM, hMah, hmA_ah, hvE, ixGrowthAh]

end LowLevel

/-! ## 5. Capability bundle `HasIxReserve` and unified `ixReserveMaybe_shim_callAt` -/

section ShimCall

variable {p : Program} (V : VSch p)

/-- Capability bundle certifying that index `k : Fin V.ni` supports `ixReserveMaybe`
under growth discipline `rk : IxRsvKind`. -/
inductive HasIxReserve (k : Fin V.ni) : IxRsvKind → Prop where
  | thash (t : ThashC.G) (hc : V.ixc k = t.c) (hv : t.Valid)
      (hcnt : (V.ix k).cntF = some t.cnt)
      (hrep : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → t.Rep m o v)
      (hrepBack : ∀ key m o v, t.Rep m o v → ((V.ix k).S key).Rep m o ((V.ix k).tv key v))
      (hroom : ∀ m o, (V.ix k).room m o = match rdP m o t.bN with | some (.u32 nb) => nb.toNat | _ => 0)
      (hblk : ∀ m o, (V.ix k).blk m o = match rdP m o t.bE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none)
      (haux : ∀ m o w, (V.ix k).aux m o w ↔ t.blkW m o w)
      (hon : (V.ix k).on = t.parFields)
      (hwn : (V.ix k).wn = t.wFields)
      : HasIxReserve k .thash
  | ohash (t : OhashC.Oh) (hc : V.ixc k = t.c) (hv : t.Valid) (hz : t.SlotZero p)
      (hcnt : (V.ix k).cntF = some t.cnt)
      (hrep : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → t.Rep m o v)
      (hrepBack : ∀ key m o v, t.Rep m o v → ((V.ix k).S key).Rep m o ((V.ix k).tv key v))
      (hroom : ∀ m o, (V.ix k).room m o = match rdP m o t.sN with | some (.u32 S) => S.toNat / 2 | _ => 0)
      (hblk : ∀ m o, (V.ix k).blk m o = match rdP m o t.sE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none)
      (haux : ∀ m o w, (V.ix k).aux m o w ↔ t.blkW m o w)
      (hon : (V.ix k).on = t.parFields)
      (hwn : (V.ix k).wn = t.wFields)
      : HasIxReserve k .ohash
  | bheap (t : BheapC.Bh) (hc : V.ixc k = t.c) (hv : t.Valid)
      (hcnt : (V.ix k).cntF = some t.nN)
      (hrep : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → t.Rep m o v)
      (hrepBack : ∀ key m o v, t.Rep m o v → ((V.ix k).S key).Rep m o ((V.ix k).tv key v))
      (hroom : ∀ m o, (V.ix k).room m o = match rdP m o t.mX with | some (.u32 mx) => mx.toNat | _ => 0)
      (hblk : ∀ m o, (V.ix k).blk m o = match rdP m o t.eE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none)
      (haux : ∀ m o w, (V.ix k).aux m o w ↔ t.blkW m o w)
      (hon : (V.ix k).on = t.parFields)
      (hwn : (V.ix k).wn = t.wFields)
      : HasIxReserve k .bheap

/-- Lift `SlotZero p` along any `ExtOf p q` (same struct definitions). -/
private theorem slotZero_extOf {q : Program} {t : OhashC.Oh} (hE : ExtOf p q) (hz : t.SlotZero p) :
    t.SlotZero q := by
  unfold OhashC.Oh.SlotZero at hz ⊢
  rw [hE.1]; exact hz

private theorem ixRsvLocals_init (c : FieldCtx) (rk : IxRsvKind) (m : Mem) (base : Env) :
    (ixRsvLocals c rk).foldlM
      (fun acc ld => do let v ← evalExpr (m.toStore acc) ld.init; .ok (acc ++ [(ld.name, v)]))
      base = .ok (base ++ ixRsvInitEnv rk) := by
  cases rk <;>
    simp [ixRsvLocals, ixRsvInitEnv, ptrL, u32L, Thash.bucketsL, Ohash.slotsL, Bheap.arrL,
      LocalDef.zeroed, nul, evalExpr, bind, Except.bind, pure, Except.pure, List.append_assoc]

private theorem baseLoc_get?_none_rsv {w : Own V.np} {oa : OwnArg} {instV : Value} {n : Nat}
    {y : Ident} (h1 : y ≠ "_inst") (h2 : y ≠ "own") (h3 : y ≠ "oidx") (h4 : y ≠ "n64") (h5 : y ≠ "_oi") :
    Env.get? (("_inst", instV) :: ownEnv V w oa ++ [("n64", Value.u64 (UInt64.ofNat n))] ++ ownLocEnv V w oa) y = none := by
  have ha : Env.get? (("_inst", instV) :: ownEnv V w oa) y = none := by
    simp only [Env.get?, h1.symm, if_false]
    exact ownEnv_get?_ne_own_oidx V h2 h3
  have hb : Env.get? (("_inst", instV) :: ownEnv V w oa ++ [("n64", Value.u64 (UInt64.ofNat n))]) y = none := by
    rw [env_get?_append_right ha]; simp [Env.get?, h4.symm]
  rw [env_get?_append_right hb]
  cases w <;> cases oa <;> simp [ownLocEnv, Env.get?, h5.symm]

private theorem loc0_get?_rsv {w : Own V.np} {oa : OwnArg} {instV : Value} {n : Nat} {rk : IxRsvKind}
    (y : Ident) (h1 : y ≠ "_inst") (h2 : y ≠ "own") (h3 : y ≠ "oidx") (h4 : y ≠ "n64") (h5 : y ≠ "_oi") :
    Env.get? ((("_inst", instV) :: ownEnv V w oa ++ [("n64", Value.u64 (UInt64.ofNat n))] ++ ownLocEnv V w oa) ++
      ixRsvInitEnv rk) y = (ixRsvInitEnv rk).get? y :=
  env_get?_append_right (baseLoc_get?_none_rsv V h1 h2 h3 h4 h5)

/-- **`Iface`-shaped trap-free `callAt` soundness for `ixReserveMaybe`**:
holds for `Thash`, `ThashNu`, `Ohash`, and `Bheap` at any depth `d`, lifted along `ExtOf p q`. -/
theorem ixReserveMaybe_shim_callAt {q : Program} {instTy : Ty}
    {k : Fin V.ni} {rk : IxRsvKind} (hrsv : HasIxReserve V k rk)
    {m : Mem} {st : GState V} {oa : OwnArg} {n : Nat} {instV : Value}
    (hE : ExtOf p q) (hN : V.NamesOk) (hA : GAbs V m st)
    (hgl : ownGlobOk V (V.ixc k) (V.own k) = true)
    (hlkS : lookupFun q (ixReserveMaybeShimName V k) = .ok (ixReserveMaybeShim V instTy k rk))
    (hpre : ixReserveMaybe_pre V k st.db oa n = true) (d : Nat) :
    ∃ m', callAt q d m (ixReserveMaybeShimName V k)
        (instV :: ownArgVals V (V.own k) oa ++ [.u64 (UInt64.ofNat n)]) =
        .ok (m', some (.bool (ixReserveMaybe_run V k rk st oa n).2)) ∧
      GAbs V m' (ixReserveMaybe_run V k rk st oa n).1 := by
  unfold ixReserveMaybe_pre at hpre
  cases ho : ownObj V (V.own k) oa with
  | none => simp [ho] at hpre
  | some o =>
    simp only [ho, Bool.and_eq_true, isOwnerB_ix_iff, decide_eq_true_eq] at hpre
    obtain ⟨hok, hn29⟩ := hpre
    obtain ⟨hAbs, hal, hah, hnx, hae⟩ := hA
    obtain ⟨F, hAF⟩ := hAbs
    have hn32 : n < 2 ^ 32 := by omega
    have hnU : (UInt32.ofNat n).toNat = n := u32_toNat_ofNat_lt hn32
    let baseLoc : Env := ("_inst", instV) :: ownEnv V (V.own k) oa ++
      [("n64", .u64 (UInt64.ofNat n))] ++ ownLocEnv V (V.own k) oa
    have hfr : buildFrame m (ixReserveMaybeShim V instTy k rk)
        (instV :: ownArgVals V (V.own k) oa ++ [.u64 (UInt64.ofNat n)]) =
        .ok (baseLoc ++ ixRsvInitEnv rk) :=
      buildFrame_own_shim V ho instV
        (extraP := [("n64", .scalar .u64)]) (extraV := [.u64 (UInt64.ofNat n)])
        (extraE := [("n64", .u64 (UInt64.ofNat n))]) (by rfl)
        (extraL := ixRsvLocals (V.ixc k) rk)
        (extraInit := ixRsvInitEnv rk)
        (ixRsvLocals_init (V.ixc k) rk m _)
    let loc0 : Env := baseLoc ++ ixRsvInitEnv rk
    have hpar0 : loc0.get? "parent" = some .null := by
      rw [loc0_get?_rsv V "parent" (by decide) (by decide) (by decide) (by decide) (by decide)]
      cases rk <;> rfl
    have hn0 : loc0.get? "n" = some (.u32 0) := by
      rw [loc0_get?_rsv V "n" (by decide) (by decide) (by decide) (by decide) (by decide)]
      cases rk <;> rfl
    have hn64Get : loc0.get? "n64" = some (.u64 (UInt64.ofNat n)) := by
      have h1 : Env.get? (("_inst", instV) :: ownEnv V (V.own k) oa) "n64" = none := by
        simp only [Env.get?]; exact ownEnv_get?_ne_own_oidx V (by decide) (by decide)
      have h2 : Env.get? (("_inst", instV) :: ownEnv V (V.own k) oa ++ [("n64", Value.u64 (UInt64.ofNat n))]) "n64" =
          some (.u64 (UInt64.ofNat n)) := by
        rw [env_get?_append_right h1]; simp [Env.get?]
      exact env_get?_append_left (env_get?_append_left h2)
    have hcntRd : ∃ g, (rdP m o.path g).isSome = true := by
      cases hrsv with
      | thash _ _ _ hcnt _ _ _ _ _ _ _ => exact ix_inl_readable V ⟨F, hAF⟩ hcnt hok
      | ohash _ _ _ _ hcnt _ _ _ _ _ _ _ => exact ix_inl_readable V ⟨F, hAF⟩ hcnt hok
      | bheap _ _ _ hcnt _ _ _ _ _ _ _ => exact ix_inl_readable V ⟨F, hAF⟩ hcnt hok
    have hptrEv : evalExpr (m.toStore loc0) (ownPtrExpr V (V.own k)) = .ok (.ptr o.path) :=
      eval_ownPtrExpr V (c := V.ixc k) (extraE := [("n64", .u64 (UInt64.ofNat n))])
        (extraInit := ixRsvInitEnv rk) hgl ho (by rfl) hcntRd
    -- Step 1: `parent = ownPtrExpr`
    have hxPar : execAt q (cl q d) (set (lv "parent") (ownPtrExpr V (V.own k))) (m.toStore loc0) =
        .ok (m.toStore (loc0.set "parent" (.ptr o.path)), .normal) :=
      x_set_var hpar0 hptrEv
    generalize hlp : loc0.set "parent" (.ptr o.path) = locP at hxPar
    have hlpNe : ∀ y, y ≠ "parent" → locP.get? y = loc0.get? y := fun y hy => by rw [← hlp, Env.get?_set_ne _ hy]
    have hlpPar : locP.get? "parent" = some (.ptr o.path) := by rw [← hlp, Env.get?_set_self, hpar0]; rfl
    have hlpN0 : locP.get? "n" = some (.u32 0) := by rw [hlpNe "n" (by decide)]; exact hn0
    have hnCastEv : evalExpr (m.toStore locP) (.cast .u32 (rv "n64")) = .ok (.u32 (UInt32.ofNat n)) := by
      have hv := ev_var (m := m) (by rw [hlpNe "n64" (by decide)]; exact hn64Get)
      change (evalExpr _ (.rd (.var "n64")) >>= evalCast .u32) = _
      rw [hv]; simp [bind, Except.bind, evalCast]
    -- Step 2: `n = (u32)n64`
    have hxN : execAt q (cl q d) (set (lv "n") (.cast .u32 (rv "n64"))) (m.toStore locP) =
        .ok (m.toStore (locP.set "n" (.u32 (UInt32.ofNat n))), .normal) :=
      x_set_var hlpN0 hnCastEv
    generalize hln : locP.set "n" (.u32 (UInt32.ofNat n)) = locN at hxN
    have hlnNe : ∀ y, y ≠ "n" → y ≠ "parent" → locN.get? y = loc0.get? y := fun y h1 h2 => by
      rw [← hln, Env.get?_set_ne _ h1, hlpNe y h2]
    have hlnPar : locN.get? "parent" = some (.ptr o.path) := by rw [← hln, Env.get?_set_ne _ (by decide)]; exact hlpPar
    have hlnN : locN.get? "n" = some (.u32 (UInt32.ofNat n)) := by rw [← hln, Env.get?_set_self, hlpN0]; rfl
    have hbody : (ixReserveMaybeShim V instTy k rk).body =
        Stmt.block ([set (lv "parent") (ownPtrExpr V (V.own k)),
                     set (lv "n") (.cast .u32 (rv "n64"))] ++ ixRsvBodySS (V.ixc k) rk) := rfl
    -- Helper: lift any `Ex` on `ixRsvBodySS` to `callAt q d`
    have hcallOf : ∀ {P : Mem → Value → Prop},
        Ex q (cl q d) (ixRsvBodySS (V.ixc k) rk) (m.toStore locN) (fun σ out => ∃ v, out = .ret (some v) ∧ P σ.toMem v) →
        ∃ m' v, callAt q d m (ixReserveMaybeShimName V k)
            (instV :: ownArgVals V (V.own k) oa ++ [.u64 (UInt64.ofNat n)]) = .ok (m', some v) ∧
          P m' v := fun ⟨σ', o', hx, v, hv, hp⟩ => by
      refine callAt_some hlkS hfr hbody ?_
      simp only [List.cons_append, List.nil_append]
      exact ex_cons hxPar (ex_cons hxN ⟨σ', o', hx, v, by rw [hv]; rfl, hp⟩)
    -- Dispatch by growth kind
    have hcapM : (V.ix k).room m o.path = st.db.cap k o := hAF.room k o hok
    have hblkM : (V.ix k).blk m o.path = st.db.iblk k o := hAF.iblk k o hok
    have hRep0 := hAF.rep k o hok
    have hRefAbs : ∀ (req : AllocReq),
        V.Abs { m with ah := .refuse req :: m.ah } st.db := fun req =>
      ⟨F, abs_nowrite hAF ⟨Nat.le_refl _, fun r _ _ => Tpool.readMem_refuse _ r⟩ (fun x hx => hAF.fresh x hx)⟩
    have hae_setIxCB : ∀ c' b', AryEmpty V (st.db.setIxCB k o (st.db.ix k o) c' b') := fun c' b' => hae
    cases hrsv with
    | thash t hc hv hcnt hrep hrepBack hroom hblk haux hon hwn =>
      have hRepT : t.Rep m o.path ((st.db.ix k o).map rowP) := hrep _ _ _ _ hRep0
      have hsomeT : ∀ y ∈ ["_old", "_nb", "_i", "_j", "_idx", "_it", "_bd", "_ob", "_nbk", "_e", "_nx"],
          (locN.get? y).isSome := by
        intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        · rw [hlnNe _ (by decide) (by decide),
            loc0_get?_rsv V _ (by decide) (by decide) (by decide) (by decide) (by decide)]
          rfl
      have hex := thash_rsvMaybe_exec (p := q) (c := cl q d) hv hRepT hAF.fresh (n := UInt32.ofNat n)
        (by rw [hnU]; exact hn29) hlnPar hlnN hsomeT
      dsimp only at hex
      rw [hnU] at hex
      have holdEq : (match rdP m o.path t.bN with | some (.u32 nb) => nb.toNat | _ => 0) = st.db.cap k o := by
        rw [← hroom m o.path]; exact hcapM
      have hobEq : (match rdP m o.path t.bE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none) = st.db.iblk k o := by
        rw [← hblk m o.path]; exact hblkM
      rw [holdEq, hobEq] at hex
      by_cases hle : n ≤ st.db.cap k o
      · rw [ixReserveMaybe_run_room V k .thash st ho hle]
        obtain ⟨m', v, hcCall, rfl, hm'⟩ := hcallOf (P := fun m' v => v = .bool true ∧ m' = m) (by
          rw [ixRsvBodySS, hc]
          obtain ⟨σ', o', hx, h1, h2⟩ := hex.1 hle
          exact ⟨σ', o', hx, .bool true, h1, rfl, h2⟩)
        subst hm'
        exact ⟨m', hcCall, ⟨F, hAF⟩, hal, hah, hnx, hae⟩
      · have hgt : st.db.cap k o < n := by omega
        have hreqEq : ixGrowthReq (V.ixc k) .thash (st.db.cap k o) n =
            ⟨.ptr (.strct t.c.elem), some (nextPow2Ge4 n)⟩ := by simp [ixGrowthReq, hc]
        cases hgr : st.al.grant st.ah (ixGrowthReq (V.ixc k) .thash (st.db.cap k o) n) with
        | false =>
          rw [ixReserveMaybe_run_grow_refuse V k .thash st ho hgt hgr]
          have hgrm : m.al.grant m.ah ⟨.ptr (.strct t.c.elem), some (nextPow2Ge4 n)⟩ = false := by
            rw [hal, hah, ← hreqEq]; exact hgr
          obtain ⟨m', v, hcCall, rfl, rfl⟩ := hcallOf
            (P := fun m' v => v = .bool false ∧ m' = { m with ah := .refuse ⟨.ptr (.strct t.c.elem), some (nextPow2Ge4 n)⟩ :: m.ah }) (by
              rw [ixRsvBodySS, hc]
              obtain ⟨σ', o', hx, h1, h2⟩ := (hex.2 hgt).1 hgrm
              exact ⟨σ', o', hx, .bool false, h1, rfl, h2⟩)
          exact ⟨_, hcCall, hRefAbs _, hal, by simp [hah, hreqEq], hnx, hae⟩
        | true =>
          rw [ixReserveMaybe_run_grow_grant V k .thash st ho hgt hgr]
          have hgrm : m.al.grant m.ah ⟨.ptr (.strct t.c.elem), some (nextPow2Ge4 n)⟩ = true := by
            rw [hal, hah, ← hreqEq]; exact hgr
          obtain ⟨m', v, hcCall, rfl, hRep', hbN', hbE', hpw', hfr', haux', hal', hah', hnx'⟩ := hcallOf
            (P := fun m' v => v = .bool true ∧ t.Rep m' o.path ((st.db.ix k o).map rowP) ∧
              rdP m' o.path t.bN = some (.u32 (UInt32.ofNat (nextPow2Ge4 n))) ∧
              rdP m' o.path t.bE = some (.ptr ⟨.blk m.next, []⟩) ∧
              PWrites (t.opW m o.path (· ∈ (st.db.ix k o).map rowP)) m m' ∧ m'.Fresh ∧
              (∀ b', rdP m' o.path t.bE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o.path ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
              m'.al = m.al ∧
              m'.ah = ixGrowthAh ⟨.ptr (.strct t.c.elem), some (nextPow2Ge4 n)⟩ (st.db.iblk k o) m.next m.ah ∧
              m'.next = m.next + 1) (by
              rw [ixRsvBodySS, hc]
              obtain ⟨σ', o', hx, h1, h2⟩ := (hex.2 hgt).2 hgrm
              exact ⟨σ', o', hx, .bool true, h1, rfl, h2⟩)
          have hnp30 : nextPow2Ge4 n ≤ 2 ^ 30 := nextPow2Ge4_le_30 (by omega)
          have hroom' : (V.ix k).room m' o.path = ixGrowthCap .thash (st.db.cap k o) n := by
            rw [hroom m' o.path, hbN']
            simp only [ixGrowthCap, UInt32.toNat_ofNat']
            exact Nat.mod_eq_of_lt (by omega)
          have hblk' : (V.ix k).blk m' o.path = some st.next := by
            rw [hblk m' o.path, hbE', hnx]
          have hAF' : V.AbsF m' (st.db.setIxCB k o (st.db.ix k o) (ixGrowthCap .thash (st.db.cap k o) n) (some st.next)) F := by
            refine op_frameB (R := fun r => r ∈ st.db.ix k o) hN hAF hok
              (fun r hr => hAF.live k o r hr) (fun r o' hr hr' => hAF.uniq k o' o r hr' hr) (fun r hr => hr)
              (fun r hr f hf => (V.spec st.db k).repReadable hRep0 _ (Or.inr ⟨rowP r, f,
                ((V.ix k).rows_tv _ _ _).mpr (mem_map_rowP.mpr hr), by rw [(V.ix k).rn_eq]; exact hf, rfl⟩))
              (hpw'.mono (fun w hw => ?_)) hfr' (hrepBack _ _ _ _ hRep') (fun w hw => ?_)
              (fun r hr => hAF.live k o r hr) (fun r hr o' hne hr' => hne (hAF.uniq k o' o r hr' hr))
              (fun r hr hn' => absurd hr hn') hroom' hblk'
            · rcases hw with ⟨f, hf, rfl⟩ | ⟨a, f, ha, hf, rfl⟩ | hbw
              · exact Or.inl ⟨o.path, f, rfl, by rw [hon]; exact hf, rfl⟩
              · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
                exact Or.inr (Or.inl ⟨rowP r, f, ⟨r, hr, rfl⟩, by rw [hwn]; exact hf, rfl⟩)
              · exact Or.inr (Or.inr ((haux m o.path w).mpr hbw))
            · obtain ⟨b', hb', rfl⟩ := (haux m' o.path w).mp hw
              rcases haux' b' hb' with h1 | h2
              · exact Or.inl ((haux m o.path _).mpr h1)
              · exact Or.inr ⟨b', h2, rfl⟩
          exact ⟨m', hcCall, ⟨F, hAF'⟩, hal'.trans hal,
            hah'.trans (by rw [hah, hnx, hreqEq]), hnx'.trans (by rw [hnx]), hae_setIxCB _ _⟩
    | ohash t hc hv hz hcnt hrep hrepBack hroom hblk haux hon hwn =>
      have hRepO : t.Rep m o.path ((st.db.ix k o).map rowP) := hrep _ _ _ _ hRep0
      have hsomeO : ∀ y ∈ ["_old", "_nb", "_i", "_j", "_m", "_h", "_it", "_bd", "_os", "_ns", "_e"],
          (locN.get? y).isSome := by
        intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        · rw [hlnNe _ (by decide) (by decide),
            loc0_get?_rsv V _ (by decide) (by decide) (by decide) (by decide) (by decide)]
          rfl
      have hex := ohash_rsvMaybe_exec (p := q) (c := cl q d) hv (slotZero_extOf hE hz) hRepO hAF.fresh
        (n := UInt32.ofNat n) (by rw [hnU]; exact hn29) hlnPar hlnN hsomeO
      dsimp only at hex
      rw [hnU] at hex
      have holdEq : (match rdP m o.path t.sN with | some (.u32 S) => S.toNat / 2 | _ => 0) = st.db.cap k o := by
        rw [← hroom m o.path]; exact hcapM
      have hobEq : (match rdP m o.path t.sE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none) = st.db.iblk k o := by
        rw [← hblk m o.path]; exact hblkM
      rw [holdEq, hobEq] at hex
      by_cases hle : n ≤ st.db.cap k o
      · rw [ixReserveMaybe_run_room V k .ohash st ho hle]
        obtain ⟨m', v, hcCall, rfl, hm'⟩ := hcallOf (P := fun m' v => v = .bool true ∧ m' = m) (by
          rw [ixRsvBodySS, hc]
          obtain ⟨σ', o', hx, h1, h2⟩ := hex.1 hle
          exact ⟨σ', o', hx, .bool true, h1, rfl, h2⟩)
        subst hm'
        exact ⟨m', hcCall, ⟨F, hAF⟩, hal, hah, hnx, hae⟩
      · have hgt : st.db.cap k o < n := by omega
        have hreqEq : ixGrowthReq (V.ixc k) .ohash (st.db.cap k o) n =
            ⟨.strct (Ohash.slotS t.c), some (nextPow2Ge4 (2 * n))⟩ := by simp [ixGrowthReq, hc]
        cases hgr : st.al.grant st.ah (ixGrowthReq (V.ixc k) .ohash (st.db.cap k o) n) with
        | false =>
          rw [ixReserveMaybe_run_grow_refuse V k .ohash st ho hgt hgr]
          have hgrm : m.al.grant m.ah ⟨.strct (Ohash.slotS t.c), some (nextPow2Ge4 (2 * n))⟩ = false := by
            rw [hal, hah, ← hreqEq]; exact hgr
          obtain ⟨m', v, hcCall, rfl, rfl⟩ := hcallOf
            (P := fun m' v => v = .bool false ∧
              m' = { m with ah := .refuse ⟨.strct (Ohash.slotS t.c), some (nextPow2Ge4 (2 * n))⟩ :: m.ah }) (by
              rw [ixRsvBodySS, hc]
              obtain ⟨σ', o', hx, h1, h2⟩ := (hex.2 hgt).1 hgrm
              exact ⟨σ', o', hx, .bool false, h1, rfl, h2⟩)
          exact ⟨_, hcCall, hRefAbs _, hal, by simp [hah, hreqEq], hnx, hae⟩
        | true =>
          rw [ixReserveMaybe_run_grow_grant V k .ohash st ho hgt hgr]
          have hgrm : m.al.grant m.ah ⟨.strct (Ohash.slotS t.c), some (nextPow2Ge4 (2 * n))⟩ = true := by
            rw [hal, hah, ← hreqEq]; exact hgr
          obtain ⟨m', v, hcCall, rfl, hRep', hsN', hsE', hpw', hfr', haux', hal', hah', hnx'⟩ := hcallOf
            (P := fun m' v => v = .bool true ∧ t.Rep m' o.path ((st.db.ix k o).map rowP) ∧
              rdP m' o.path t.sN = some (.u32 (UInt32.ofNat (nextPow2Ge4 (2 * n)))) ∧
              rdP m' o.path t.sE = some (.ptr ⟨.blk m.next, []⟩) ∧
              PWrites (t.opW m o.path (· ∈ (st.db.ix k o).map rowP)) m m' ∧ m'.Fresh ∧
              (∀ b', rdP m' o.path t.sE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o.path ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
              m'.al = m.al ∧
              m'.ah = ixGrowthAh ⟨.strct (Ohash.slotS t.c), some (nextPow2Ge4 (2 * n))⟩ (st.db.iblk k o) m.next m.ah ∧
              m'.next = m.next + 1) (by
              rw [ixRsvBodySS, hc]
              obtain ⟨σ', o', hx, h1, h2⟩ := (hex.2 hgt).2 hgrm
              exact ⟨σ', o', hx, .bool true, h1, rfl, h2⟩)
          have hnp30 : nextPow2Ge4 (2 * n) ≤ 2 ^ 30 := nextPow2Ge4_le_30 (by omega)
          have hroom' : (V.ix k).room m' o.path = ixGrowthCap .ohash (st.db.cap k o) n := by
            rw [hroom m' o.path, hsN']
            simp only [ixGrowthCap, UInt32.toNat_ofNat']
            rw [Nat.mod_eq_of_lt (by omega)]
          have hblk' : (V.ix k).blk m' o.path = some st.next := by
            rw [hblk m' o.path, hsE', hnx]
          have hAF' : V.AbsF m' (st.db.setIxCB k o (st.db.ix k o) (ixGrowthCap .ohash (st.db.cap k o) n) (some st.next)) F := by
            refine op_frameB (R := fun r => r ∈ st.db.ix k o) hN hAF hok
              (fun r hr => hAF.live k o r hr) (fun r o' hr hr' => hAF.uniq k o' o r hr' hr) (fun r hr => hr)
              (fun r hr f hf => (V.spec st.db k).repReadable hRep0 _ (Or.inr ⟨rowP r, f,
                ((V.ix k).rows_tv _ _ _).mpr (mem_map_rowP.mpr hr), by rw [(V.ix k).rn_eq]; exact hf, rfl⟩))
              (hpw'.mono (fun w hw => ?_)) hfr' (hrepBack _ _ _ _ hRep') (fun w hw => ?_)
              (fun r hr => hAF.live k o r hr) (fun r hr o' hne hr' => hne (hAF.uniq k o' o r hr' hr))
              (fun r hr hn' => absurd hr hn') hroom' hblk'
            · rcases hw with ⟨f, hf, rfl⟩ | ⟨a, f, ha, hf, rfl⟩ | hbw
              · exact Or.inl ⟨o.path, f, rfl, by rw [hon]; exact hf, rfl⟩
              · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
                exact Or.inr (Or.inl ⟨rowP r, f, ⟨r, hr, rfl⟩, by rw [hwn]; exact hf, rfl⟩)
              · exact Or.inr (Or.inr ((haux m o.path w).mpr hbw))
            · obtain ⟨b', hb', rfl⟩ := (haux m' o.path w).mp hw
              rcases haux' b' hb' with h1 | h2
              · exact Or.inl ((haux m o.path _).mpr h1)
              · exact Or.inr ⟨b', h2, rfl⟩
          exact ⟨m', hcCall, ⟨F, hAF'⟩, hal'.trans hal,
            hah'.trans (by rw [hah, hnx, hreqEq]), hnx'.trans (by rw [hnx]), hae_setIxCB _ _⟩
    | bheap t hc hv hcnt hrep hrepBack hroom hblk haux hon hwn =>
      have hRepB : t.Rep m o.path ((st.db.ix k o).map rowP) := hrep _ _ _ _ hRep0
      have hsomeB : ∀ y ∈ ["_old", "_nm", "_i", "_cnt", "_ob", "_nb"], (locN.get? y).isSome := by
        intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
        · rw [hlnNe _ (by decide) (by decide),
            loc0_get?_rsv V _ (by decide) (by decide) (by decide) (by decide) (by decide)]
          rfl
      have hex := bheap_rsvMaybe_exec (p := q) (c := cl q d) hv hRepB hAF.fresh (n := UInt32.ofNat n)
        (by rw [hnU]; exact hn29) hlnPar hlnN hsomeB
      dsimp only at hex
      rw [hnU] at hex
      have holdEq : (match rdP m o.path t.mX with | some (.u32 mx) => mx.toNat | _ => 0) = st.db.cap k o := by
        rw [← hroom m o.path]; exact hcapM
      have hobEq : (match rdP m o.path t.eE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none) = st.db.iblk k o := by
        rw [← hblk m o.path]; exact hblkM
      rw [holdEq, hobEq] at hex
      by_cases hle : n ≤ st.db.cap k o
      · rw [ixReserveMaybe_run_room V k .bheap st ho hle]
        obtain ⟨m', v, hcCall, rfl, hm'⟩ := hcallOf (P := fun m' v => v = .bool true ∧ m' = m) (by
          rw [ixRsvBodySS, hc]
          obtain ⟨σ', o', hx, h1, h2⟩ := hex.1 hle
          exact ⟨σ', o', hx, .bool true, h1, rfl, h2⟩)
        subst hm'
        exact ⟨m', hcCall, ⟨F, hAF⟩, hal, hah, hnx, hae⟩
      · have hgt : st.db.cap k o < n := by omega
        have hreqEq : ixGrowthReq (V.ixc k) .bheap (st.db.cap k o) n =
            ⟨.ptr (.strct t.c.elem), some (max (max (2 * st.db.cap k o) n) 4)⟩ := by simp [ixGrowthReq, hc]
        cases hgr : st.al.grant st.ah (ixGrowthReq (V.ixc k) .bheap (st.db.cap k o) n) with
        | false =>
          rw [ixReserveMaybe_run_grow_refuse V k .bheap st ho hgt hgr]
          have hgrm : m.al.grant m.ah ⟨.ptr (.strct t.c.elem), some (max (max (2 * st.db.cap k o) n) 4)⟩ = false := by
            rw [hal, hah, ← hreqEq]; exact hgr
          obtain ⟨m', v, hcCall, rfl, rfl⟩ := hcallOf
            (P := fun m' v => v = .bool false ∧
              m' = { m with ah := .refuse ⟨.ptr (.strct t.c.elem), some (max (max (2 * st.db.cap k o) n) 4)⟩ :: m.ah }) (by
              rw [ixRsvBodySS, hc]
              obtain ⟨σ', o', hx, h1, h2⟩ := (hex.2 hgt).1 hgrm
              exact ⟨σ', o', hx, .bool false, h1, rfl, h2⟩)
          exact ⟨_, hcCall, hRefAbs _, hal, by simp [hah, hreqEq], hnx, hae⟩
        | true =>
          rw [ixReserveMaybe_run_grow_grant V k .bheap st ho hgt hgr]
          have hgrm : m.al.grant m.ah ⟨.ptr (.strct t.c.elem), some (max (max (2 * st.db.cap k o) n) 4)⟩ = true := by
            rw [hal, hah, ← hreqEq]; exact hgr
          obtain ⟨m', v, hcCall, rfl, hRep', hmX', heE', hpw', hfr', haux', hal', hah', hnx'⟩ := hcallOf
            (P := fun m' v => v = .bool true ∧ t.Rep m' o.path ((st.db.ix k o).map rowP) ∧
              rdP m' o.path t.mX = some (.u32 (UInt32.ofNat (max (max (2 * st.db.cap k o) n) 4))) ∧
              rdP m' o.path t.eE = some (.ptr ⟨.blk m.next, []⟩) ∧
              PWrites (t.opW m o.path (· ∈ (st.db.ix k o).map rowP)) m m' ∧ m'.Fresh ∧
              (∀ b', rdP m' o.path t.eE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o.path ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
              m'.al = m.al ∧
              m'.ah = ixGrowthAh ⟨.ptr (.strct t.c.elem), some (max (max (2 * st.db.cap k o) n) 4)⟩
                (st.db.iblk k o) m.next m.ah ∧
              m'.next = m.next + 1) (by
              rw [ixRsvBodySS, hc]
              obtain ⟨σ', o', hx, h1, h2⟩ := (hex.2 hgt).2 hgrm
              exact ⟨σ', o', hx, .bool true, h1, rfl, h2⟩)
          have hnm30 : max (max (2 * st.db.cap k o) n) 4 ≤ 2 ^ 30 := by omega
          have hroom' : (V.ix k).room m' o.path = ixGrowthCap .bheap (st.db.cap k o) n := by
            rw [hroom m' o.path, hmX']
            simp only [ixGrowthCap, UInt32.toNat_ofNat']
            exact Nat.mod_eq_of_lt (by omega)
          have hblk' : (V.ix k).blk m' o.path = some st.next := by
            rw [hblk m' o.path, heE', hnx]
          have hAF' : V.AbsF m' (st.db.setIxCB k o (st.db.ix k o) (ixGrowthCap .bheap (st.db.cap k o) n) (some st.next)) F := by
            refine op_frameB (R := fun r => r ∈ st.db.ix k o) hN hAF hok
              (fun r hr => hAF.live k o r hr) (fun r o' hr hr' => hAF.uniq k o' o r hr' hr) (fun r hr => hr)
              (fun r hr f hf => (V.spec st.db k).repReadable hRep0 _ (Or.inr ⟨rowP r, f,
                ((V.ix k).rows_tv _ _ _).mpr (mem_map_rowP.mpr hr), by rw [(V.ix k).rn_eq]; exact hf, rfl⟩))
              (hpw'.mono (fun w hw => ?_)) hfr' (hrepBack _ _ _ _ hRep') (fun w hw => ?_)
              (fun r hr => hAF.live k o r hr) (fun r hr o' hne hr' => hne (hAF.uniq k o' o r hr' hr))
              (fun r hr hn' => absurd hr hn') hroom' hblk'
            · rcases hw with ⟨f, hf, rfl⟩ | ⟨a, f, ha, hf, rfl⟩ | hbw
              · exact Or.inl ⟨o.path, f, rfl, by rw [hon]; exact hf, rfl⟩
              · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
                exact Or.inr (Or.inl ⟨rowP r, f, ⟨r, hr, rfl⟩, by rw [hwn]; exact hf, rfl⟩)
              · exact Or.inr (Or.inr ((haux m o.path w).mpr hbw))
            · obtain ⟨b', hb', rfl⟩ := (haux m' o.path w).mp hw
              rcases haux' b' hb' with h1 | h2
              · exact Or.inl ((haux m o.path _).mpr h1)
              · exact Or.inr ⟨b', h2, rfl⟩
          exact ⟨m', hcCall, ⟨F, hAF'⟩, hal'.trans hal,
            hah'.trans (by rw [hah, hnx, hreqEq]), hnx'.trans (by rw [hnx]), hae_setIxCB _ _⟩

end ShimCall

end Amcc.View.GStore
