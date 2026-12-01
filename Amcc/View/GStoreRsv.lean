import Amcc.View.GStoreIx
import Amcc.View.IxMaybe

/-!
# Generic Store — Non-Trapping Index Reserve (`Amcc.View.GStoreRsv`)

Implements `ixReserveMaybe (k : Fin V.ni)` for all growing index kinds
(`Ohash`, chained unique `Thash`, chained non-unique `ThashNu`, and `Bheap`,
analogous to `aryReserveMaybe` for `Tary`), delegating directly to the
generated `<Field>_AbsReserveMaybe` function in `p`:

- Pure growth arithmetic (`nextPow2Ge4`, `ixGrowthCap`, `ixGrowthReq`, `ixGrowthAh`)
  matching `Thash`, `Ohash`, and `Bheap` doubling rules exactly;
- Two-statement VLang-ABI C-subset shim (`gs_<Ix>_AbsReserveMaybe`) calling the
  generated `<Field>_AbsReserveMaybe` function, with `shimC17Ok = true`;
- Computable `Bool` precondition `ixReserveMaybe_pre`, deterministic transition
  `ixReserveMaybe_run` on `GState V`, `GWf` preservation, allocator-free
  `ixReserveMaybe_spec` + `ixReserveMaybe_spec_holds`, `SameOutside` footprint
  `{.ix k o, .alloc}`, and exact run-level progress laws;
- `HasIxReserve V k rk` capability bundle and `ExtOf`-lifted trap-free `callAt`
  soundness theorem `ixReserveMaybe_shim_callAt` reusing `absReserveMaybe_exact`
  from `ThashGrow`, `OhashReserve`, and `BheapGrow`.
-/

set_option maxHeartbeats 1600000

namespace Amcc.View.GStore

open CSubset Amcc.Logic Amcc.Gen Amcc.Exec Amcc.View Amcc.View.ExactAlloc Amcc.Containers
open Amcc.Gen.Tpool (rowP encR)
open Amcc.Gen.ThashC (nextPow2Ge4 nextPow2Ge4_ge nextPow2Ge4_le_30 rsvGrowthAh)
open Codegen.CRep Codegen.CCompileProof

/-! ## 1. Growth discipline and pure arithmetic (`IxRsvKind`, `ixGrowthCap`) -/

/-- Growth discipline for an index that supports `ixReserveMaybe`. -/
inductive IxRsvKind where
  /-- Chained `Thash` / `ThashNu` (capacity = `buckets_n = nextPow2Ge4 n`). -/
  | thash
  /-- Open-addressing `Ohash` (capacity = `slots_n / 2`, `slots_n = nextPow2Ge4 (2 * n)`). -/
  | ohash
  /-- Binary heap `Bheap` (capacity = `max = max (max (2 * old) n) 4`). -/
  | bheap
  deriving DecidableEq, Repr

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
abbrev ixGrowthAh (req : AllocReq) (B : Option Nat) (next : Nat) (ah : List AllocEv) : List AllocEv :=
  rsvGrowthAh req B next ah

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

/-! ## 2. Two-statement VLang-ABI shim calling `<Field>_AbsReserveMaybe` -/

section Shims

variable {p : Program} (V : VSch p)

/-- Shim function name for `ixReserveMaybe k`. -/
def ixReserveMaybeShimName (k : Fin V.ni) : Ident :=
  s!"gs_{(V.ixc k).fn "AbsReserveMaybe"}"

/-- Thin VLang-ABI shim for `ixReserveMaybe k`, calling the generated
`<Field>_AbsReserveMaybe(owner..., (uint32_t)n64)`. -/
def ixReserveMaybeShim (instTy : Ty) (k : Fin V.ni) : FunDef :=
  let c := V.ixc k
  let w := V.own k
  { name   := ixReserveMaybeShimName V k
    params := ("_inst", .ptr instTy) :: ownParams V w ++ [("n64", .scalar .u64)]
    ret    := some (.scalar .bool)
    locals := ownLocals V w ++ [boolL "_ok"]
    body   := Stmt.block
      [ .call (some "_ok") (c.fn "AbsReserveMaybe") (ownCallExprs V w ++ [.cast .u32 (rv "n64")])
      , .ret (some (rv "_ok")) ] }

theorem ixReserveMaybeShim_c17Ok (instTy : Ty) (k : Fin V.ni) :
    shimC17Ok (ixReserveMaybeShim V instTy k) = true := by
  simp only [shimC17Ok, ixReserveMaybeShim, funHasSpan, List.any_cons, List.any_append,
    ownParams_noSpan, ownLocals_noSpan, List.all_append, ownLocals_idxOk,
    boolL, Stmt.block, stmtLoopOk, stmtIdxOk, ownCallExprs_idxOk, exprIdxOk, lvalIdxOk]
  rfl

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

/-! ## 4. Capability bundle `HasIxReserve` and unified `ixReserveMaybe_shim_callAt` -/

section ShimCall

variable {p : Program} (V : VSch p)

/-- Capability bundle certifying that index `k : Fin V.ni` supports `ixReserveMaybe`
under growth discipline `rk : IxRsvKind`, delegating to the generated
`<Field>_AbsReserveMaybe` function in `p`. -/
inductive HasIxReserve (k : Fin V.ni) : IxRsvKind → Prop where
  | thash (t : ThashC.G) (hc : V.ixc k = t.c) (hv : t.Valid)
      (hlkAM : lookupFun p (t.c.fn "AbsReserveMaybe") = .ok (Thash.absReserveMaybeDef t.c))
      (hlkRel : lookupFun p (t.c.fn "Release") = .ok (Thash.releaseDef t.c))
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
      (hlkAM : lookupFun p (t.c.fn "AbsReserveMaybe") = .ok (Ohash.absReserveMaybeDef t.c))
      (hlkRel : lookupFun p (t.c.fn "Release") = .ok (Ohash.releaseDef t.c))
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
      (hlkAM : lookupFun p (t.c.fn "AbsReserveMaybe") = .ok (Bheap.absReserveMaybeDef t.c))
      (hlkRel : lookupFun p (t.c.fn "Release") = .ok (Bheap.releaseDef t.c))
      (hcnt : (V.ix k).cntF = some t.nN)
      (hrep : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → t.Rep m o v)
      (hrepBack : ∀ key m o v, t.Rep m o v → ((V.ix k).S key).Rep m o ((V.ix k).tv key v))
      (hroom : ∀ m o, (V.ix k).room m o = match rdP m o t.mX with | some (.u32 mx) => mx.toNat | _ => 0)
      (hblk : ∀ m o, (V.ix k).blk m o = match rdP m o t.eE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none)
      (haux : ∀ m o w, (V.ix k).aux m o w ↔ t.blkW m o w)
      (hon : (V.ix k).on = t.parFields)
      (hwn : (V.ix k).wn = t.wFields)
      : HasIxReserve k .bheap

/-- **`Iface`-shaped trap-free `callAt` soundness for `ixReserveMaybe`**:
holds for `Thash`, `ThashNu`, `Ohash`, and `Bheap` at depth `d + 1`, calling
the generated `<Field>_AbsReserveMaybe` lifted along `ExtOf p q`. -/
theorem ixReserveMaybe_shim_callAt {q : Program} {instTy : Ty}
    {k : Fin V.ni} {rk : IxRsvKind} (hrsv : HasIxReserve V k rk)
    {m : Mem} {st : GState V} {oa : OwnArg} {n : Nat} {instV : Value}
    (hE : ExtOf p q) (hN : V.NamesOk) (hA : GAbs V m st)
    (hgl : ownGlobOk V (V.ixc k) (V.own k) = true)
    (hlkS : lookupFun q (ixReserveMaybeShimName V k) = .ok (ixReserveMaybeShim V instTy k))
    (hpre : ixReserveMaybe_pre V k st.db oa n = true) (d : Nat) :
    ∃ m', callAt q (d + 1) m (ixReserveMaybeShimName V k)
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
    have hownAt : OwnerAt (V.ixc k) o.path := ownGlobOk_ownerAt V hgl ho
    have hcapM : (V.ix k).room m o.path = st.db.cap k o := hAF.room k o hok
    have hblkM : (V.ix k).blk m o.path = st.db.iblk k o := hAF.iblk k o hok
    have hRep0 := hAF.rep k o hok
    have hRefAbs : ∀ (req : AllocReq),
        V.Abs { m with ah := .refuse req :: m.ah } st.db := fun req =>
      ⟨F, abs_nowrite hAF ⟨Nat.le_refl _, fun r _ _ => Tpool.readMem_refuse _ r⟩ (fun x hx => hAF.fresh x hx)⟩
    have hae_setIxCB : ∀ c' b', AryEmpty V (st.db.setIxCB k o (st.db.ix k o) c' b') := fun c' b' => hae
    have hcntRd : ∃ g, (rdP m o.path g).isSome = true := by
      cases hrsv with
      | thash _ _ _ _ _ hcnt _ _ _ _ _ _ _ => exact ix_inl_readable V ⟨F, hAF⟩ hcnt hok
      | ohash _ _ _ _ _ _ hcnt _ _ _ _ _ _ _ => exact ix_inl_readable V ⟨F, hAF⟩ hcnt hok
      | bheap _ _ _ _ _ hcnt _ _ _ _ _ _ _ => exact ix_inl_readable V ⟨F, hAF⟩ hcnt hok
    -- Step 1: exact call to the generated `<Field>_AbsReserveMaybe` in `p`
    have hinner : ∃ m', callAt p d m ((V.ixc k).fn "AbsReserveMaybe")
        (argsV (V.ixc k) o.path ++ [.u32 (UInt32.ofNat n)]) =
        .ok (m', some (.bool (ixReserveMaybe_run V k rk st oa n).2)) ∧
        GAbs V m' (ixReserveMaybe_run V k rk st oa n).1 := by
      cases hrsv with
      | thash t hc hv hlkAM _ hcnt hrep hrepBack hroom hblk haux hon hwn =>
        have hRepT : t.Rep m o.path ((st.db.ix k o).map rowP) := hrep _ _ _ _ hRep0
        have hex := t.absReserveMaybe_exact hv hlkAM (hc ▸ hownAt) hRepT hAF.fresh (UInt32.ofNat n)
          (by rw [hnU]; omega) d
        dsimp only at hex
        rw [hnU] at hex
        have holdEq : (match rdP m o.path t.bN with | some (.u32 nb) => nb.toNat | _ => 0) = st.db.cap k o := by
          rw [← hroom m o.path]; exact hcapM
        have hobEq : (match rdP m o.path t.bE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none) = st.db.iblk k o := by
          rw [← hblk m o.path]; exact hblkM
        obtain ⟨nb0, _, hbN0, _, hcase0, -⟩ := id hRepT
        have hrew : (match rdP m o.path t.bN with | some (.u32 nb) => nb.toNat | _ => 0) = st.db.cap k o := holdEq
        simp only [hbN0] at holdEq hex
        rw [holdEq] at hex
        have hex' :
            (n ≤ st.db.cap k o →
              callAt p d m (t.c.fn "AbsReserveMaybe") (argsV t.c o.path ++ [.u32 (UInt32.ofNat n)]) =
                .ok (m, some (.bool true))) ∧
            (st.db.cap k o < n →
              (m.al.grant m.ah ⟨.ptr (.strct t.c.elem), some (nextPow2Ge4 n)⟩ = false →
                callAt p d m (t.c.fn "AbsReserveMaybe") (argsV t.c o.path ++ [.u32 (UInt32.ofNat n)]) =
                  .ok ({ m with ah := .refuse ⟨.ptr (.strct t.c.elem), some (nextPow2Ge4 n)⟩ :: m.ah }, some (.bool false))) ∧
              (m.al.grant m.ah ⟨.ptr (.strct t.c.elem), some (nextPow2Ge4 n)⟩ = true →
                ∃ m', callAt p d m (t.c.fn "AbsReserveMaybe") (argsV t.c o.path ++ [.u32 (UInt32.ofNat n)]) =
                    .ok (m', some (.bool true)) ∧
                  t.Rep m' o.path ((st.db.ix k o).map rowP) ∧
                  rdP m' o.path t.bN = some (.u32 (UInt32.ofNat (nextPow2Ge4 n))) ∧
                  rdP m' o.path t.bE = some (.ptr ⟨.blk m.next, []⟩) ∧
                  PWrites (t.opW m o.path (· ∈ (st.db.ix k o).map rowP)) m m' ∧
                  m'.Fresh ∧
                  (∀ b', rdP m' o.path t.bE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o.path ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
                  m'.al = m.al ∧
                  m'.ah = rsvGrowthAh ⟨.ptr (.strct t.c.elem), some (nextPow2Ge4 n)⟩ (st.db.iblk k o) m.next m.ah ∧
                  m'.next = m.next + 1)) := by
          rcases hcase0 with ⟨_, hbE0, -⟩ | ⟨_, b0, hbE0, -⟩ <;> (simp only [hbE0] at hobEq hex; rwa [hobEq] at hex)
        clear hex hrew
        by_cases hle : n ≤ st.db.cap k o
        · rw [ixReserveMaybe_run_room V k .thash st ho hle]
          exact ⟨m, by rw [hc]; exact hex'.1 hle, ⟨F, hAF⟩, hal, hah, hnx, hae⟩
        · have hgt : st.db.cap k o < n := by omega
          have hreqEq : ixGrowthReq (V.ixc k) .thash (st.db.cap k o) n =
              ⟨.ptr (.strct t.c.elem), some (nextPow2Ge4 n)⟩ := by simp [ixGrowthReq, hc]
          cases hgr : st.al.grant st.ah (ixGrowthReq (V.ixc k) .thash (st.db.cap k o) n) with
          | false =>
            rw [ixReserveMaybe_run_grow_refuse V k .thash st ho hgt hgr]
            have hgrm : m.al.grant m.ah ⟨.ptr (.strct t.c.elem), some (nextPow2Ge4 n)⟩ = false := by
              rw [hal, hah, ← hreqEq]; exact hgr
            exact ⟨_, by rw [hc]; exact (hex'.2 hgt).1 hgrm, hRefAbs _, hal, by simp [hah, hreqEq], hnx, hae⟩
          | true =>
            rw [ixReserveMaybe_run_grow_grant V k .thash st ho hgt hgr]
            have hgrm : m.al.grant m.ah ⟨.ptr (.strct t.c.elem), some (nextPow2Ge4 n)⟩ = true := by
              rw [hal, hah, ← hreqEq]; exact hgr
            obtain ⟨m', hcCall, hRep', hbN', hbE', hpw', hfr', haux', hal', hah', hnx'⟩ := (hex'.2 hgt).2 hgrm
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
            exact ⟨m', by rw [hc]; exact hcCall, ⟨F, hAF'⟩, hal'.trans hal,
              hah'.trans (by rw [hah, hnx, hreqEq]), hnx'.trans (by rw [hnx]), hae_setIxCB _ _⟩
      | ohash t hc hv hz hlkAM _ hcnt hrep hrepBack hroom hblk haux hon hwn =>
        have hRepO : t.Rep m o.path ((st.db.ix k o).map rowP) := hrep _ _ _ _ hRep0
        have hex := t.absReserveMaybe_exact hv hlkAM hz (hc ▸ hownAt) hRepO hAF.fresh (UInt32.ofNat n)
          (by rw [hnU]; exact hn29) d
        dsimp only at hex
        rw [hnU] at hex
        have holdEq : (match rdP m o.path t.sN with | some (.u32 S) => S.toNat / 2 | _ => 0) = st.db.cap k o := by
          rw [← hroom m o.path]; exact hcapM
        have hobEq : (match rdP m o.path t.sE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none) = st.db.iblk k o := by
          rw [← hblk m o.path]; exact hblkM
        obtain ⟨S0, _, hsN0, _, hcase0, -⟩ := id hRepO
        simp only [hsN0] at holdEq hex
        rw [holdEq] at hex
        have hex' :
            (n ≤ st.db.cap k o →
              callAt p d m (t.c.fn "AbsReserveMaybe") (argsV t.c o.path ++ [.u32 (UInt32.ofNat n)]) =
                .ok (m, some (.bool true))) ∧
            (st.db.cap k o < n →
              (m.al.grant m.ah ⟨.strct (Ohash.slotS t.c), some (nextPow2Ge4 (2 * n))⟩ = false →
                callAt p d m (t.c.fn "AbsReserveMaybe") (argsV t.c o.path ++ [.u32 (UInt32.ofNat n)]) =
                  .ok ({ m with ah := .refuse ⟨.strct (Ohash.slotS t.c), some (nextPow2Ge4 (2 * n))⟩ :: m.ah }, some (.bool false))) ∧
              (m.al.grant m.ah ⟨.strct (Ohash.slotS t.c), some (nextPow2Ge4 (2 * n))⟩ = true →
                ∃ m', callAt p d m (t.c.fn "AbsReserveMaybe") (argsV t.c o.path ++ [.u32 (UInt32.ofNat n)]) =
                    .ok (m', some (.bool true)) ∧
                  t.Rep m' o.path ((st.db.ix k o).map rowP) ∧
                  rdP m' o.path t.sN = some (.u32 (UInt32.ofNat (nextPow2Ge4 (2 * n)))) ∧
                  rdP m' o.path t.sE = some (.ptr ⟨.blk m.next, []⟩) ∧
                  PWrites (t.opW m o.path (· ∈ (st.db.ix k o).map rowP)) m m' ∧
                  m'.Fresh ∧
                  (∀ b', rdP m' o.path t.sE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o.path ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
                  m'.al = m.al ∧
                  m'.ah = rsvGrowthAh ⟨.strct (Ohash.slotS t.c), some (nextPow2Ge4 (2 * n))⟩ (st.db.iblk k o) m.next m.ah ∧
                  m'.next = m.next + 1)) := by
          rcases hcase0 with ⟨_, hsE0, -⟩ | ⟨_, b0, hsE0, -⟩ <;> (simp only [hsE0] at hobEq hex; rwa [hobEq] at hex)
        clear hex
        by_cases hle : n ≤ st.db.cap k o
        · rw [ixReserveMaybe_run_room V k .ohash st ho hle]
          exact ⟨m, by rw [hc]; exact hex'.1 hle, ⟨F, hAF⟩, hal, hah, hnx, hae⟩
        · have hgt : st.db.cap k o < n := by omega
          have hreqEq : ixGrowthReq (V.ixc k) .ohash (st.db.cap k o) n =
              ⟨.strct (Ohash.slotS t.c), some (nextPow2Ge4 (2 * n))⟩ := by simp [ixGrowthReq, hc]
          cases hgr : st.al.grant st.ah (ixGrowthReq (V.ixc k) .ohash (st.db.cap k o) n) with
          | false =>
            rw [ixReserveMaybe_run_grow_refuse V k .ohash st ho hgt hgr]
            have hgrm : m.al.grant m.ah ⟨.strct (Ohash.slotS t.c), some (nextPow2Ge4 (2 * n))⟩ = false := by
              rw [hal, hah, ← hreqEq]; exact hgr
            exact ⟨_, by rw [hc]; exact (hex'.2 hgt).1 hgrm, hRefAbs _, hal, by simp [hah, hreqEq], hnx, hae⟩
          | true =>
            rw [ixReserveMaybe_run_grow_grant V k .ohash st ho hgt hgr]
            have hgrm : m.al.grant m.ah ⟨.strct (Ohash.slotS t.c), some (nextPow2Ge4 (2 * n))⟩ = true := by
              rw [hal, hah, ← hreqEq]; exact hgr
            obtain ⟨m', hcCall, hRep', hsN', hsE', hpw', hfr', haux', hal', hah', hnx'⟩ := (hex'.2 hgt).2 hgrm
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
            exact ⟨m', by rw [hc]; exact hcCall, ⟨F, hAF'⟩, hal'.trans hal,
              hah'.trans (by rw [hah, hnx, hreqEq]), hnx'.trans (by rw [hnx]), hae_setIxCB _ _⟩
      | bheap t hc hv hlkAM _ hcnt hrep hrepBack hroom hblk haux hon hwn =>
        have hRepB : t.Rep m o.path ((st.db.ix k o).map rowP) := hrep _ _ _ _ hRep0
        have hex := t.absReserveMaybe_exact hv hlkAM (hc ▸ hownAt) hRepB hAF.fresh (UInt32.ofNat n)
          (by rw [hnU]; exact hn29) d
        dsimp only at hex
        rw [hnU] at hex
        have holdEq : (match rdP m o.path t.mX with | some (.u32 mx) => mx.toNat | _ => 0) = st.db.cap k o := by
          rw [← hroom m o.path]; exact hcapM
        have hobEq : (match rdP m o.path t.eE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none) = st.db.iblk k o := by
          rw [← hblk m o.path]; exact hblkM
        obtain ⟨_, mx0, _, hmX0, hcase0, -⟩ := id hRepB
        simp only [hmX0] at holdEq hex
        rw [holdEq] at hex
        have hex' :
            (n ≤ st.db.cap k o →
              callAt p d m (t.c.fn "AbsReserveMaybe") (argsV t.c o.path ++ [.u32 (UInt32.ofNat n)]) =
                .ok (m, some (.bool true))) ∧
            (st.db.cap k o < n →
              (m.al.grant m.ah ⟨.ptr (.strct t.c.elem), some (max (max (2 * st.db.cap k o) n) 4)⟩ = false →
                callAt p d m (t.c.fn "AbsReserveMaybe") (argsV t.c o.path ++ [.u32 (UInt32.ofNat n)]) =
                  .ok ({ m with ah := .refuse ⟨.ptr (.strct t.c.elem), some (max (max (2 * st.db.cap k o) n) 4)⟩ :: m.ah },
                    some (.bool false))) ∧
              (m.al.grant m.ah ⟨.ptr (.strct t.c.elem), some (max (max (2 * st.db.cap k o) n) 4)⟩ = true →
                ∃ m', callAt p d m (t.c.fn "AbsReserveMaybe") (argsV t.c o.path ++ [.u32 (UInt32.ofNat n)]) =
                    .ok (m', some (.bool true)) ∧
                  t.Rep m' o.path ((st.db.ix k o).map rowP) ∧
                  rdP m' o.path t.mX = some (.u32 (UInt32.ofNat (max (max (2 * st.db.cap k o) n) 4))) ∧
                  rdP m' o.path t.eE = some (.ptr ⟨.blk m.next, []⟩) ∧
                  PWrites (t.opW m o.path (· ∈ (st.db.ix k o).map rowP)) m m' ∧
                  m'.Fresh ∧
                  (∀ b', rdP m' o.path t.eE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o.path ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
                  m'.al = m.al ∧
                  m'.ah = rsvGrowthAh ⟨.ptr (.strct t.c.elem), some (max (max (2 * st.db.cap k o) n) 4)⟩
                    (st.db.iblk k o) m.next m.ah ∧
                  m'.next = m.next + 1)) := by
          rcases hcase0 with ⟨_, heE0⟩ | ⟨_, b0, heE0, -⟩ <;> (simp only [heE0] at hobEq hex; rwa [hobEq] at hex)
        clear hex
        by_cases hle : n ≤ st.db.cap k o
        · rw [ixReserveMaybe_run_room V k .bheap st ho hle]
          exact ⟨m, by rw [hc]; exact hex'.1 hle, ⟨F, hAF⟩, hal, hah, hnx, hae⟩
        · have hgt : st.db.cap k o < n := by omega
          have hreqEq : ixGrowthReq (V.ixc k) .bheap (st.db.cap k o) n =
              ⟨.ptr (.strct t.c.elem), some (max (max (2 * st.db.cap k o) n) 4)⟩ := by simp [ixGrowthReq, hc]
          cases hgr : st.al.grant st.ah (ixGrowthReq (V.ixc k) .bheap (st.db.cap k o) n) with
          | false =>
            rw [ixReserveMaybe_run_grow_refuse V k .bheap st ho hgt hgr]
            have hgrm : m.al.grant m.ah ⟨.ptr (.strct t.c.elem), some (max (max (2 * st.db.cap k o) n) 4)⟩ = false := by
              rw [hal, hah, ← hreqEq]; exact hgr
            exact ⟨_, by rw [hc]; exact (hex'.2 hgt).1 hgrm, hRefAbs _, hal, by simp [hah, hreqEq], hnx, hae⟩
          | true =>
            rw [ixReserveMaybe_run_grow_grant V k .bheap st ho hgt hgr]
            have hgrm : m.al.grant m.ah ⟨.ptr (.strct t.c.elem), some (max (max (2 * st.db.cap k o) n) 4)⟩ = true := by
              rw [hal, hah, ← hreqEq]; exact hgr
            obtain ⟨m', hcCall, hRep', hmX', heE', hpw', hfr', haux', hal', hah', hnx'⟩ := (hex'.2 hgt).2 hgrm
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
            exact ⟨m', by rw [hc]; exact hcCall, ⟨F, hAF'⟩, hal'.trans hal,
              hah'.trans (by rw [hah, hnx, hreqEq]), hnx'.trans (by rw [hnx]), hae_setIxCB _ _⟩
    -- Step 2: lift along `ExtOf p q` and step through the 2-statement shim
    obtain ⟨m', hcP, hG'⟩ := hinner
    have hcQ := callAt_extOf hE hcP
    let baseLoc : Env := ("_inst", instV) :: ownEnv V (V.own k) oa ++ [("n64", .u64 (UInt64.ofNat n))] ++
      ownLocEnv V (V.own k) oa
    have hfr : buildFrame m (ixReserveMaybeShim V instTy k)
        (instV :: ownArgVals V (V.own k) oa ++ [.u64 (UInt64.ofNat n)]) =
        .ok (baseLoc ++ [("_ok", .bool false)]) :=
      buildFrame_own_shim V ho instV
        (extraP := [("n64", .scalar .u64)]) (extraV := [.u64 (UInt64.ofNat n)])
        (extraE := [("n64", .u64 (UInt64.ofNat n))]) (by rfl)
        (extraL := [boolL "_ok"])
        (extraInit := [("_ok", .bool false)])
        (by simp [boolL, LocalDef.zeroed, evalExpr, bind, Except.bind, pure, Except.pure])
    have hownArgs := eval_ownCallExprs_gen V (c := V.ixc k) (instV := instV)
      (extraE := [("n64", .u64 (UInt64.ofNat n))]) (extraInit := [("_ok", .bool false)])
      hgl ho (by rfl) hcntRd
    let loc0 : Env := baseLoc ++ [("_ok", .bool false)]
    have hnGet : loc0.get? "n64" = some (.u64 (UInt64.ofNat n)) := by
      have h1 : Env.get? (("_inst", instV) :: ownEnv V (V.own k) oa) "n64" = none := by
        simp only [Env.get?]; exact ownEnv_get?_ne_own_oidx V (by decide) (by decide)
      have h2 : Env.get? (("_inst", instV) :: ownEnv V (V.own k) oa ++ [("n64", .u64 (UInt64.ofNat n))]) "n64" =
          some (.u64 (UInt64.ofNat n)) := by
        rw [env_get?_append_right h1]; simp [Env.get?]
      exact env_get?_append_left (env_get?_append_left h2)
    have hnEv : evalExpr (m.toStore loc0) (.cast .u32 (rv "n64")) =
        .ok (.u32 (UInt32.ofNat n)) := by
      have hv := ev_var (m := m) hnGet
      change (evalExpr _ (.rd (.var "n64")) >>= evalCast .u32) = _
      rw [hv]; simp [bind, Except.bind, evalCast]
    have hargs : (ownCallExprs V (V.own k) ++ [Expr.cast .u32 (rv "n64")]).mapM
        (evalExpr (m.toStore loc0)) =
        .ok (argsV (V.ixc k) o.path ++ [Value.u32 (UInt32.ofNat n)]) := by
      rw [List.mapM_append, hownArgs]
      simp [hnEv, bind, Except.bind, pure, Except.pure]
    have hokNone : baseLoc.get? "_ok" = none := by
      have h1 : Env.get? (("_inst", instV) :: ownEnv V (V.own k) oa) "_ok" = none := by
        simp only [Env.get?]; exact ownEnv_get?_ne_own_oidx V (by decide) (by decide)
      have h2 : Env.get? (("_inst", instV) :: ownEnv V (V.own k) oa ++ [("n64", .u64 (UInt64.ofNat n))]) "_ok" = none := by
        rw [env_get?_append_right h1]; simp [Env.get?]
      rw [env_get?_append_right h2]
      exact ownLocEnv_get?_ne_oi V (by decide)
    have hokGet : loc0.get? "_ok" = some (.bool false) := by
      rw [env_get?_append_right hokNone]; simp [Env.get?]
    refine ⟨m', ?_, hG'⟩
    simp only [callAt, hlkS, hfr, bind, Except.bind]
    have hbody : (ixReserveMaybeShim V instTy k).body =
        .seq (.call (some "_ok") ((V.ixc k).fn "AbsReserveMaybe")
              (ownCallExprs V (V.own k) ++ [.cast .u32 (rv "n64")]))
             (.ret (some (rv "_ok"))) := rfl
    rw [hbody, execStmt, execAt_seq']
    rw [x_call_some hokGet hargs hcQ, ownEnv_set_last hokNone]
    have hokGet' : Env.get? (baseLoc ++ [("_ok", Value.bool (ixReserveMaybe_run V k rk st oa n).2)]) "_ok" =
        some (.bool (ixReserveMaybe_run V k rk st oa n).2) := by
      rw [env_get?_append_right hokNone]; simp [Env.get?]
    simp only [bind, Except.bind, execAt, rv, ev_var hokGet']
    rfl

/-! ## 5. Non-trapping index buffer release (`ixRelease`) -/

/-- Shim function name for `ixRelease k`. -/
def ixReleaseShimName (k : Fin V.ni) : Ident :=
  s!"gs_{(V.ixc k).fn "Release"}"

/-- Thin VLang-ABI shim for `ixRelease k`, calling the generated
`<Field>_Release(owner...)`. -/
def ixReleaseShim (instTy : Ty) (k : Fin V.ni) : FunDef :=
  let c := V.ixc k
  let w := V.own k
  { name   := ixReleaseShimName V k
    params := ("_inst", .ptr instTy) :: ownParams V w
    ret    := none
    locals := ownLocals V w
    body   := .call none (c.fn "Release") (ownCallExprs V w) }

theorem ixReleaseShim_c17Ok (instTy : Ty) (k : Fin V.ni) :
    shimC17Ok (ixReleaseShim V instTy k) = true := by
  simp only [shimC17Ok, ixReleaseShim, funHasSpan, List.any_cons,
    ownParams_noSpan, ownLocals_noSpan, ownLocals_idxOk, stmtLoopOk, stmtIdxOk, ownCallExprs_idxOk]
  rfl

/-- Computable precondition for `ixRelease`: live owner and index is empty. -/
def ixRelease_pre (k : Fin V.ni) (db : View.State V.np V.ni) (oa : OwnArg) : Bool :=
  match ownObj V (V.own k) oa with
  | some o => isOwnerB V db (V.own k) o && (db.ix k o).isEmpty
  | none   => false

/-- Deterministic state transition for `ixRelease` on `GState V`: resets `cap := 0`,
`iblk := none`, and records `.free ob` on `ah` iff `st.db.iblk k o = some ob`. -/
def ixRelease_run (k : Fin V.ni) (st : GState V) (oa : OwnArg) : GState V :=
  match ownObj V (V.own k) oa with
  | some o =>
    { st with
      db := st.db.setIxCB k o [] 0 none
      ah := (st.db.iblk k o).elim st.ah (fun ob => .free ob :: st.ah) }
  | none => st

/-- Allocator-free relational specification of `ixRelease` on `View.State`. -/
def ixRelease_spec (k : Fin V.ni) (db db' : View.State V.np V.ni) (oa : OwnArg) : Prop :=
  ∃ o, ownObj V (V.own k) oa = some o ∧
    db' = db.setIxCB k o [] 0 none

/-- Footprint of `ixRelease`: `{.ix k o, .alloc}`. -/
def ixRelease_fp (k : Fin V.ni) (oa : OwnArg) (sl : Slot V) : Prop :=
  ixOnly_fp V k oa sl ∨ sl = .alloc

theorem ixRelease_spec_holds (k : Fin V.ni) (st : GState V) {oa : OwnArg}
    (hpre : ixRelease_pre V k st.db oa = true) :
    ixRelease_spec V k st.db (ixRelease_run V k st oa).db oa := by
  unfold ixRelease_pre at hpre; unfold ixRelease_run ixRelease_spec
  cases ho : ownObj V (V.own k) oa with
  | none => simp [ho] at hpre
  | some o => exact ⟨o, rfl, rfl⟩

/-- `GWf` preservation for `ixRelease_run`. -/
theorem ixRelease_run_gWf (k : Fin V.ni) {st : GState V} {oa : OwnArg}
    (hwf : GWf V st) (hpre : ixRelease_pre V k st.db oa = true) :
    GWf V (ixRelease_run V k st oa) := by
  unfold ixRelease_pre at hpre; unfold ixRelease_run
  cases ho : ownObj V (V.own k) oa with
  | none => simp [ho] at hpre
  | some o =>
    simp only [ho, Bool.and_eq_true, List.isEmpty_iff] at hpre
    dsimp only
    have hdb : st.db.setIxCB k o [] 0 none = st.db.setIxCB k o (st.db.ix k o) 0 none := by
      rw [hpre.2]
    rw [hdb]
    exact ⟨dbInv_setIxCB_cap V hwf.dbInv k o 0 none, hwf.ltNext⟩

/-- Frame law for `ixRelease_run`: touches only `{.ix k o, .alloc}`. -/
theorem ixRelease_frame (k : Fin V.ni) (st : GState V) (oa : OwnArg) :
    SameOutside V (ixRelease_fp V k oa) st (ixRelease_run V k st oa) := by
  unfold ixRelease_run ixRelease_fp
  cases ho : ownObj V (V.own k) oa with
  | none => exact SameOutside.refl _ _
  | some o =>
    intro sl hnot
    have hnotIx : ¬ ixOnly_fp V k oa sl := fun h => hnot (Or.inl h)
    have hnotAl : sl ≠ .alloc := fun h => hnot (Or.inr h)
    cases sl with
    | ix k' o' =>
      have hne : ¬ (k' = k ∧ o' = o) := by
        rintro ⟨rfl, rfl⟩; exact hnotIx (by simp [ixOnly_fp, ho])
      simp [read, State.setIxCB, hne]
    | alloc => exact absurd rfl hnotAl
    | pool _ _ | val _ _ | sval _ _ | ary _ _ | oracle => rfl

/-- **`Iface`-shaped trap-free `callAt` soundness for `ixRelease`**:
holds for `Thash`, `ThashNu`, `Ohash`, and `Bheap` at depth `d + 1`, calling
the generated `<Field>_Release` lifted along `ExtOf p q`. -/
theorem ixRelease_shim_callAt {q : Program} {instTy : Ty}
    {k : Fin V.ni} {rk : IxRsvKind} (hrsv : HasIxReserve V k rk)
    {m : Mem} {st : GState V} {oa : OwnArg} {instV : Value}
    (hE : ExtOf p q) (hN : V.NamesOk) (hA : GAbs V m st)
    (hgl : ownGlobOk V (V.ixc k) (V.own k) = true)
    (hlkS : lookupFun q (ixReleaseShimName V k) = .ok (ixReleaseShim V instTy k))
    (hpre : ixRelease_pre V k st.db oa = true) (d : Nat) :
    ∃ m', callAt q (d + 1) m (ixReleaseShimName V k)
        (instV :: ownArgVals V (V.own k) oa) = .ok (m', none) ∧
      GAbs V m' (ixRelease_run V k st oa) := by
  unfold ixRelease_pre at hpre
  cases ho : ownObj V (V.own k) oa with
  | none => simp [ho] at hpre
  | some o =>
    simp only [ho, Bool.and_eq_true, isOwnerB_ix_iff, List.isEmpty_iff] at hpre
    obtain ⟨hok, hempty⟩ := hpre
    obtain ⟨hAbs, hal, hah, hnx, hae⟩ := hA
    have hcntRd : ∃ g, (rdP m o.path g).isSome = true := by
      cases hrsv with
      | thash _ _ _ _ _ hcnt _ _ _ _ _ _ _ => exact ix_inl_readable V hAbs hcnt hok
      | ohash _ _ _ _ _ _ hcnt _ _ _ _ _ _ _ => exact ix_inl_readable V hAbs hcnt hok
      | bheap _ _ _ _ _ hcnt _ _ _ _ _ _ _ => exact ix_inl_readable V hAbs hcnt hok
    have hinner : ∃ m', callAt p d m ((V.ixc k).fn "Release") (argsV (V.ixc k) o.path) = .ok (m', none) ∧
        V.Abs m' (st.db.setIxCB k o [] 0 none) ∧
        m'.al = m.al ∧ m'.next = m.next ∧
        m'.ah = (st.db.iblk k o).elim m.ah (fun ob => .free ob :: m.ah) := by
      cases hrsv with
      | thash t hc hv _ hlkRel _ hrep hrepBack hroom hblk haux hon hwn =>
        obtain ⟨m', hcP, hAbs', hal', hnx', hah'⟩ :=
          thash_release_callAt hN hAbs hc hv hrep hrepBack hroom hblk haux hon hwn hok hempty hlkRel d
        exact ⟨m', by rw [hc]; exact hcP, hAbs', hal', hnx', hah'⟩
      | ohash t hc hv _ _ hlkRel _ hrep hrepBack hroom hblk haux hon hwn =>
        obtain ⟨m', hcP, hAbs', hal', hnx', hah'⟩ :=
          ohash_release_callAt hN hAbs hc hv hrep hrepBack hroom hblk haux hon hwn hok hempty hlkRel d
        exact ⟨m', by rw [hc]; exact hcP, hAbs', hal', hnx', hah'⟩
      | bheap t hc hv _ hlkRel _ hrep hrepBack hroom hblk haux hon hwn =>
        obtain ⟨m', hcP, hAbs', hal', hnx', hah'⟩ :=
          bheap_release_callAt hN hAbs hc hv hrep hrepBack hroom hblk haux hon hwn hok hempty hlkRel d
        exact ⟨m', by rw [hc]; exact hcP, hAbs', hal', hnx', hah'⟩
    obtain ⟨m', hcP, hAbs', hal', hnx', hah'⟩ := hinner
    have hcQ := callAt_extOf hE hcP
    let baseLoc : Env := ("_inst", instV) :: ownEnv V (V.own k) oa ++ [] ++ ownLocEnv V (V.own k) oa
    have hfr : buildFrame m (ixReleaseShim V instTy k) (instV :: ownArgVals V (V.own k) oa) =
        .ok (baseLoc ++ []) := by
      have h := buildFrame_own_shim V (m := m) (instTy := instTy) ho instV
        (nm := ixReleaseShimName V k) (ret := none) (body := (ixReleaseShim V instTy k).body)
        (extraP := []) (extraV := []) (extraE := []) rfl
        (extraL := []) (extraInit := []) (by simp [pure, Except.pure])
      simpa [ixReleaseShim, baseLoc] using h
    have hargs := eval_ownCallExprs_gen V (c := V.ixc k) (instV := instV)
      (extraE := []) (extraInit := []) hgl ho rfl hcntRd
    simp only [ixRelease_run, ho]
    refine ⟨m', ?_, hAbs', hal'.trans hal, hah'.trans (by rw [hah]), hnx'.trans hnx, hae⟩
    simp only [callAt, hlkS, hfr, bind, Except.bind]
    have hbody : (ixReleaseShim V instTy k).body =
        .call none ((V.ixc k).fn "Release") (ownCallExprs V (V.own k)) := rfl
    rw [hbody, execStmt, x_call_none hargs hcQ]
    rfl

end ShimCall

end Amcc.View.GStore
