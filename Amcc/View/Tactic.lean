import Amcc.View.Laws
import Amcc.View.Span

/-!
# Symbolic Execution Tactic and Cursor Loop Rules for Client Code

Automates client-code proofs over `V.VEx` and `V.VExR` (`docs/CLIENT-TACTIC.md`):
1. **Expression & argument evaluation (`veval_tac`, `vargs_tac`)**:
   Syntax-directed evaluation of literals, nulls, local variables (`rfl` on concrete
   `Env` frames), typed row field reads (`veval_fld_eq`), binary/unary/cast operators,
   and the four byte-span forms (`veval_spanOf_*`, `veval_spanLen`, `veval_spanSub`,
   `veval_spanAt`, with a `VBytes` hypothesis; `Amcc/View/Span.lean`);
2. **Statement stepping (`vstep`, `vsteps`, `vcall_read`, `vcall_some`, `vcall_none`)**:
   Automatic stepping through straight-line blocks, local assignments, non-key and
   key field writes (`vex_set`, `vex_setW`), resolved conditionals, returns, and
   generated `callAt` specifications;
3. **Standard cursor loop rules (`vexr_append`, `vexr_cursor_all`)**:
   Packages the `First` / `forN` / `Next` cursor traversal over any list-backed index
   so client proofs only verify the per-row step on a single live row `ci`.
-/

namespace Amcc.View

open CSubset Amcc.Logic Amcc.Gen Amcc.Exec Amcc.Containers
open Amcc.Gen.Tpool (rowP encR)

variable {p : Program}

/-! ## 1. Block Composition and Cursor Loop Rules -/

variable {V : VSch p} {q : Program} {c : Cl} {s : State V.np V.ni} {loc : Env}
  {Q : Env → Outcome → Prop}

/-- Sequence two read-only statement lists in `V.VExR`. -/
theorem vexr_append {ss as : List Stmt} {P : Env → Prop}
    (h : V.VExR q c ss s loc (fun loc' o => o = .normal ∧ P loc'))
    (k : ∀ loc', P loc' → V.VExR q c as s loc' Q) :
    V.VExR q c (ss ++ as) s loc Q := by
  intro m hA
  obtain ⟨σ', o, h1, hmem, rfl, hP⟩ := h m hA
  obtain ⟨σ'', o'', h2, hmem2, hQ⟩ := k σ'.loc hP m hA
  have hst : m.toStore σ'.loc = σ' := by
    cases σ'; cases hmem; rfl
  rw [hst] at h2
  exact ⟨σ'', o'', by rw [← x_block_flatten, x_block_cons h1, h2], hmem2, hQ⟩

/-- Read a typed `u64` value field on a live row. -/
theorem veval_fld_u64 {s : State V.np V.ni} {loc : Env} {x f : Ident} {b : Nat} {n : UInt64}
    (hx : loc.get? x = some (.ptr (Obj.row b).path)) (hy : V.ValAt s (.row b) f)
    (hv : s.val (.row b) f = .u64 n) :
    V.VEval s loc (.rd (.fld (.deref x) f)) (.u64 n) :=
  hv ▸ veval_fld (y := .row b) hx hy

/-- Write a non-key field of a live row with `hx` first so `apply vex_set_row rfl` fails fast. -/
theorem vex_set_row {as : List Stmt} {Q : State V.np V.ni → Env → Outcome → Prop} {T : Nat → Prop}
    {x : Ident} {b : Nat} {g : Ident} {e : Expr} {v : Value}
    (hx : loc.get? x = some (.ptr (Obj.row b).path)) (hy : V.ValAt s (.row b) g)
    (hN : V.NamesOk) (hg : V.FieldFree g) (he : V.VEval s loc e v)
    (hk : V.VEx q c as (s.setVal (.row b) g v) loc Q T) :
    V.VEx q c (.assign (.fld (.deref x) g) e :: as) s loc Q T :=
  vex_set hN hx hy hg he hk

/-- Write a `u64` field (including key fields of unindexed rows) with left-to-right unification. -/
theorem vex_set_u64 {as : List Stmt} {Q : State V.np V.ni → Env → Outcome → Prop} {T : Nat → Prop}
    {x : Ident} {b : Nat} {g : Ident} {e : Expr} {n : UInt64}
    (hx : loc.get? x = some (.ptr (Obj.row b).path)) (hy : V.ValAt s (.row b) g)
    (hN : V.NamesOk) (he : V.VEval s loc e (.u64 n)) (hg : V.WriteOk s (.row b) g (.u64 n))
    (hk : V.VEx q c as (s.setVal (.row b) g (.u64 n)) loc Q T) :
    V.VEx q c (.assign (.fld (.deref x) g) e :: as) s loc Q T :=
  vex_setW hN hx hy hg he hk

/-- A newly allocated row `b` is live in its pool `t` at root. -/
theorem mem_alloc_live_self {t : Fin V.np} {b : Nat} :
    b ∈ (V.alloc s t b).live t (.glob V.g) := by
  simp [VSch.alloc]

/-- Live rows remain live across `V.alloc`. -/
theorem mem_alloc_live_of_mem {t t0 : Fin V.np} {o : Obj} {b b0 : Nat} (h : b ∈ s.live t o) :
    b ∈ (V.alloc s t0 b0).live t o := by
  by_cases he : t = t0 ∧ o = .glob V.g
  · obtain ⟨rfl, rfl⟩ := he; simp [VSch.alloc, h]
  · simp [VSch.alloc, VSch.allocAt, he, h]

/-- Relate `decide (a ≤ b)` and `decide (b < a)` on `UInt64`. -/
theorem u64_le_eq_not_lt (a b : UInt64) : decide (a ≤ b) = !decide (b < a) := by
  by_cases h : b < a
  · have hle : ¬ (a ≤ b) := fun h' =>
      Nat.not_le_of_gt (UInt64.lt_iff_toNat_lt.mp h) (UInt64.le_iff_toNat_le.mp h')
    simp [h, hle]
  · have hle : a ≤ b := UInt64.le_iff_toNat_le.mpr (Nat.not_lt.mp (mt UInt64.lt_iff_toNat_lt.mpr h))
    simp [h, hle]

/-- When `a ≤ a + b` on `UInt64`, unsigned addition does not wrap. -/
theorem u64_toNat_add_of_le {a b : UInt64} (h : a ≤ a + b) :
    (a + b).toNat = a.toNat + b.toNat := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hle : a.toNat ≤ (a + b).toNat := UInt64.le_iff_toNat_le.mp h
  rw [UInt64.toNat_add] at hle ⊢
  omega

/-- Subtracting and adding back `b ≤ a` on `UInt64` restores `a` without wrapping. -/
theorem u64_sub_add_cancel {a b : UInt64} (h : b ≤ a) :
    a - b + b = a ∧ a - b ≤ a - b + b := by
  have ha := a.toNat_lt
  have hle : b.toNat ≤ a.toNat := UInt64.le_iff_toNat_le.mp h
  have hsub : (a - b).toNat = a.toNat - b.toNat := UInt64.toNat_sub_of_le a b h
  have heq : a - b + b = a := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, hsub]
    omega
  refine ⟨heq, ?_⟩
  rw [heq]
  exact UInt64.le_iff_toNat_le.mpr (by omega)

/-- Every pool's combined live row list is duplicate-free when `V.Abs m s` holds. -/
theorem abs_live_nodup (hord : V.PoolOrd) {m : Mem} (hA : V.Abs m s) (t : Fin V.np) : (V.allLive s t).Nodup := by
  obtain ⟨_, hAF⟩ := hA
  exact V.allLive_nodup hord hAF.nodup t

/-- After erasing `b ∈ s.ix k o` from an `Llist` index `k` at owner `o`, `b` is in no owner's list for `k`. -/
theorem llist_not_mem_after_rem {k : Fin V.ni} {o : Obj} (ho : V.Owner s k o)
    (hR : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → Llist.Rep (V.ixc k) m o v)
    {m : Mem} (hA : V.Abs m s) {b : Nat} (hb : b ∈ s.ix k o) :
    ∀ o', b ∉ (s.setIx k o ((s.ix k o).erase b)).ix k o' := by
  have hnd := llist_ix_nodup ho hR hA
  obtain ⟨_, hAF⟩ := hA
  intro o'
  by_cases he : o' = o
  · subst he
    simp only [State.setIx_self]
    exact List.Nodup.not_mem_erase hnd
  · rw [State.setIx_other_own s k he]
    exact fun hm => he (hAF.uniq k o' o b hm hb)

/-- Check that root-owned pool `t` owns no indexes or pools and its only index is `k0`. -/
def VSch.singleIxLeafB (V : VSch p) (t : Fin V.np) (k0 : Fin V.ni) : Bool :=
  (V.poolOwn t == .root) &&
  (List.finRange V.np).all (fun t' =>
    match V.poolOwn t' with
    | .root | .rootInl _ _ | .rootSub _ _ => true
    | .rows pt | .inl pt _ _ | .sub pt _ _ => pt != t) &&
  (List.finRange V.ni).all fun k =>
    (V.elem k != t || k == k0) &&
    match V.own k with
    | .root | .rootInl _ _ | .rootSub _ _ => true
    | .rows t' | .inl t' _ _ | .sub t' _ _ => t' != t

/-- `<Pool>_Delete(row)` for a root-owned leaf pool `t` whose only index is `k0`, once `b` is outside `k0`. -/
theorem pool_delete_single_callAt (hN : V.NamesOk) (hZ : V.ZeroOk) {m : Mem} (hA : V.Abs m s)
    {t : Fin V.np} {k0 : Fin V.ni} (hleaf : V.singleIxLeafB t k0 = true)
    (hflat : V.flatB t = true)
    (hn : Tpool.NextIn (V.pool t) V.structs) (hz : Tpool.ZOk (V.pool t) V.structs p)
    {b : Nat} (hb : b ∈ s.live t (.glob V.g)) (hout0 : ∀ o, b ∉ s.ix k0 o)
    {elem : Ident} {xs : List XrefIx}
    (hlkU : lookupFun p s!"{elem}_Unxref" = .ok (unxrefDef elem xs))
    (hlkD : lookupFun p ((V.pool t).fn "Delete") = .ok (Tpool.deleteDef (V.pool t) (some s!"{elem}_Unxref")))
    (hxs : ∀ x ∈ xs, ∃ k, V.ixc k = x.ix.ctx ∧ V.elem k = t)
    (hvs : ∀ x ∈ xs, ∀ v, x.via = some v → v ∈ V.rowVals t) (d : Nat) :
    ∃ m', callAt p (d + 1) m ((V.pool t).fn "Delete") [.ptr (rowP b)] = .ok (m', none) ∧
      V.Abs m' (V.dealloc s t b) := by
  obtain ⟨F, hAF⟩ := hA
  simp only [VSch.singleIxLeafB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange,
    forall_const, Bool.or_eq_true, bne_iff_ne] at hleaf
  obtain ⟨⟨hroot, hpools⟩, hall⟩ := hleaf
  have hbAll : b ∈ V.allLive s t := by rw [V.allLive_root s hroot]; exact hb
  have hout : ∀ k o, b ∉ s.ix k o := by
    intro k o hm
    rcases (hall k).1 with hne | rfl
    · exact hne (V.live_apart hN.poolOrd hAF.nodup hAF.pempty (hAF.live k o b hm) hbAll)
    · exact hout0 o hm
  have hown0 : ∀ k o, OfRow b o → s.ix k o = [] := by
    intro k o hof
    refine hAF.empty k o (fun hown => ?_)
    have hno := (hall k).2
    unfold VSch.Owner at hown
    revert hown hno
    cases V.own k with
    | root => rintro rfl -; simp [OfRow] at hof
    | rootInl _ _ => rintro ⟨_, _, rfl⟩ -; simp [OfRow] at hof
    | rootSub _ _ => rintro rfl -; simp [OfRow] at hof
    | rows t' =>
      rintro ⟨b', hb', rfl⟩ hne
      simp only [OfRow] at hof; subst hof
      exact (bne_iff_ne.mp hne) (V.live_apart hN.poolOrd hAF.nodup hAF.pempty hb' hbAll)
    | inl t' f n =>
      rintro ⟨b', hb', i, _, rfl⟩ hne
      simp only [OfRow] at hof; subst hof
      exact (bne_iff_ne.mp hne) (V.live_apart hN.poolOrd hAF.nodup hAF.pempty hb' hbAll)
    | sub t' f fs =>
      rintro ⟨b', hb', rfl⟩ hne
      simp only [OfRow] at hof; subst hof
      exact (bne_iff_ne.mp hne) (V.live_apart hN.poolOrd hAF.nodup hAF.pempty hb' hbAll)
  have hownP0 : ∀ t' o, OfRow b o → s.live t' o = [] ∧ s.free t' o = [] := by
    intro t' o hof
    have hno : ¬ V.OwnerK s (V.poolOwn t') o := by
      intro hown
      have hp := hpools t'
      unfold VSch.OwnerK at hown; revert hown hp
      cases V.poolOwn t' with
      | root => rintro rfl -; simp [OfRow] at hof
      | rootInl _ _ => rintro ⟨_, _, rfl⟩ -; simp [OfRow] at hof
      | rootSub _ _ => rintro rfl -; simp [OfRow] at hof
      | rows pt =>
        rintro ⟨b', hb', rfl⟩ hne
        simp only [OfRow] at hof; subst hof
        exact (bne_iff_ne.mp hne) (V.live_apart hN.poolOrd hAF.nodup hAF.pempty hb' hbAll)
      | inl pt f n =>
        rintro ⟨b', hb', i, _, rfl⟩ hne
        simp only [OfRow] at hof; subst hof
        exact (bne_iff_ne.mp hne) (V.live_apart hN.poolOrd hAF.nodup hAF.pempty hb' hbAll)
      | sub pt f fs =>
        rintro ⟨b', hb', rfl⟩ hne
        simp only [OfRow] at hof; subst hof
        exact (bne_iff_ne.mp hne) (V.live_apart hN.poolOrd hAF.nodup hAF.pempty hb' hbAll)
    obtain ⟨hF0, hL0⟩ := hAF.pempty t' o hno
    exact ⟨hL0, (hAF.freeN t' o).symm.trans hF0⟩
  exact pool_delete_callAt hN hZ ⟨F, hAF⟩ hflat hn hz hb hout hown0 hownP0 hlkU hlkD hxs hvs d hroot

/-- `<Pool>_Delete(row)` for a root-owned leaf pool `t` whose only index is `k0`, when `b` is still
indexed in `s.ix k0 o` (via a single-entry `VXref` list `[e]`): runs `Unxref` (removing `b`
from `k0` and clearing its `via` pointer, if any) and returns `b` to pool `t`. -/
theorem pool_delete_single_indexed_callAt (hN : V.NamesOk) (hZ : V.ZeroOk) {m : Mem} (hA : V.Abs m s)
    {elem : Ident} {t : Fin V.np} {k0 : Fin V.ni} {e : VXref V t}
    (hek : e.k = k0) (heb : e.b = true)
    (hleaf : V.singleIxLeafB t k0 = true) (hflat : V.flatB t = true)
    (hn : Tpool.NextIn (V.pool t) V.structs) (hz : Tpool.ZOk (V.pool t) V.structs p)
    {b D : Nat} (hb : b ∈ s.live t (.glob V.g))
    (ho : V.Owner s k0 e.o) (hmem : b ∈ s.ix k0 e.o) (hdep : (V.ix k0).kRem ≤ D)
    (hlkU : lookupFun p s!"{elem}_Unxref" = .ok (unxrefDef elem [e.x]))
    (hlkD : lookupFun p ((V.pool t).fn "Delete") = .ok (Tpool.deleteDef (V.pool t) (some s!"{elem}_Unxref")))
    (hvia : e.x.ix.ctx.glob = none →
      ∃ v, e.x.via = some v ∧ v ∈ V.rowVals t ∧ s.val (.row b) v = RbtreeC.encPtr (e.pv.map Obj.path))
    (hpv : e.x.ix.ctx.glob = none → e.pv = some e.o)
    (hviaF : ∀ v, e.x.via = some v → v ∈ V.rowVals t ∧ V.FieldFree v) :
    let s1 := (s.setIx k0 e.o ((s.ix k0 e.o).erase b)).clearVias b ((Xref.viasOf [e.x]).map Prod.fst)
    ∃ m', callAt p (D + 2) m ((V.pool t).fn "Delete") [.ptr (rowP b)] = .ok (m', none) ∧
      V.Abs m' (V.dealloc s1 t b) := by
  obtain ⟨F, hAF⟩ := hA
  simp only [VSch.singleIxLeafB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange,
    forall_const, Bool.or_eq_true, bne_iff_ne] at hleaf
  obtain ⟨⟨hroot, hpools⟩, hall⟩ := hleaf
  have hbAll : b ∈ V.allLive s t := by rw [V.allLive_root s hroot]; exact hb
  have hout_other : ∀ k : Fin V.ni, (∀ e' ∈ [e], e'.k ≠ k) → ∀ o', b ∉ s.ix k o' := by
    intro k hne o' hm
    have hneq : k ≠ k0 := fun eq => hne e (by simp) (hek.trans eq.symm)
    rcases (hall k).1 with hne_t | rfl
    · exact hne_t (V.live_apart hN.poolOrd hAF.nodup hAF.pempty (hAF.live k o' b hm) hbAll)
    · exact hneq rfl
  have hown0 : ∀ k o, OfRow b o → s.ix k o = [] := by
    intro k o hof
    refine hAF.empty k o (fun hown => ?_)
    have hno := (hall k).2
    unfold VSch.Owner at hown; revert hown hno
    cases V.own k with
    | root => rintro rfl -; simp [OfRow] at hof
    | rootInl _ _ => rintro ⟨_, _, rfl⟩ -; simp [OfRow] at hof
    | rootSub _ _ => rintro rfl -; simp [OfRow] at hof
    | rows t' =>
      rintro ⟨b', hb', rfl⟩ hne
      simp only [OfRow] at hof; subst hof
      exact (bne_iff_ne.mp hne) (V.live_apart hN.poolOrd hAF.nodup hAF.pempty hb' hbAll)
    | inl t' f n =>
      rintro ⟨b', hb', i, _, rfl⟩ hne
      simp only [OfRow] at hof; subst hof
      exact (bne_iff_ne.mp hne) (V.live_apart hN.poolOrd hAF.nodup hAF.pempty hb' hbAll)
    | sub t' f fs =>
      rintro ⟨b', hb', rfl⟩ hne
      simp only [OfRow] at hof; subst hof
      exact (bne_iff_ne.mp hne) (V.live_apart hN.poolOrd hAF.nodup hAF.pempty hb' hbAll)
  have hownP0 : ∀ t' o, OfRow b o → s.live t' o = [] ∧ s.free t' o = [] := by
    intro t' o hof
    have hno : ¬ V.OwnerK s (V.poolOwn t') o := by
      intro hown
      have hp := hpools t'
      unfold VSch.OwnerK at hown; revert hown hp
      cases V.poolOwn t' with
      | root => rintro rfl -; simp [OfRow] at hof
      | rootInl _ _ => rintro ⟨_, _, rfl⟩ -; simp [OfRow] at hof
      | rootSub _ _ => rintro rfl -; simp [OfRow] at hof
      | rows pt =>
        rintro ⟨b', hb', rfl⟩ hne
        simp only [OfRow] at hof; subst hof
        exact (bne_iff_ne.mp hne) (V.live_apart hN.poolOrd hAF.nodup hAF.pempty hb' hbAll)
      | inl pt f n =>
        rintro ⟨b', hb', i, _, rfl⟩ hne
        simp only [OfRow] at hof; subst hof
        exact (bne_iff_ne.mp hne) (V.live_apart hN.poolOrd hAF.nodup hAF.pempty hb' hbAll)
      | sub pt f fs =>
        rintro ⟨b', hb', rfl⟩ hne
        simp only [OfRow] at hof; subst hof
        exact (bne_iff_ne.mp hne) (V.live_apart hN.poolOrd hAF.nodup hAF.pempty hb' hbAll)
    obtain ⟨hF0, hL0⟩ := hAF.pempty t' o hno
    exact ⟨hL0, (hAF.freeN t' o).symm.trans hF0⟩
  have hres := pool_delete_indexed_callAt hN hZ ⟨F, hAF⟩ (elem := elem) (es := [e]) (D := D)
    hflat hn hz hb hlkU hlkD (by simp)
    (fun e' he' => by simp at he'; subst he'; exact hvia)
    (fun e' he' => by simp at he'; subst he'; exact hviaF)
    (fun e' he' _ => by
      simp at he'; subst he'
      exact ⟨hek ▸ ho, hek ▸ hmem, hpv, hek ▸ hdep⟩)
    (fun e' he' hf => by simp at he'; subst he'; rw [heb] at hf; cases hf)
    hout_other hown0 hownP0 hroot
  simpa [VSch.unxrefRem, heb, hek] using hres

/-- Package a trap-free `V.VEx` proof into a `callAt` specification. -/
theorem vcall_ok {d : Nat} {f : Ident} {args : List Value} {fd : FunDef} {fr : Env} {ss : List Stmt}
    {s' : State V.np V.ni} {r : Option Value}
    (hlk : lookupFun q f = .ok fd) (hfr : ∀ m : Mem, buildFrame m fd args = .ok fr) (hb : fd.body = Stmt.block ss)
    (h : V.VEx q (cl q d) ss s fr (fun s1 _ o => s1 = s' ∧ outV o = r) (fun _ => False))
    {m : Mem} (hA : V.Abs m s) :
    ∃ m', callAt q d m f args = .ok (m', r) ∧ m'.tr = m.tr ∧ m'.host = m.host ∧ V.Abs m' s' := by
  rcases vcall (R := fun s1 r1 => s1 = s' ∧ r1 = r) (T := fun _ => False) hlk hfr hb h hA with
    ⟨m', _, hcall, htr, hhost, _, hA', rfl, rfl⟩ | ⟨_, hF, _⟩
  · exact ⟨m', hcall, htr, hhost, hA'⟩
  · exact False.elim hF

/-- Package a trap-free `V.VEx` proof with an arbitrary `fd.body` (`.seq` or `.block`) into a `callAt` specification. -/
theorem vcall_ok_stmt {d : Nat} {f : Ident} {args : List Value} {fd : FunDef} {fr : Env}
    {s' : State V.np V.ni} {r : Option Value}
    (hlk : lookupFun q f = .ok fd) (hfr : ∀ m : Mem, buildFrame m fd args = .ok fr)
    (h : V.VEx q (cl q d) [fd.body] s fr (fun s1 _ o => s1 = s' ∧ outV o = r) (fun _ => False))
    {m : Mem} (hA : V.Abs m s) :
    ∃ m', callAt q d m f args = .ok (m', r) ∧ m'.tr = m.tr ∧ m'.host = m.host ∧ V.Abs m' s' := by
  rcases vcall_stmt (R := fun s1 r1 => s1 = s' ∧ r1 = r) (T := fun _ => False) hlk hfr h hA with
    ⟨m', _, hcall, htr, hhost, _, hA', rfl, rfl⟩ | ⟨_, hF, _⟩
  · exact ⟨m', hcall, htr, hhost, hA'⟩
  · exact False.elim hF

/-- Package a trap-free relational `V.VEx` proof with an arbitrary `fd.body` into a `callAt` specification. -/
theorem vcall_stmt_notrap {d : Nat} {f : Ident} {args : List Value} {fd : FunDef} {fr : Env}
    {R : State V.np V.ni → Option Value → Prop}
    (hlk : lookupFun q f = .ok fd) (hfr : ∀ m : Mem, buildFrame m fd args = .ok fr)
    (h : V.VEx q (cl q d) [fd.body] s fr (fun s1 _ o => R s1 (outV o)) (fun _ => False))
    {m : Mem} (hA : V.Abs m s) :
    ∃ m' r, callAt q d m f args = .ok (m', r) ∧ m'.tr = m.tr ∧ m'.host = m.host ∧
      ∃ s', V.Abs m' s' ∧ R s' r := by
  rcases vcall_stmt (R := R) (T := fun _ => False) hlk hfr h hA with hok | ⟨_, hF, _⟩
  · exact hok
  · exact False.elim hF

/-- **Standard cursor loop rule (`cs.all P`)**:
Walks a nodup index list `cs` via `forN iVar bd (if okVar { body; itVar = nextFn(itVar); })`
followed by `return okVar`, reducing the proof to the per-row `body` on a single `ci ∈ cs`. -/
theorem vexr_cursor_all (hE : ExtOf p q) {d : Nat}
    {cs : List Nat} (hnd : cs.Nodup) (P : Nat → Bool)
    (envOf : Value → Value → Value → Value → Env)
    (okVar itVar iVar nextFn : Ident) (bd : Index) (body : List Stmt)
    (pr0 i0 : Value)
    (hbd : ∀ m, V.Abs m s → evalIndex (m.toStore (envOf pr0 (.bool true) (encR cs.head?) i0)) bd = .ok cs.length)
    (hnext : ∀ ci ∈ cs, ∀ m, V.Abs m s → callAt p (d + 1) m nextFn [.ptr (rowP ci)] = .ok (m, some (encR (nextAfter cs ci))))
    (hbody : ∀ ci ∈ cs, ∀ prV iV,
      V.VExR q (cl q (d + 2)) body s (envOf prV (.bool true) (.ptr (rowP ci)) iV)
        (fun loc' o => o = .normal ∧ ∃ prV', loc' = envOf prV' (.bool (P ci)) (.ptr (rowP ci)) iV))
    (hget_ok : ∀ prV okV itV iV, (envOf prV okV itV iV).get? okVar = some okV := by intros; rfl)
    (hget_it : ∀ prV okV itV iV, (envOf prV okV itV iV).get? itVar = some itV := by intros; rfl)
    (hset_it : ∀ prV okV itV itV' iV, (envOf prV okV itV iV).set itVar itV' = envOf prV okV itV' iV := by intros; rfl)
    (hset_i  : ∀ prV okV itV iV iV', (envOf prV okV itV iV).set iVar iV' = envOf prV okV itV iV' := by intros; rfl) :
    V.VExR q (cl q (d + 2))
      [ .forN iVar bd
          (.block [ .cond (.rd (.var okVar))
                      (.block (body ++ [ .call (some itVar) nextFn [.rd (.var itVar)] ]))
                      .skip ])
      , .ret (some (.rd (.var okVar))) ]
      s (envOf pr0 (.bool true) (encR cs.head?) i0)
      (fun _ o => outV o = some (.bool (cs.all P))) := by
  let inv (i : Nat) (loc : Env) : Prop :=
    ∃ prV itV iV,
      loc = envOf prV (.bool ((cs.take i).all P)) itV iV ∧
      ((cs.take i).all P = true → itV = encR (cs.drop i).head?)
  refine vexr_forN (n := cs.length) hbd inv ⟨pr0, encR cs.head?, i0, rfl, fun _ => rfl⟩
    (fun i loc' hi ⟨prV, itV, iV, hloc, hcur⟩ => ?_)
    (fun loc' ⟨prV, itV, iV, hloc, _⟩ => ?_)
  · subst hloc
    rw [hset_i]
    refine vexr_cond (veval_var (hget_ok ..)) ?_
    cases hok : (cs.take i).all P with
    | false =>
      simp only [Bool.false_eq_true, if_false]
      refine vexr_skip (vexr_nil ⟨rfl, prV, itV, .u32 (UInt32.ofNat i), ?_, ?_⟩)
      · have htake1 : (cs.take (i + 1)).all P = false := by
          rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.all_append, hok]
          rfl
        rw [htake1]
      · intro h
        rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.all_append, hok] at h
        cases h
    | true =>
      simp only [if_true]
      refine vexr_blk ?_
      simp only [List.append_nil]
      let ci := cs[i]
      have hci : ci ∈ cs := List.getElem_mem hi
      have hit : itV = .ptr (rowP ci) := by
        rw [hcur hok, drop_head?_of_lt hi]; rfl
      subst hit
      refine vexr_append (hbody ci hci prV (.u32 (UInt32.ofNat i))) ?_
      rintro loc1 ⟨prV', rfl⟩
      refine vexr_call_read hE (d := d + 1) (by rw [hget_it]; rfl)
        (vargs_cons (veval_var (hget_it ..)) vargs_nil)
        (hnext ci hci) ?_
      rw [hset_it]
      refine vexr_nil ⟨rfl, prV', encR (nextAfter cs ci), .u32 (UInt32.ofNat i), ?_, ?_⟩
      · have htake1 : (cs.take (i + 1)).all P = P ci := by
          rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
              List.all_append, hok, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true]
        rw [htake1]
      · intro _
        rw [nextAfter_getElem_of_nodup hnd hi]
  · subst hloc
    rw [hset_i, List.take_length]
    exact vexr_ret (veval_var (hget_ok ..)) rfl

/-- **A `forW` loop that only reads**, by an invariant `I` and exit predicate `E` on the locals. -/
theorem vexr_forW {x : Ident} {bd : Index} {g : Expr} {ss : List Stmt} {n : Nat}
    (hb : ∀ m, V.Abs m s → evalIndex (m.toStore loc) bd = .ok n)
    (I : Nat → Env → Prop) (E : Env → Prop) (h0 : I 0 loc)
    (hstep : ∀ i loc', i < n → I i loc' →
      (V.VEval s (loc'.set x (.u32 (UInt32.ofNat i))) g (.bool false) ∧
        E (loc'.set x (.u32 (UInt32.ofNat i)))) ∨
      (V.VEval s (loc'.set x (.u32 (UInt32.ofNat i))) g (.bool true) ∧
        V.VExR q c ss s (loc'.set x (.u32 (UInt32.ofNat i))) (fun loc'' o => o = .normal ∧ I (i + 1) loc'')))
    (hend : ∀ loc', I n loc' → E (loc'.set x (.u32 (UInt32.ofNat n))))
    (hk : ∀ loc', E loc' → V.VExR q c as s loc' Q) :
    V.VExR q c (.forW x bd g (Stmt.block ss) :: as) s loc Q := by
  intro m hA
  refine ex_forW_inv (hb m hA)
    (fun i σ => σ.toMem = m ∧ I i σ.loc)
    (fun σ => σ.toMem = m ∧ E σ.loc)
    (fun i σ hi ⟨h1, h2⟩ => ?_)
    (fun σ ⟨h1, h2⟩ => ⟨h1, hend σ.loc h2⟩)
    ⟨rfl, h0⟩
    (fun σ ⟨h1, h2⟩ => ?_)
  · have e : σ = m.toStore σ.loc := by rw [← h1]; rfl
    rw [e]
    rcases hstep i σ.loc hi h2 with ⟨hg, hE⟩ | ⟨hg, hbody⟩
    · exact Or.inl ⟨hg m hA, rfl, hE⟩
    · refine Or.inr ⟨hg m hA, ?_⟩
      obtain ⟨σ₁, o, hx, hm, ho, hI⟩ := hbody m hA
      exact ⟨σ₁, o, hx, ho, hm, hI⟩
  · have e : σ = m.toStore σ.loc := by rw [← h1]; rfl
    rw [e]
    exact hk σ.loc h2 m hA

/-- **Standard `First`-to-`NULL` cursor loop rule (`cs.all P`)**:
Walks a nodup index list `cs` from `First` until `itVar == NULL` via
`forW iVar bd (itVar != NULL) { if okVar { body } itVar = nextFn(itVar); }`
followed by `return okVar`, without needing the list length as a function parameter. -/
theorem vexr_cursor_while (hE : ExtOf p q) {d B : Nat}
    {cs : List Nat} (hnd : cs.Nodup) (hlen : cs.length ≤ B) (P : Nat → Bool)
    (envOf : Value → Value → Value → Value → Env)
    (okVar itVar iVar nextFn : Ident) (elemTy : Ty) (bd : Index) (body : List Stmt)
    (pr0 i0 : Value)
    (hbd : ∀ m, V.Abs m s → evalIndex (m.toStore (envOf pr0 (.bool true) (encR cs.head?) i0)) bd = .ok B)
    (hnext : ∀ ci ∈ cs, ∀ m, V.Abs m s → callAt p (d + 1) m nextFn [.ptr (rowP ci)] = .ok (m, some (encR (nextAfter cs ci))))
    (hbody : ∀ ci ∈ cs, ∀ prV iV,
      V.VExR q (cl q (d + 2)) body s (envOf prV (.bool true) (.ptr (rowP ci)) iV)
        (fun loc' o => o = .normal ∧ ∃ prV', loc' = envOf prV' (.bool (P ci)) (.ptr (rowP ci)) iV))
    (hget_ok : ∀ prV okV itV iV, (envOf prV okV itV iV).get? okVar = some okV := by intros; rfl)
    (hget_it : ∀ prV okV itV iV, (envOf prV okV itV iV).get? itVar = some itV := by intros; rfl)
    (hset_it : ∀ prV okV itV itV' iV, (envOf prV okV itV iV).set itVar itV' = envOf prV okV itV' iV := by intros; rfl)
    (hset_i  : ∀ prV okV itV iV iV', (envOf prV okV itV iV).set iVar iV' = envOf prV okV itV iV' := by intros; rfl) :
    V.VExR q (cl q (d + 2))
      [ .forW iVar bd (.bin .ne (.rd (.var itVar)) (.null elemTy))
          (.block [ .cond (.rd (.var okVar)) (.block body) .skip
                  , .call (some itVar) nextFn [.rd (.var itVar)] ])
      , .ret (some (.rd (.var okVar))) ]
      s (envOf pr0 (.bool true) (encR cs.head?) i0)
      (fun _ o => outV o = some (.bool (cs.all P))) := by
  let inv (i : Nat) (loc : Env) : Prop :=
    i ≤ cs.length ∧ ∃ prV iV,
      loc = envOf prV (.bool ((cs.take i).all P)) (encR (cs.drop i).head?) iV
  let exitP (loc : Env) : Prop :=
    ∃ prV itV iV, loc = envOf prV (.bool (cs.all P)) itV iV
  refine vexr_forW (n := B) hbd inv exitP ⟨Nat.zero_le _, pr0, i0, rfl⟩
    (fun i loc' _ ⟨hi_le, prV, iV, hloc⟩ => ?_)
    (fun loc' ⟨hi_le, prV, iV, hloc⟩ => ?_)
    (fun loc' ⟨prV, itV, iV, hloc⟩ => ?_)
  · subst hloc; rw [hset_i]
    rcases Nat.lt_or_eq_of_le hi_le with hi | rfl
    · refine Or.inr ⟨?_, ?_⟩
      · rw [drop_head?_of_lt hi, encR]
        exact veval_bin (by decide) (by decide) (veval_var (hget_it ..)) (veval_of (fun _ => rfl)) rfl
      · let ci := cs[i]
        have hci : ci ∈ cs := List.getElem_mem hi
        have hd : (cs.drop i).head? = some ci := drop_head?_of_lt hi
        rw [hd, encR]
        refine vexr_cond (veval_var (hget_ok ..)) ?_
        cases hok : (cs.take i).all P with
        | false =>
          simp only [Bool.false_eq_true, if_false]
          refine vexr_skip (vexr_call_read hE (d := d + 1) (by rw [hget_it]; rfl)
            (vargs_cons (veval_var (hget_it ..)) vargs_nil) (hnext ci hci) ?_)
          rw [hset_it]
          refine vexr_nil ⟨rfl, hi, prV, .u32 (UInt32.ofNat i), ?_⟩
          have htake1 : (cs.take (i + 1)).all P = false := by
            rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.all_append, hok]; rfl
          rw [htake1, nextAfter_getElem_of_nodup hnd hi]
        | true =>
          simp only [if_true]
          refine vexr_blk (vexr_append (hbody ci hci prV (.u32 (UInt32.ofNat i))) ?_)
          rintro loc1 ⟨prV', rfl⟩
          refine vexr_call_read hE (d := d + 1) (by rw [hget_it]; rfl)
            (vargs_cons (veval_var (hget_it ..)) vargs_nil) (hnext ci hci) ?_
          rw [hset_it]
          refine vexr_nil ⟨rfl, hi, prV', .u32 (UInt32.ofNat i), ?_⟩
          have htake1 : (cs.take (i + 1)).all P = P ci := by
            rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
                List.all_append, hok, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true]
          rw [htake1, nextAfter_getElem_of_nodup hnd hi]
    · refine Or.inl ⟨?_, prV, .null, .u32 (UInt32.ofNat cs.length), ?_⟩
      · rw [List.drop_length, List.head?_nil, encR]
        exact veval_bin (by decide) (by decide) (veval_var (hget_it ..)) (veval_of (fun _ => rfl)) rfl
      · rw [List.take_length, List.drop_length, List.head?_nil, encR]
  · subst hloc; rw [hset_i]
    have hBeq : B = cs.length := Nat.le_antisymm hi_le hlen
    subst hBeq; rw [List.take_length]
    exact ⟨prV, _, _, rfl⟩
  · subst hloc
    exact vexr_ret (veval_var (hget_ok ..)) rfl

/-! ## 2. Symbolic Execution Tactics (`vlive_tac`, `veval_tac`, `vargs_tac`, `vstep`, `vsteps`, `vcall_*`) -/

/-- Prove row liveness (`b ∈ s_k.live t`) across `setVal`, `setIx`, and `V.alloc`, unifying `t`. -/
syntax "vlive_tac" : tactic

macro_rules
  | `(tactic| vlive_tac) =>
    `(tactic| (
      try simp only [State.setVal_live, State.setIx_live]
      first
      | assumption
      | exact mem_alloc_live_self
      | (apply mem_alloc_live_of_mem; vlive_tac)))

/-- Evaluate a CSubset expression on the database view (`V.VEval`). -/
syntax "veval_tac" : tactic

macro_rules
  | `(tactic| veval_tac) =>
    `(tactic|
      first
      | exact veval_var rfl
      | exact veval_of (fun _ => rfl)
      | exact veval_fld (y := .row _) rfl ⟨_, by vlive_tac, by decide⟩
      | (apply veval_fld_u64
         · exact rfl
         · exact ⟨_, by vlive_tac, by decide⟩
         · simp [*]; done)
      | (apply veval_bin
         · decide
         · decide
         · veval_tac
         · veval_tac
         · simp [evalBin, evalDivMod, evalShr, evalShl, *]; try rfl; done)
      | (apply veval_un
         · veval_tac
         · simp [evalUn, *]; try rfl; done)
      | (apply veval_cast
         · veval_tac
         · simp [evalCast, *]; try rfl; done)
      -- Spans (card `csubset-bytespan`): the bytes from a `VBytes` hypothesis,
      -- the bounds from the context.
      | (apply veval_spanLen
         · veval_tac)
      | (apply veval_spanSub
         · veval_tac
         · veval_tac
         · veval_tac
         · first | assumption | omega)
      | (apply veval_spanAt
         · veval_tac
         · veval_tac
         · assumption
         · first | assumption | omega
         · first | assumption | omega)
      | (apply veval_spanOf_glob
         · assumption
         · veval_tac
         · veval_tac
         · first | assumption | omega)
      | (apply veval_spanOf_deref
         · exact rfl
         · assumption
         · veval_tac
         · veval_tac
         · first | assumption | omega)
      | (apply veval_spanOf_fld
         · exact rfl
         · assumption
         · veval_tac
         · veval_tac
         · first | assumption | omega))

/-- Evaluate a list of CSubset argument expressions (`V.VArgs`). -/
syntax "vargs_tac" : tactic

macro_rules
  | `(tactic| vargs_tac) =>
    `(tactic| repeat' (first | exact vargs_nil | (apply vargs_cons
                                                  · veval_tac)))

/-- Step a single straight-line statement in `V.VEx` or `V.VExR`. -/
syntax "vstep" : tactic

macro_rules
  | `(tactic| vstep) =>
    `(tactic|
      first
      | apply vex_skip
      | apply vexr_skip
      | (apply vex_blk; simp only [List.cons_append, List.nil_append])
      | (apply vexr_blk; simp only [List.cons_append, List.nil_append])
      | apply vex_seq
      | apply vexr_seq
      | (apply vex_svar
         · exact rfl
         · veval_tac)
      | (apply vexr_svar
         · exact rfl
         · veval_tac)
      | (apply vex_set_row
         · exact rfl
         · exact ⟨_, by vlive_tac, by decide⟩
         · first | assumption | exact VSch.namesOk_of _ (by decide)
         · exact VSch.fieldFree_of _ (by decide)
         · veval_tac)
      | (apply vex_set_u64
         · exact rfl
         · exact ⟨_, by vlive_tac, by decide⟩
         · first | assumption | exact VSch.namesOk_of _ (by decide)
         · veval_tac
         · exact VSch.writeOk_u64 _ (by decide) (fun _ _ => rfl) (fun k _ o => by simp [*]) _)
      | (apply vex_cond (β := false)
         · veval_tac
         simp only [Bool.false_eq_true, if_false])
      | (apply vex_cond (β := true)
         · veval_tac
         simp only [if_true])
      | (apply vexr_cond (β := false)
         · veval_tac
         simp only [Bool.false_eq_true, if_false])
      | (apply vexr_cond (β := true)
         · veval_tac
         simp only [if_true])
      | (apply vex_ret
         · veval_tac
         · first | exact rfl | exact ⟨rfl, rfl⟩ | simp [outV, *])
      | (apply vexr_ret
         · veval_tac
         · first | exact rfl | exact ⟨rfl, rfl⟩ | simp [outV, *])
      | exact vex_nil (by simp [*]; done)
      | exact vexr_nil (by first | exact ⟨rfl, _, rfl⟩ | (simp [*]; done)))

/-- Step as many straight-line statements as possible in `V.VEx` or `V.VExR`. -/
syntax "vsteps" : tactic

macro_rules
  | `(tactic| vsteps) => `(tactic| repeat' vstep)

/-- Scoped expression evaluator: never rewrites against unrelated user hypotheses (`simp [*]`). -/
syntax "veval_tac_scoped" : tactic

macro_rules
  | `(tactic| veval_tac_scoped) =>
    `(tactic|
      first
      | exact veval_var rfl
      | exact veval_of (fun _ => rfl)
      | (apply veval_fld_u64
         · exact rfl
         · exact ⟨_, by vlive_tac, by decide⟩
         · assumption)
      | exact veval_fld (y := .row _) rfl ⟨_, by vlive_tac, by decide⟩
      | (apply veval_bin
         · decide
         · decide
         · veval_tac_scoped
         · veval_tac_scoped
         · first | exact rfl | (simp only [evalBin, evalDivMod, evalShr, evalShl]; rfl))
      | (apply veval_un
         · veval_tac_scoped
         · first | exact rfl | (simp only [evalUn]; rfl))
      | (apply veval_cast
         · veval_tac_scoped
         · first | exact rfl | (simp only [evalCast]; rfl))
      | (apply veval_spanLen
         · veval_tac_scoped)
      | (apply veval_spanSub
         · veval_tac_scoped
         · veval_tac_scoped
         · veval_tac_scoped
         · first | assumption | omega)
      | (apply veval_spanAt
         · veval_tac_scoped
         · veval_tac_scoped
         · assumption
         · first | assumption | omega
         · first | assumption | omega)
      | (apply veval_spanOf_glob
         · assumption
         · veval_tac_scoped
         · veval_tac_scoped
         · first | assumption | omega)
      | (apply veval_spanOf_deref
         · exact rfl
         · assumption
         · veval_tac_scoped
         · veval_tac_scoped
         · first | assumption | omega)
      | (apply veval_spanOf_fld
         · exact rfl
         · assumption
         · veval_tac_scoped
         · veval_tac_scoped
         · first | assumption | omega))

/-- Scoped argument-list evaluator using `veval_tac_scoped`. -/
syntax "vargs_tac_scoped" : tactic

macro_rules
  | `(tactic| vargs_tac_scoped) =>
    `(tactic| repeat' (first | exact vargs_nil | (apply vargs_cons
                                                  · veval_tac_scoped)))

/-- Scoped single-statement stepper using `veval_tac_scoped` (never runs `simp [*]` on expressions). -/
syntax "vstep_scoped" : tactic

macro_rules
  | `(tactic| vstep_scoped) =>
    `(tactic|
      first
      | apply vex_skip
      | apply vexr_skip
      | (apply vex_blk; simp only [List.cons_append, List.nil_append])
      | (apply vexr_blk; simp only [List.cons_append, List.nil_append])
      | apply vex_seq
      | apply vexr_seq
      | (apply vex_svar
         · exact rfl
         · veval_tac_scoped)
      | (apply vexr_svar
         · exact rfl
         · veval_tac_scoped)
      | (apply vex_set_row
         · exact rfl
         · exact ⟨_, by vlive_tac, by decide⟩
         · first | assumption | exact VSch.namesOk_of _ (by decide)
         · exact VSch.fieldFree_of _ (by decide)
         · veval_tac_scoped)
      | (apply vex_set_u64
         · exact rfl
         · exact ⟨_, by vlive_tac, by decide⟩
         · first | assumption | exact VSch.namesOk_of _ (by decide)
         · veval_tac_scoped
         · exact VSch.writeOk_u64 _ (by decide) (fun _ _ => rfl) (fun k _ o => by simp [*]) _)
      | (apply vex_cond (β := false)
         · veval_tac_scoped
         simp only [Bool.false_eq_true, if_false])
      | (apply vex_cond (β := true)
         · veval_tac_scoped
         simp only [if_true])
      | (apply vexr_cond (β := false)
         · veval_tac_scoped
         simp only [Bool.false_eq_true, if_false])
      | (apply vexr_cond (β := true)
         · veval_tac_scoped
         simp only [if_true])
      | (apply vex_ret
         · veval_tac_scoped
         · first | exact rfl | exact ⟨rfl, rfl⟩ | (simp only [outV]; assumption))
      | (apply vexr_ret
         · veval_tac_scoped
         · first | exact rfl | exact ⟨rfl, rfl⟩ | (simp only [outV]; assumption))
      | exact vex_nil (by first | exact ⟨rfl, rfl⟩ | (simp [*]; done))
      | exact vexr_nil (by first | exact ⟨rfl, _, rfl⟩ | (simp [*]; done)))

/-- Step as many straight-line statements as possible using `vstep_scoped`. -/
syntax "vsteps_scoped" : tactic

macro_rules
  | `(tactic| vsteps_scoped) => `(tactic| repeat' vstep_scoped)

/-- Step a read-only generated call in `V.VEx` or `V.VExR`. -/
syntax "vcall_read" ppSpace term:max ppSpace term:max : tactic

macro_rules
  | `(tactic| vcall_read $hE $spec) =>
    `(tactic|
      first
      | (refine vex_call_read $hE (d := _ + 1) rfl ?_ $spec ?_
         · vargs_tac)
      | (refine vexr_call_read $hE (d := _ + 1) rfl ?_ $spec ?_
         · vargs_tac))

/-- Step a mutating generated call returning a value in `V.VEx`. -/
syntax "vcall_some" ppSpace term:max ppSpace term:max : tactic

macro_rules
  | `(tactic| vcall_some $hE $spec) =>
    `(tactic|
      (refine vex_call_some $hE (d := _ + 1) rfl ?_ $spec ?_
       · vargs_tac))

/-- Step a mutating void generated call in `V.VEx`. -/
syntax "vcall_none" ppSpace term:max ppSpace term:max : tactic

macro_rules
  | `(tactic| vcall_none $hE $spec) =>
    `(tactic|
      (refine vex_call_none $hE (d := _ + 1) ?_ $spec ?_
       · vargs_tac))

end Amcc.View
