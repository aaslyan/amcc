import Amcc.Containers.HashIdx.Footprint
import Amcc.Containers.HashIdx.Grow
import Amcc.Logic.Fresh
import Amcc.Logic.Frame

/-!
# `HashIdx`: growing the table, on memory

`<pfx>_grow(db)` reads the old table, asks the allocator for one twice the
size, installs it, puts every row of the old table into it (`<pfx>_put`,
`put_sim`) and frees the old table. On memory (fresh, holding the index
`idx` in a table of `S` slots):

* `grow_refused`: the allocator refuses: the call stops with the layout's
  trap (fail-stop; the exchange's `ME_TRAP_MEMORY`);
* `grow_granted`: it grants: the call returns, and the memory holds `idx`
  in a table of `2 S` slots (`Hash.rehash_spec`); the old table's block is
  freed, the new one is a fresh block, and no other block's fields change
  but the parent's table pointer and mask;
* `insertGrow_spec`: the growing insert (`S ≥ 2`): grow if half full, then
  the presized insert under its new name `<pfx>_place` (`insert_spec`, now
  stated for any name); the index becomes `idx ++ [o]`;
* `init_spec`: the first table, an empty index of 16 slots.

`rehash_loop` runs the C's loop over the old slots against the model's
`rehashF`; the frame clauses are stated on heap reads (`hp.get?`), so the
growing insert chains the grow's frame with the place's.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Amcc.Containers.HashIdx

open CSubset Amcc.Logic Amcc.Lens Amcc.Containers
open Amcc.Containers.OrdList.TreeC (Ptr encPtr DB Cl Ex ex_cons ex_ret callAt_none ex_call s_var
  ex_whenSome ex_whenB args2 outV cl)
open Amcc.Containers.Hash (HashOK emptyF rehashF rehashBody)
open Amcc.Containers.Tree (Ctl loopN)

variable {prog : Program}

/-- `<pfx>_grow`'s frame. -/
def frGrow (db old t os ns i p : Value) : Env :=
  [(DB, db), ("old", old), ("t", t), ("os", os), ("ns", ns), ("i", i), ("p", p)]

theorem grow_frame (L : Layout) (m : Mem) (db : Nat) :
    buildFrame m L.growFn [encPtr (some db)] =
      .ok (frGrow (encPtr (some db)) .null .null (.u32 0) (.u32 0) (.u32 0) .null) := rfl

/-- The request `<pfx>_grow` makes: `ns` table slots. -/
theorem allocReq_tab (L : Layout) (σ : Store) {x : Ident} {k : UInt32} (hx : σ.getLocal x = some (.u32 k))
    (hk : k.toNat ≤ L.tabLen) :
    allocReq prog σ L.tTab (some (.var x)) =
      .ok (⟨L.tO, some k.toNat⟩, Value.arrOf k.toNat .null) := by
  simp only [allocReq, evalIndex, hx, Layout.tTab, bind, Except.bind, if_pos hk, zeroOfTy, Layout.tO]

/-- **A refused table stops the call**, with the layout's trap. -/
theorem grow_refused {L : Layout} (hlk : lookupFun prog (L.f "grow") = .ok L.growFn)
    {m : Mem} {db tb S : Nat} {T : List Ptr} {mk n : UInt32} (hs : L.Shp m db tb S T mk n)
    (htl : 2 * S ≤ L.tabLen) (h2 : 2 * S < 2 ^ 32)
    (hno : m.al.grant m.ah ⟨L.tO, some (2 * S)⟩ = false) (d : Nat) :
    callAt prog d m (L.f "grow") [encPtr (some db)] = .error (.trap L.trapCode) := by
  have hmk : (mk + Nat.toUInt32 1).toNat = S := by
    rw [u32_add_toNat (by have := hs.le; have := hs.maskv; simp; omega)]; simp [hs.maskv]
  have hns : (mk + Nat.toUInt32 1 + (mk + Nat.toUInt32 1)).toNat = 2 * S := by
    rw [u32_add_toNat (by rw [hmk]; omega), hmk]; omega
  have hno' : m.al.grant m.ah ⟨L.tO, some (mk + Nat.toUInt32 1 + (mk + Nat.toUInt32 1)).toNat⟩ = false := by
    rw [hns]; exact hno
  have hbody : execStmt prog d L.growFn.body
      (m.toStore (frGrow (encPtr (some db)) .null .null (.u32 0) (.u32 0) (.u32 0) .null)) =
      .error (.trap L.trapCode) := by
    rw [OrdList.TreeC.execStmt_cl]
    simp only [Layout.growFn, Layout.fnD, Layout.blk, Layout.set, Layout.var, Layout.rd, Layout.g,
      Layout.pf, Layout.parVar, Layout.rvx, Layout.when, Layout.eq, Layout.nullTab, Layout.lu32]
    rw [x_block_cons (x_set_var (by rfl) (ev_g hs.tab)),
      x_block_cons (x_set_var (by rfl) (ev_bin_ok (by decide) (by decide) (ev_g hs.mask) (ev_lit_u32 _) rfl)),
      x_block_cons (x_set_var (by rfl) (ev_bin_ok (by decide) (by decide) (ev_var (by rfl)) (ev_var (by rfl)) rfl)),
      x_block_cons (x_alloc_none (by rfl) (allocReq_tab L _ rfl (by rw [hns]; exact htl)) hno'),
      execAt_block_cons', execAt_seq']
    rw [x_when_true (ev_bin_ok (by decide) (by decide) (ev_var (by rfl)) (ev_null _) rfl)]
    rfl
  simp only [callAt, hlk, grow_frame, bind, Except.bind, hbody]


/-- The memory after `<pfx>_grow`'s allocation, before its writes. -/
def gAlloc (L : Layout) (m : Mem) (S : Nat) : Mem :=
  { m with hp := (m.next, Value.arrOf (2 * S) .null) :: m.hp, next := m.next + 1,
           ah := .alloc ⟨L.tO, some (2 * S)⟩ m.next :: m.ah }

/-- The memory after the parent's table pointer and mask are set. -/
def gSet (L : Layout) (m : Mem) (db S : Nat) (mk' : UInt32) : Mem :=
  wrB (wrB (gAlloc L m S) db L.tab (.ptr ⟨.blk m.next, []⟩)) db L.mask (.u32 mk')

theorem rdB_cons_ne {m : Mem} {b a : Nat} {v : Value} {f : Ident} (h : a ≠ b) :
    rdB { m with hp := (b, v) :: m.hp } a f = rdB m a f := by
  simp [rdB, Heap.get?, Ne.symm h]

theorem rdB_filter_ne {m : Mem} {b a : Nat} {f : Ident} (h : a ≠ b) :
    rdB { m with hp := m.hp.filter (fun kv => !(kv.1 == b)) } a f = rdB m a f := by
  unfold rdB
  congr 1
  show Heap.get? (m.hp.filter (fun kv => !(kv.1 == b))) a = m.hp.get? a
  rw [Amcc.Logic.Frame.heap_get?_filter (fun k => !(k == b)) m.hp a]
  simp [h]

theorem get?_filter_ne {h : Heap} {b a : Nat} (hab : a ≠ b) :
    Heap.get? (h.filter (fun kv => !(kv.1 == b))) a = h.get? a := by
  rw [Amcc.Logic.Frame.heap_get?_filter (fun k => !(k == b)) h a]; simp [hab]

theorem get?_filter_self (h : Heap) (b : Nat) : Heap.get? (h.filter (fun kv => !(kv.1 == b))) b = none := by
  rw [Amcc.Logic.Frame.heap_get?_filter (fun k => !(k == b)) h b]; simp



theorem get?_wrB_ne {m : Mem} {a b : Nat} {f : Ident} {w : Value} (h : a ≠ b) :
    (wrB m b f w).hp.get? a = m.hp.get? a := Heap.get?_set_ne _ h _

/-- The memory after `free(b)`. -/
def gFree (W : Mem) (b : Nat) : Mem :=
  { W with hp := W.hp.filter (fun kv => !(kv.1 == b)), ah := .free b :: W.ah }

theorem rdB_gFree {W : Mem} {b a : Nat} {f : Ident} (h : a ≠ b) : rdB (gFree W b) a f = rdB W a f := by
  unfold rdB gFree; simp only; rw [get?_filter_ne h]

/-! ## The rehash loop -/

theorem env_set_comm : ∀ (e : Env) {x y : Ident} (_ : x ≠ y) (v w : Value),
    (e.set x v).set y w = (e.set y w).set x v
  | [], _, _, _, _, _ => rfl
  | (k, u) :: t, x, y, h, v, w => by
    by_cases hx : k = x
    · subst hx
      have hy : k ≠ y := h
      simp [Env.set, hy]
    · by_cases hy : k = y
      · subst hy; simp [Env.set, hx]
      · simp [Env.set, hx, hy, env_set_comm t h v w]

theorem env_set_get : ∀ {e : Env} {x : Ident} {v : Value}, e.get? x = some v → e.set x v = e
  | [], _, _, h => by cases h
  | (k, u) :: t, x, v, h => by
    simp only [Env.get?] at h
    simp only [Env.set]
    split
    · rename_i e; rw [if_pos e] at h; cases h; subst e; rfl
    · rename_i e; rw [if_neg e] at h; rw [env_set_get h]

theorem Layout.Shp.withTab {L : Layout} {M : Mem} {db nb S' : Nat} {T0 Tk : List Ptr} {mk' n : UInt32}
    (hs : L.Shp M db nb S' T0 mk' n) (hl : Tk.length = S') :
    L.Shp (withTab M nb Tk) db nb S' Tk mk' n where
  tab := by rw [rdB_withTab hs.blk]; exact hs.tab
  blk := withTab_get hs.blk
  mask := by rw [rdB_withTab hs.blk]; exact hs.mask
  cnt := by rw [rdB_withTab hs.blk]; exact hs.cnt
  pow := hs.pow
  len := hl
  maskv := hs.maskv
  nlt := hs.nlt

/-- **The rehash loop computes the model's rehash.** From a memory whose
parent points at an empty table of `S'` slots (block `nb`) while the old
table `T` (block `tb`) is intact, the loop over the old slots leaves the new
table equal to `rehashF`'s result. -/
theorem rehash_loop {L : Layout} (hlkP : lookupFun prog (L.f "put") = .ok L.putFn) {dd : Nat}
    {M : Mem} {db tb nb S' : Nat} {T T' : List Ptr} {mk' n : UInt32} {loc : Env} {osv : UInt32}
    {iv0 pv0 : Value} {as : List Stmt} {Q : CSubset.Store → Outcome → Prop}
    (hs : L.Shp M db nb S' (List.replicate S' none) mk' n)
    (htb : M.hp.get? tb = some (.arr (T.map encPtr))) (hne : tb ≠ nb)
    (hdb : loc.get? "db" = some (encPtr (some db))) (hold : loc.get? "old" = some (.ptr ⟨.blk tb, []⟩))
    (hos : loc.get? "os" = some (.u32 osv)) (hosv : osv.toNat = T.length)
    (hi0 : loc.get? "i" = some iv0) (hp0 : loc.get? "p" = some pv0) (hT31 : T.length ≤ 2 ^ 31)
    (hrows : ∀ y a, Hash.slot T y = some a → ∃ h : UInt32, rdB M a L.hash = some (.u32 h))
    (hreh : rehashF T (L.hvM M) n.toNat (List.replicate S' none) = some T')
    (k : ∀ iv pv, Ex prog (cl prog (dd + 1)) as ((withTab M nb T').toStore ((loc.set "i" iv).set "p" pv)) Q) :
    Ex prog (cl prog (dd + 1))
      (.forN "i" (.var "os") (Stmt.block [
        .assign (.var "p") (.rd (.idx (.deref "old") (.var "i"))),
        Stmt.when (.bin .ne (.rd (.var "p")) (.null (.strct L.elem)))
          (Stmt.block [.call none (L.f "put") [.rd (.var "db"), .rd (.var "p")]])]) :: as)
      (M.toStore loc) Q := by
  have hS'blk := hs.blk
  -- the invariant before iteration `j`
  let I : Nat → CSubset.Store → Prop := fun j σ => ∃ Tj ival pval,
    σ = (withTab M nb Tj).toStore ((loc.set "i" ival).set "p" pval) ∧ Tj.length = S' ∧ j ≤ T.length ∧
      loopN (rehashBody T (L.hvM M) n.toNat) (fun s => some s.2) (T.length - j) (j, Tj) = some T'
  let Qf : CSubset.Store × Outcome → Prop := fun r => r.2 = .normal ∧ ∃ ival pval,
    r.1 = (withTab M nb T').toStore ((loc.set "i" ival).set "p" pval)
  have hrd : ∀ (Tj : List Ptr) a f, rdB (withTab M nb Tj) a f = rdB M a f := fun Tj a f => rdB_withTab hS'blk
  have hold' : ∀ (Tj : List Ptr), (withTab M nb Tj).hp.get? tb = some (.arr (T.map encPtr)) := by
    intro Tj; show (M.hp.set nb _).get? tb = _; rw [Heap.get?_set_ne _ hne]; exact htb
  let B := execAt prog (cl prog (dd + 1)) (Stmt.block [
        .assign (.var "p") (.rd (.idx (.deref "old") (.var "i"))),
        Stmt.when (.bin .ne (.rd (.var "p")) (.null (.strct L.elem)))
          (Stmt.block [.call none (L.f "put") [.rd (.var "db"), .rd (.var "p")]])])
  have hstep : ∀ j σ, 0 ≤ j → j < 0 + T.length → I j σ →
      ∃ σ' o, B (σ.setLocal "i" (.u32 (UInt32.ofNat j))) = .ok (σ', o) ∧
        (o = .normal → I (j + 1) σ') ∧ (∀ v, o = .ret v → Qf (σ', .ret v)) := by
    intro j σ _ hj ⟨Tj, ival, pval, hσ, hlen, hjT, hloop⟩
    subst hσ
    have hjl : j < T.length := by omega
    have hjk : (UInt32.ofNat j).toNat = j := by
      rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have hset : (((withTab M nb Tj).toStore ((loc.set "i" ival).set "p" pval)).setLocal "i"
        (.u32 (UInt32.ofNat j))) = (withTab M nb Tj).toStore ((loc.set "i" (.u32 (UInt32.ofNat j))).set "p" pval) := by
      simp only [Store.setLocal, Mem.toStore]
      rw [env_set_comm _ (by decide : ("p" : Ident) ≠ "i"), OrdList.TreeC.Env.set_set]
    rw [hset]
    -- the model's step
    obtain ⟨rest, hrest⟩ : ∃ r, T.length - j = r + 1 := ⟨T.length - j - 1, by omega⟩
    rw [hrest] at hloop
    have hTj : T[j]? = some T[j] := List.getElem?_eq_getElem hjl
    simp only [loopN, rehashBody, hTj] at hloop
    have hrest' : T.length - (j + 1) = rest := by omega
    have hgi : ((loc.set "i" (.u32 (UInt32.ofNat j))).set "p" pval).get? "i" = some (.u32 (UInt32.ofNat j)) := by
      rw [Env.get?_set_ne _ (by decide), Env.get?_set_self, hi0]; rfl
    have hgo : ((loc.set "i" (.u32 (UInt32.ofNat j))).set "p" pval).get? "old" = some (.ptr ⟨.blk tb, []⟩) := by
      rw [Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide)]; exact hold
    have hgp : (((loc.set "i" (.u32 (UInt32.ofNat j))).set "p" pval).get? "p").isSome := by
      rw [Env.isSome_get?_set, Env.isSome_get?_set, hp0]; rfl
    obtain ⟨σ', o, hB, hQ⟩ : Ex prog (cl prog (dd + 1)) [
        .assign (.var "p") (.rd (.idx (.deref "old") (.var "i"))),
        Stmt.when (.bin .ne (.rd (.var "p")) (.null (.strct L.elem)))
          (Stmt.block [.call none (L.f "put") [.rd (.var "db"), .rd (.var "p")]])]
        ((withTab M nb Tj).toStore ((loc.set "i" (.u32 (UInt32.ofNat j))).set "p" pval))
        (fun σ' o => o = .normal ∧ I (j + 1) σ') := by
      refine s_var hgp (ev_idx hgo hgi (hold' Tj) (by rw [List.getElem?_map, hjk, hTj]; rfl)) ?_
      have hgp2 : (((loc.set "i" (.u32 (UInt32.ofNat j))).set "p" pval).set "p" (encPtr T[j])).get? "p" =
          some (encPtr T[j]) := by
        rw [Env.get?_set_self, Env.get?_set_self, Env.get?_set_ne _ (by decide), hp0]; rfl
      have hgdb : (((loc.set "i" (.u32 (UInt32.ofNat j))).set "p" pval).set "p" (encPtr T[j])).get? "db" =
          some (encPtr (some db)) := by
        rw [Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide)]; exact hdb
      have hloc2 : (((loc.set "i" (.u32 (UInt32.ofNat j))).set "p" pval).set "p" (encPtr T[j])) =
          (loc.set "i" (.u32 (UInt32.ofNat j))).set "p" (encPtr T[j]) := OrdList.TreeC.Env.set_set _ _ _ _
      refine ex_whenSome (x := "p") (p := T[j]) hgp2 (fun a ha => ?_) (fun hn => ?_)
      · rw [ha] at hloop
        simp only at hloop
        cases he : emptyF Tj (L.hvM M a) n.toNat with
        | none => rw [he] at hloop; cases hloop
        | some ps =>
          rw [he] at hloop
          simp only [Option.map_some] at hloop
          obtain ⟨h, hh⟩ := hrows j a (by simp [Hash.slot, hTj, ha])
          have hhv : L.hvM M a = h.toNat := by simp [Layout.hvM, hh]
          rw [hhv] at he
          obtain ⟨m', hcall, rfl⟩ := put_sim hlkP (hs.withTab hlen) (by rw [hrd]; exact hh) he dd
          refine ex_call (d := dd) (args2 (ev_var hgdb) (ev_var (by rw [hgp2, ha]))) hcall ?_
          refine OrdList.TreeC.ex_nil ⟨rfl, Tj.set ps (some a), .u32 (UInt32.ofNat j), encPtr (some a), ?_,
            by rw [List.length_set, hlen], by omega, by rw [hrest']; exact hloop⟩
          rw [wrA_withTab, hloc2, ha]
      · rw [hn] at hloop
        simp only at hloop
        refine OrdList.TreeC.ex_nil ⟨rfl, Tj, .u32 (UInt32.ofNat j), encPtr none, ?_, hlen, by omega,
          by rw [hrest']; exact hloop⟩
        rw [hloc2, hn]
    exact ⟨σ', o, hB, fun _ => hQ.2, fun v hv => by rw [hQ.1] at hv; cases hv⟩
  have hfin : ∀ σ, I (0 + T.length) σ → Qf (σ.setLocal "i" (.u32 (UInt32.ofNat (0 + T.length))), .normal) := by
    intro σ ⟨Tj, ival, pval, hσ, hlen, hjT, hloop⟩
    subst hσ
    rw [Nat.zero_add, Nat.sub_self] at hloop
    simp only [loopN, Option.some.injEq] at hloop
    subst hloop
    refine ⟨rfl, .u32 (UInt32.ofNat (0 + T.length)), pval, ?_⟩
    simp only [Store.setLocal, Mem.toStore]
    rw [env_set_comm _ (by decide : ("p" : Ident) ≠ "i"), OrdList.TreeC.Env.set_set]
  obtain ⟨r, hr, hq⟩ := forLoop_inv B "i" I Qf T.length 0 (M.toStore loc) hstep hfin
    ⟨List.replicate S' none, iv0, pv0,
      by rw [withTab_self hS'blk, env_set_get hi0, env_set_get hp0], by simp, Nat.zero_le _,
      by simpa [rehashF] using hreh⟩
  obtain ⟨σ8, o8⟩ := r
  obtain ⟨ho8, iv, pv, hσ8⟩ := hq
  simp only at ho8 hσ8
  subst ho8 hσ8
  exact ex_cons (by rw [x_forN (evalIndex_var hos), hosv]; exact hr) (k iv pv)


/-- **A granted table: the index in twice the slots.** -/
theorem grow_granted {L : Layout} (hd : L.Distinct) (hlk : lookupFun prog (L.f "grow") = .ok L.growFn)
    (hlkP : lookupFun prog (L.f "put") = .ok L.putFn) {hf : UInt64 → UInt32}
    {m : Mem} (hfr : m.Fresh) {db S : Nat} {idx : List Nat} (hr : L.Rep hf m db S idx)
    (htl : 2 * S ≤ L.tabLen) (h31 : 2 * S ≤ 2 ^ 31)
    (hyes : m.al.grant m.ah ⟨L.tO, some (2 * S)⟩ = true) (dd : Nat) :
    ∃ m', callAt prog (dd + 1) m (L.f "grow") [encPtr (some db)] = .ok (m', none) ∧
      L.Rep hf m' db (2 * S) idx ∧ m'.Fresh ∧
      (∀ a, a < m.next → a ≠ db → (∀ vs, m.hp.get? a ≠ some (.arr vs)) → m'.hp.get? a = m.hp.get? a) ∧
      (∀ a f w, rdB m a f = some w → f ≠ L.tab → f ≠ L.mask → rdB m' a f = some w) ∧
      L.TabIs m' db m.next ∧ Writes (L.parFp m db) m m' ∧ Owns (L.parFp m db) m m' := by
  obtain ⟨tb, T, mk, n, hs, hok, hrows, hinl⟩ := hr
  have hle := hs.le
  have hnS := hs.nlt
  have hmk : (mk + Nat.toUInt32 1).toNat = S := by
    rw [u32_add_toNat (by have := hs.maskv; simp; omega)]; simp [hs.maskv]
  have hns : (mk + Nat.toUInt32 1 + (mk + Nat.toUInt32 1)).toNat = 2 * S := by
    rw [u32_add_toNat (by rw [hmk]; omega), hmk]; omega
  have hmk' : (mk + Nat.toUInt32 1 + (mk + Nat.toUInt32 1) - Nat.toUInt32 1).toNat + 1 = 2 * S := by
    rw [u32_sub_toNat (by rw [hns]; simp; omega), hns]; simp; omega
  have hyes' : m.al.grant m.ah ⟨L.tO, some (mk + Nat.toUInt32 1 + (mk + Nat.toUInt32 1)).toNat⟩ = true := by
    rw [hns]; exact hyes
  have htbn : tb < m.next := hfr.lt (by rw [hs.blk]; rfl)
  have hdbn : db < m.next := hfr.lt (by
    have := hs.tab; unfold rdB at this; cases e : m.hp.get? db <;> simp_all)
  -- the model: the rehash into 2 S slots
  obtain ⟨T', hreh, hlen', hok'⟩ := Hash.rehash_spec hok (S' := 2 * S) (N := n.toNat) (by omega) (Nat.le_refl _)
  refine callAt_none (P := fun m' => L.Rep hf m' db (2 * S) idx ∧ m'.Fresh ∧
      (∀ a, a < m.next → a ≠ db → (∀ vs, m.hp.get? a ≠ some (.arr vs)) → m'.hp.get? a = m.hp.get? a) ∧
      (∀ a f w, rdB m a f = some w → f ≠ L.tab → f ≠ L.mask → rdB m' a f = some w) ∧
      L.TabIs m' db m.next ∧ Writes (L.parFp m db) m m' ∧ Owns (L.parFp m db) m m')
    hlk (grow_frame L m db) rfl ?_
  simp only [Layout.growFn, Layout.fnD, Layout.blk, Layout.set, Layout.var, Layout.rd, Layout.g,
    Layout.pf, Layout.parVar, Layout.rvx, Layout.when, Layout.eq, Layout.ne, Layout.nullTab, Layout.lu32,
    Layout.nullO, Layout.dbA]
  -- old = db->tab; os = db->mask + 1; ns = os + os;
  refine s_var (by rfl) (ev_g hs.tab) ?_
  refine s_var (by rfl) (ev_bin_ok (by decide) (by decide) (ev_g hs.mask) (ev_lit_u32 _) rfl) ?_
  refine s_var (by rfl) (ev_bin_ok (by decide) (by decide) (ev_var (by rfl)) (ev_var (by rfl)) rfl) ?_
  -- t = amcc_alloc_n(ns, …): granted
  refine ex_cons (x_alloc_some (by rfl) (allocReq_tab L _ rfl (by rw [hns]; exact htl)) hyes') ?_
  rw [hns]
  -- if (t == NULL) me_trap(…): not taken
  refine ex_whenB (ev_bin_ok (by decide) (by decide) (ev_var (by rfl)) (ev_null _) rfl)
    (fun h => by cases h) (fun _ => ?_)
  -- db->tab = t; db->mask = ns - 1;
  have hg0 : ∀ f, rdB (gAlloc L m S) db f = rdB m db f := fun f => rdB_cons_ne (Nat.ne_of_lt hdbn)
  refine ex_cons (x_set_pf (by rfl) ((hg0 _).trans hs.tab) (ev_var (by rfl))) ?_
  have hm1 : rdB (wrB (gAlloc L m S) db L.tab (.ptr ⟨.blk m.next, []⟩)) db L.mask = some (.u32 mk) := by
    rw [rdB_wrB_ne_fld _ _ _ hd.tab_mask.symm, hg0]; exact hs.mask
  refine ex_cons (x_set_pf (by rfl) hm1 (ev_bin_ok (by decide) (by decide) (ev_var (by rfl))
    (ev_lit_u32 _) rfl)) ?_
  -- the memory with the new, empty table installed
  have hnbtb : tb ≠ m.next := Nat.ne_of_lt htbn
  have hnbdb : db ≠ m.next := Nat.ne_of_lt hdbn
  have hrd6 : ∀ a f, a ≠ m.next → f ≠ L.tab → f ≠ L.mask →
      rdB (gSet L m db S (mk + Nat.toUInt32 1 + (mk + Nat.toUInt32 1) - Nat.toUInt32 1)) a f = rdB m a f := by
    intro a f ha h1 h2
    simp only [gSet]; rw [rdB_wrB_ne_fld _ _ _ h2, rdB_wrB_ne_fld _ _ _ h1]; exact rdB_cons_ne ha
  obtain ⟨k0, hk0, hSk⟩ := hs.pow
  have hk1 : k0 + 1 ≤ 31 := by
    have : 2 ^ (k0 + 1) ≤ 2 ^ 31 := by rw [Nat.pow_succ, ← hSk]; omega
    exact (Nat.pow_le_pow_iff_right (by decide)).mp this
  have hsN : L.Shp (gSet L m db S (mk + Nat.toUInt32 1 + (mk + Nat.toUInt32 1) - Nat.toUInt32 1)) db m.next (2 * S)
      (List.replicate (2 * S) none) (mk + Nat.toUInt32 1 + (mk + Nat.toUInt32 1) - Nat.toUInt32 1) n := by
    refine ⟨?_, ?_, rdB_wrB_self hm1 _, ?_, ⟨k0 + 1, hk1, by rw [Nat.pow_succ, ← hSk]; omega⟩, by simp,
      hmk', by omega⟩
    · simp only [gSet]; rw [rdB_wrB_ne_fld _ _ _ hd.tab_mask]
      exact rdB_wrB_self ((hg0 _).trans hs.tab) _
    · simp only [gSet]
      refine get?_wrB_arr (get?_wrB_arr ?_)
      simp [gAlloc, Heap.get?, Value.arrOf, List.map_replicate, OrdList.TreeC.encPtr]
    · rw [hrd6 _ _ hnbdb hd.tab_n.symm hd.mask_n.symm]; exact hs.cnt
  have htb6 : (gSet L m db S (mk + Nat.toUInt32 1 + (mk + Nat.toUInt32 1) - Nat.toUInt32 1)).hp.get? tb =
      some (.arr (T.map encPtr)) := by
    simp only [gSet]; refine get?_wrB_arr (get?_wrB_arr ?_)
    simp [gAlloc, Heap.get?, hnbtb.symm, hs.blk]
  have hnbm : m.hp.get? m.next = none := hfr _ (Nat.le_refl _)
  have hhv6 : L.hvM (gSet L m db S (mk + Nat.toUInt32 1 + (mk + Nat.toUInt32 1) - Nat.toUInt32 1)) = L.hvM m := by
    funext a
    by_cases ea : a = m.next
    · subst ea
      have h1 : rdB m m.next L.hash = none := by simp [rdB, hnbm]
      have h2 : rdB (gSet L m db S (mk + Nat.toUInt32 1 + (mk + Nat.toUInt32 1) - Nat.toUInt32 1)) m.next L.hash
          = none := by
        simp only [rdB]
        rw [hsN.blk]; rfl
      simp only [Layout.hvM, h1, h2]
    · simp only [Layout.hvM, hrd6 _ _ ea hd.hash_tab hd.hash_mask]
  rw [← hhv6] at hreh
  refine rehash_loop hlkP hsN htb6 hnbtb (by rfl) (by rfl) (by rfl) (by rw [hmk, hs.len]) (by rfl) (by rfl)
    (by rw [hs.len]; exact hle)
    (fun y a hy => by
      obtain ⟨ka, -, hha⟩ := hrows a (hok.mem.mpr ⟨y, hy⟩)
      have ha : a ≠ m.next := fun e => by
        have := hfr.lt (show (m.hp.get? a).isSome by unfold rdB at hha; cases e2 : m.hp.get? a <;> simp_all)
        omega
      exact ⟨_, (hrd6 _ _ ha hd.hash_tab hd.hash_mask).trans hha⟩) hreh (fun iv pv => ?_)
  -- free(old)
  have hold' : (withTab (gSet L m db S (mk + Nat.toUInt32 1 + (mk + Nat.toUInt32 1) - Nat.toUInt32 1))
      m.next T').hp.get? tb = some (.arr (T.map encPtr)) := by
    show (Heap.set _ m.next _).get? tb = _; rw [Heap.get?_set_ne _ hnbtb]; exact htb6
  refine ex_cons (x_free (by rfl) hold') ?_
  suffices hP : ∀ G, gSet L m db S (mk + Nat.toUInt32 1 + (mk + Nat.toUInt32 1) - Nat.toUInt32 1) = G →
      L.Rep hf (gFree (withTab G m.next T') tb) db (2 * S) idx ∧
      (gFree (withTab G m.next T') tb).Fresh ∧
      (∀ a, a < m.next → a ≠ db → (∀ vs, m.hp.get? a ≠ some (.arr vs)) →
        (gFree (withTab G m.next T') tb).hp.get? a = m.hp.get? a) ∧
      (∀ a f w, rdB m a f = some w → f ≠ L.tab → f ≠ L.mask →
        rdB (gFree (withTab G m.next T') tb) a f = some w) ∧
      L.TabIs (gFree (withTab G m.next T') tb) db m.next ∧
      Writes (L.parFp m db) m (gFree (withTab G m.next T') tb) ∧
      Owns (L.parFp m db) m (gFree (withTab G m.next T') tb) from
    OrdList.TreeC.ex_nil ⟨rfl, hP _ rfl⟩
  intro G hG
  have hwG : Writes (L.parFp m db) m G := by
    rw [← hG]
    have wA : Writes (L.parFp m db) m (gAlloc L m S) :=
      (Writes.refl _ m).step (Nat.le_succ _) rfl (fun b hb _ => by
        simp [gAlloc, Heap.get?, Nat.ne_of_gt hb])
    exact (wA.wrB ⟨rfl, Or.inl rfl⟩ _).wrB ⟨rfl, Or.inr (Or.inl rfl)⟩ _
  rw [hG] at hsN htb6 hrd6 hhv6
  -- reading the final memory
  have hrdF : ∀ a f, a ≠ tb → rdB (gFree (withTab G m.next T') tb) a f = rdB G a f := fun a f ha =>
    (rdB_gFree ha).trans (rdB_withTab hsN.blk)
  have hGm : ∀ a f, a ≠ db → a ≠ m.next → rdB G a f = rdB m a f := by
    intro a f h1 h2; rw [← hG]; simp only [gSet]
    rw [rdB_wrB_ne_blk _ h1, rdB_wrB_ne_blk _ h1]; exact rdB_cons_ne h2
  have hrowne : ∀ a, a ∈ idx → a ≠ tb ∧ a ≠ m.next := by
    intro a ha
    obtain ⟨ka, hka, -⟩ := hrows a ha
    refine ⟨ne_tab_of_rdB hka hs.blk, fun e => ?_⟩
    have := hfr.lt (show (m.hp.get? a).isSome by unfold rdB at hka; cases e2 : m.hp.get? a <;> simp_all)
    omega
  have hrdR : ∀ a f, a ∈ idx → f ≠ L.tab → f ≠ L.mask →
      rdB (gFree (withTab G m.next T') tb) a f = rdB m a f := fun a f ha h1 h2 =>
    (hrdF a f (hrowne a ha).1).trans (hrd6 a f (hrowne a ha).2 h1 h2)
  have hdbtb : db ≠ tb := ne_tab_of_rdB hs.tab hs.blk
  refine ⟨⟨m.next, T', mk + Nat.toUInt32 1 + (mk + Nat.toUInt32 1) - Nat.toUInt32 1, n,
    ⟨by rw [hrdF _ _ hdbtb]; exact hsN.tab, ?_, by rw [hrdF _ _ hdbtb]; exact hsN.mask,
      by rw [hrdF _ _ hdbtb]; exact hsN.cnt, hsN.pow, hlen', hsN.maskv, hsN.nlt⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_,
      by show rdB _ db L.tab = _; rw [hrdF _ _ hdbtb]; exact hsN.tab, ?_, ?_⟩
  · show Heap.get? ((withTab G m.next T').hp.filter _) m.next = _
    rw [get?_filter_ne (Ne.symm hnbtb)]; exact withTab_get hsN.blk
  · refine hok'.congr (fun a ha => ?_)
    simp only [Layout.hvM, hrdR a _ ha hd.hash_tab hd.hash_mask]
  · intro a ha
    obtain ⟨ka, h1, h2⟩ := hrows a ha
    exact ⟨ka, by rw [hrdR a _ ha hd.key_tab hd.key_mask]; exact h1,
      by rw [hrdR a _ ha hd.hash_tab hd.hash_mask]; exact h2⟩
  · intro a ha; rw [hrdR a _ ha hd.inl_tab hd.inl_mask]; exact hinl a ha
  · intro x hx
    have hGn : G.next = m.next + 1 := by rw [← hG]; rfl
    have hx' : m.next + 1 ≤ x := by rw [← hGn]; exact hx
    show Heap.get? ((withTab G m.next T').hp.filter _) x = none
    rw [get?_filter_ne (by omega)]
    have : (withTab G m.next T').hp.get? x = none := by
      show (Heap.set _ m.next _).get? x = _
      rw [Heap.get?_set_ne _ (by omega), ← hG]; simp only [gSet]
      refine OrdList.TreeC.Lens.wrB_none (OrdList.TreeC.Lens.wrB_none ?_)
      simp only [gAlloc, Heap.get?]; rw [if_neg (by omega)]; exact hfr x (by omega)
    simp [this]
  · intro a ha hadb harr
    have hatb : a ≠ tb := fun e => harr _ (e ▸ hs.blk)
    show Heap.get? ((withTab G m.next T').hp.filter _) a = _
    rw [get?_filter_ne hatb]
    show (Heap.set _ m.next _).get? a = _
    rw [Heap.get?_set_ne _ (by omega), ← hG]; simp only [gSet]
    rw [get?_wrB_ne hadb, get?_wrB_ne hadb]
    simp only [gAlloc, Heap.get?]; rw [if_neg (by omega)]
  · intro a f w hw h1 h2
    have hatb : a ≠ tb := ne_tab_of_rdB hw hs.blk
    have han : a ≠ m.next := fun e => by
      have := hfr.lt (show (m.hp.get? a).isSome by unfold rdB at hw; cases e2 : m.hp.get? a <;> simp_all)
      omega
    rw [hrdF _ _ hatb, hrd6 _ _ han h1 h2]; exact hw
  · refine ((hwG.step (m'' := withTab G m.next T') (Nat.le_refl _) rfl (fun b hb _ => ?_)).step
      (m'' := gFree (withTab G m.next T') tb) (Nat.le_refl _) rfl (fun b _ hw => ?_))
    · show (Heap.set _ m.next _).get? b = _
      exact Heap.get?_set_ne _ (by omega) _
    · have hbt : b ≠ tb := fun e => hw (e ▸ hs.tab)
      exact get?_filter_ne (h := (withTab G m.next T').hp) hbt
  · intro b hb f
    have hbt : b = tb := by
      have h2 : rdB m db L.tab = some (.ptr ⟨.blk b, []⟩) := hb
      rw [hs.tab] at h2; cases h2; rfl
    subst hbt
    refine ⟨rdB_arr hs.blk f, ?_⟩
    simp only [rdB, gFree]; rw [get?_filter_self]; rfl

/-! ## The growing insert -/

theorem shr1_lt {mk n : UInt32} : decide (mk >>> Nat.toUInt32 1 < n) = decide (mk.toNat / 2 < n.toNat) := by
  rw [decide_eq_decide, UInt32.lt_iff_toNat_lt, UInt32.toNat_shiftRight]
  simp [Nat.shiftRight_eq_div_pow]

theorem insertGrow_frame (L : Layout) (m : Mem) (db o : Nat) (hv : UInt32) :
    buildFrame m L.insertGrowFn [encPtr (some db), encPtr (some o), .u32 hv] =
      .ok [(DB, encPtr (some db)), ("o", encPtr (some o)), ("hv", .u32 hv)] := rfl

/-- **The growing insert.** On an index of `S ≥ 2` slots, a row `o` not
indexed: if the table is half full (`(S - 1) / 2 < |idx|`) it doubles (the
allocation granted), then the row goes in. The index becomes `idx ++ [o]`
in `S'` slots; every block below the counter other than `o`, the parent and
the tables reads as it did. -/
theorem insertGrow_spec {L : Layout} {hf : UInt64 → UInt32} (hd : L.Distinct)
    (hlk : lookupFun prog (L.f "insert") = .ok L.insertGrowFn)
    (hlkG : lookupFun prog (L.f "grow") = .ok L.growFn)
    (hlkP : lookupFun prog (L.f "put") = .ok L.putFn)
    (hlkC : lookupFun prog (L.f "place") = .ok L.placeFn)
    {m : Mem} (hfr : m.Fresh) {db S : Nat} {idx : List Nat} (hr : L.Rep hf m db S idx)
    {o : Nat} {ko : UInt64} (hoi : o ∉ idx) (hko : rdB m o L.key = some (.u64 ko))
    (hoh : (rdB m o L.hash).isSome) (hol : (rdB m o L.inl).isSome) (hS2 : 2 ≤ S)
    (hgrow : (S - 1) / 2 < idx.length →
      2 * S ≤ L.tabLen ∧ 2 * S ≤ 2 ^ 31 ∧ m.al.grant m.ah ⟨L.tO, some (2 * S)⟩ = true)
    (dd : Nat) :
    ∃ m', callAt prog (dd + 2) m (L.f "insert") [encPtr (some db), encPtr (some o), .u32 (hf ko)] =
        .ok (m', none) ∧
      L.Rep hf m' db (if (S - 1) / 2 < idx.length then 2 * S else S) (idx ++ [o]) ∧ m'.Fresh ∧
      (∀ a f, a < m.next → a ≠ o → a ≠ db → (∀ vs, m.hp.get? a ≠ some (.arr vs)) → rdB m' a f = rdB m a f) ∧
      Writes (L.fp m db o) m m' ∧ Owns (L.fp m db o) m m' := by
  obtain ⟨tb, T, mk, n, hs, hok, -, -⟩ := id hr
  have hcnt : n.toNat = idx.length := hok.cnt
  have hon : o < m.next := hfr.lt (show (m.hp.get? o).isSome by
    unfold rdB at hko; cases e : m.hp.get? o <;> simp_all)
  have hlkC' : lookupFun prog (L.f "place") = .ok { L.insertFn with name := L.f "place" } := hlkC
  suffices h : ∃ m', callAt prog (dd + 2) m (L.f "insert") [encPtr (some db), encPtr (some o), .u32 (hf ko)] =
        .ok (m', none) ∧
      L.Rep hf m' db (if (S - 1) / 2 < idx.length then 2 * S else S) (idx ++ [o]) ∧
      (∀ a f, a < m.next → a ≠ o → a ≠ db → (∀ vs, m.hp.get? a ≠ some (.arr vs)) → rdB m' a f = rdB m a f) ∧
      Writes (L.fp m db o) m m' ∧ Owns (L.fp m db o) m m' by
    obtain ⟨m', hc, h1, h2, h3, h4⟩ := h
    exact ⟨m', hc, h1, (callAt_fresh hc).2 hfr, h2, h3, h4⟩
  refine callAt_none hlk (insertGrow_frame L m db o (hf ko)) rfl ?_
  simp only [Layout.insertGrowFn, Layout.fnD, Layout.blk, Layout.rd, Layout.g, Layout.pf, Layout.parVar,
    Layout.rvx, Layout.when, Layout.var, Layout.lu32, Layout.dbA]
  refine ex_whenB (ev_bin_ok (by decide) (by decide)
    (ev_bin_ok (by decide) (by decide) (ev_g hs.mask) (ev_lit_u32 _) (bin_shr_u32 _ _ (by decide)))
    (ev_g hs.cnt) rfl) (fun hb => ?_) (fun hb => ?_)
  · -- half full: grow, then place
    have hc : (S - 1) / 2 < idx.length := by
      have h1 := hb; rw [shr1_lt] at h1; have h2 := hs.maskv; simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h1; omega
    obtain ⟨htl, h31, hyes⟩ := hgrow hc
    obtain ⟨m1, hcG, hr1, -, hhp1, hfl1, htab1, hw1, ho1⟩ := grow_granted hd hlkG hlkP hfr hr htl h31 hyes dd
    obtain ⟨m2, hcP, hr2, hfr2⟩ := insert_spec hd hlkC' hr1 hoi
      (hfl1 _ _ _ hko hd.key_tab hd.key_mask)
      (by obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hoh; rw [hfl1 _ _ _ hw hd.hash_tab hd.hash_mask]; rfl)
      (by obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hol; rw [hfl1 _ _ _ hw hd.inl_tab hd.inl_mask]; rfl)
      (by have := hs.nlt; omega) (dd + 1)
    refine ex_call (d := dd + 1) (OrdList.TreeC.args1 (ev_var (by rfl))) hcG ?_
    refine ex_call (d := dd + 1) (OrdList.TreeC.args3 (ev_var (by rfl)) (ev_var (by rfl)) (ev_var (by rfl))) hcP ?_
    refine OrdList.TreeC.ex_nil ⟨rfl, ?_⟩
    rw [if_pos hc, Mem.toStore_toMem]
    have hoh1 : (rdB m1 o L.hash).isSome := by
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hoh; rw [hfl1 _ _ _ hw hd.hash_tab hd.hash_mask]; rfl
    have hol1 : (rdB m1 o L.inl).isSome := by
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hol; rw [hfl1 _ _ _ hw hd.inl_tab hd.inl_mask]; rfl
    obtain ⟨hw2, -⟩ := insert_writes hd hlkC' hr1 hoi hoh1 hol1 (by have := hs.nlt; omega) hcP
    have htb1 : ∀ b, L.TabIs m1 db b → b = m.next := fun b h => by
      have h' : rdB m1 db L.tab = some (.ptr ⟨.blk b, []⟩) := h
      rw [htab1] at h'; cases h'; rfl
    refine ⟨hr2, fun a f ha hao hadb harr => ?_, hw1.seq hw2 (L.parFp_le_fp m db o) (fun _ _ _ h => h)
      (fun b hb h => ?_), fun b hb f => ?_⟩
    · have h1 := hhp1 a ha hadb harr
      rw [hfr2 a f hao hadb (by rw [h1]; exact harr)]
      simp only [rdB, h1]
    · rcases h with h | h
      · have := htb1 b h
        omega
      · exact h.elim
    · -- the old table: freed by the grow, untouched by the place
      have hb' : (L.parFp m db).blk b := by rcases hb with hb | hb; exact hb; exact hb.elim
      obtain ⟨h0, h1⟩ := ho1 b hb' f
      refine ⟨h0, ?_⟩
      have hbn : b < m.next := by
        have := hfr.lt (show (m.hp.get? b).isSome by
          have h2 : rdB m db L.tab = some (.ptr ⟨.blk b, []⟩) := hb'
          obtain ⟨tb0, T0, mk0, n0, hs0, -⟩ := hr
          rw [hs0.tab] at h2; cases h2; rw [hs0.blk]; rfl)
        exact this
      have hnb : ¬ (L.fp m1 db o).blk b := by
        rintro (h | h)
        · have := htb1 b h; omega
        · exact h.elim
      have hag := hw2.2.2 b (Nat.lt_of_lt_of_le hbn hw1.1) hnb
      have hbo : b ≠ o := fun e => by
        subst e; obtain ⟨tb0, T0, mk0, n0, hs0, -⟩ := hr
        have h2 : rdB m db L.tab = some (.ptr ⟨.blk b, []⟩) := hb'
        rw [hs0.tab] at h2; cases h2; exact ne_tab_of_rdB hko hs0.blk rfl
      have hbdb : b ≠ db := fun e => by
        subst e; obtain ⟨tb0, T0, mk0, n0, hs0, -⟩ := hr
        have h2 : rdB m b L.tab = some (.ptr ⟨.blk b, []⟩) := hb'
        exact ne_tab_of_rdB h2 (by rw [hs0.tab] at h2; cases h2; exact hs0.blk) rfl
      have := OAgree.rd (f := f) (fun h => by
        rcases h with ⟨e, -⟩ | ⟨e, -⟩
        · exact hbdb e
        · exact hbo e) hag
      simp only [rdB] at h1 ⊢
      rw [← this]; exact h1
  · -- room: place
    have hc : ¬ (S - 1) / 2 < idx.length := by
      have h1 := hb; rw [shr1_lt] at h1; have h2 := hs.maskv; simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h1; omega
    obtain ⟨m2, hcP, hr2, hfr2⟩ := insert_spec hd hlkC' hr hoi hko hoh hol (by omega) (dd + 1)
    refine ex_call (d := dd + 1) (OrdList.TreeC.args3 (ev_var (by rfl)) (ev_var (by rfl)) (ev_var (by rfl))) hcP ?_
    refine OrdList.TreeC.ex_nil ⟨rfl, ?_⟩
    rw [if_neg hc, Mem.toStore_toMem]
    obtain ⟨hw2, ho2⟩ := insert_writes hd hlkC' hr hoi hoh hol (by omega) hcP
    exact ⟨hr2, fun a f _ hao hadb harr => hfr2 a f hao hadb harr, hw2, ho2⟩

/-! ## The first table -/

/-- The memory after `<pfx>_init`'s allocation. -/
def iAlloc (L : Layout) (m : Mem) : Mem :=
  { m with hp := (m.next, Value.arrOf 16 .null) :: m.hp, next := m.next + 1,
           ah := .alloc ⟨L.tO, some 16⟩ m.next :: m.ah }

def frInit (db t : Value) : Env := [(DB, db), ("t", t)]

theorem init_frame (L : Layout) (m : Mem) (db : Nat) :
    buildFrame m L.initFn [encPtr (some db)] = .ok (frInit (encPtr (some db)) .null) := rfl

theorem allocReq_16 (L : Layout) (σ : Store) (hk : 16 ≤ L.tabLen) :
    allocReq prog σ L.tTab (some (.lit 16)) = .ok (⟨L.tO, some 16⟩, Value.arrOf 16 .null) := by
  simp only [allocReq, evalIndex, Layout.tTab, bind, Except.bind, if_pos hk, zeroOfTy, Layout.tO]

/-- **The first table.** With the allocation of 16 slots granted, `<pfx>_init`
leaves an empty index of 16 slots; it writes the parent's table pointer,
mask and count, and adds the table's block, and nothing else. -/
theorem init_spec {L : Layout} {hf : UInt64 → UInt32} (hd : L.Distinct)
    (hlk : lookupFun prog (L.f "init") = .ok L.initFn) {m : Mem} (hfr : m.Fresh) {db : Nat}
    {w1 w2 w3 : Value} (h1 : rdB m db L.tab = some w1) (h2 : rdB m db L.mask = some w2)
    (h3 : rdB m db L.n = some w3) (htl : 16 ≤ L.tabLen)
    (hyes : m.al.grant m.ah ⟨L.tO, some 16⟩ = true) (dd : Nat) :
    ∃ m', callAt prog dd m (L.f "init") [encPtr (some db)] = .ok (m', none) ∧
      L.Rep hf m' db 16 [] ∧ m'.Fresh ∧
      (∀ a, a < m.next → a ≠ db → m'.hp.get? a = m.hp.get? a) ∧
      (∀ f, f ≠ L.tab → f ≠ L.mask → f ≠ L.n → rdB m' db f = rdB m db f) ∧
      Writes (L.dbFp db) m m' := by
  have hdbn : db < m.next := hfr.lt (by unfold rdB at h1; cases e : m.hp.get? db <;> simp_all)
  suffices h : ∃ m', callAt prog dd m (L.f "init") [encPtr (some db)] = .ok (m', none) ∧
      L.Rep hf m' db 16 [] ∧
      (∀ a, a < m.next → a ≠ db → m'.hp.get? a = m.hp.get? a) ∧
      (∀ f, f ≠ L.tab → f ≠ L.mask → f ≠ L.n → rdB m' db f = rdB m db f) ∧
      Writes (L.dbFp db) m m' by
    obtain ⟨m', hc, h1, h2⟩ := h
    exact ⟨m', hc, h1, (callAt_fresh hc).2 hfr, h2⟩
  refine callAt_none hlk (init_frame L m db) rfl ?_
  simp only [Layout.initFn, Layout.fnD, Layout.blk, Layout.set, Layout.var, Layout.rd, Layout.g,
    Layout.pf, Layout.parVar, Layout.rvx, Layout.when, Layout.eq, Layout.nullTab, Layout.lu32]
  refine ex_cons (x_alloc_some (by rfl) (allocReq_16 L _ htl) hyes) ?_
  change Ex _ _ _ ((iAlloc L m).toStore _) _
  refine ex_whenB (ev_bin_ok (by decide) (by decide) (ev_var (by rfl)) (ev_null _) rfl)
    (fun h => by cases h) (fun _ => ?_)
  -- the memory after the allocation
  generalize hA : iAlloc L m = A
  have hAdb : ∀ f, rdB A db f = rdB m db f := fun f => by rw [← hA]; exact rdB_cons_ne (Nat.ne_of_lt hdbn)
  have hAnb : A.hp.get? m.next = some (Value.arrOf 16 .null) := by rw [← hA]; simp [iAlloc, Heap.get?]
  have hAo : ∀ a, a ≠ m.next → A.hp.get? a = m.hp.get? a := fun a ha => by
    rw [← hA]; simp [iAlloc, Heap.get?, Ne.symm ha]
  refine ex_cons (x_set_pf (by rfl) ((hAdb _).trans h1) (ev_var (by rfl))) ?_
  have hm1 : rdB (wrB A db L.tab (.ptr ⟨.blk m.next, []⟩)) db L.mask = some w2 := by
    rw [rdB_wrB_ne_fld _ _ _ hd.tab_mask.symm, hAdb]; exact h2
  refine ex_cons (x_set_pf (by rfl) hm1 (ev_lit_u32 _)) ?_
  have hn1 : rdB (wrB (wrB A db L.tab (.ptr ⟨.blk m.next, []⟩)) db L.mask (.u32 (Nat.toUInt32 15))) db L.n
      = some w3 := by
    rw [rdB_wrB_ne_fld _ _ _ hd.mask_n.symm, rdB_wrB_ne_fld _ _ _ hd.tab_n.symm, hAdb]; exact h3
  refine ex_cons (x_set_pf (by rfl) hn1 (ev_lit_u32 _)) ?_
  refine OrdList.TreeC.ex_nil ⟨rfl, ?_⟩
  rw [Mem.toStore_toMem]
  have hne : db ≠ m.next := Nat.ne_of_lt hdbn
  refine ⟨⟨m.next, List.replicate 16 none, Nat.toUInt32 15, Nat.toUInt32 0,
    ⟨?_, ?_, ?_, ?_, ⟨4, by decide, rfl⟩, by simp, rfl, by decide⟩,
    by simpa using Hash.hashOK_empty (S := 16) (by decide) _, by simp, by simp⟩, ?_, ?_, ?_⟩
  · rw [rdB_wrB_ne_fld _ _ _ hd.tab_n, rdB_wrB_ne_fld _ _ _ hd.tab_mask]
    exact rdB_wrB_self ((hAdb _).trans h1) _
  · refine get?_wrB_arr (get?_wrB_arr (get?_wrB_arr ?_))
    rw [hAnb]; simp [Value.arrOf, List.map_replicate, OrdList.TreeC.encPtr]
  · rw [rdB_wrB_ne_fld _ _ _ hd.mask_n]; exact rdB_wrB_self hm1 _
  · exact rdB_wrB_self hn1 _
  · intro a ha hadb
    rw [get?_wrB_ne hadb, get?_wrB_ne hadb, get?_wrB_ne hadb, hAo _ (by omega)]
  · intro f e1 e2 e3
    rw [rdB_wrB_ne_fld _ _ _ e3, rdB_wrB_ne_fld _ _ _ e2, rdB_wrB_ne_fld _ _ _ e1, hAdb]
  · have wA : Writes (L.dbFp db) m A := by
      rw [← hA]
      exact (Writes.refl _ m).step (Nat.le_succ _) rfl (fun b hb _ => by
        simp [iAlloc, Heap.get?, Nat.ne_of_gt hb])
    exact ((wA.wrB ⟨rfl, Or.inl rfl⟩ _).wrB ⟨rfl, Or.inr (Or.inl rfl)⟩ _).wrB ⟨rfl, Or.inr (Or.inr rfl)⟩ _
