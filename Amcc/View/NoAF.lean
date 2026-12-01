import Amcc.Gen.XrefIx
import Amcc.Gen.XrefBheap
import Amcc.Gen.XrefOhash

/-!
# Allocator-Free (`stmtNoAF`) Preservation Helpers (`Amcc.View.NoAF`)

Pure C-subset lemmas proving that statements without `.alloc`/`.free` preserve
`(al, ah, next)`, plus the four reserved-insert `noAF` lemmas (`Ohash`, `Thash`,
`ThashNu`, `Bheap`). Kept below `Amcc.View.Ix` so both `VIx` (for backing-block
preservation under reserved insert) and `Amcc.View.GStore*` can share them.
-/

set_option maxHeartbeats 800000

namespace Amcc.View.ExactAlloc

open CSubset Amcc.Logic Amcc.Gen Amcc.Exec

theorem forLoop_inv {B : CSubset.Store → Except Err (CSubset.Store × Outcome)}
    {x : Ident} {P : CSubset.Store → CSubset.Store → Prop}
    (htrans : ∀ a b c, P a b → P b c → P a c)
    (hset : ∀ σ v, P σ (σ.setLocal x v))
    (hstep : ∀ σ σ' o, B σ = .ok (σ', o) → P σ σ') :
    ∀ (n i : Nat) (σ σ' : CSubset.Store) (o : Outcome),
      forLoop B x i n σ = .ok (σ', o) → P σ σ'
  | 0, _, σ, _, _, h => by cases h; exact hset σ _
  | n + 1, i, σ, σ', o, h => by
    simp only [forLoop, bind, Except.bind] at h
    cases h1 : B (σ.setLocal x (.u32 (UInt32.ofNat i))) with
    | error _ => rw [h1] at h; cases h
    | ok r1 =>
      rw [h1] at h
      obtain ⟨σ1, o1⟩ := r1
      have hp1 : P σ σ1 := htrans _ _ _ (hset σ _) (hstep _ _ _ h1)
      cases o1 with
      | normal => exact htrans _ _ _ hp1 (forLoop_inv htrans hset hstep n (i + 1) σ1 σ' o h)
      | ret _ => cases h; exact hp1

theorem forLoopW_inv {B : CSubset.Store → Except Err (CSubset.Store × Outcome)}
    {g : Expr} {x : Ident} {P : CSubset.Store → CSubset.Store → Prop}
    (htrans : ∀ a b c, P a b → P b c → P a c)
    (hset : ∀ σ v, P σ (σ.setLocal x v))
    (hstep : ∀ σ σ' o, B σ = .ok (σ', o) → P σ σ') :
    ∀ (n i : Nat) (σ σ' : CSubset.Store) (o : Outcome),
      forLoopW B g x i n σ = .ok (σ', o) → P σ σ'
  | 0, _, σ, _, _, h => by cases h; exact hset σ _
  | n + 1, i, σ, σ', o, h => by
    simp only [forLoopW, bind, Except.bind] at h
    cases hg : evalExpr (σ.setLocal x (.u32 (UInt32.ofNat i))) g with
    | error _ => rw [hg] at h; cases h
    | ok vg =>
      rw [hg] at h
      cases vg with
      | bool b =>
        cases b with
        | false => cases h; exact hset σ _
        | true =>
          cases h1 : B (σ.setLocal x (.u32 (UInt32.ofNat i))) with
          | error _ => rw [h1] at h; cases h
          | ok r1 =>
            rw [h1] at h
            obtain ⟨σ1, o1⟩ := r1
            have hp1 : P σ σ1 := htrans _ _ _ (hset σ _) (hstep _ _ _ h1)
            cases o1 with
            | normal => exact htrans _ _ _ hp1 (forLoopW_inv htrans hset hstep n (i + 1) σ1 σ' o h)
            | ret _ => cases h; exact hp1
      | _ => cases h

theorem writePath_alloc_eq {σ σ' : CSubset.Store} {P : Path} {v : Value}
    (h : σ.writePath P v = some σ') :
    σ'.al = σ.al ∧ σ'.ah = σ.ah ∧ σ'.next = σ.next := by
  simp only [CSubset.Store.writePath] at h
  cases hr : σ.rootVal P.root with
  | none => simp [hr] at h
  | some rv =>
    simp only [hr] at h
    cases hs : rv.setPath P.steps v with
    | none => simp [hs] at h
    | some rv' =>
      simp only [hs, Option.some.injEq] at h
      subst h
      cases P.root <;> exact ⟨rfl, rfl, rfl⟩

theorem writeLoc_alloc_eq {σ σ' : CSubset.Store} {loc : Loc} {v : Value}
    (h : writeLoc σ loc v = .ok σ') :
    σ'.al = σ.al ∧ σ'.ah = σ.ah ∧ σ'.next = σ.next := by
  cases loc with
  | lcl x =>
    simp only [writeLoc] at h
    cases hget : σ.getLocal x with
    | none => rw [hget] at h; cases h
    | some _ => rw [hget] at h; cases h; exact ⟨rfl, rfl, rfl⟩
  | glb P =>
    simp only [writeLoc] at h
    split at h
    · cases h
    · cases hw : σ.writePath P v with
      | none => rw [hw] at h; cases h
      | some σ1 => rw [hw] at h; cases h; exact writePath_alloc_eq hw

/-- Every `execAt` step keeps the allocator oracle `al` fixed. -/
theorem execAt_al {p : Program}
    {cc : Stmt → CSubset.Store → Except Err (CSubset.Store × Outcome)}
    (hcc : ∀ s σ σ' o, cc s σ = .ok (σ', o) → σ'.al = σ.al) :
    ∀ {s : Stmt} {σ σ' : CSubset.Store} {o : Outcome},
      execAt p cc s σ = .ok (σ', o) → σ'.al = σ.al
  | .skip, _, _, _, h => by cases h; rfl
  | .trap _, _, _, _, h => by cases h
  | .ret none, _, _, _, h => by cases h; rfl
  | .ret (some e), σ, σ', o, h => by
    obtain ⟨_, _, h⟩ := bindOk h; cases h; rfl
  | .assign l e, σ, σ', o, h => by
    obtain ⟨loc, _, h⟩ := bindOk h
    obtain ⟨v, _, h⟩ := bindOk h
    obtain ⟨σ1, hw, h⟩ := bindOk h
    cases h; exact (writeLoc_alloc_eq hw).1
  | .seq a b, σ, σ', o, h => by
    obtain ⟨⟨σ1, o1⟩, ha, h⟩ := bindOk h
    have h1 := execAt_al hcc ha
    cases o1 with
    | normal => exact (execAt_al hcc h).trans h1
    | ret _ => cases h; exact h1
  | .cond e a b, σ, σ', o, h => by
    obtain ⟨v, _, h⟩ := bindOk h
    cases v with
    | bool bv => cases bv <;> exact execAt_al hcc h
    | _ => cases h
  | .forN x b body, σ, σ', o, h => by
    obtain ⟨n, _, h⟩ := bindOk h
    exact forLoop_inv (P := fun a b => b.al = a.al)
      (fun _ _ _ h1 h2 => h2.trans h1) (fun _ _ => rfl)
      (fun _ _ _ hs => execAt_al hcc hs) n 0 σ σ' o h
  | .forW x b g body, σ, σ', o, h => by
    obtain ⟨n, _, h⟩ := bindOk h
    exact forLoopW_inv (P := fun a b => b.al = a.al)
      (fun _ _ _ h1 h2 => h2.trans h1) (fun _ _ => rfl)
      (fun _ _ _ hs => execAt_al hcc hs) n 0 σ σ' o h
  | .call dst f args, σ, σ', o, h => by
    obtain ⟨fd, _, h⟩ := bindOk h
    obtain ⟨vs, _, h⟩ := bindOk h
    obtain ⟨fr, _, h⟩ := bindOk h
    obtain ⟨⟨σ1, o1⟩, hc, h⟩ := bindOk h
    have h1 : σ1.al = σ.al := hcc fd.body (σ.toMem.toStore fr) σ1 o1 hc
    cases dst with
    | none => cases h; exact h1
    | some x =>
      cases o1 with
      | normal => cases h
      | ret rv =>
        cases rv with
        | none => cases h
        | some v =>
          obtain ⟨σ2, hw, h⟩ := bindOk h
          cases h; exact (writeLoc_alloc_eq hw).1.trans h1
  | .host dst f args, σ, σ', o, h => by
    obtain ⟨vs, _, h⟩ := bindOk h
    cases hr : σ.host.reply f vs σ.tr with
    | trap _ | stuck => simp [hr] at h
    | ret rv =>
      simp only [hr] at h
      cases dst with
      | none => cases h; rfl
      | some x =>
        cases rv with
        | none => cases h
        | some v =>
          obtain ⟨σ2, hw, h⟩ := bindOk h
          cases h; exact (writeLoc_alloc_eq hw).1
  | .alloc x t n, σ, σ', o, h => by
    obtain ⟨⟨r, v⟩, _, h⟩ := bindOk h
    dsimp only at h
    split at h
    · obtain ⟨σ2, hw, h⟩ := bindOk h
      cases h; exact (writeLoc_alloc_eq hw).1
    · obtain ⟨σ2, hw, h⟩ := bindOk h
      cases h; exact (writeLoc_alloc_eq hw).1
  | .free x t, σ, σ', o, h => by
    dsimp only [execAt] at h
    cases hg : σ.getLocal x with
    | none => simp [hg] at h
    | some v =>
      simp only [hg] at h
      cases v with
      | ptr P =>
        cases P with
        | mk rt st =>
          cases rt with
          | blk b =>
            cases st with
            | nil =>
              cases hhp : σ.hp.get? b with
              | none => simp [hhp] at h
              | some _ => simp only [hhp, Except.ok.injEq, Prod.mk.injEq] at h; cases h.1; rfl
            | cons _ _ => cases h
          | glob _ | ro _ => cases h
      | _ => cases h

theorem execStmt_al {p : Program} :
    ∀ {d : Nat} {s : Stmt} {σ σ' : CSubset.Store} {o : Outcome},
      execStmt p d s σ = .ok (σ', o) → σ'.al = σ.al
  | 0, _, _, _, _, h => execAt_al (fun _ _ _ _ hc => by cases hc) h
  | d + 1, _, _, _, _, h => execAt_al (fun _ _ _ _ hc => execStmt_al hc) h

/-- Every `callAt` preserves the allocator oracle `m.al`. -/
theorem callAt_al {p : Program} {d : Nat} {m m' : Mem} {f : Ident} {vs : List Value} {r : Option Value}
    (h : callAt p d m f vs = .ok (m', r)) : m'.al = m.al := by
  obtain ⟨_, _, _, _, _, _, h3, rfl, _⟩ := callAt_inv h
  exact execStmt_al h3

/-- Syntactic check: `s` contains no `.alloc`, no `.free`, and every `.call` targets a function in `okCall`. -/
def stmtNoAF (okCall : Ident → Bool) : Stmt → Bool
  | .seq a b      => stmtNoAF okCall a && stmtNoAF okCall b
  | .cond _ a b   => stmtNoAF okCall a && stmtNoAF okCall b
  | .forN _ _ b   => stmtNoAF okCall b
  | .forW _ _ _ b => stmtNoAF okCall b
  | .call _ f _   => okCall f
  | .alloc _ _ _  => false
  | .free _ _     => false
  | _             => true

@[simp] theorem stmtNoAF_block (okCall : Ident → Bool) : ∀ ss : List Stmt,
    stmtNoAF okCall (Stmt.block ss) = ss.all (stmtNoAF okCall)
  | [] => rfl
  | [s] => by simp [Stmt.block]
  | s :: t :: rest => by
    change stmtNoAF okCall (.seq s (Stmt.block (t :: rest))) = _
    simp only [stmtNoAF, List.all_cons, stmtNoAF_block okCall (t :: rest)]

@[simp] theorem stmtNoAF_blk (okCall : Ident → Bool) (ss : List Stmt) :
    stmtNoAF okCall (blk ss) = ss.all (stmtNoAF okCall) := stmtNoAF_block okCall ss

theorem execAt_noAF {p : Program} {okCall : Ident → Bool}
    {cc : Stmt → CSubset.Store → Except Err (CSubset.Store × Outcome)}
    (hcc : ∀ f fd, okCall f = true → lookupFun p f = .ok fd →
      ∀ σ σ' o, cc fd.body σ = .ok (σ', o) → σ'.al = σ.al ∧ σ'.ah = σ.ah ∧ σ'.next = σ.next) :
    ∀ {s : Stmt} {σ σ' : CSubset.Store} {o : Outcome},
      stmtNoAF okCall s = true → execAt p cc s σ = .ok (σ', o) →
      σ'.al = σ.al ∧ σ'.ah = σ.ah ∧ σ'.next = σ.next
  | .skip, _, _, _, _, h => by cases h; exact ⟨rfl, rfl, rfl⟩
  | .trap _, _, _, _, _, h => by cases h
  | .ret none, _, _, _, _, h => by cases h; exact ⟨rfl, rfl, rfl⟩
  | .ret (some e), σ, _, _, _, h => by
    obtain ⟨_, _, h⟩ := bindOk h; cases h; exact ⟨rfl, rfl, rfl⟩
  | .assign l e, σ, _, _, _, h => by
    obtain ⟨loc, _, h⟩ := bindOk h
    obtain ⟨v, _, h⟩ := bindOk h
    obtain ⟨σ1, hw, h⟩ := bindOk h
    cases h; exact writeLoc_alloc_eq hw
  | .seq a b, σ, _, _, hno, h => by
    simp only [stmtNoAF, Bool.and_eq_true] at hno
    obtain ⟨⟨σ1, o1⟩, ha, h⟩ := bindOk h
    have h1 := execAt_noAF hcc hno.1 ha
    cases o1 with
    | normal =>
      have h2 := execAt_noAF hcc hno.2 h
      exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩
    | ret _ => cases h; exact h1
  | .cond e a b, σ, _, _, hno, h => by
    simp only [stmtNoAF, Bool.and_eq_true] at hno
    obtain ⟨v, _, h⟩ := bindOk h
    cases v with
    | bool bv =>
      cases bv with
      | false => exact execAt_noAF hcc hno.2 h
      | true => exact execAt_noAF hcc hno.1 h
    | _ => cases h
  | .forN x b body, σ, σ', o, hno, h => by
    simp only [stmtNoAF] at hno
    obtain ⟨n, _, h⟩ := bindOk h
    exact forLoop_inv (P := fun a b => b.al = a.al ∧ b.ah = a.ah ∧ b.next = a.next)
      (fun _ _ _ h1 h2 => ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩)
      (fun _ _ => ⟨rfl, rfl, rfl⟩)
      (fun _ _ _ hs => execAt_noAF hcc hno hs) n 0 σ σ' o h
  | .forW x b g body, σ, σ', o, hno, h => by
    simp only [stmtNoAF] at hno
    obtain ⟨n, _, h⟩ := bindOk h
    exact forLoopW_inv (P := fun a b => b.al = a.al ∧ b.ah = a.ah ∧ b.next = a.next)
      (fun _ _ _ h1 h2 => ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩)
      (fun _ _ => ⟨rfl, rfl, rfl⟩)
      (fun _ _ _ hs => execAt_noAF hcc hno hs) n 0 σ σ' o h
  | .call dst f args, σ, _, _, hno, h => by
    simp only [stmtNoAF] at hno
    obtain ⟨fd, hlk, h⟩ := bindOk h
    obtain ⟨vs, _, h⟩ := bindOk h
    obtain ⟨fr, _, h⟩ := bindOk h
    obtain ⟨⟨σ1, o1⟩, hc, h⟩ := bindOk h
    have h1 := hcc f fd hno hlk (σ.toMem.toStore fr) σ1 o1 hc
    cases dst with
    | none => cases h; exact h1
    | some x =>
      cases o1 with
      | normal => cases h
      | ret rv =>
        cases rv with
        | none => cases h
        | some v =>
          obtain ⟨σ2, hw, h⟩ := bindOk h
          cases h
          have h2 := writeLoc_alloc_eq hw
          exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩
  | .host dst f args, σ, _, _, _, h => by
    obtain ⟨vs, _, h⟩ := bindOk h
    cases hr : σ.host.reply f vs σ.tr with
    | trap _ | stuck => simp [hr] at h
    | ret rv =>
      simp only [hr] at h
      cases dst with
      | none => cases h; exact ⟨rfl, rfl, rfl⟩
      | some x =>
        cases rv with
        | none => cases h
        | some v =>
          obtain ⟨σ2, hw, h⟩ := bindOk h
          cases h; exact writeLoc_alloc_eq (σ := { σ with tr := σ.tr ++ [(f, vs)] }) hw
  | .alloc _ _ _, _, _, _, hno, _ => by cases hno
  | .free _ _, _, _, _, hno, _ => by cases hno

theorem execStmt_noAF_closed {p : Program} {okCall : Ident → Bool}
    (hclosed : ∀ f fd, okCall f = true → lookupFun p f = .ok fd → stmtNoAF okCall fd.body = true) :
    ∀ {d : Nat} {s : Stmt} {σ σ' : CSubset.Store} {o : Outcome},
      stmtNoAF okCall s = true → execStmt p d s σ = .ok (σ', o) →
      σ'.al = σ.al ∧ σ'.ah = σ.ah ∧ σ'.next = σ.next
  | 0, _, _, _, _, hno, h => execAt_noAF (fun _ _ _ _ _ _ _ hc => by cases hc) hno h
  | d + 1, _, _, _, _, hno, h =>
    execAt_noAF (fun f fd hok hlk _ _ _ hc => execStmt_noAF_closed hclosed (hclosed f fd hok hlk) hc) hno h

/-- Any call inside a closed set of alloc-free/free-free functions preserves `(al, ah, next)`. -/
theorem callAt_noAF_closed {p : Program} {okCall : Ident → Bool}
    (hclosed : ∀ f fd, okCall f = true → lookupFun p f = .ok fd → stmtNoAF okCall fd.body = true)
    {d : Nat} {m m' : Mem} {f : Ident} {vs : List Value} {r : Option Value}
    (hf : okCall f = true) (h : callAt p d m f vs = .ok (m', r)) :
    m'.al = m.al ∧ m'.ah = m.ah ∧ m'.next = m.next := by
  obtain ⟨fd, _, _, _, hlk, _, h3, rfl, _⟩ := callAt_inv h
  exact execStmt_noAF_closed hclosed (hclosed f fd hf hlk) h3

end Amcc.View.ExactAlloc

namespace Amcc.View.GStore

open CSubset Amcc.Logic Amcc.Gen Amcc.Exec Amcc.View.ExactAlloc

/-- Helper: `wrP` preserves `m.next`. -/
theorem wrP_next_eq (m : Mem) (q : Path) (f : Ident) (w : Value) :
    (wrP m q f w).next = m.next := by
  unfold wrP
  split
  · rename_i σ h
    simp only [Store.writePath] at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h
        cases (fldPath q f).root <;> simp [Store.setRoot, Store.toMem, Mem.toStore]
  · rfl

/-- When `Ohash` already has `2 * (len + 1) ≤ slots_n`, `InsertMaybe` preserves `(al, ah, next)`. -/
theorem ohash_insert_noAF {p : Program} {t : OhashC.Oh}
    (hv : t.Valid) (hz : t.SlotZero p)
    (hlkI : lookupFun p (t.c.fn "InsertMaybe") = .ok (Ohash.insertMaybeDef t.c t.key))
    (hlkH : lookupFun p (t.c.fn "Hash") = .ok (Thash.hashDef t.c t.kt))
    (hlkR : lookupFun p (t.c.fn "Reserve") = .ok (Ohash.reserveDef t.c))
    (hlkA : lookupFun p (t.c.fn "AbsReserve") = .ok (Ohash.absReserveDef t.c))
    {m m' : Mem} {o q : Path} {rs : List Path} {r : Option Value} {d : Nat}
    (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (hfresh : m.Fresh)
    (hq : q ∉ rs) (hrdy : t.Ready m q) (hsep : Rbtree.SepOn o (q :: rs)) (hcap : rs.length + 3 < 2 ^ 29)
    {S : UInt32} (hsN : rdP m o t.sN = some (.u32 S)) (hroom : 2 * (rs.length + 1) ≤ S.toNat)
    (hc : callAt p (d + 2) m (t.c.fn "InsertMaybe") (argsV t.c o ++ [.ptr q]) = .ok (m', r)) :
    m'.al = m.al ∧ m'.ah = m.ah ∧ m'.next = m.next := by
  have hd := hv.distinct
  have hsn := t.hv_not_slot
  have hg := t.rep_glob hr hown
  obtain ⟨hinl, hhvS, kvq, hkvq, hdq⟩ := hrdy
  have hSq : ∀ x, x ∈ rs → Sep q x := fun x hx => hsep q x (Or.inr (by simp)) (Or.inr (by simp [hx]))
  have hSoq : Sep o q := hsep o q (Or.inl rfl) (Or.inr (by simp))
  have hqne : ∀ x ∈ rs, x ≠ q := fun x hx e => hq (e ▸ hx)
  have hnotpar : ∀ f, f ∈ t.rowFields → f ∉ t.parFields := fun f hf h' => hd.row_par f hf f h' rfl
  have hfr := frame_fnPV (c := t.c) (m := m) hown hg (op := "InsertMaybe") (ps := [("row", t.c.eT)])
    (r := some (.scalar .bool)) (ls := t.insLs) (body := t.insertSS)
    (by unfold OhashC.Oh.insertSS OhashC.Oh.insSS FieldCtx.args; cases t.c.glob <;> rfl)
    (by
      intro ld hld
      simp only [OhashC.Oh.insLs, List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := [.ptr q]) rfl
  change buildFrame m (Ohash.insertMaybeDef t.c t.key) (argsV t.c o ++ [.ptr q]) = _ at hfr
  generalize hloc : frameOfV t.c o [("row", t.c.eT)] [.ptr q] t.insLs = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by rw [← hloc]; simp only [OhashC.Oh.insLs]; oh_get hown
  have hrow : loc0.get? "row" = some (.ptr q) := by rw [← hloc]; simp only [OhashC.Oh.insLs]; oh_get hown
  have hret0 : loc0.get? "_ret" = some (.bool false) := by rw [← hloc]; simp only [OhashC.Oh.insLs]; oh_get hown
  have hh0 : loc0.get? "_h" = some (.u32 0) := by rw [← hloc]; simp only [OhashC.Oh.insLs]; oh_get hown
  simp only [callAt, hlkI, hfr, bind, Except.bind] at hc
  cases hex : execStmt p (d + 2) (Ohash.insertMaybeDef t.c t.key).body (m.toStore loc0) with
  | error _ => rw [hex] at hc; cases hc
  | ok res =>
    rw [hex] at hc
    obtain ⟨σf, outf⟩ := res
    have hmf : σf.toMem = m' := by
      cases outf <;> (simp only [Except.ok.injEq, Prod.mk.injEq] at hc; exact hc.1)
    rw [← hmf]
    change execAt p (execStmt p (d + 1))
      (.seq (Amcc.Gen.set (lv "_ret") (bl true))
        (.seq (when (lnot (rf "row" (Ohash.inF t.c)))
          (callTo "_h" (t.c.fn "Hash") [rf "row" t.key] ::
           Amcc.Gen.set (fx "row" (Ohash.hashF t.c)) (rv "_h") ::
           when (le (t.c.rpf "slots_n") (add (t.c.rpf "n") (t.c.rpf "n"))) [call (t.c.fn "Reserve") (t.c.args ++ [u32l 1])] ::
           [ Amcc.Gen.set (lv "_m") (sub (t.c.rpf "slots_n") (u32l 1))
           , Amcc.Gen.set (lv "_s") (t.c.rpf "slots")
           , Amcc.Gen.set (lv "_i") (.bin .band (rv "_h") (rv "_m"))
           , Amcc.Gen.set (lv "_e") (.rd (Ohash.rowAt "_s" "_i"))
           , Amcc.Gen.set (lv "_bd") (add (t.c.rpf "n") (u32l 1))
           , loopW "_it" (.var "_bd") (Ohash.probeG t.c t.key "_h" (rf "row" t.key)) Ohash.stepSS
           , when (notNull "_e" t.c.elem) [Amcc.Gen.set (lv "_ret") (bl false)]
           , when (rv "_ret")
             [ Amcc.Gen.set (Ohash.rowAt "_s" "_i") (rv "row")
             , Amcc.Gen.set (Ohash.hcAt "_s" "_i") (rv "_h")
             , Amcc.Gen.set (fx "row" (Ohash.inF t.c)) (bl true)
             , Amcc.Gen.set (t.c.pf "n") (add (t.c.rpf "n") (u32l 1)) ] ]))
          (ret (rv "_ret")))) (m.toStore loc0) = .ok (σf, outf) at hex
    rw [execAt_seq'] at hex
    have hx1 : execAt p (execStmt p (d + 1)) (Amcc.Gen.set (lv "_ret") (bl true)) (m.toStore loc0) =
        .ok (m.toStore (loc0.set "_ret" (.bool true)), .normal) :=
      x_set_var (p := p) (c := execStmt p (d + 1)) hret0 rfl
    rw [hx1] at hex; simp only [bind, Except.bind] at hex
    generalize hl1 : loc0.set "_ret" (.bool true) = loc1 at hex
    have h1 : ∀ y, y ≠ "_ret" → loc1.get? y = loc0.get? y := fun y hy => by rw [← hl1, Env.get?_set_ne _ hy]
    have h1row : loc1.get? "row" = some (.ptr q) := by rw [h1 _ (by decide)]; exact hrow
    have h1par : loc1.get? "parent" = some (.ptr o) := by rw [h1 _ (by decide)]; exact hpar
    have h1h : loc1.get? "_h" = some (.u32 0) := by rw [h1 _ (by decide)]; exact hh0
    rw [execAt_seq'] at hex
    obtain ⟨⟨σw, outw⟩, hxw, hexRet⟩ := bindOk hex
    have hflag : evalExpr (m.toStore loc1) (lnot (rf "row" (Ohash.inF t.c))) = .ok (.bool true) :=
      ev_lnot (ev_pq h1row hinl)
    simp only [when, Stmt.when, execAt, hflag, bind, Except.bind] at hxw
    change execAt p (execStmt p (d + 1))
      (.seq (callTo "_h" (t.c.fn "Hash") [rf "row" t.key])
        (.seq (Amcc.Gen.set (fx "row" (Ohash.hashF t.c)) (rv "_h"))
          (.seq (when (le (t.c.rpf "slots_n") (add (t.c.rpf "n") (t.c.rpf "n"))) [call (t.c.fn "Reserve") (t.c.args ++ [u32l 1])])
            (blk [ Amcc.Gen.set (lv "_m") (sub (t.c.rpf "slots_n") (u32l 1))
                 , Amcc.Gen.set (lv "_s") (t.c.rpf "slots")
                 , Amcc.Gen.set (lv "_i") (.bin .band (rv "_h") (rv "_m"))
                 , Amcc.Gen.set (lv "_e") (.rd (Ohash.rowAt "_s" "_i"))
                 , Amcc.Gen.set (lv "_bd") (add (t.c.rpf "n") (u32l 1))
                 , loopW "_it" (.var "_bd") (Ohash.probeG t.c t.key "_h" (rf "row" t.key)) Ohash.stepSS
                 , when (notNull "_e" t.c.elem) [Amcc.Gen.set (lv "_ret") (bl false)]
                 , when (rv "_ret")
                   [ Amcc.Gen.set (Ohash.rowAt "_s" "_i") (rv "row")
                   , Amcc.Gen.set (Ohash.hcAt "_s" "_i") (rv "_h")
                   , Amcc.Gen.set (fx "row" (Ohash.inF t.c)) (bl true)
                   , Amcc.Gen.set (t.c.pf "n") (add (t.c.rpf "n") (u32l 1)) ] ]))))
      (m.toStore loc1) = .ok (σw, outw) at hxw
    rw [execAt_seq'] at hxw
    have hx2 : execAt p (execStmt p (d + 1)) (callTo "_h" (t.c.fn "Hash") [rf "row" t.key]) (m.toStore loc1) =
        .ok (m.toStore (loc1.set "_h" (.u32 (ThashC.hashV kvq))), .normal) :=
      x_call_some (p := p) (d := d + 1) (m := m) (loc := loc1) (x := "_h") h1h
        (args1 (ev_pq h1row hkvq)) (ThashC.hash_call hlkH hdq m (d + 1))
    rw [hx2] at hxw; simp only [bind, Except.bind] at hxw
    generalize hl2 : loc1.set "_h" (.u32 (ThashC.hashV kvq)) = loc2 at hxw
    have h2 : ∀ y, y ≠ "_h" → loc2.get? y = loc1.get? y := fun y hy => by rw [← hl2, Env.get?_set_ne _ hy]
    have h2h : loc2.get? "_h" = some (.u32 (ThashC.hashV kvq)) := by rw [← hl2, Env.get?_set_self, h1h]; rfl
    have h2row : loc2.get? "row" = some (.ptr q) := by rw [h2 _ (by decide)]; exact h1row
    have h2par : loc2.get? "parent" = some (.ptr o) := by rw [h2 _ (by decide)]; exact h1par
    rw [execAt_seq'] at hxw
    obtain ⟨hv0, hhv0⟩ := Option.isSome_iff_exists.mp hhvS
    have hx3 : execAt p (execStmt p (d + 1)) (Amcc.Gen.set (fx "row" (Ohash.hashF t.c)) (rv "_h")) (m.toStore loc2) =
        .ok ((wrP m q t.hv (.u32 (ThashC.hashV kvq))).toStore loc2, .normal) :=
      x_set_pq (p := p) (c := execStmt p (d + 1)) h2row hhv0 (ev_var h2h)
    rw [hx3] at hxw; simp only [bind, Except.bind] at hxw
    generalize hm1 : wrP m q t.hv (.u32 (ThashC.hashV kvq)) = m1 at hxw
    have hqbk : ∀ b, rdP m o t.sE = some (.ptr ⟨.blk b, []⟩) → q.root ≠ .blk b := fun b hb =>
      t.out_slots hr hsn hb (by rw [hhv0]; rfl)
    have hr1 : t.Rep m1 o rs := t.rep_frame hr (fun r hfp => by
      rw [← hm1]
      refine readMem_wrP_of ?_
      rcases hfp with ⟨f, hf, rfl⟩ | ⟨x, f, hx, hf, rfl⟩ | ⟨b, hb, s, rfl⟩
      · exact ThashC.fld_nov hSoq.symm (fun _ e => hnotpar t.hv (by simp [OhashC.Oh.rowFields]) (e ▸ hf))
      · exact ThashC.fld_nov (hSq x hx) (fun e => absurd e.symm (hqne x hx))
      · simp [Path.overlaps, fldPath, hqbk b hb])
    have hfresh1 : m1.Fresh := by rw [← hm1]; exact ThashC.wrP_fresh hfresh _ _ _
    have hsN1 : rdP m1 o t.sN = some (.u32 S) := by
      rw [← hm1, OhashC.Ins.rdP_wrP_other hSoq.symm
        (fun _ e => hnotpar t.hv (by simp [OhashC.Oh.rowFields]) (by rw [e]; simp [OhashC.Oh.parFields]))]
      exact hsN
    have h1al : m1.al = m.al := by rw [← hm1]; exact (OhashC.Ins.wrP_al_ah m q t.hv _).1
    have h1ah : m1.ah = m.ah := by rw [← hm1]; exact (OhashC.Ins.wrP_al_ah m q t.hv _).2
    have h1nx : m1.next = m.next := by rw [← hm1]; exact wrP_next_eq m q t.hv _
    have _ := hlkR; have _ := hlkA; have _ := hz; have _ := hfresh1
    have hcnt1 : rdP m1 o t.cnt = some (.u32 (UInt32.ofNat rs.length)) := t.rep_cnt hr1
    have h2len : (UInt32.ofNat rs.length + UInt32.ofNat rs.length).toNat = 2 * rs.length := by
      rw [UInt32.toNat_add, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (show rs.length < 2 ^ 32 by omega)]; omega
    have hcondR : evalExpr (m1.toStore loc2) (le (t.c.rpf "slots_n") (add (t.c.rpf "n") (t.c.rpf "n"))) = .ok (.bool false) := by
      have h := ev_bin_ok (o := .le) (by decide) (by decide) (ev_pq h2par hsN1)
        (ev_bin_ok (o := .add) (by decide) (by decide) (ev_pq h2par hcnt1) (ev_pq h2par hcnt1) rfl) rfl
      have hleF : decide (S ≤ UInt32.ofNat rs.length + UInt32.ofNat rs.length) = false := by
        rw [decide_eq_false_iff_not, UInt32.le_iff_toNat_le]; omega
      rwa [hleF] at h
    rw [execAt_seq'] at hxw
    have hx4 : execAt p (execStmt p (d + 1))
        (when (le (t.c.rpf "slots_n") (add (t.c.rpf "n") (t.c.rpf "n"))) [call (t.c.fn "Reserve") (t.c.args ++ [u32l 1])])
        (m1.toStore loc2) = .ok (m1.toStore loc2, .normal) := by
      simp only [when, Stmt.when, execAt, hcondR, bind, Except.bind]
    rw [hx4] at hxw; simp only [bind, Except.bind] at hxw
    have hnoTail : stmtNoAF (fun _ => false)
        (blk [ Amcc.Gen.set (lv "_m") (sub (t.c.rpf "slots_n") (u32l 1))
             , Amcc.Gen.set (lv "_s") (t.c.rpf "slots")
             , Amcc.Gen.set (lv "_i") (.bin .band (rv "_h") (rv "_m"))
             , Amcc.Gen.set (lv "_e") (.rd (Ohash.rowAt "_s" "_i"))
             , Amcc.Gen.set (lv "_bd") (add (t.c.rpf "n") (u32l 1))
             , loopW "_it" (.var "_bd") (Ohash.probeG t.c t.key "_h" (rf "row" t.key)) Ohash.stepSS
             , when (notNull "_e" t.c.elem) [Amcc.Gen.set (lv "_ret") (bl false)]
             , when (rv "_ret")
               [ Amcc.Gen.set (Ohash.rowAt "_s" "_i") (rv "row")
               , Amcc.Gen.set (Ohash.hcAt "_s" "_i") (rv "_h")
               , Amcc.Gen.set (fx "row" (Ohash.inF t.c)) (bl true)
               , Amcc.Gen.set (t.c.pf "n") (add (t.c.rpf "n") (u32l 1)) ] ]) = true := by
      simp [Ohash.stepSS, blk, Stmt.block, when, Stmt.when, loopW, Amcc.Gen.set, stmtNoAF]
    have hwa := execAt_noAF (fun _ _ h => by cases h) hnoTail hxw
    have hwa' : σw.al = m.al ∧ σw.ah = m.ah ∧ σw.next = m.next :=
      ⟨hwa.1.trans h1al, hwa.2.1.trans h1ah, hwa.2.2.trans h1nx⟩
    cases outw with
    | normal =>
      have hretNo : stmtNoAF (fun _ => false) (ret (rv "_ret")) = true := rfl
      have hra := execAt_noAF (fun _ _ h => by cases h) hretNo hexRet
      exact ⟨hra.1.trans hwa'.1, hra.2.1.trans hwa'.2.1, hra.2.2.trans hwa'.2.2⟩
    | ret _ => cases hexRet; exact hwa'

/-- When unique `Thash` already has `len + 1 ≤ buckets_n`, `InsertMaybe` preserves `(al, ah, next)`. -/
theorem thash_insert_noAF {p : Program} {t : ThashC.Th}
    (hv : t.Valid)
    (hlkI : lookupFun p (t.c.fn "InsertMaybe") = .ok (Thash.insertMaybeDef t.c t.key))
    (hlkH : lookupFun p (t.c.fn "Hash") = .ok (Thash.hashDef t.c t.kt))
    (hlkR : lookupFun p (t.c.fn "Reserve") = .ok (Thash.reserveDef t.c))
    (hlkA : lookupFun p (t.c.fn "AbsReserve") = .ok (Thash.absReserveDef t.c))
    {m m' : Mem} {o q : Path} {rs : List Path} {r : Option Value} {d : Nat}
    (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (hfresh : m.Fresh)
    (hq : q ∉ rs) (hrdy : t.Ready m q) (hsep : Rbtree.SepOn o (q :: rs)) (hcap : rs.length + 3 < 2 ^ 29)
    {nb : UInt32} (hbN : rdP m o t.bN = some (.u32 nb)) (hroom : rs.length + 1 ≤ nb.toNat)
    (hc : callAt p (d + 2) m (t.c.fn "InsertMaybe") (argsV t.c o ++ [.ptr q]) = .ok (m', r)) :
    m'.al = m.al ∧ m'.ah = m.ah ∧ m'.next = m.next := by
  have hrG : t.toG.Rep m o rs := t.rep_iff.mp hr
  have hd := (show t.toG.Valid from hv).distinct
  have hg := t.toG.rep_glob hrG hown
  obtain ⟨hinl, hnxS, hhvS, kvq, hkvq, hdq⟩ := hrdy
  have hSq : ∀ x, x ∈ rs → Sep q x := fun x hx => hsep q x (Or.inr (by simp)) (Or.inr (by simp [hx]))
  have hSoq : Sep o q := hsep o q (Or.inl rfl) (Or.inr (by simp))
  have hqne : ∀ x ∈ rs, x ≠ q := fun x hx e => hq (e ▸ hx)
  let ls : List LocalDef :=
    [boolL "_ret", u32L "_idx", u32L "_it", u32L "_bd", Thash.bucketsL t.c "_b", ptrL "_e" t.c.elem]
  have hfr := frame_fnPV (c := t.c) (m := m) hown hg (op := "InsertMaybe") (ps := [("row", t.c.eT)])
    (r := some (.scalar .bool)) (ls := ls)
    (body := t.toG.insertSS (rf "row" t.key) (Thash.dupLoop t.c t.key))
    (by unfold ThashC.G.insertSS ThashC.G.insSS Thash.dupLoop FieldCtx.args
        cases t.c.glob <;>
          simp [blk, when, Stmt.when, Stmt.block, ifte, loopW, call, callTo, rv, fx, rf,
            Amcc.Gen.set, lv, sub, add, le, land, eq, notNull, Thash.slot,
            stmtMentions, exprMentions, lvalMentions, FieldCtx.rpf, FieldCtx.pf])
    (by
      intro ld hld
      simp only [ls, List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := [.ptr q]) rfl
  change buildFrame m (Thash.insertMaybeDef t.c t.key) (argsV t.c o ++ [.ptr q]) = _ at hfr
  generalize hloc : frameOfV t.c o [("row", t.c.eT)] [.ptr q] ls = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by
    rw [← hloc]; simp only [ls]; revert hown; unfold OwnerAt frameOfV
    cases t.c.glob <;> intro hh <;> (try subst hh) <;>
      simp [Env.get?, bp, nlv, initV, u32L, boolL, LocalDef.zeroed, Thash.bucketsL]
  have hrow : loc0.get? "row" = some (.ptr q) := by
    rw [← hloc]; simp only [ls]; revert hown; unfold OwnerAt frameOfV
    cases t.c.glob <;> intro hh <;> (try subst hh) <;>
      simp [Env.get?, bp, nlv, initV, u32L, boolL, LocalDef.zeroed, Thash.bucketsL]
  have hret0 : loc0.get? "_ret" = some (.bool false) := by
    rw [← hloc]; simp only [ls]; revert hown; unfold OwnerAt frameOfV
    cases t.c.glob <;> intro hh <;> (try subst hh) <;>
      simp [Env.get?, bp, nlv, initV, u32L, boolL, LocalDef.zeroed, Thash.bucketsL]
  have hidx0 : loc0.get? "_idx" = some (.u32 0) := by
    rw [← hloc]; simp only [ls]; revert hown; unfold OwnerAt frameOfV
    cases t.c.glob <;> intro hh <;> (try subst hh) <;>
      simp [Env.get?, bp, nlv, initV, u32L, boolL, LocalDef.zeroed, Thash.bucketsL]
  simp only [callAt, hlkI, hfr, bind, Except.bind] at hc
  cases hex : execStmt p (d + 2) (Thash.insertMaybeDef t.c t.key).body (m.toStore loc0) with
  | error _ => rw [hex] at hc; cases hc
  | ok res =>
    rw [hex] at hc
    obtain ⟨σf, outf⟩ := res
    have hmf : σf.toMem = m' := by
      cases outf <;> (simp only [Except.ok.injEq, Prod.mk.injEq] at hc; exact hc.1)
    rw [← hmf]
    change execAt p (execStmt p (d + 1))
      (.seq (Amcc.Gen.set (lv "_ret") (bl true))
        (.seq (when (lnot (rf "row" (Thash.inF t.c)))
          (callTo "_idx" (t.c.fn "Hash") [rf "row" t.key] ::
           Amcc.Gen.set (fx "row" (Thash.hashF t.c)) (rv "_idx") ::
           when (le (t.c.rpf "buckets_n") (t.c.rpf "n")) [call (t.c.fn "Reserve") (t.c.args ++ [u32l 1])] ::
           [ Amcc.Gen.set (lv "_idx") (.bin .band (rf "row" (Thash.hashF t.c)) (sub (t.c.rpf "buckets_n") (u32l 1)))
           , Amcc.Gen.set (lv "_b") (t.c.rpf "buckets_elems")
           , Amcc.Gen.set (lv "_e") (.rd (Thash.slot "_b" "_idx"))
           , Amcc.Gen.set (lv "_bd") (add (t.c.rpf "n") (u32l 1))
           , Thash.dupLoop t.c t.key
           , when (rv "_ret")
             [ Amcc.Gen.set (fx "row" (Thash.nextF t.c)) (.rd (Thash.slot "_b" "_idx"))
             , Amcc.Gen.set (Thash.slot "_b" "_idx") (rv "row")
             , Amcc.Gen.set (fx "row" (Thash.inF t.c)) (bl true)
             , Amcc.Gen.set (t.c.pf "n") (add (t.c.rpf "n") (u32l 1)) ] ]))
          (ret (rv "_ret")))) (m.toStore loc0) = .ok (σf, outf) at hex
    rw [execAt_seq'] at hex
    have hx1 : execAt p (execStmt p (d + 1)) (Amcc.Gen.set (lv "_ret") (bl true)) (m.toStore loc0) =
        .ok (m.toStore (loc0.set "_ret" (.bool true)), .normal) :=
      x_set_var (p := p) (c := execStmt p (d + 1)) hret0 rfl
    rw [hx1] at hex; simp only [bind, Except.bind] at hex
    generalize hl1 : loc0.set "_ret" (.bool true) = loc1 at hex
    have h1 : ∀ y, y ≠ "_ret" → loc1.get? y = loc0.get? y := fun y hy => by rw [← hl1, Env.get?_set_ne _ hy]
    have h1row : loc1.get? "row" = some (.ptr q) := by rw [h1 _ (by decide)]; exact hrow
    have h1par : loc1.get? "parent" = some (.ptr o) := by rw [h1 _ (by decide)]; exact hpar
    have h1idx : loc1.get? "_idx" = some (.u32 0) := by rw [h1 _ (by decide)]; exact hidx0
    rw [execAt_seq'] at hex
    obtain ⟨⟨σw, outw⟩, hxw, hexRet⟩ := bindOk hex
    have hflag : evalExpr (m.toStore loc1) (lnot (rf "row" (Thash.inF t.c))) = .ok (.bool true) :=
      ev_lnot (ev_pq h1row hinl)
    simp only [when, Stmt.when, execAt, hflag, bind, Except.bind] at hxw
    change execAt p (execStmt p (d + 1))
      (.seq (callTo "_idx" (t.c.fn "Hash") [rf "row" t.key])
        (.seq (Amcc.Gen.set (fx "row" (Thash.hashF t.c)) (rv "_idx"))
          (.seq (when (le (t.c.rpf "buckets_n") (t.c.rpf "n")) [call (t.c.fn "Reserve") (t.c.args ++ [u32l 1])])
            (blk [ Amcc.Gen.set (lv "_idx") (.bin .band (rf "row" (Thash.hashF t.c)) (sub (t.c.rpf "buckets_n") (u32l 1)))
                 , Amcc.Gen.set (lv "_b") (t.c.rpf "buckets_elems")
                 , Amcc.Gen.set (lv "_e") (.rd (Thash.slot "_b" "_idx"))
                 , Amcc.Gen.set (lv "_bd") (add (t.c.rpf "n") (u32l 1))
                 , Thash.dupLoop t.c t.key
                 , when (rv "_ret")
                   [ Amcc.Gen.set (fx "row" (Thash.nextF t.c)) (.rd (Thash.slot "_b" "_idx"))
                   , Amcc.Gen.set (Thash.slot "_b" "_idx") (rv "row")
                   , Amcc.Gen.set (fx "row" (Thash.inF t.c)) (bl true)
                   , Amcc.Gen.set (t.c.pf "n") (add (t.c.rpf "n") (u32l 1)) ] ]))))
      (m.toStore loc1) = .ok (σw, outw) at hxw
    rw [execAt_seq'] at hxw
    have hx2 : execAt p (execStmt p (d + 1)) (callTo "_idx" (t.c.fn "Hash") [rf "row" t.key]) (m.toStore loc1) =
        .ok (m.toStore (loc1.set "_idx" (.u32 (ThashC.hashV kvq))), .normal) :=
      x_call_some (p := p) (d := d + 1) (m := m) (loc := loc1) (x := "_idx") h1idx
        (args1 (ev_pq h1row hkvq)) (ThashC.hash_call hlkH hdq m (d + 1))
    rw [hx2] at hxw; simp only [bind, Except.bind] at hxw
    generalize hl2 : loc1.set "_idx" (.u32 (ThashC.hashV kvq)) = loc2 at hxw
    have h2 : ∀ y, y ≠ "_idx" → loc2.get? y = loc1.get? y := fun y hy => by rw [← hl2, Env.get?_set_ne _ hy]
    have h2idx : loc2.get? "_idx" = some (.u32 (ThashC.hashV kvq)) := by rw [← hl2, Env.get?_set_self, h1idx]; rfl
    have h2row : loc2.get? "row" = some (.ptr q) := by rw [h2 _ (by decide)]; exact h1row
    have h2par : loc2.get? "parent" = some (.ptr o) := by rw [h2 _ (by decide)]; exact h1par
    rw [execAt_seq'] at hxw
    obtain ⟨hv0, hhv0⟩ := Option.isSome_iff_exists.mp hhvS
    have hx3 : execAt p (execStmt p (d + 1)) (Amcc.Gen.set (fx "row" (Thash.hashF t.c)) (rv "_idx")) (m.toStore loc2) =
        .ok ((wrP m q t.hv (.u32 (ThashC.hashV kvq))).toStore loc2, .normal) :=
      x_set_pq (p := p) (c := execStmt p (d + 1)) h2row hhv0 (ev_var h2idx)
    rw [hx3] at hxw; simp only [bind, Except.bind] at hxw
    generalize hm1 : wrP m q t.hv (.u32 (ThashC.hashV kvq)) = m1 at hxw
    have hqbk : ∀ b, rdP m o t.toG.bE = some (.ptr ⟨.blk b, []⟩) → q.root ≠ .blk b := fun b hb => by
      obtain ⟨vs, hvs, hpv⟩ := t.toG.rep_blk hrG hb
      exact fld_not_ptrarr hvs hpv (show (readMem m (fldPath q t.hv)).isSome by
        rw [show readMem m (fldPath q t.hv) = rdP m q t.hv from rfl, hhv0]; rfl)
    have hr1 : t.toG.Rep m1 o rs := t.toG.rep_frame hrG (fun r hfp => by
      rw [← hm1]
      refine readMem_wrP_of ?_
      rcases hfp with ⟨f, hf, rfl⟩ | ⟨x, f, hx, hf, rfl⟩ | ⟨b, hb, rfl⟩
      · refine ThashC.fld_nov hSoq.symm (fun _ e => ?_)
        subst e; simp [ThashC.G.parFields] at hf
        rcases hf with h | h | h
        · exact hd.bE_hv h.symm
        · exact hd.bN_hv h.symm
        · exact hd.cnt_hv h.symm
      · exact ThashC.fld_nov (hSq x hx) (fun e => absurd e.symm (hqne x hx))
      · rw [overlaps_symm]; exact ThashC.root_nov (hqbk b hb))
    have hfresh1 : m1.Fresh := by rw [← hm1]; exact ThashC.wrP_fresh hfresh _ _ _
    have hbN1 : rdP m1 o t.toG.bN = some (.u32 nb) := by
      rw [← hm1]
      exact (ThashC.G.rdP_wrP_sep' hSoq.symm (fun _ => hd.bN_hv)).trans hbN
    have h1al : m1.al = m.al := by rw [← hm1]; exact (ThashC.G.wrP_al_ah m q t.hv _).1
    have h1ah : m1.ah = m.ah := by rw [← hm1]; exact (ThashC.G.wrP_al_ah m q t.hv _).2
    have h1nx : m1.next = m.next := by rw [← hm1]; exact wrP_next_eq m q t.hv _
    have _ := hlkR; have _ := hlkA; have _ := hfresh1
    have hcnt1 : rdP m1 o t.toG.cnt = some (.u32 (UInt32.ofNat rs.length)) := by obtain ⟨_, _, _, h, -⟩ := hr1; exact h
    have hlen1N : (UInt32.ofNat rs.length).toNat = rs.length := by rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have hcondR : evalExpr (m1.toStore loc2) (le (t.c.rpf "buckets_n") (t.c.rpf "n")) = .ok (.bool false) := by
      have h := ev_bin_ok (o := .le) (by decide) (by decide) (ev_pq h2par hbN1) (ev_pq h2par hcnt1) rfl
      have hleF : decide (nb ≤ UInt32.ofNat rs.length) = false := by
        rw [decide_eq_false_iff_not, UInt32.le_iff_toNat_le]; omega
      rwa [hleF] at h
    rw [execAt_seq'] at hxw
    have hx4 : execAt p (execStmt p (d + 1))
        (when (le (t.c.rpf "buckets_n") (t.c.rpf "n")) [call (t.c.fn "Reserve") (t.c.args ++ [u32l 1])])
        (m1.toStore loc2) = .ok (m1.toStore loc2, .normal) := by
      simp only [when, Stmt.when, execAt, hcondR, bind, Except.bind]
    rw [hx4] at hxw; simp only [bind, Except.bind] at hxw
    have hnoTail : stmtNoAF (fun _ => false)
        (blk [ Amcc.Gen.set (lv "_idx") (.bin .band (rf "row" (Thash.hashF t.c)) (sub (t.c.rpf "buckets_n") (u32l 1)))
             , Amcc.Gen.set (lv "_b") (t.c.rpf "buckets_elems")
             , Amcc.Gen.set (lv "_e") (.rd (Thash.slot "_b" "_idx"))
             , Amcc.Gen.set (lv "_bd") (add (t.c.rpf "n") (u32l 1))
             , Thash.dupLoop t.c t.key
             , when (rv "_ret")
               [ Amcc.Gen.set (fx "row" (Thash.nextF t.c)) (.rd (Thash.slot "_b" "_idx"))
               , Amcc.Gen.set (Thash.slot "_b" "_idx") (rv "row")
               , Amcc.Gen.set (fx "row" (Thash.inF t.c)) (bl true)
               , Amcc.Gen.set (t.c.pf "n") (add (t.c.rpf "n") (u32l 1)) ] ]) = true := by
      simp [Thash.dupLoop, blk, Stmt.block, when, Stmt.when, ifte, loopW, Amcc.Gen.set, stmtNoAF]
    have hwa := execAt_noAF (fun _ _ h => by cases h) hnoTail hxw
    have hwa' : σw.al = m.al ∧ σw.ah = m.ah ∧ σw.next = m.next :=
      ⟨hwa.1.trans h1al, hwa.2.1.trans h1ah, hwa.2.2.trans h1nx⟩
    cases outw with
    | normal =>
      have hretNo : stmtNoAF (fun _ => false) (ret (rv "_ret")) = true := rfl
      have hra := execAt_noAF (fun _ _ h => by cases h) hretNo hexRet
      exact ⟨hra.1.trans hwa'.1, hra.2.1.trans hwa'.2.1, hra.2.2.trans hwa'.2.2⟩
    | ret _ => cases hexRet; exact hwa'

/-- When non-unique `ThashNu` already has `len + 1 ≤ buckets_n`, `InsertMaybe` preserves `(al, ah, next)`. -/
theorem thashNu_insert_noAF {p : Program} {t : ThashC.Th}
    (hv : (t.toGU false).Valid)
    (hlkI : lookupFun p (t.c.fn "InsertMaybe") = .ok (Thash.insertMaybeNuDef t.c t.key))
    (hlkH : lookupFun p (t.c.fn "Hash") = .ok (Thash.hashDef t.c t.kt))
    (hlkR : lookupFun p (t.c.fn "Reserve") = .ok (Thash.reserveDef t.c))
    (hlkA : lookupFun p (t.c.fn "AbsReserve") = .ok (Thash.absReserveDef t.c))
    {m m' : Mem} {o q : Path} {rs : List Path} {r : Option Value} {d : Nat}
    (hown : OwnerAt t.c o) (hr : (t.toGU false).Rep m o rs) (hfresh : m.Fresh)
    (hq : q ∉ rs) (hrdy : (t.toGU false).Ready m q) (hsep : Rbtree.SepOn o (q :: rs)) (hcap : rs.length + 3 < 2 ^ 29)
    {nb : UInt32} (hbN : rdP m o t.bN = some (.u32 nb)) (hroom : rs.length + 1 ≤ nb.toNat)
    (hc : callAt p (d + 2) m (t.c.fn "InsertMaybe") (argsV t.c o ++ [.ptr q]) = .ok (m', r)) :
    m'.al = m.al ∧ m'.ah = m.ah ∧ m'.next = m.next := by
  let g := t.toGU false
  have hd := hv.distinct
  have hg := g.rep_glob hr hown
  obtain ⟨hinl, hnxS, hhvS, hdq⟩ := hrdy
  obtain ⟨kq, hkq⟩ := Option.isSome_iff_exists.mp hdq
  have hSq : ∀ x, x ∈ rs → Sep q x := fun x hx => hsep q x (Or.inr (by simp)) (Or.inr (by simp [hx]))
  have hSoq : Sep o q := hsep o q (Or.inl rfl) (Or.inr (by simp))
  have hqne : ∀ x ∈ rs, x ≠ q := fun x hx e => hq (e ▸ hx)
  let ls : List LocalDef := [boolL "_ret", u32L "_idx", Thash.bucketsL t.c "_b"]
  have hfr := frame_fnPV (c := t.c) (m := m) hown hg (op := "InsertMaybe") (ps := [("row", t.c.eT)])
    (r := some (.scalar .bool)) (ls := ls)
    (body := g.insertNuSS (rf "row" t.key))
    (by unfold ThashC.G.insertNuSS ThashC.G.insNuSS FieldCtx.args
        cases t.c.glob <;>
          simp [g, ThashC.Th.toGU, blk, when, Stmt.when, Stmt.block, call, callTo, rv, fx, rf,
            Amcc.Gen.set, lv, sub, add, le, Thash.slot, stmtMentions, exprMentions, lvalMentions,
            FieldCtx.rpf, FieldCtx.pf])
    (by
      intro ld hld
      simp only [ls, List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := [.ptr q]) rfl
  change buildFrame m (Thash.insertMaybeNuDef t.c t.key) (argsV t.c o ++ [.ptr q]) = _ at hfr
  generalize hloc : frameOfV t.c o [("row", t.c.eT)] [.ptr q] ls = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by
    rw [← hloc]; simp only [ls]; revert hown; unfold OwnerAt frameOfV
    cases t.c.glob <;> intro hh <;> (try subst hh) <;>
      simp [Env.get?, bp, nlv, initV, u32L, boolL, LocalDef.zeroed, Thash.bucketsL]
  have hrow : loc0.get? "row" = some (.ptr q) := by
    rw [← hloc]; simp only [ls]; revert hown; unfold OwnerAt frameOfV
    cases t.c.glob <;> intro hh <;> (try subst hh) <;>
      simp [Env.get?, bp, nlv, initV, u32L, boolL, LocalDef.zeroed, Thash.bucketsL]
  have hret0 : loc0.get? "_ret" = some (.bool false) := by
    rw [← hloc]; simp only [ls]; revert hown; unfold OwnerAt frameOfV
    cases t.c.glob <;> intro hh <;> (try subst hh) <;>
      simp [Env.get?, bp, nlv, initV, u32L, boolL, LocalDef.zeroed, Thash.bucketsL]
  have hidx0 : loc0.get? "_idx" = some (.u32 0) := by
    rw [← hloc]; simp only [ls]; revert hown; unfold OwnerAt frameOfV
    cases t.c.glob <;> intro hh <;> (try subst hh) <;>
      simp [Env.get?, bp, nlv, initV, u32L, boolL, LocalDef.zeroed, Thash.bucketsL]
  simp only [callAt, hlkI, hfr, bind, Except.bind] at hc
  cases hex : execStmt p (d + 2) (Thash.insertMaybeNuDef t.c t.key).body (m.toStore loc0) with
  | error _ => rw [hex] at hc; cases hc
  | ok res =>
    rw [hex] at hc
    obtain ⟨σf, outf⟩ := res
    have hmf : σf.toMem = m' := by
      cases outf <;> (simp only [Except.ok.injEq, Prod.mk.injEq] at hc; exact hc.1)
    rw [← hmf]
    change execAt p (execStmt p (d + 1))
      (.seq (Amcc.Gen.set (lv "_ret") (bl true))
        (.seq (when (lnot (rf "row" (Thash.inF t.c)))
          (callTo "_idx" (t.c.fn "Hash") [rf "row" t.key] ::
           Amcc.Gen.set (fx "row" (Thash.hashF t.c)) (rv "_idx") ::
           when (le (t.c.rpf "buckets_n") (t.c.rpf "n")) [call (t.c.fn "Reserve") (t.c.args ++ [u32l 1])] ::
           [ Amcc.Gen.set (lv "_idx") (.bin .band (rf "row" (Thash.hashF t.c)) (sub (t.c.rpf "buckets_n") (u32l 1)))
           , Amcc.Gen.set (lv "_b") (t.c.rpf "buckets_elems")
           , Amcc.Gen.set (fx "row" (Thash.nextF t.c)) (.rd (Thash.slot "_b" "_idx"))
           , Amcc.Gen.set (Thash.slot "_b" "_idx") (rv "row")
           , Amcc.Gen.set (fx "row" (Thash.inF t.c)) (bl true)
           , Amcc.Gen.set (t.c.pf "n") (add (t.c.rpf "n") (u32l 1)) ]))
          (ret (rv "_ret")))) (m.toStore loc0) = .ok (σf, outf) at hex
    rw [execAt_seq'] at hex
    have hx1 : execAt p (execStmt p (d + 1)) (Amcc.Gen.set (lv "_ret") (bl true)) (m.toStore loc0) =
        .ok (m.toStore (loc0.set "_ret" (.bool true)), .normal) :=
      x_set_var (p := p) (c := execStmt p (d + 1)) hret0 rfl
    rw [hx1] at hex; simp only [bind, Except.bind] at hex
    generalize hl1 : loc0.set "_ret" (.bool true) = loc1 at hex
    have h1 : ∀ y, y ≠ "_ret" → loc1.get? y = loc0.get? y := fun y hy => by rw [← hl1, Env.get?_set_ne _ hy]
    have h1row : loc1.get? "row" = some (.ptr q) := by rw [h1 _ (by decide)]; exact hrow
    have h1par : loc1.get? "parent" = some (.ptr o) := by rw [h1 _ (by decide)]; exact hpar
    have h1idx : loc1.get? "_idx" = some (.u32 0) := by rw [h1 _ (by decide)]; exact hidx0
    rw [execAt_seq'] at hex
    obtain ⟨⟨σw, outw⟩, hxw, hexRet⟩ := bindOk hex
    have hflag : evalExpr (m.toStore loc1) (lnot (rf "row" (Thash.inF t.c))) = .ok (.bool true) :=
      ev_lnot (ev_pq h1row hinl)
    simp only [when, Stmt.when, execAt, hflag, bind, Except.bind] at hxw
    change execAt p (execStmt p (d + 1))
      (.seq (callTo "_idx" (t.c.fn "Hash") [rf "row" t.key])
        (.seq (Amcc.Gen.set (fx "row" (Thash.hashF t.c)) (rv "_idx"))
          (.seq (when (le (t.c.rpf "buckets_n") (t.c.rpf "n")) [call (t.c.fn "Reserve") (t.c.args ++ [u32l 1])])
            (blk [ Amcc.Gen.set (lv "_idx") (.bin .band (rf "row" (Thash.hashF t.c)) (sub (t.c.rpf "buckets_n") (u32l 1)))
                 , Amcc.Gen.set (lv "_b") (t.c.rpf "buckets_elems")
                 , Amcc.Gen.set (fx "row" (Thash.nextF t.c)) (.rd (Thash.slot "_b" "_idx"))
                 , Amcc.Gen.set (Thash.slot "_b" "_idx") (rv "row")
                 , Amcc.Gen.set (fx "row" (Thash.inF t.c)) (bl true)
                 , Amcc.Gen.set (t.c.pf "n") (add (t.c.rpf "n") (u32l 1)) ]))))
      (m.toStore loc1) = .ok (σw, outw) at hxw
    rw [execAt_seq'] at hxw
    obtain ⟨hkv, hhev, hhcall⟩ := (t.hashCodeU false hlkH).hash (m := m) (d + 1) h1row hkq
    have hx2 : execAt p (execStmt p (d + 1)) (callTo "_idx" (t.c.fn "Hash") [rf "row" t.key]) (m.toStore loc1) =
        .ok (m.toStore (loc1.set "_idx" (.u32 (g.kr.hash kq))), .normal) :=
      x_call_some (p := p) (d := d + 1) (m := m) (loc := loc1) (x := "_idx") h1idx
        (args1 hhev) hhcall
    rw [hx2] at hxw; simp only [bind, Except.bind] at hxw
    generalize hl2 : loc1.set "_idx" (.u32 (g.kr.hash kq)) = loc2 at hxw
    have h2 : ∀ y, y ≠ "_idx" → loc2.get? y = loc1.get? y := fun y hy => by rw [← hl2, Env.get?_set_ne _ hy]
    have h2idx : loc2.get? "_idx" = some (.u32 (g.kr.hash kq)) := by rw [← hl2, Env.get?_set_self, h1idx]; rfl
    have h2row : loc2.get? "row" = some (.ptr q) := by rw [h2 _ (by decide)]; exact h1row
    have h2par : loc2.get? "parent" = some (.ptr o) := by rw [h2 _ (by decide)]; exact h1par
    rw [execAt_seq'] at hxw
    obtain ⟨hv0, hhv0⟩ := Option.isSome_iff_exists.mp hhvS
    have hx3 : execAt p (execStmt p (d + 1)) (Amcc.Gen.set (fx "row" (Thash.hashF t.c)) (rv "_idx")) (m.toStore loc2) =
        .ok ((wrP m q g.hv (.u32 (g.kr.hash kq))).toStore loc2, .normal) :=
      x_set_pq (p := p) (c := execStmt p (d + 1)) h2row hhv0 (ev_var h2idx)
    rw [hx3] at hxw; simp only [bind, Except.bind] at hxw
    generalize hm1 : wrP m q g.hv (.u32 (g.kr.hash kq)) = m1 at hxw
    have hqbk : ∀ b, rdP m o g.bE = some (.ptr ⟨.blk b, []⟩) → q.root ≠ .blk b := fun b hb => by
      obtain ⟨vs, hvs, hpv⟩ := g.rep_blk hr hb
      exact fld_not_ptrarr hvs hpv (show (readMem m (fldPath q g.hv)).isSome by
        rw [show readMem m (fldPath q g.hv) = rdP m q g.hv from rfl, hhv0]; rfl)
    have hr1 : g.Rep m1 o rs := g.rep_frame hr (fun r hfp => by
      rw [← hm1]
      refine readMem_wrP_of ?_
      rcases hfp with ⟨f, hf, rfl⟩ | ⟨x, f, hx, hf, rfl⟩ | ⟨b, hb, rfl⟩
      · refine ThashC.fld_nov hSoq.symm (fun _ e => ?_)
        subst e; simp [ThashC.G.parFields] at hf
        rcases hf with h | h | h
        · exact hd.bE_hv h.symm
        · exact hd.bN_hv h.symm
        · exact hd.cnt_hv h.symm
      · exact ThashC.fld_nov (hSq x hx) (fun e => absurd e.symm (hqne x hx))
      · rw [overlaps_symm]; exact ThashC.root_nov (hqbk b hb))
    have hfresh1 : m1.Fresh := by rw [← hm1]; exact ThashC.wrP_fresh hfresh _ _ _
    have hbN1 : rdP m1 o g.bN = some (.u32 nb) := by
      rw [← hm1, ThashC.G.rdP_wrP_sep' hSoq.symm (fun _ e => hd.bN_hv e)]
      exact hbN
    have h1al : m1.al = m.al := by rw [← hm1]; exact (ThashC.G.wrP_al_ah m q g.hv _).1
    have h1ah : m1.ah = m.ah := by rw [← hm1]; exact (ThashC.G.wrP_al_ah m q g.hv _).2
    have h1nx : m1.next = m.next := by rw [← hm1]; exact wrP_next_eq m q g.hv _
    have _ := hlkR; have _ := hlkA; have _ := hfresh1
    have hcnt1 : rdP m1 o g.cnt = some (.u32 (UInt32.ofNat rs.length)) := by obtain ⟨_, _, _, h, -⟩ := hr1; exact h
    have hlen1N : (UInt32.ofNat rs.length).toNat = rs.length := by rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have hcondR : evalExpr (m1.toStore loc2) (le (t.c.rpf "buckets_n") (t.c.rpf "n")) = .ok (.bool false) := by
      have h := ev_bin_ok (o := .le) (by decide) (by decide) (ev_pq h2par hbN1) (ev_pq h2par hcnt1) rfl
      have hleF : decide (nb ≤ UInt32.ofNat rs.length) = false := by
        rw [decide_eq_false_iff_not, UInt32.le_iff_toNat_le]; omega
      rwa [hleF] at h
    rw [execAt_seq'] at hxw
    have hx4 : execAt p (execStmt p (d + 1))
        (when (le (t.c.rpf "buckets_n") (t.c.rpf "n")) [call (t.c.fn "Reserve") (t.c.args ++ [u32l 1])])
        (m1.toStore loc2) = .ok (m1.toStore loc2, .normal) := by
      simp only [when, Stmt.when, execAt, hcondR, bind, Except.bind]
    rw [hx4] at hxw; simp only [bind, Except.bind] at hxw
    have hnoTail : stmtNoAF (fun _ => false)
        (blk [ Amcc.Gen.set (lv "_idx") (.bin .band (rf "row" (Thash.hashF t.c)) (sub (t.c.rpf "buckets_n") (u32l 1)))
             , Amcc.Gen.set (lv "_b") (t.c.rpf "buckets_elems")
             , Amcc.Gen.set (fx "row" (Thash.nextF t.c)) (.rd (Thash.slot "_b" "_idx"))
             , Amcc.Gen.set (Thash.slot "_b" "_idx") (rv "row")
             , Amcc.Gen.set (fx "row" (Thash.inF t.c)) (bl true)
             , Amcc.Gen.set (t.c.pf "n") (add (t.c.rpf "n") (u32l 1)) ]) = true := by
      simp [blk, Stmt.block, Amcc.Gen.set, stmtNoAF]
    have hwa := execAt_noAF (fun _ _ h => by cases h) hnoTail hxw
    have hwa' : σw.al = m.al ∧ σw.ah = m.ah ∧ σw.next = m.next :=
      ⟨hwa.1.trans h1al, hwa.2.1.trans h1ah, hwa.2.2.trans h1nx⟩
    cases outw with
    | normal =>
      have hretNo : stmtNoAF (fun _ => false) (ret (rv "_ret")) = true := rfl
      have hra := execAt_noAF (fun _ _ h => by cases h) hretNo hexRet
      exact ⟨hra.1.trans hwa'.1, hra.2.1.trans hwa'.2.1, hra.2.2.trans hwa'.2.2⟩
    | ret _ => cases hexRet; exact hwa'

/-- When `Bheap` already has `len + 1 ≤ max`, `Insert` preserves `(al, ah, next)`. -/
theorem bheap_insert_noAF {p : Program} {t : BheapC.Bh}
    (hv : t.Valid)
    (hlkI : lookupFun p (t.c.fn "Insert") = .ok (Bheap.insertDef t.c))
    (hlkR : lookupFun p (t.c.fn "Reserve") = .ok (Bheap.reserveDef t.c))
    (hlkU : lookupFun p (t.c.fn "Upheap") = .ok (Bheap.upheapDef t.c t.key))
    {m m' : Mem} {o q : Path} {rs : List Path} {r : Option Value} {d : Nat}
    (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (hfresh : m.Fresh)
    (hrdy : t.Ready m q) (hcap : rs.length + 3 < 2 ^ 29)
    {mx : UInt32} (hmX : rdP m o t.mX = some (.u32 mx)) (hroom : rs.length + 1 ≤ mx.toNat)
    (hc : callAt p (d + 1) m (t.c.fn "Insert") (argsV t.c o ++ [.ptr q]) = .ok (m', r)) :
    m'.al = m.al ∧ m'.ah = m.ah ∧ m'.next = m.next := by
  obtain ⟨hin, -, -⟩ := hrdy
  have hg : ∀ g, t.c.glob = some g → ∃ v, Env.get? m.glb g = some v := by
    obtain ⟨_, _, hnN, -⟩ := hr
    intro g hg'; have h := hown; unfold OwnerAt at h; rw [hg'] at h; subst h; exact glob_of_rdP hnN
  let ls : List LocalDef := [u32L "_n", u32L "_ni", Bheap.arrL t.c "_a"]
  have hfr := frame_fnPV (c := t.c) (m := m) hown hg (op := "Insert") (ps := [("row", t.c.eT)])
    (r := none) (ls := ls)
    (body := [when (lnot (rf "row" (Bheap.inF t.c))) t.insSS])
    (by unfold BheapC.Bh.insSS FieldCtx.args; cases t.c.glob <;> rfl)
    (by
      intro ld hld
      simp only [ls, List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := [.ptr q]) rfl
  change buildFrame m (Bheap.insertDef t.c) (argsV t.c o ++ [.ptr q]) = _ at hfr
  generalize hloc : frameOfV t.c o [("row", t.c.eT)] [.ptr q] ls = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by
    rw [← hloc]; simp only [ls]; revert hown; unfold OwnerAt frameOfV
    cases t.c.glob <;> intro hh <;> (try subst hh) <;>
      simp [Env.get?, bp, nlv, initV, u32L, LocalDef.zeroed, Bheap.arrL]
  have hrow : loc0.get? "row" = some (.ptr q) := by
    rw [← hloc]; simp only [ls]; revert hown; unfold OwnerAt frameOfV
    cases t.c.glob <;> intro hh <;> (try subst hh) <;>
      simp [Env.get?, bp, nlv, initV, u32L, LocalDef.zeroed, Bheap.arrL]
  simp only [callAt, hlkI, hfr, bind, Except.bind] at hc
  cases hex : execStmt p (d + 1) (Bheap.insertDef t.c).body (m.toStore loc0) with
  | error _ => rw [hex] at hc; cases hc
  | ok res =>
    rw [hex] at hc
    obtain ⟨σf, outf⟩ := res
    have hmf : σf.toMem = m' := by
      cases outf <;> (simp only [Except.ok.injEq, Prod.mk.injEq] at hc; exact hc.1)
    rw [← hmf]
    have hguard : evalExpr (m.toStore loc0) (lnot (rf "row" (Bheap.inF t.c))) = .ok (.bool true) :=
      ev_lnot (ev_pq hrow hin)
    change execAt p (execStmt p d) (when (lnot (rf "row" (Bheap.inF t.c))) t.insSS) (m.toStore loc0) =
      .ok (σf, outf) at hex
    simp only [when, Stmt.when, execAt, hguard, bind, Except.bind] at hex
    change execAt p (execStmt p d)
      (.seq (when (le (t.c.rpf "max") (t.c.rpf "n")) [call (t.c.fn "Reserve") (t.c.args ++ [u32l 1])])
        (blk [ Amcc.Gen.set (lv "_n") (t.c.rpf "n")
             , Amcc.Gen.set (t.c.pf "n") (add (rv "_n") (u32l 1))
             , callTo "_ni" (t.c.fn "Upheap") (t.c.args ++ [rv "row", rv "_n"])
             , Amcc.Gen.set (fx "row" (Bheap.idxF t.c)) (rv "_ni")
             , Amcc.Gen.set (fx "row" (Bheap.inF t.c)) (bl true)
             , Amcc.Gen.set (lv "_a") (t.c.rpf "elems")
             , Amcc.Gen.set (Bheap.at_ "_a" "_ni") (rv "row") ])) (m.toStore loc0) = .ok (σf, outf) at hex
    rw [execAt_seq'] at hex
    have _ := hv; have _ := hlkR; have _ := hfresh
    obtain ⟨hs0, _, hnN0, -, -, -, -, hperm0, -⟩ := id hr
    have hlrs0 : hs0.length = rs.length := hperm0.length_eq
    have hlen0N : (UInt32.ofNat hs0.length).toNat = hs0.length := by rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have hcondR : evalExpr (m.toStore loc0) (le (t.c.rpf "max") (t.c.rpf "n")) = .ok (.bool false) := by
      have h := ev_bin_ok (o := .le) (by decide) (by decide) (ev_pq hpar hmX) (ev_pq hpar hnN0) rfl
      have hleF : decide (mx ≤ UInt32.ofNat hs0.length) = false := by
        rw [decide_eq_false_iff_not, UInt32.le_iff_toNat_le]; omega
      rwa [hleF] at h
    have hxR : execAt p (execStmt p d)
        (when (le (t.c.rpf "max") (t.c.rpf "n")) [call (t.c.fn "Reserve") (t.c.args ++ [u32l 1])])
        (m.toStore loc0) = .ok (m.toStore loc0, .normal) := by
      simp only [when, Stmt.when, execAt, hcondR, bind, Except.bind]
    rw [hxR] at hex; simp only [bind, Except.bind] at hex
    have hnoTail : stmtNoAF (fun nm => nm == t.c.fn "Upheap")
        (blk [ Amcc.Gen.set (lv "_n") (t.c.rpf "n")
             , Amcc.Gen.set (t.c.pf "n") (add (rv "_n") (u32l 1))
             , callTo "_ni" (t.c.fn "Upheap") (t.c.args ++ [rv "row", rv "_n"])
             , Amcc.Gen.set (fx "row" (Bheap.idxF t.c)) (rv "_ni")
             , Amcc.Gen.set (fx "row" (Bheap.inF t.c)) (bl true)
             , Amcc.Gen.set (lv "_a") (t.c.rpf "elems")
             , Amcc.Gen.set (Bheap.at_ "_a" "_ni") (rv "row") ]) = true := by
      simp [blk, Stmt.block, callTo, Amcc.Gen.set, stmtNoAF]
    have hupNo : stmtNoAF (fun _ => false) (Bheap.upheapDef t.c t.key).body = true := by
      simp [Bheap.upheapDef, FieldCtx.fnP, blk, Stmt.block, ifte, loopW, Amcc.Gen.set, ret, stmtNoAF]
    exact execAt_noAF (okCall := fun nm => nm == t.c.fn "Upheap")
      (fun f fd hf hlk σ σ' out hx => by
        have heq : f = t.c.fn "Upheap" := eq_of_beq hf
        subst heq; rw [hlkU] at hlk; cases hlk
        cases d with
        | zero => exact execAt_noAF (fun _ _ h => by cases h) hupNo hx
        | succ _ => exact execAt_noAF (fun _ _ h => by cases h) hupNo hx)
      hnoTail hex

end Amcc.View.GStore
