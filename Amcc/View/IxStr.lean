import Amcc.Gen.ThashStr
import Amcc.View.Ix

/-!
# String-keyed `Thash` in the database view (`Amcc.View.IxStr`)

This module sits above `Amcc.Gen.ThashStr` (which transitively depends on
`Amcc.View.Laws` via `SpanLibMem`) and provides:
- `strGet_of_smallstr_rep`: connects `Smallstr.Rep` to `ThashStr.strGet`;
- `GStore.thashStr_insert_noAF` and `GStore.thashStrNu_insert_noAF`: alloc/free
  invariance of `InsertMaybe` when the bucket array already has room;
- `View.thashStrV` and `View.thashStrNuV`: `VIx` instances for unique and
  non-unique string-keyed `Thash` indexes.
-/

namespace Amcc.View

open CSubset Amcc.Logic Amcc.Gen Amcc.Exec Amcc.Gen.ThashC Amcc.Gen.ThashStr
open Amcc.View.ExactAlloc

/-- A `Smallstr.Rep` on row `q` yields `ThashStr.strGet` equal to its abstract bytes. -/
theorem strGet_of_smallstr_rep {f : Ident} {N : Nat} {m : Mem} {q : Path} {v : List UInt8}
    (h : Smallstr.Rep f N m q v) : ThashStr.strGet f m q = some v := by
  obtain ⟨bs, k, h1, h2, hinv, hrep⟩ := h
  exact ThashStr.strGet_eq.mpr ⟨bs, k, h1, h2, by have := hinv.size; have := hinv.count; omega, hrep⟩

namespace GStore

open Amcc.View.GStore

/-- `span_eq` executes no `.alloc`, `.free`, or `.call`. -/
theorem span_eq_noAF : stmtNoAF (fun _ => false) SpanLib.eqDef.body = true := rfl

/-- When a unique string-keyed `Thash` already has `len + 1 ≤ buckets_n`, `InsertMaybe`
preserves `(al, ah, next)`. -/
theorem thashStr_insert_noAF {p : Program} {c : FieldCtx} {key : Ident}
    (hv : (strG c key).Valid)
    (hlkI : lookupFun p (c.fn "InsertMaybe") = .ok (Thash.insertMaybeStrDef c key))
    (hlkH : lookupFun p (c.fn "Hash") = .ok (Thash.hashStrDef c))
    (hlkE : lookupFun p "span_eq" = .ok SpanLib.eqDef)
    (hlkR : lookupFun p (c.fn "Reserve") = .ok (Thash.reserveDef c))
    (hlkA : lookupFun p (c.fn "AbsReserve") = .ok (Thash.absReserveDef c))
    {m m' : Mem} {o q : Path} {rs : List Path} {r : Option Value} {d : Nat}
    (hown : OwnerAt c o) (hr : (strG c key).Rep m o rs) (hfresh : m.Fresh)
    (hq : q ∉ rs) (hrdy : (strG c key).Ready m q) (hsep : Rbtree.SepOn o (q :: rs)) (hcap : rs.length + 3 < 2 ^ 29)
    {nb : UInt32} (hbN : rdP m o (strG c key).bN = some (.u32 nb)) (hroom : rs.length + 1 ≤ nb.toNat)
    (hc : callAt p (d + 2) m (c.fn "InsertMaybe") (argsV c o ++ [.ptr q]) = .ok (m', r)) :
    m'.al = m.al ∧ m'.ah = m.ah ∧ m'.next = m.next := by
  let g := strG c key
  have hd := hv.distinct
  have hg := g.rep_glob hr hown
  obtain ⟨hinl, _, hhvS, hdq⟩ := hrdy
  obtain ⟨kq, hkq⟩ := Option.isSome_iff_exists.mp hdq
  have hSq : ∀ x, x ∈ rs → Sep q x := fun x hx => hsep q x (Or.inr (by simp)) (Or.inr (by simp [hx]))
  have hSoq : Sep o q := hsep o q (Or.inl rfl) (Or.inr (by simp))
  have hqne : ∀ x ∈ rs, x ≠ q := fun x hx e => hq (e ▸ hx)
  let ls : List LocalDef :=
    [boolL "_ret", u32L "_idx", u32L "_it", u32L "_bd", Thash.bucketsL c "_b", ptrL "_e" c.elem, boolL "_eq"]
  have hfr := frame_fnPV (c := c) (m := m) hown hg (op := "InsertMaybe") (ps := [("row", c.eT)])
    (r := some (.scalar .bool)) (ls := ls)
    (body := g.insertSS (Thash.keySpan key "row") (Thash.dupStr c key))
    (by unfold ThashC.G.insertSS ThashC.G.insSS Thash.dupStr Thash.keySpan FieldCtx.args
        cases c.glob <;>
          simp [g, strG, blk, when, Stmt.when, Stmt.block, ifte, loopW, call, callTo, rv, fx, rf,
            Amcc.Gen.set, lv, sub, add, le, land, notNull, Thash.slot,
            stmtMentions, exprMentions, lvalMentions, FieldCtx.rpf, FieldCtx.pf])
    (by
      intro ld hld
      simp only [ls, List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := [.ptr q]) rfl
  change buildFrame m (Thash.insertMaybeStrDef c key) (argsV c o ++ [.ptr q]) = _ at hfr
  generalize hloc : frameOfV c o [("row", c.eT)] [.ptr q] ls = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by
    rw [← hloc]; simp only [ls]; revert hown; unfold OwnerAt frameOfV
    cases c.glob <;> intro hh <;> (try subst hh) <;>
      simp [Env.get?, bp, nlv, initV, u32L, boolL, LocalDef.zeroed, Thash.bucketsL]
  have hrow : loc0.get? "row" = some (.ptr q) := by
    rw [← hloc]; simp only [ls]; revert hown; unfold OwnerAt frameOfV
    cases c.glob <;> intro hh <;> (try subst hh) <;>
      simp [Env.get?, bp, nlv, initV, u32L, boolL, LocalDef.zeroed, Thash.bucketsL]
  have hret0 : loc0.get? "_ret" = some (.bool false) := by
    rw [← hloc]; simp only [ls]; revert hown; unfold OwnerAt frameOfV
    cases c.glob <;> intro hh <;> (try subst hh) <;>
      simp [Env.get?, bp, nlv, initV, u32L, boolL, LocalDef.zeroed, Thash.bucketsL]
  have hidx0 : loc0.get? "_idx" = some (.u32 0) := by
    rw [← hloc]; simp only [ls]; revert hown; unfold OwnerAt frameOfV
    cases c.glob <;> intro hh <;> (try subst hh) <;>
      simp [Env.get?, bp, nlv, initV, u32L, boolL, LocalDef.zeroed, Thash.bucketsL]
  simp only [callAt, hlkI, hfr, bind, Except.bind] at hc
  cases hex : execStmt p (d + 2) (Thash.insertMaybeStrDef c key).body (m.toStore loc0) with
  | error _ => rw [hex] at hc; cases hc
  | ok res =>
    rw [hex] at hc
    obtain ⟨σf, outf⟩ := res
    have hmf : σf.toMem = m' := by
      cases outf <;> (simp only [Except.ok.injEq, Prod.mk.injEq] at hc; exact hc.1)
    rw [← hmf]
    change execAt p (execStmt p (d + 1))
      (.seq (Amcc.Gen.set (lv "_ret") (bl true))
        (.seq (when (lnot (rf "row" (Thash.inF c)))
          (callTo "_idx" (c.fn "Hash") [Thash.keySpan key "row"] ::
           Amcc.Gen.set (fx "row" (Thash.hashF c)) (rv "_idx") ::
           when (le (c.rpf "buckets_n") (c.rpf "n")) [call (c.fn "Reserve") (c.args ++ [u32l 1])] ::
           [ Amcc.Gen.set (lv "_idx") (.bin .band (rf "row" (Thash.hashF c)) (sub (c.rpf "buckets_n") (u32l 1)))
           , Amcc.Gen.set (lv "_b") (c.rpf "buckets_elems")
           , Amcc.Gen.set (lv "_e") (.rd (Thash.slot "_b" "_idx"))
           , Amcc.Gen.set (lv "_bd") (add (c.rpf "n") (u32l 1))
           , Thash.dupStr c key
           , when (rv "_ret")
             [ Amcc.Gen.set (fx "row" (Thash.nextF c)) (.rd (Thash.slot "_b" "_idx"))
             , Amcc.Gen.set (Thash.slot "_b" "_idx") (rv "row")
             , Amcc.Gen.set (fx "row" (Thash.inF c)) (bl true)
             , Amcc.Gen.set (c.pf "n") (add (c.rpf "n") (u32l 1)) ] ]))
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
    have hflag : evalExpr (m.toStore loc1) (lnot (rf "row" (Thash.inF c))) = .ok (.bool true) :=
      ev_lnot (ev_pq h1row hinl)
    simp only [when, Stmt.when, execAt, hflag, bind, Except.bind] at hxw
    change execAt p (execStmt p (d + 1))
      (.seq (callTo "_idx" (c.fn "Hash") [Thash.keySpan key "row"])
        (.seq (Amcc.Gen.set (fx "row" (Thash.hashF c)) (rv "_idx"))
          (.seq (when (le (c.rpf "buckets_n") (c.rpf "n")) [call (c.fn "Reserve") (c.args ++ [u32l 1])])
            (blk [ Amcc.Gen.set (lv "_idx") (.bin .band (rf "row" (Thash.hashF c)) (sub (c.rpf "buckets_n") (u32l 1)))
                 , Amcc.Gen.set (lv "_b") (c.rpf "buckets_elems")
                 , Amcc.Gen.set (lv "_e") (.rd (Thash.slot "_b" "_idx"))
                 , Amcc.Gen.set (lv "_bd") (add (c.rpf "n") (u32l 1))
                 , Thash.dupStr c key
                 , when (rv "_ret")
                   [ Amcc.Gen.set (fx "row" (Thash.nextF c)) (.rd (Thash.slot "_b" "_idx"))
                   , Amcc.Gen.set (Thash.slot "_b" "_idx") (rv "row")
                   , Amcc.Gen.set (fx "row" (Thash.inF c)) (bl true)
                   , Amcc.Gen.set (c.pf "n") (add (c.rpf "n") (u32l 1)) ] ]))))
      (m.toStore loc1) = .ok (σw, outw) at hxw
    rw [execAt_seq'] at hxw
    obtain ⟨kv, hkv, hcH⟩ := (ThashStr.hashCode (u := true) hlkH).hash (m := m) (loc := loc1) (d := d + 1) h1row hkq
    have hx2 : execAt p (execStmt p (d + 1)) (callTo "_idx" (c.fn "Hash") [Thash.keySpan key "row"]) (m.toStore loc1) =
        .ok (m.toStore (loc1.set "_idx" (.u32 (fnv kq))), .normal) :=
      x_call_some (p := p) (d := d + 1) (m := m) (loc := loc1) (x := "_idx") h1idx (args1 hkv) hcH
    rw [hx2] at hxw; simp only [bind, Except.bind] at hxw
    generalize hl2 : loc1.set "_idx" (.u32 (fnv kq)) = loc2 at hxw
    have h2 : ∀ y, y ≠ "_idx" → loc2.get? y = loc1.get? y := fun y hy => by rw [← hl2, Env.get?_set_ne _ hy]
    have h2idx : loc2.get? "_idx" = some (.u32 (fnv kq)) := by rw [← hl2, Env.get?_set_self, h1idx]; rfl
    have h2row : loc2.get? "row" = some (.ptr q) := by rw [h2 _ (by decide)]; exact h1row
    have h2par : loc2.get? "parent" = some (.ptr o) := by rw [h2 _ (by decide)]; exact h1par
    rw [execAt_seq'] at hxw
    obtain ⟨hv0, hhv0⟩ := Option.isSome_iff_exists.mp hhvS
    have hx3 : execAt p (execStmt p (d + 1)) (Amcc.Gen.set (fx "row" (Thash.hashF c)) (rv "_idx")) (m.toStore loc2) =
        .ok ((wrP m q g.hv (.u32 (fnv kq))).toStore loc2, .normal) :=
      x_set_pq (p := p) (c := execStmt p (d + 1)) h2row hhv0 (ev_var h2idx)
    rw [hx3] at hxw; simp only [bind, Except.bind] at hxw
    generalize hm1 : wrP m q g.hv (.u32 (fnv kq)) = m1 at hxw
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
      rw [← hm1]
      exact (ThashC.G.rdP_wrP_sep' hSoq.symm (fun _ => hd.bN_hv)).trans hbN
    have h1al : m1.al = m.al := by rw [← hm1]; exact (ThashC.G.wrP_al_ah m q g.hv _).1
    have h1ah : m1.ah = m.ah := by rw [← hm1]; exact (ThashC.G.wrP_al_ah m q g.hv _).2
    have h1nx : m1.next = m.next := by rw [← hm1]; exact wrP_next_eq m q g.hv _
    have _ := hlkR; have _ := hlkA; have _ := hfresh1
    have hcnt1 : rdP m1 o g.cnt = some (.u32 (UInt32.ofNat rs.length)) := by obtain ⟨_, _, _, h, -⟩ := hr1; exact h
    have hlen1N : (UInt32.ofNat rs.length).toNat = rs.length := by rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have hcondR : evalExpr (m1.toStore loc2) (le (c.rpf "buckets_n") (c.rpf "n")) = .ok (.bool false) := by
      have h := ev_bin_ok (o := .le) (by decide) (by decide) (ev_pq h2par hbN1) (ev_pq h2par hcnt1) rfl
      have hleF : decide (nb ≤ UInt32.ofNat rs.length) = false := by
        rw [decide_eq_false_iff_not, UInt32.le_iff_toNat_le]; omega
      rwa [hleF] at h
    rw [execAt_seq'] at hxw
    have hx4 : execAt p (execStmt p (d + 1))
        (when (le (c.rpf "buckets_n") (c.rpf "n")) [call (c.fn "Reserve") (c.args ++ [u32l 1])])
        (m1.toStore loc2) = .ok (m1.toStore loc2, .normal) := by
      simp only [when, Stmt.when, execAt, hcondR, bind, Except.bind]
    rw [hx4] at hxw; simp only [bind, Except.bind] at hxw
    have hnoTail : stmtNoAF (fun nm => nm == "span_eq")
        (blk [ Amcc.Gen.set (lv "_idx") (.bin .band (rf "row" (Thash.hashF c)) (sub (c.rpf "buckets_n") (u32l 1)))
             , Amcc.Gen.set (lv "_b") (c.rpf "buckets_elems")
             , Amcc.Gen.set (lv "_e") (.rd (Thash.slot "_b" "_idx"))
             , Amcc.Gen.set (lv "_bd") (add (c.rpf "n") (u32l 1))
             , Thash.dupStr c key
             , when (rv "_ret")
               [ Amcc.Gen.set (fx "row" (Thash.nextF c)) (.rd (Thash.slot "_b" "_idx"))
               , Amcc.Gen.set (Thash.slot "_b" "_idx") (rv "row")
               , Amcc.Gen.set (fx "row" (Thash.inF c)) (bl true)
               , Amcc.Gen.set (c.pf "n") (add (c.rpf "n") (u32l 1)) ] ]) = true := by
      simp [Thash.dupStr, blk, Stmt.block, when, Stmt.when, ifte, loopW, Amcc.Gen.set, callTo, stmtNoAF]
    have hwa := execAt_noAF (okCall := fun nm => nm == "span_eq") (fun f fd hok hlk σ σ' o' hce => by
      have heq : f = "span_eq" := eq_of_beq hok
      subst heq; rw [hlkE] at hlk; cases hlk
      exact execStmt_noAF_closed (okCall := fun _ => false) (fun _ _ h => by cases h) span_eq_noAF hce) hnoTail hxw
    have hwa' : σw.al = m.al ∧ σw.ah = m.ah ∧ σw.next = m.next :=
      ⟨hwa.1.trans h1al, hwa.2.1.trans h1ah, hwa.2.2.trans h1nx⟩
    cases outw with
    | normal =>
      have hretNo : stmtNoAF (fun _ => false) (ret (rv "_ret")) = true := rfl
      have hra := execAt_noAF (fun _ _ h => by cases h) hretNo hexRet
      exact ⟨hra.1.trans hwa'.1, hra.2.1.trans hwa'.2.1, hra.2.2.trans hwa'.2.2⟩
    | ret _ => cases hexRet; exact hwa'

/-- When a non-unique string-keyed `Thash` already has `len + 1 ≤ buckets_n`, `InsertMaybe`
preserves `(al, ah, next)`. -/
theorem thashStrNu_insert_noAF {p : Program} {c : FieldCtx} {key : Ident}
    (hv : (strG c key false).Valid)
    (hlkI : lookupFun p (c.fn "InsertMaybe") = .ok (Thash.insertMaybeNuStrDef c key))
    (hlkH : lookupFun p (c.fn "Hash") = .ok (Thash.hashStrDef c))
    (hlkR : lookupFun p (c.fn "Reserve") = .ok (Thash.reserveDef c))
    (hlkA : lookupFun p (c.fn "AbsReserve") = .ok (Thash.absReserveDef c))
    {m m' : Mem} {o q : Path} {rs : List Path} {r : Option Value} {d : Nat}
    (hown : OwnerAt c o) (hr : (strG c key false).Rep m o rs) (hfresh : m.Fresh)
    (hq : q ∉ rs) (hrdy : (strG c key false).Ready m q) (hsep : Rbtree.SepOn o (q :: rs)) (hcap : rs.length + 3 < 2 ^ 29)
    {nb : UInt32} (hbN : rdP m o (strG c key false).bN = some (.u32 nb)) (hroom : rs.length + 1 ≤ nb.toNat)
    (hc : callAt p (d + 2) m (c.fn "InsertMaybe") (argsV c o ++ [.ptr q]) = .ok (m', r)) :
    m'.al = m.al ∧ m'.ah = m.ah ∧ m'.next = m.next := by
  let g := strG c key false
  have hd := hv.distinct
  have hg := g.rep_glob hr hown
  obtain ⟨hinl, _, hhvS, hdq⟩ := hrdy
  obtain ⟨kq, hkq⟩ := Option.isSome_iff_exists.mp hdq
  have hSq : ∀ x, x ∈ rs → Sep q x := fun x hx => hsep q x (Or.inr (by simp)) (Or.inr (by simp [hx]))
  have hSoq : Sep o q := hsep o q (Or.inl rfl) (Or.inr (by simp))
  have hqne : ∀ x ∈ rs, x ≠ q := fun x hx e => hq (e ▸ hx)
  let ls : List LocalDef := [boolL "_ret", u32L "_idx", Thash.bucketsL c "_b"]
  have hfr := frame_fnPV (c := c) (m := m) hown hg (op := "InsertMaybe") (ps := [("row", c.eT)])
    (r := some (.scalar .bool)) (ls := ls)
    (body := g.insertNuSS (Thash.keySpan key "row"))
    (by unfold ThashC.G.insertNuSS ThashC.G.insNuSS Thash.keySpan FieldCtx.args
        cases c.glob <;>
          simp [g, strG, blk, when, Stmt.when, Stmt.block, call, callTo, rv, fx, rf,
            Amcc.Gen.set, lv, sub, add, le, Thash.slot, stmtMentions, exprMentions, lvalMentions,
            FieldCtx.rpf, FieldCtx.pf])
    (by
      intro ld hld
      simp only [ls, List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := [.ptr q]) rfl
  change buildFrame m (Thash.insertMaybeNuStrDef c key) (argsV c o ++ [.ptr q]) = _ at hfr
  generalize hloc : frameOfV c o [("row", c.eT)] [.ptr q] ls = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by
    rw [← hloc]; simp only [ls]; revert hown; unfold OwnerAt frameOfV
    cases c.glob <;> intro hh <;> (try subst hh) <;>
      simp [Env.get?, bp, nlv, initV, u32L, boolL, LocalDef.zeroed, Thash.bucketsL]
  have hrow : loc0.get? "row" = some (.ptr q) := by
    rw [← hloc]; simp only [ls]; revert hown; unfold OwnerAt frameOfV
    cases c.glob <;> intro hh <;> (try subst hh) <;>
      simp [Env.get?, bp, nlv, initV, u32L, boolL, LocalDef.zeroed, Thash.bucketsL]
  have hret0 : loc0.get? "_ret" = some (.bool false) := by
    rw [← hloc]; simp only [ls]; revert hown; unfold OwnerAt frameOfV
    cases c.glob <;> intro hh <;> (try subst hh) <;>
      simp [Env.get?, bp, nlv, initV, u32L, boolL, LocalDef.zeroed, Thash.bucketsL]
  have hidx0 : loc0.get? "_idx" = some (.u32 0) := by
    rw [← hloc]; simp only [ls]; revert hown; unfold OwnerAt frameOfV
    cases c.glob <;> intro hh <;> (try subst hh) <;>
      simp [Env.get?, bp, nlv, initV, u32L, boolL, LocalDef.zeroed, Thash.bucketsL]
  simp only [callAt, hlkI, hfr, bind, Except.bind] at hc
  cases hex : execStmt p (d + 2) (Thash.insertMaybeNuStrDef c key).body (m.toStore loc0) with
  | error _ => rw [hex] at hc; cases hc
  | ok res =>
    rw [hex] at hc
    obtain ⟨σf, outf⟩ := res
    have hmf : σf.toMem = m' := by
      cases outf <;> (simp only [Except.ok.injEq, Prod.mk.injEq] at hc; exact hc.1)
    rw [← hmf]
    change execAt p (execStmt p (d + 1))
      (.seq (Amcc.Gen.set (lv "_ret") (bl true))
        (.seq (when (lnot (rf "row" (Thash.inF c)))
          (callTo "_idx" (c.fn "Hash") [Thash.keySpan key "row"] ::
           Amcc.Gen.set (fx "row" (Thash.hashF c)) (rv "_idx") ::
           when (le (c.rpf "buckets_n") (c.rpf "n")) [call (c.fn "Reserve") (c.args ++ [u32l 1])] ::
           [ Amcc.Gen.set (lv "_idx") (.bin .band (rf "row" (Thash.hashF c)) (sub (c.rpf "buckets_n") (u32l 1)))
           , Amcc.Gen.set (lv "_b") (c.rpf "buckets_elems")
           , Amcc.Gen.set (fx "row" (Thash.nextF c)) (.rd (Thash.slot "_b" "_idx"))
           , Amcc.Gen.set (Thash.slot "_b" "_idx") (rv "row")
           , Amcc.Gen.set (fx "row" (Thash.inF c)) (bl true)
           , Amcc.Gen.set (c.pf "n") (add (c.rpf "n") (u32l 1)) ]))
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
    have hflag : evalExpr (m.toStore loc1) (lnot (rf "row" (Thash.inF c))) = .ok (.bool true) :=
      ev_lnot (ev_pq h1row hinl)
    simp only [when, Stmt.when, execAt, hflag, bind, Except.bind] at hxw
    change execAt p (execStmt p (d + 1))
      (.seq (callTo "_idx" (c.fn "Hash") [Thash.keySpan key "row"])
        (.seq (Amcc.Gen.set (fx "row" (Thash.hashF c)) (rv "_idx"))
          (.seq (when (le (c.rpf "buckets_n") (c.rpf "n")) [call (c.fn "Reserve") (c.args ++ [u32l 1])])
            (blk [ Amcc.Gen.set (lv "_idx") (.bin .band (rf "row" (Thash.hashF c)) (sub (c.rpf "buckets_n") (u32l 1)))
                 , Amcc.Gen.set (lv "_b") (c.rpf "buckets_elems")
                 , Amcc.Gen.set (fx "row" (Thash.nextF c)) (.rd (Thash.slot "_b" "_idx"))
                 , Amcc.Gen.set (Thash.slot "_b" "_idx") (rv "row")
                 , Amcc.Gen.set (fx "row" (Thash.inF c)) (bl true)
                 , Amcc.Gen.set (c.pf "n") (add (c.rpf "n") (u32l 1)) ]))))
      (m.toStore loc1) = .ok (σw, outw) at hxw
    rw [execAt_seq'] at hxw
    obtain ⟨kv, hkv, hcH⟩ := (ThashStr.hashCode (u := false) hlkH).hash (m := m) (loc := loc1) (d := d + 1) h1row hkq
    have hx2 : execAt p (execStmt p (d + 1)) (callTo "_idx" (c.fn "Hash") [Thash.keySpan key "row"]) (m.toStore loc1) =
        .ok (m.toStore (loc1.set "_idx" (.u32 (fnv kq))), .normal) :=
      x_call_some (p := p) (d := d + 1) (m := m) (loc := loc1) (x := "_idx") h1idx (args1 hkv) hcH
    rw [hx2] at hxw; simp only [bind, Except.bind] at hxw
    generalize hl2 : loc1.set "_idx" (.u32 (fnv kq)) = loc2 at hxw
    have h2 : ∀ y, y ≠ "_idx" → loc2.get? y = loc1.get? y := fun y hy => by rw [← hl2, Env.get?_set_ne _ hy]
    have h2idx : loc2.get? "_idx" = some (.u32 (fnv kq)) := by rw [← hl2, Env.get?_set_self, h1idx]; rfl
    have h2row : loc2.get? "row" = some (.ptr q) := by rw [h2 _ (by decide)]; exact h1row
    have h2par : loc2.get? "parent" = some (.ptr o) := by rw [h2 _ (by decide)]; exact h1par
    rw [execAt_seq'] at hxw
    obtain ⟨hv0, hhv0⟩ := Option.isSome_iff_exists.mp hhvS
    have hx3 : execAt p (execStmt p (d + 1)) (Amcc.Gen.set (fx "row" (Thash.hashF c)) (rv "_idx")) (m.toStore loc2) =
        .ok ((wrP m q g.hv (.u32 (fnv kq))).toStore loc2, .normal) :=
      x_set_pq (p := p) (c := execStmt p (d + 1)) h2row hhv0 (ev_var h2idx)
    rw [hx3] at hxw; simp only [bind, Except.bind] at hxw
    generalize hm1 : wrP m q g.hv (.u32 (fnv kq)) = m1 at hxw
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
      rw [← hm1]
      exact (ThashC.G.rdP_wrP_sep' hSoq.symm (fun _ => hd.bN_hv)).trans hbN
    have h1al : m1.al = m.al := by rw [← hm1]; exact (ThashC.G.wrP_al_ah m q g.hv _).1
    have h1ah : m1.ah = m.ah := by rw [← hm1]; exact (ThashC.G.wrP_al_ah m q g.hv _).2
    have h1nx : m1.next = m.next := by rw [← hm1]; exact wrP_next_eq m q g.hv _
    have _ := hlkR; have _ := hlkA; have _ := hfresh1
    have hcnt1 : rdP m1 o g.cnt = some (.u32 (UInt32.ofNat rs.length)) := by obtain ⟨_, _, _, h, -⟩ := hr1; exact h
    have hlen1N : (UInt32.ofNat rs.length).toNat = rs.length := by rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have hcondR : evalExpr (m1.toStore loc2) (le (c.rpf "buckets_n") (c.rpf "n")) = .ok (.bool false) := by
      have h := ev_bin_ok (o := .le) (by decide) (by decide) (ev_pq h2par hbN1) (ev_pq h2par hcnt1) rfl
      have hleF : decide (nb ≤ UInt32.ofNat rs.length) = false := by
        rw [decide_eq_false_iff_not, UInt32.le_iff_toNat_le]; omega
      rwa [hleF] at h
    rw [execAt_seq'] at hxw
    have hx4 : execAt p (execStmt p (d + 1))
        (when (le (c.rpf "buckets_n") (c.rpf "n")) [call (c.fn "Reserve") (c.args ++ [u32l 1])])
        (m1.toStore loc2) = .ok (m1.toStore loc2, .normal) := by
      simp only [when, Stmt.when, execAt, hcondR, bind, Except.bind]
    rw [hx4] at hxw; simp only [bind, Except.bind] at hxw
    have hnoTail : stmtNoAF (fun _ => false)
        (blk [ Amcc.Gen.set (lv "_idx") (.bin .band (rf "row" (Thash.hashF c)) (sub (c.rpf "buckets_n") (u32l 1)))
             , Amcc.Gen.set (lv "_b") (c.rpf "buckets_elems")
             , Amcc.Gen.set (fx "row" (Thash.nextF c)) (.rd (Thash.slot "_b" "_idx"))
             , Amcc.Gen.set (Thash.slot "_b" "_idx") (rv "row")
             , Amcc.Gen.set (fx "row" (Thash.inF c)) (bl true)
             , Amcc.Gen.set (c.pf "n") (add (c.rpf "n") (u32l 1)) ]) = true := by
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

end GStore

/-! ## `VIx` instances for string-keyed `Thash` -/

private theorem thashStr_rreadyStrWrite {c : FieldCtx} {key : Ident} {u : Bool}
    (hv : (strG c key u).Valid) {m m' : Mem} {q : Path} {f : Ident} {N : Nat} {v' : Templates.Smallstr.Str}
    (hsk : some key = some f) (hr : (strG c key u).Ready m q)
    (hrep : Smallstr.Rep f N m' q v') (hpw : PWrites (Smallstr.Foot q f) m m') :
    (strG c key u).Ready m' q := by
  cases hsk
  have hnd : [key, Smallstr.cntF key, (strG c key u).nx, (strG c key u).hv, (strG c key u).inl].Nodup :=
    (List.nodup_append.mp hv).1
  have hdisj : ∀ g, g ≠ key → g ≠ Smallstr.cntF key → (rdP m q g).isSome → rdP m' q g = rdP m q g :=
    fun g h1 h2 hs => hpw.2 (fldPath q g) (fun w hw => by
      rcases hw with rfl | rfl
      · have hd : Disj [PathStep.fld key] [.fld g] := by
          unfold Disj; simp [List.cons_prefix_cons, h1, h1.symm]
        simpa [pathApp, fldPath] using overlaps_pathApp (P := q) (fs := []) hd
      · have hd : Disj [PathStep.fld (Smallstr.cntF key)] [.fld g] := by
          unfold Disj; simp [List.cons_prefix_cons, h2, h2.symm]
        simpa [pathApp, fldPath] using overlaps_pathApp (P := q) (fs := []) hd) hs
  have hnd1 : key ≠ (strG c key u).nx ∧ key ≠ (strG c key u).hv ∧ key ≠ (strG c key u).inl := by
    have h1 := (List.nodup_cons.mp hnd).1
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h1
    exact ⟨h1.2.1, h1.2.2.1, h1.2.2.2⟩
  have hnd2 : Smallstr.cntF key ≠ (strG c key u).nx ∧ Smallstr.cntF key ≠ (strG c key u).hv ∧
      Smallstr.cntF key ≠ (strG c key u).inl := by
    have h2 := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h2
    exact ⟨h2.1, h2.2.1, h2.2.2⟩
  obtain ⟨bs, k, hA, hC, hI, _⟩ := hrep
  have hsg : ThashStr.strGet key m' q = some (Templates.Smallstr.absRpascal bs k.toNat) :=
    ThashStr.strGet_eq.mpr ⟨bs, k, hA, hC, by have := hI.size; have := hI.count; omega, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hdisj _ hnd1.2.2.symm hnd2.2.2.symm (by rw [hr.1]; rfl)]; exact hr.1
  · rw [hdisj _ hnd1.1.symm hnd2.1.symm hr.2.1]; exact hr.2.1
  · rw [hdisj _ hnd1.2.1.symm hnd2.2.1.symm hr.2.2.1]; exact hr.2.2.1
  · show (ThashStr.strGet key m' q).isSome; rw [hsg]; rfl

/-- Unique string-keyed `Thash` (`ThashStr.strG c key true`). -/
def thashStrV (c : FieldCtx) (key : Ident) (N : Nat) (p : Program) (hv : (strG c key).Valid)
    (hlkI : lookupFun p (c.fn "InsertMaybe") = .ok (Thash.insertMaybeStrDef c key))
    (hlkH : lookupFun p (c.fn "Hash") = .ok (Thash.hashStrDef c))
    (hlkE : lookupFun p "span_eq" = .ok SpanLib.eqDef)
    (hlkR : lookupFun p (c.fn "Reserve") = .ok (Thash.reserveDef c))
    (hlkA : lookupFun p (c.fn "AbsReserve") = .ok (Thash.absReserveDef c))
    (hlkF : lookupFun p (c.fn "Find") = .ok (Thash.findStrDef c key))
    (hlkD : lookupFun p (c.fn "Remove") = .ok (Thash.removeDef c)) : VIx p c where
  S _ := Xref.thashGIx (strG c key) p hv rfl hlkI (ThashStr.insertCode hlkH hlkE)
    hlkR hlkA hlkF (ThashStr.findCode hlkH hlkE) hlkD key true (fun h => ThashStr.keyArg_ka (key := key) h)
  tv _ v := v
  insL _ v q := q :: v
  RReady _ m q := (strG c key).Ready m q
  mem_tv _ _ _ := Iff.rfl
  rows_tv _ _ _ := Iff.rfl
  ins_tv _ _ _ := rfl
  del_tv _ _ _ := rfl
  ready_tv _ _ _ _ _ := Iff.rfl
  mem_insL _ _ _ _ := List.mem_cons
  insN _ v b := b :: v
  insN_map _ _ _ := rfl
  okOf _ o v q h hc := ⟨fun x y hx hy => h x y
    (by rcases hx with rfl | hx <;> simp_all) (by rcases hy with rfl | hy <;> simp_all), hc⟩
  okOfExact _ o v q h hc := ⟨fun x y hx hy => h x y
    (by rcases hx with rfl | hx <;> simp_all) (by rcases hy with rfl | hy <;> simp_all), hc⟩
  okBound_of_lt29 _ h := h
  insNoGrow h := by cases h
  rep_nodup _ _ _ _ hr := by obtain ⟨_, _, _, _, _, _, hnd, -⟩ := hr; exact hnd
  rready_reads _ m m' q h hag :=
    Xref.thashG_ready_reads (strG c key) h (fun f hf => hag _ ⟨q, f, rfl, hf, rfl⟩)
  rz := [(Thash.inF c, .bool false), (Thash.nextF c, .null), (Thash.hashF c, .u32 0), (Smallstr.cntF key, .u8 0)]
  rzArr := [(key, N)]
  readyZero _ m q h harr _ := by
    refine ⟨h (Thash.inF c, .bool false) (by simp),
      by show (rdP m q (Thash.nextF c)).isSome; rw [h (Thash.nextF c, .null) (by simp)]; rfl,
      by show (rdP m q (Thash.hashF c)).isSome; rw [h (Thash.hashF c, .u32 0) (by simp)]; rfl, ?_⟩
    have hsg : ThashStr.strGet key m q = some [] :=
      ThashStr.strGet_eq.mpr ⟨List.replicate (N + 1) 0, 0,
        by rw [List.map_replicate]; exact harr (key, N) (by simp),
        h (Smallstr.cntF key, .u8 0) (by simp), by simp, rfl⟩
    show (ThashStr.strGet key m q).isSome
    rw [hsg]; rfl
  oz := (Empty.thashGZ (strG c key)).map (fun x => (x.1, x.2.val))
  repZero _ m o h := Empty.G.rep_zero (fun x hx => h (x.1, x.2.val) (List.mem_map_of_mem hx))
  auxZero m o h w := by
    rintro ⟨b, hb, -⟩
    rw [h ((strG c key).bE, .null) (List.mem_map_of_mem (f := fun x : Ident × Empty.Z => (x.1, x.2.val))
      (a := ((strG c key).bE, Empty.Z.null)) (List.mem_cons_self ..))] at hb
    cases hb
  rep_key _ _ _ _ _ _ h := h
  rready_key _ _ _ _ _ h := h
  kOk _ _ _ := False
  kT := none
  strKey := some key
  kOk_of _ _ _ h := by cases h
  rreadyWrite _ _ _ _ _ _ _ _ _ h := h.elim
  rreadyStrWrite _ _ _ _ _ _ _ hsk hr hrep hpw := thashStr_rreadyStrWrite hv hsk hr hrep hpw
  room m o := match rdP m o (strG c key).bN with | some (.u32 nb) => nb.toNat | _ => 0
  roomZ := 0
  roomC := none
  room_const _ h := by cases h
  room_reads m m' o h := by rw [h (strG c key).bN (by simp [G.parFields])]
  roomZero m o h := by
    rw [h ((strG c key).bN, .u32 0) (List.mem_map_of_mem (f := fun x : Ident × Empty.Z => (x.1, x.2.val))
      (a := ((strG c key).bN, Empty.Z.zero)) (by simp [Empty.thashGZ]))]; rfl
  blk m o := match rdP m o (strG c key).bE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none
  blk_reads m m' o h := by rw [h (strG c key).bE (by simp [G.parFields])]
  blkZero m o h := by
    rw [h ((strG c key).bE, .null) (List.mem_map_of_mem (f := fun x : Ident × Empty.Z => (x.1, x.2.val))
      (a := ((strG c key).bE, Empty.Z.null)) (by simp [Empty.thashGZ]))]
  insRoom _ m o v q d hf hown hr hrdy hok hroom := by
    obtain ⟨hsep, hcap⟩ := hok
    cases hb : rdP m o (strG c key).bN with
    | none => simp [hb] at hroom
    | some w =>
      cases w <;> simp [hb] at hroom
      next nb =>
      have hq : q ∉ v := Xref.thashG_not_mem (strG c key) hr hrdy.1
      rcases (strG c key).insertMaybe_spec hv hlkI (ThashStr.insertCode hlkH hlkE) hlkR hlkA hown hr hf hq hrdy hsep hcap d with
        ⟨-, -, -, -, hfew⟩ | ⟨m', w, hc, -, hrt, hrf, -, hblk, hbn⟩
      · exact absurd (hfew nb hb) (by omega)
      have hbn' := hbn nb hb hroom
      have hnoAF := GStore.thashStr_insert_noAF hv hlkI hlkH hlkE hlkR hlkA hown hr hf hq hrdy hsep hcap hb hroom hc
      have hf' : m'.Fresh := (callAt_fresh hc).2 hf
      have hr' : (strG c key).Rep m' o (if w then q :: v else v) := by cases w; exact hrf rfl; exact hrt rfl
      obtain ⟨nb', _, hbN', -, hcase', -⟩ := hr'
      rcases hcase' with ⟨rfl, -, -⟩ | ⟨-, b', hbE', ⟨harr', -, -⟩, -, -⟩
      · rw [hbn', hb] at hbN'; cases hbN'; simp at hroom
      have hlt : b' < m.next := by
        rw [← hnoAF.2.2]
        exact hf'.lt (show (m'.hp.get? b').isSome by rw [← readMem_root, harr']; rfl)
      rcases hblk b' hbE' with ⟨b'', hbE, e⟩ | hge
      · cases e
        exact ⟨m', _, hc, by simp only [hbn', hb], by simp only [hbE', hbE]⟩
      · omega
  remRoom _ m m' o v q d hown hr hq hc := by
    obtain ⟨m'', hc', -, -, -, hbE, -, -, -, hbn⟩ := (strG c key).remove_spec hv hlkD hown hr hq d
    change callAt p d m (c.fn "Remove") (argsV c o ++ [.ptr q]) = _ at hc'
    rw [Nat.add_zero] at hc; rw [hc] at hc'; cases hc'
    exact ⟨by simp only [hbn], by simp only [hbE]⟩
  absRsv := true
  absRsvSpec _ _ m o v n d hf hown hr hn hvn := by
    rcases (strG c key).absReserve_spec hv hlkA hown hr hf n (by omega) d with
      ⟨k, nb, hc, hg, -⟩ | ⟨m', hc, hr', ⟨nb, hnb, hle, hnb30⟩, hpw, haux, -⟩
    · exact Or.inl ⟨k, _, hc, hg⟩
    · refine Or.inr ⟨m', hc, hr', ?_, hpw.mono (fun w hw => ?_), fun w ⟨b', hb', e⟩ => ?_⟩
      · show n.toNat ≤ (match rdP m' o (strG c key).bN with | some (.u32 nb) => nb.toNat | _ => 0)
        simp only [hnb]
        rw [Tary.u32_toNat (show nb < 2 ^ 32 by omega)]; exact hle
      · rcases hw with ⟨f, hf, rfl⟩ | ⟨a, f, ha, hf, rfl⟩ | hb
        · exact Or.inl ⟨o, f, rfl, hf, rfl⟩
        · exact Or.inr (Or.inl ⟨a, f, ha, hf, rfl⟩)
        · exact Or.inr (Or.inr hb)
      · subst e
        rcases haux b' hb' with h | h
        · exact Or.inl h
        · exact Or.inr ⟨b', h, rfl⟩
  rsv1 := false
  rsv1Spec h := by cases h
  cntF := some (strG c key).cnt
  cntRead _ m o v f hf hr := by cases hf; obtain ⟨_, _, _, h, -⟩ := hr; exact h
  roomF := none
  roomRead _ _ _ _ _ h := by cases h
  on := (strG c key).parFields
  wn := (strG c key).wFields
  rn := (strG c key).rowFields
  auxF := []
  aux := (strG c key).blkW
  kIns := 2
  kRem := 0
  on_eq _ := rfl
  wn_eq _ := rfl
  rn_eq _ := rfl
  auxF_eq _ := rfl
  aux_eq _ := rfl
  kIns_eq _ := rfl
  kRem_eq _ := rfl

/-- Non-unique string-keyed `Thash` (`ThashStr.strG c key false`). -/
def thashStrNuV (c : FieldCtx) (key : Ident) (N : Nat) (p : Program) (hv : (strG c key false).Valid)
    (hlkI : lookupFun p (c.fn "InsertMaybe") = .ok (Thash.insertMaybeNuStrDef c key))
    (hlkH : lookupFun p (c.fn "Hash") = .ok (Thash.hashStrDef c))
    (hlkR : lookupFun p (c.fn "Reserve") = .ok (Thash.reserveDef c))
    (hlkA : lookupFun p (c.fn "AbsReserve") = .ok (Thash.absReserveDef c))
    (hlkD : lookupFun p (c.fn "Remove") = .ok (Thash.removeDef c)) : VIx p c where
  S _ := Xref.thashNuIx (strG c key false) p hv rfl hlkI (ThashStr.hashCode (u := false) hlkH) hlkR hlkA hlkD
  tv _ v := v
  insL _ v q := q :: v
  RReady _ m q := (strG c key false).Ready m q
  mem_tv _ _ _ := Iff.rfl
  rows_tv _ _ _ := Iff.rfl
  ins_tv _ _ _ := rfl
  del_tv _ _ _ := rfl
  ready_tv _ _ _ _ _ := Iff.rfl
  mem_insL _ _ _ _ := List.mem_cons
  insN _ v b := b :: v
  insN_map _ _ _ := rfl
  okOf _ o v q h hc := ⟨fun x y hx hy => h x y
    (by rcases hx with rfl | hx <;> simp_all) (by rcases hy with rfl | hy <;> simp_all), hc⟩
  okOfExact _ o v q h hc := ⟨fun x y hx hy => h x y
    (by rcases hx with rfl | hx <;> simp_all) (by rcases hy with rfl | hy <;> simp_all), hc⟩
  okBound_of_lt29 _ h := h
  insNoGrow h := by cases h
  rep_nodup _ _ _ _ hr := by obtain ⟨_, _, _, _, _, _, hnd, -⟩ := hr; exact hnd
  rready_reads _ m m' q h hag :=
    Xref.thashG_ready_reads (strG c key false) h (fun f hf => hag _ ⟨q, f, rfl, hf, rfl⟩)
  rz := [(Thash.inF c, .bool false), (Thash.nextF c, .null), (Thash.hashF c, .u32 0), (Smallstr.cntF key, .u8 0)]
  rzArr := [(key, N)]
  readyZero _ m q h harr _ := by
    refine ⟨h (Thash.inF c, .bool false) (by simp),
      by show (rdP m q (Thash.nextF c)).isSome; rw [h (Thash.nextF c, .null) (by simp)]; rfl,
      by show (rdP m q (Thash.hashF c)).isSome; rw [h (Thash.hashF c, .u32 0) (by simp)]; rfl, ?_⟩
    have hsg : ThashStr.strGet key m q = some [] :=
      ThashStr.strGet_eq.mpr ⟨List.replicate (N + 1) 0, 0,
        by rw [List.map_replicate]; exact harr (key, N) (by simp),
        h (Smallstr.cntF key, .u8 0) (by simp), by simp, rfl⟩
    show (ThashStr.strGet key m q).isSome
    rw [hsg]; rfl
  oz := (Empty.thashGZ (strG c key false)).map (fun x => (x.1, x.2.val))
  repZero _ m o h := Empty.G.rep_zero (fun x hx => h (x.1, x.2.val) (List.mem_map_of_mem hx))
  auxZero m o h w := by
    rintro ⟨b, hb, -⟩
    rw [h ((strG c key false).bE, .null) (List.mem_map_of_mem (f := fun x : Ident × Empty.Z => (x.1, x.2.val))
      (a := ((strG c key false).bE, Empty.Z.null)) (List.mem_cons_self ..))] at hb
    cases hb
  rep_key _ _ _ _ _ _ h := h
  rready_key _ _ _ _ _ h := h
  kOk _ _ _ := False
  kT := none
  strKey := some key
  kOk_of _ _ _ h := by cases h
  rreadyWrite _ _ _ _ _ _ _ _ _ h := h.elim
  rreadyStrWrite _ _ _ _ _ _ _ hsk hr hrep hpw := thashStr_rreadyStrWrite hv hsk hr hrep hpw
  room m o := match rdP m o (strG c key false).bN with | some (.u32 nb) => nb.toNat | _ => 0
  roomZ := 0
  roomC := none
  room_const _ h := by cases h
  room_reads m m' o h := by rw [h (strG c key false).bN (by simp [G.parFields])]
  roomZero m o h := by
    rw [h ((strG c key false).bN, .u32 0) (List.mem_map_of_mem (f := fun x : Ident × Empty.Z => (x.1, x.2.val))
      (a := ((strG c key false).bN, Empty.Z.zero)) (by simp [Empty.thashGZ]))]; rfl
  blk m o := match rdP m o (strG c key false).bE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none
  blk_reads m m' o h := by rw [h (strG c key false).bE (by simp [G.parFields])]
  blkZero m o h := by
    rw [h ((strG c key false).bE, .null) (List.mem_map_of_mem (f := fun x : Ident × Empty.Z => (x.1, x.2.val))
      (a := ((strG c key false).bE, Empty.Z.null)) (by simp [Empty.thashGZ]))]
  insRoom _ m o v q d hf hown hr hrdy hok hroom := by
    obtain ⟨hsep, hcap⟩ := hok
    cases hb : rdP m o (strG c key false).bN with
    | none => simp [hb] at hroom
    | some w =>
      cases w <;> simp [hb] at hroom
      next nb =>
      have hq : q ∉ v := Xref.thashG_not_mem (strG c key false) hr hrdy.1
      rcases (strG c key false).insertMaybeNu_spec hv rfl hlkI (ThashStr.hashCode (u := false) hlkH) hlkR hlkA hown hr hf hq hrdy hsep hcap d with
        ⟨-, -, -, -, hfew⟩ | ⟨m', hc, hr', -, hblk, hbn⟩
      · exact absurd (hfew nb hb) (by omega)
      have hbn' := hbn nb hb hroom
      have hnoAF := GStore.thashStrNu_insert_noAF hv hlkI hlkH hlkR hlkA hown hr hf hq hrdy hsep hcap hb hroom hc
      have hf' : m'.Fresh := (callAt_fresh hc).2 hf
      obtain ⟨nb', _, hbN', -, hcase', -⟩ := hr'
      rcases hcase' with ⟨rfl, -, -⟩ | ⟨-, b', hbE', ⟨harr', -, -⟩, -, -⟩
      · rw [hbn', hb] at hbN'; cases hbN'; simp at hroom
      have hlt : b' < m.next := by
        rw [← hnoAF.2.2]
        exact hf'.lt (show (m'.hp.get? b').isSome by rw [← readMem_root, harr']; rfl)
      rcases hblk b' hbE' with ⟨b'', hbE, e⟩ | hge
      · cases e
        exact ⟨m', _, hc, by simp only [hbn', hb], by simp only [hbE', hbE]⟩
      · omega
  remRoom _ m m' o v q d hown hr hq hc := by
    obtain ⟨m'', hc', -, -, -, hbE, -, -, -, hbn⟩ := (strG c key false).remove_spec hv hlkD hown hr hq d
    change callAt p d m (c.fn "Remove") (argsV c o ++ [.ptr q]) = _ at hc'
    rw [Nat.add_zero] at hc; rw [hc] at hc'; cases hc'
    exact ⟨by simp only [hbn], by simp only [hbE]⟩
  absRsv := true
  absRsvSpec _ _ m o v n d hf hown hr hn hvn := by
    rcases (strG c key false).absReserve_spec hv hlkA hown hr hf n (by omega) d with
      ⟨k, nb, hc, hg, -⟩ | ⟨m', hc, hr', ⟨nb, hnb, hle, hnb30⟩, hpw, haux, -⟩
    · exact Or.inl ⟨k, _, hc, hg⟩
    · refine Or.inr ⟨m', hc, hr', ?_, hpw.mono (fun w hw => ?_), fun w ⟨b', hb', e⟩ => ?_⟩
      · show n.toNat ≤ (match rdP m' o (strG c key false).bN with | some (.u32 nb) => nb.toNat | _ => 0)
        simp only [hnb]
        rw [Tary.u32_toNat (show nb < 2 ^ 32 by omega)]; exact hle
      · rcases hw with ⟨f, hf, rfl⟩ | ⟨a, f, ha, hf, rfl⟩ | hb
        · exact Or.inl ⟨o, f, rfl, hf, rfl⟩
        · exact Or.inr (Or.inl ⟨a, f, ha, hf, rfl⟩)
        · exact Or.inr (Or.inr hb)
      · subst e
        rcases haux b' hb' with h | h
        · exact Or.inl h
        · exact Or.inr ⟨b', h, rfl⟩
  rsv1 := false
  rsv1Spec h := by cases h
  cntF := some (strG c key false).cnt
  cntRead _ m o v f hf hr := by cases hf; obtain ⟨_, _, _, h, -⟩ := hr; exact h
  roomF := none
  roomRead _ _ _ _ _ h := by cases h
  on := (strG c key false).parFields
  wn := (strG c key false).wFields
  rn := (strG c key false).rowFields
  auxF := []
  aux := (strG c key false).blkW
  kIns := 2
  kRem := 0
  on_eq _ := rfl
  wn_eq _ := rfl
  rn_eq _ := rfl
  auxF_eq _ := rfl
  aux_eq _ := rfl
  kIns_eq _ := rfl
  kRem_eq _ := rfl

end Amcc.View
