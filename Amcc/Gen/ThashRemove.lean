import Amcc.Gen.ThashFind

/-!
# `Thash`: `Remove`

`Remove(parent, row)` on a row in the index: its bucket from its stored
hash; if it heads the chain the bucket takes its successor, else a walk finds
its predecessor (at most `n + 1` steps), which takes it; then the row's link
is `NULL`, its flag clear, the count one less.

`remove_exec` runs the body to an explicit memory; `remove_rep` shows that
memory holds `rs.erase q`; `remove_spec` is the call specification.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.ThashC

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.RbtreeC (encPtr decKey bin_eq_encPtr)
open Amcc.Gen.Rbtree (SepOn)

theorem bin_ne_encPtr (a b : RbtreeC.Ptr) : evalBin .ne (encPtr a) (encPtr b) = .ok (.bool (decide (a ≠ b))) := by
  cases a <;> cases b <;> try rfl
  rename_i a b
  by_cases h : a = b
  · subst h; simp [encPtr, evalBin]
  · simp [encPtr, evalBin, h]

namespace G

variable (t : G)

/-- `Remove`'s statements. -/
def removeSS : List Stmt :=
  [ when (rf "row" (Thash.inF t.c))
    [ set (lv "_idx") (.bin .band (rf "row" (Thash.hashF t.c)) (sub (t.c.rpf "buckets_n") (u32l 1)))
    , set (lv "_b") (t.c.rpf "buckets_elems")
    , set (lv "_e") (.rd (Thash.slot "_b" "_idx"))
    , ifte (eq (rv "_e") (rv "row"))
      [ set (Thash.slot "_b" "_idx") (rf "row" (Thash.nextF t.c)) ]
      [ set (lv "_bd") (add (t.c.rpf "n") (u32l 1))
      , loopW "_it" (.var "_bd") (land (notNull "_e" t.c.elem) (ne (rf "_e" (Thash.nextF t.c)) (rv "row")))
        [ set (lv "_e") (rf "_e" (Thash.nextF t.c)) ]
      , when (notNull "_e" t.c.elem) [set (fx "_e" (Thash.nextF t.c)) (rf "row" (Thash.nextF t.c))] ]
    , set (fx "row" (Thash.nextF t.c)) t.c.enul
    , set (fx "row" (Thash.inF t.c)) (bl false)
    , set (t.c.pf "n") (sub (t.c.rpf "n") (u32l 1)) ] ]

theorem remove_body : (Thash.removeDef t.c).body = Stmt.block t.removeSS := rfl

/-- The unlink: the bucket takes the row's successor when the row heads its
chain, else the predecessor does. -/
def unlink (m : Mem) (b : Nat) (vs : List Value) (i : Nat) (pre post : List Path) : Mem :=
  match pre.getLast? with
  | none => wrA m b vs i (encPtr post.head?)
  | some pp => wrP m pp t.nx (encPtr post.head?)

/-- What `Remove` leaves: the unlink, then the row's link, flag, and the count. -/
def removed (m : Mem) (o q : Path) (b : Nat) (vs : List Value) (i : Nat) (pre post : List Path) (len : Nat) : Mem :=
  wrP (wrP (wrP (t.unlink m b vs i pre post) q t.nx .null) q t.inl (.bool false)) o t.cnt
    (.u32 (UInt32.ofNat len - 1))

/-- The distinct names `Remove` relies on. -/
structure Distinct : Prop where
  nx_in : t.nx ≠ t.inl
  nx_hv : t.nx ≠ t.hv
  hv_in : t.hv ≠ t.inl
  key_nx : t.nx ∉ t.kr.flds
  key_hv : t.hv ∉ t.kr.flds
  key_in : t.inl ∉ t.kr.flds
  cnt_nx : t.cnt ≠ t.nx
  cnt_in : t.cnt ≠ t.inl
  cnt_hv : t.cnt ≠ t.hv
  cnt_key : t.cnt ∉ t.kr.flds
  cnt_bN : t.cnt ≠ t.bN
  cnt_bE : t.cnt ≠ t.bE
  bN_nx : t.bN ≠ t.nx
  bN_in : t.bN ≠ t.inl
  bN_hv : t.bN ≠ t.hv
  bN_key : t.bN ∉ t.kr.flds
  bE_nx : t.bE ≠ t.nx
  bE_in : t.bE ≠ t.inl
  bE_hv : t.bE ≠ t.hv
  bE_key : t.bE ∉ t.kr.flds
  bE_bN : t.bE ≠ t.bN

theorem Valid.distinct {t : G} (hv : t.Valid) : t.Distinct := by
  simp only [Valid, rowFields, parFields, List.append_assoc, List.nodup_append, List.cons_append,
    List.nil_append, List.nodup_cons, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | (intro e; have h := hv.2.2 _ e; simp_all)
    | (intro e; simp_all)

/-- The `n+1`-th row of `pre ++ q :: post`, past the `n`-th row of `pre`. -/
theorem getElem?_succ_split {pre post : List Path} {q : Path} {n : Nat} (hn : n < pre.length) :
    (pre ++ q :: post)[n + 1]? = if h : n + 1 < pre.length then some pre[n + 1] else some q := by
  split
  · rename_i h; rw [List.getElem?_append_left h, List.getElem?_eq_getElem h]
  · rename_i h
    have : n + 1 = pre.length := by omega
    rw [this, List.getElem?_append_right (Nat.le_refl _)]; simp

/-- **`Remove`, run**: on a row `q` in chain `i` of the block, the body
leaves `removed`. -/
theorem remove_exec (hd : t.Distinct) {p : Program} (hlk : lookupFun p (t.c.fn "Remove") = .ok (Thash.removeDef t.c))
    {m : Mem} {o q : Path} (hown : OwnerAt t.c o) (hg : ∀ g, t.c.glob = some g → ∃ v, Env.get? m.glb g = some v)
    {b j i len : Nat} {chs : List (List Path)} {pre post : List Path} (hj : j ≤ 30)
    (hbN : rdP m o t.bN = some (.u32 (UInt32.ofNat (2 ^ j)))) (hbE : rdP m o t.bE = some (.ptr ⟨.blk b, []⟩))
    (hcnt : rdP m o t.cnt = some (.u32 (UInt32.ofNat len)))
    (hblk : readMem m ⟨.blk b, []⟩ = some (.arr (chs.map (fun ch => encPtr ch.head?))))
    (hi : i < chs.length) (hch : chs[i] = pre ++ q :: post) (hchain : Chain m t.nx chs[i].head? chs[i])
    (hnd : (pre ++ q :: post).Nodup) (hsep : SepOn o (pre ++ q :: post))
    (hob : o.root ≠ .blk b) (hrb : ∀ r ∈ pre ++ q :: post, r.root ≠ .blk b)
    (hflag : rdP m q t.inl = some (.bool true)) {h : UInt32} (hqhv : rdP m q t.hv = some (.u32 h))
    (hqi : h.toNat % 2 ^ j = i) (hlen : pre.length < len + 1) (hlen32 : len + 1 < 2 ^ 32) (d : Nat) :
    callAt p d m (t.c.fn "Remove") (argsV t.c o ++ [.ptr q]) =
      .ok (t.removed m o q b (chs.map (fun ch => encPtr ch.head?)) i pre post len, none) := by
  have hfr := frame_fnPV (c := t.c) (m := m) hown hg (op := "Remove") (ps := [("row", t.c.eT)])
    (r := none) (ls := [u32L "_idx", u32L "_it", u32L "_bd", Thash.bucketsL t.c "_b", ptrL "_e" t.c.elem])
    (body := t.removeSS) rfl (by
      intro ld hld
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := [.ptr q]) rfl
  generalize hloc : frameOfV t.c o [("row", t.c.eT)] [.ptr q]
    [u32L "_idx", u32L "_it", u32L "_bd", Thash.bucketsL t.c "_b", ptrL "_e" t.c.elem] = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by rw [← hloc]; th_get hown
  have hrow : loc0.get? "row" = some (.ptr q) := by rw [← hloc]; th_get hown
  have hidx : (loc0.get? "_idx").isSome := by rw [← hloc]; th_get hown
  have hit : (loc0.get? "_it").isSome := by rw [← hloc]; th_get hown
  have hbd : (loc0.get? "_bd").isSome := by rw [← hloc]; th_get hown
  have hb0 : (loc0.get? "_b").isSome := by rw [← hloc]; th_get hown
  have he0 : (loc0.get? "_e").isSome := by rw [← hloc]; th_get hown
  have hqm : q ∈ pre ++ q :: post := by simp
  have hqpre : q ∉ pre := fun h' => by
    rw [List.nodup_append] at hnd; exact hnd.2.2 q h' q (by simp) rfl
  -- the memory after the unlink, and what it still reads
  let vs := chs.map (fun ch => encPtr ch.head?)
  let m1 := t.unlink m b vs i pre post
  have hq1 : ∀ f, rdP m1 q f = rdP m q f := by
    intro f
    simp only [m1, unlink]
    cases hl : pre.getLast? with
    | none => exact readMem_wrA_ne (by simpa [fldPath] using hrb q hqm)
    | some pp =>
      have hpp : pp ∈ pre := List.mem_of_getLast? hl
      have hne : pp ≠ q := fun e => hqpre (e ▸ hpp)
      rcases hsep pp q (Or.inr (by simp [hpp])) (Or.inr hqm) with e | hs
      · exact absurd e hne
      · exact rdP_wrP_sep _ hs _ _ _
  have ho1 : ∀ f, f ≠ t.nx → rdP m1 o f = rdP m o f := by
    intro f hf
    simp only [m1, unlink]
    cases hl : pre.getLast? with
    | none => exact readMem_wrA_ne (by simpa [fldPath] using hob)
    | some pp =>
      have hpp : pp ∈ pre := List.mem_of_getLast? hl
      rcases hsep pp o (Or.inr (by simp [hpp])) (Or.inl rfl) with e | hs
      · subst e; exact rdP_wrP_fld _ _ hf _
      · exact rdP_wrP_sep _ hs _ _ _
  rw [hch] at hchain
  have hqn : rdP m q t.nx = some (encPtr post.head?) := by
    have := hchain.get pre.length (by simp)
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero] at this
    rw [this, List.getElem?_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left, List.getElem?_cons_succ]; cases post <;> rfl
  have hpj : 2 ^ j ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hj
  -- the rest, from whatever frame the unlink leaves
  have hrest : ∀ loc, loc.get? "row" = some (.ptr q) → loc.get? "parent" = some (.ptr o) →
      Ex p (cl p d) [ set (fx "row" (Thash.nextF t.c)) t.c.enul, set (fx "row" (Thash.inF t.c)) (bl false)
        , set (t.c.pf "n") (sub (t.c.rpf "n") (u32l 1)) ] (m1.toStore loc)
        (fun σ o' => outV o' = none ∧ σ.toMem = t.removed m o q b vs i pre post len) := by
    intro loc hr hp
    have h1 : rdP m1 q t.nx = some (encPtr post.head?) := by rw [hq1]; exact hqn
    refine ex_cons (x_set_pq hr h1 (rfl : evalExpr _ t.c.enul = .ok .null)) ?_
    have h2 : rdP (wrP m1 q t.nx .null) q t.inl = some (.bool true) := by
      rw [rdP_wrP_fld _ _ hd.nx_in.symm, hq1]; exact hflag
    refine ex_cons (x_set_pq hr h2 (rfl : evalExpr _ (bl false) = .ok (.bool false))) ?_
    have h3 : rdP (wrP (wrP m1 q t.nx .null) q t.inl (.bool false)) o t.cnt = some (.u32 (UInt32.ofNat len)) := by
      rcases hsep q o (Or.inr hqm) (Or.inl rfl) with e | hs
      · subst e
        rw [rdP_wrP_fld _ _ hd.cnt_in, rdP_wrP_fld _ _ hd.cnt_nx, ho1 _ hd.cnt_nx]; exact hcnt
      · rw [rdP_wrP_sep _ hs, rdP_wrP_sep _ hs, ho1 _ hd.cnt_nx]; exact hcnt
    refine ex_cons (x_set_pq hp h3 (ev_bin_ok (by decide) (by decide) (ev_pq hp h3) rfl rfl)) ?_
    exact ex_nil ⟨rfl, rfl⟩
  obtain ⟨m', hc, rfl⟩ := callAt_none (P := fun m' => m' = t.removed m o q b vs i pre post len)
    hlk hfr t.remove_body (by
  simp only [removeSS]
  refine ex_when (ev_pq hrow hflag) ?_
  simp only [if_true, List.append_nil]
  let idx : UInt32 := h &&& (UInt32.ofNat (2 ^ j) - 1)
  have hidxN : idx.toNat = i := by rw [band_mask _ hj, hqi]
  refine s_var (w := .u32 idx) hidx
    (ev_bin_ok (by decide) (by decide) (ev_pq hrow hqhv)
      (ev_bin_ok (by decide) (by decide) (ev_pq hpar hbN) rfl rfl) rfl) ?_
  generalize hl1 : loc0.set "_idx" (.u32 idx) = loc1
  have h1 : ∀ y, y ≠ "_idx" → loc1.get? y = loc0.get? y := fun y hy => by rw [← hl1, Env.get?_set_ne _ hy]
  have h1idx : loc1.get? "_idx" = some (.u32 idx) := by
    rw [← hl1, Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hidx; rw [hw]; rfl
  refine s_var (w := .ptr ⟨.blk b, []⟩) (by rw [h1 _ (by decide)]; exact hb0)
    (ev_pq (by rw [h1 _ (by decide)]; exact hpar) hbE) ?_
  generalize hl2 : loc1.set "_b" (.ptr ⟨.blk b, []⟩) = loc2
  have h2 : ∀ y, y ≠ "_b" → loc2.get? y = loc1.get? y := fun y hy => by rw [← hl2, Env.get?_set_ne _ hy]
  have h2b : loc2.get? "_b" = some (.ptr ⟨.blk b, []⟩) := by
    rw [← hl2, Env.get?_set_self, h1 _ (by decide)]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hb0; rw [hw]; rfl
  have hblk' : m.hp.get? b = some (.arr vs) := by rw [← readMem_root]; exact hblk
  have hslot : vs[idx.toNat]? = some (encPtr (pre ++ q :: post).head?) := by
    rw [hidxN, List.getElem?_map, List.getElem?_eq_getElem hi, hch]; rfl
  refine s_var (w := encPtr (pre ++ q :: post).head?) (by rw [h2 _ (by decide), h1 _ (by decide)]; exact he0)
    (ev_idx h2b (by rw [h2 _ (by decide)]; exact h1idx) hblk' hslot) ?_
  generalize hl3 : loc2.set "_e" (encPtr (pre ++ q :: post).head?) = loc3
  have h3 : ∀ y, y ≠ "_e" → loc3.get? y = loc2.get? y := fun y hy => by rw [← hl3, Env.get?_set_ne _ hy]
  have h3e : loc3.get? "_e" = some (encPtr (pre ++ q :: post).head?) := by
    rw [← hl3, Env.get?_set_self, h2 _ (by decide), h1 _ (by decide)]
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp he0; rw [hw]; rfl
  have h3row : loc3.get? "row" = some (encPtr (some q)) := by
    rw [h3 _ (by decide), h2 _ (by decide), h1 _ (by decide)]; exact hrow
  have h3par : loc3.get? "parent" = some (.ptr o) := by
    rw [h3 _ (by decide), h2 _ (by decide), h1 _ (by decide)]; exact hpar
  refine ex_ifB (ev_bin_ok (by decide) (by decide) (ev_var h3e) (ev_var h3row) (bin_eq_encPtr _ _)) ?_ ?_
  · -- the row heads its chain
    intro hhd
    have hpre : pre = [] := by
      cases pre with
      | nil => rfl
      | cons x xs => simp at hhd; subst hhd; simp at hqpre
    subst hpre
    have hl : idx.toNat < vs.length := by rw [hidxN]; simpa [vs] using hi
    refine ex_cons (x_set_idx (by rw [h3 _ (by decide)]; exact h2b) (by rw [h3 _ (by decide), h2 _ (by decide)]; exact h1idx) hblk' hl
      (ev_pq h3row hqn)) ?_
    rw [hidxN]
    exact hrest loc3 h3row h3par
  · -- a walk to the predecessor
    intro hhd
    have hpre : pre ≠ [] := by
      rintro rfl; simp at hhd
    obtain ⟨pp, hpp⟩ : ∃ pp, pre.getLast? = some pp := by
      cases h' : pre.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp h') hpre
      | some pp => exact ⟨pp, rfl⟩
    have hlenpos : 0 < pre.length := by
      cases pre with
      | nil => exact absurd rfl hpre
      | cons _ _ => simp
    have hlast : pre[pre.length - 1]'(by omega) = pp := by
      rw [List.getLast?_eq_getElem?] at hpp
      rw [List.getElem?_eq_getElem (by omega)] at hpp
      exact Option.some.inj hpp
    have hlen1 : (UInt32.ofNat len + 1).toNat = len + 1 := by
      rw [UInt32.toNat_add, UInt32.toNat_ofNat']; simp; omega
    refine s_var (w := .u32 (UInt32.ofNat len + 1)) (by rw [h3 _ (by decide), h2 _ (by decide), h1 _ (by decide)]; exact hbd)
      (ev_bin_ok (by decide) (by decide) (ev_pq h3par hcnt) rfl rfl) ?_
    generalize hl4 : loc3.set "_bd" (.u32 (UInt32.ofNat len + 1)) = loc4
    have h4 : ∀ y, y ≠ "_bd" → loc4.get? y = loc3.get? y := fun y hy => by rw [← hl4, Env.get?_set_ne _ hy]
    have h4bd : loc4.get? "_bd" = some (.u32 (UInt32.ofNat len + 1)) := by
      rw [← hl4, Env.get?_set_self, h3 _ (by decide), h2 _ (by decide), h1 _ (by decide)]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hbd; rw [hw]; rfl
    let I : Nat → CSubset.Store → Prop := fun n σ => ∃ loc, ∃ hn : n < pre.length, σ = m.toStore loc ∧
      loc.get? "_e" = some (.ptr pre[n]) ∧ loc.get? "row" = some (encPtr (some q)) ∧
      loc.get? "parent" = some (.ptr o) ∧ (loc.get? "_it").isSome
    let E : CSubset.Store → Prop := fun σ => ∃ loc, σ = m.toStore loc ∧ loc.get? "_e" = some (.ptr pp) ∧
      loc.get? "row" = some (encPtr (some q)) ∧ loc.get? "parent" = some (.ptr o)
    have he4 : loc4.get? "_e" = some (.ptr pre[0]) := by
      rw [h4 _ (by decide), h3e]
      cases pre with
      | nil => exact absurd rfl hpre
      | cons x xs => rfl
    refine ex_forW_inv (n := len + 1) (by rw [evalIndex_var h4bd, hlen1]) I E ?_ ?_
      ⟨loc4, hlenpos, rfl, he4, by rw [h4 _ (by decide)]; exact h3row, by rw [h4 _ (by decide)]; exact h3par,
        by rw [h4 _ (by decide), h3 _ (by decide), h2 _ (by decide), h1 _ (by decide)]; exact hit⟩ ?_
    · rintro n σ - ⟨loc, hn, rfl, he, hr, hp, hit'⟩
      rw [toStore_setLocal]
      have he' : (loc.set "_it" (.u32 (UInt32.ofNat n))).get? "_e" = some (encPtr (some pre[n])) := by
        rw [Env.get?_set_ne _ (by decide)]; exact he
      have hr' : (loc.set "_it" (.u32 (UInt32.ofNat n))).get? "row" = some (encPtr (some q)) := by
        rw [Env.get?_set_ne _ (by decide)]; exact hr
      have hp' : (loc.set "_it" (.u32 (UInt32.ofNat n))).get? "parent" = some (.ptr o) := by
        rw [Env.get?_set_ne _ (by decide)]; exact hp
      have hnx := hchain.get n (by simp; omega)
      rw [List.getElem_append_left hn, getElem?_succ_split hn] at hnx
      by_cases hn1 : n + 1 < pre.length
      · rw [dif_pos hn1] at hnx
        have hne : pre[n + 1] ≠ q := fun e => hqpre (e ▸ List.getElem_mem hn1)
        refine Or.inr ⟨ev_land_true (RbtreeC.ev_ne_null_ptr he' _)
          (by refine (ev_bin_ok (by decide) (by decide) (ev_pq he' hnx) (ev_var hr') (bin_ne_encPtr _ _)).trans ?_; simp [hne]), ?_⟩
        refine s_var (by rw [he']; rfl) (ev_pq he' hnx) (ex_nil ⟨rfl, ?_⟩)
        exact ⟨_, hn1, rfl, by rw [Env.get?_set_self, he']; rfl, by rw [Env.get?_set_ne _ (by decide)]; exact hr',
          by rw [Env.get?_set_ne _ (by decide)]; exact hp', by rw [Env.isSome_get?_set, Env.isSome_get?_set]; exact hit'⟩
      · rw [dif_neg hn1] at hnx
        have hnl : n = pre.length - 1 := by omega
        refine Or.inl ⟨ev_land_true (RbtreeC.ev_ne_null_ptr he' _)
          (by refine (ev_bin_ok (by decide) (by decide) (ev_pq he' hnx) (ev_var hr') (bin_ne_encPtr _ _)).trans ?_; simp), ?_⟩
        refine ⟨_, rfl, ?_, hr', hp'⟩
        rw [he']; subst hnl; rw [hlast]; rfl
    · rintro σ ⟨loc, hn, -⟩
      omega
    · rintro σ ⟨loc, rfl, he, hr, hp⟩
      have hppm : pp ∈ pre := List.mem_of_getLast? hpp
      have hppnx := hchain.readable pp (by simp [hppm])
      obtain ⟨w0, hw0⟩ := Option.isSome_iff_exists.mp hppnx
      refine ex_when (RbtreeC.ev_ne_null_ptr (v := some pp) he _) ?_
      simp only [Option.isSome_some, if_true, List.cons_append, List.nil_append]
      refine ex_cons (x_set_pq he hw0 (ev_pq hr hqn)) ?_
      have : t.unlink m b vs i pre post = wrP m pp t.nx (encPtr post.head?) := by simp [unlink, hpp]
      rw [← this]
      exact hrest loc hr hp)
  exact hc

end G

/-! ## Facts the representation proofs use -/

/-- Two fields of separated objects do not overlap unless they are one field. -/
theorem fld_nov {x y : Path} {f g : Ident} (hs : Sep x y) (h : x = y → f ≠ g) :
    (fldPath x f).overlaps (fldPath y g) = false := by
  rcases hs with rfl | hs
  · exact fldPath_ne_disjoint (h rfl)
  · exact fldPath_disjoint hs

/-- A field of an object outside block `b` does not overlap the block. -/
theorem root_nov {x : Path} {b : Nat} {f : Ident} (h : x.root ≠ .blk b) :
    (⟨.blk b, []⟩ : Path).overlaps (fldPath x f) = false :=
  overlaps_root_ne (by simpa [fldPath] using Ne.symm h)

theorem nodup_of_mem_flatten {α : Type} : ∀ {L : List (List α)} {l : List α}, L.flatten.Nodup → l ∈ L → l.Nodup
  | a :: L, l, h, hl => by
    rw [List.flatten_cons, List.nodup_append] at h
    rcases List.mem_cons.mp hl with rfl | hl
    · exact h.1
    · exact nodup_of_mem_flatten h.2.1 hl

/-- A row on two chains of a duplicate-free set is on one. -/
theorem chains_disj {α : Type} : ∀ {L : List (List α)} {i i' : Nat} (hi : i < L.length) (hi' : i' < L.length) {x : α},
    L.flatten.Nodup → x ∈ L[i] → x ∈ L[i'] → i = i'
  | a :: L, 0, 0, _, _, _, _, _, _ => rfl
  | a :: L, 0, i' + 1, _, hi', x, h, hx, hx' => by
    rw [List.flatten_cons, List.nodup_append] at h
    exact absurd rfl (h.2.2 x hx x (List.mem_flatten.mpr ⟨_, List.getElem_mem _, hx'⟩))
  | a :: L, i + 1, 0, hi, _, x, h, hx, hx' => by
    rw [List.flatten_cons, List.nodup_append] at h
    exact absurd rfl (h.2.2 x hx' x (List.mem_flatten.mpr ⟨_, List.getElem_mem _, hx⟩))
  | a :: L, i + 1, i' + 1, hi, hi', x, h, hx, hx' => by
    rw [List.flatten_cons, List.nodup_append] at h
    have := chains_disj (L := L) (i := i) (i' := i') (by simpa using hi) (by simpa using hi') h.2.1 hx hx'
    omega

theorem sepOn_mono {o : Path} {S T : List Path} (h : SepOn o S) (hT : ∀ x ∈ T, x ∈ S) : SepOn o T :=
  fun x y hx hy => h x y (hx.imp_right (hT x)) (hy.imp_right (hT y))

theorem ofNat_sub_one {n : Nat} (h1 : 1 ≤ n) (h2 : n < 2 ^ 32) : UInt32.ofNat n - 1 = UInt32.ofNat (n - 1) := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_sub, UInt32.toNat_ofNat', UInt32.toNat_ofNat']
  simp; omega

/-- A row's field the index does not write keeps its value across a write
footprint made of other fields and other blocks. -/
theorem keep_fld {W : Path → Prop} {m m' : Mem} (hw : PWrites W m m') {x : Path} {f : Ident}
    (hs : (rdP m x f).isSome) (hd : ∀ w, W w → w.overlaps (fldPath x f) = false) : rdP m' x f = rdP m x f :=
  hw.2 _ hd hs

namespace G

variable (t : G)

/-- The block the owner's `buckets_elems` points at, as a footprint (its root
path covers every slot). -/
def blkW (m : Mem) (o : Path) : Path → Prop := fun w =>
  ∃ b, rdP m o t.bE = some (.ptr ⟨.blk b, []⟩) ∧ w = ⟨.blk b, []⟩

/-- **What a `Thash` operation writes**: the owner's three fields, the three
written fields of the rows `S`, and the bucket block. -/
def opW (m : Mem) (o : Path) (S : Path → Prop) : Path → Prop := fun w =>
  (∃ f, f ∈ t.parFields ∧ w = fldPath o f) ∨ (∃ a f, S a ∧ f ∈ t.wFields ∧ w = fldPath a f) ∨ t.blkW m o w

/-- **`Remove(o, q)`, `q` in the set**: the memory holds `rs.erase q`, `q`'s
flag is clear, and only the owner's count, the links and flags of `q` and its
predecessor, and the bucket block are written; the bucket array and its
length are as they were. -/
theorem remove_spec (hv : t.Valid) {p : Program} (hlk : lookupFun p (t.c.fn "Remove") = .ok (Thash.removeDef t.c))
    {m : Mem} {o : Path} {rs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs) {q : Path} (hq : q ∈ rs)
    (d : Nat) :
    ∃ m', callAt p d m (t.c.fn "Remove") (argsV t.c o ++ [.ptr q]) = .ok (m', none) ∧ t.Rep m' o (rs.erase q) ∧
      rdP m' q t.inl = some (.bool false) ∧ PWrites (t.opW m o (· ∈ rs)) m m' ∧ rdP m' o t.bE = rdP m o t.bE ∧
      rdP m' q t.nx = some .null ∧ rdP m' q t.hv = rdP m q t.hv ∧ (∀ f ∈ t.kr.flds, rdP m' q f = rdP m q f) ∧
      rdP m' o t.bN = rdP m o t.bN := by
  have hd := hv.distinct
  have hg := t.rep_glob hr hown
  obtain ⟨nb, chs, hbN, hcnt, hcase, hperm, hnd, hfl, hkeys, hsep, hlen⟩ := hr
  rcases hcase with ⟨rfl, -, rfl⟩ | ⟨⟨j, hj2, hj30, rfl⟩, b, hbE, ⟨hblk, hchl, hchs⟩, hob, hrb⟩
  · exact absurd (hperm.mem_iff.mpr hq) (by simp)
  obtain ⟨i, hi, hqi⟩ := Th.mem_chain hperm hq
  obtain ⟨pre, post, hch⟩ := List.append_of_mem hqi
  have hcm : ∀ x ∈ chs[i], x ∈ rs := fun x hx => Th.chain_mem hperm hi hx
  have hndf : chs.flatten.Nodup := hperm.nodup_iff.mpr hnd
  have hndc : chs[i].Nodup := nodup_of_mem_flatten hndf (List.getElem_mem hi)
  rw [hch] at hcm hndc
  obtain ⟨kq, hkq, hhq, hiq⟩ := (hchs i hi).2 q hqi
  have hlenc := Th.chain_length hperm hi
  rw [hch] at hlenc
  have hexec := t.remove_exec hd hlk hown hg hj30 hbN hbE hcnt hblk hi hch (hch ▸ (hchs i hi).1) hndc
    (sepOn_mono hsep hcm) hob (fun r hr' => hrb r (hcm r hr')) (hfl q hq) hhq hiq
    (by simp at hlenc; omega) (by omega) d
  refine ⟨_, hexec, ?_⟩
  have hqpre : q ∉ pre := fun h' => by
    rw [List.nodup_append] at hndc; exact hndc.2.2 q h' q (by simp) rfl
  generalize hM : t.removed m o q b (chs.map (fun ch => encPtr ch.head?)) i pre post rs.length = M
  -- the precise footprint
  let W0 : Path → Prop := fun w => (pre = [] ∧ w = ⟨.blk b, []⟩) ∨
    (∃ pp, pre.getLast? = some pp ∧ w = fldPath pp t.nx) ∨ w = fldPath q t.nx ∨ w = fldPath q t.inl ∨
    w = fldPath o t.cnt
  have hW0 : PWrites W0 m M := by
    rw [← hM]; unfold removed unlink
    cases hl : pre.getLast? with
    | none =>
      have hpre : pre = [] := List.getLast?_eq_none_iff.mp hl
      exact (((ThashC.PWrites.wrA (PWrites.refl W0 m) (Or.inl ⟨hpre, rfl⟩) _ _ _).wrP
        (Or.inr (Or.inr (Or.inl rfl))) _).wrP (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) _).wrP
        (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) _
    | some pp =>
      exact ((((PWrites.refl W0 m).wrP (Or.inr (Or.inl ⟨pp, hl, rfl⟩)) _).wrP
        (Or.inr (Or.inr (Or.inl rfl))) _).wrP (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) _).wrP
        (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) _
  -- a field outside the footprint keeps its value
  have nov : ∀ x f, x.root ≠ .blk b → (∀ pp, pre.getLast? = some pp → Sep pp x ∧ (pp = x → t.nx ≠ f)) →
      Sep q x → (q = x → t.nx ≠ f ∧ t.inl ≠ f) → Sep o x → (o = x → t.cnt ≠ f) →
      ∀ w, W0 w → w.overlaps (fldPath x f) = false := by
    intro x f hxb hpp hqx hqx' hox hox' w hw
    rcases hw with ⟨-, rfl⟩ | ⟨pp, hpp', rfl⟩ | rfl | rfl | rfl
    · exact root_nov hxb
    · exact fld_nov (hpp pp hpp').1 (hpp pp hpp').2
    · exact fld_nov hqx (fun e => (hqx' e).1)
    · exact fld_nov hqx (fun e => (hqx' e).2)
    · exact fld_nov hox hox'
  have hS : ∀ x y, x ∈ rs → y ∈ rs → Sep x y := fun x y hx hy => hsep x y (Or.inr hx) (Or.inr hy)
  have hSo : ∀ x, x ∈ rs → Sep o x := fun x hx => hsep o x (Or.inl rfl) (Or.inr hx)
  have hppm : ∀ pp, pre.getLast? = some pp → pp ∈ rs := fun pp h' =>
    hcm pp (List.mem_append_left _ (List.mem_of_getLast? h'))
  -- a row's key and stored hash are not written
  have hrowk : ∀ x ∈ rs, ∀ f, f ∈ t.kr.flds ∨ f = t.hv → (rdP m x f).isSome → rdP M x f = rdP m x f := by
    intro x hx f hf hs'
    refine keep_fld hW0 hs' (nov x f (hrb x hx) (fun pp h' => ⟨hS _ _ (hppm pp h') hx, fun _ => ?_⟩)
      (hS _ _ hq hx) (fun _ => ⟨?_, ?_⟩) (hSo x hx) (fun _ => ?_))
    · rcases hf with hf | rfl
      · rintro rfl; exact hd.key_nx hf
      · exact hd.nx_hv
    · rcases hf with hf | rfl
      · rintro rfl; exact hd.key_nx hf
      · exact hd.nx_hv
    · rcases hf with hf | rfl
      · rintro rfl; exact hd.key_in hf
      · exact hd.hv_in.symm
    · rcases hf with hf | rfl
      · rintro rfl; exact hd.cnt_key hf
      · exact hd.cnt_hv
  -- a row whose key reads keeps it
  have hkeyR : ∀ x ∈ rs, ∀ k, t.kr.get m x = some k → t.kr.get M x = some k := fun x hx k hk => by
    rw [t.kr.frame (fun f hf => hrowk x hx f (Or.inl hf) (t.kr.readable hk f hf))]; exact hk
  -- the owner's fields but the count
  have hown' : ∀ f, f = t.bN ∨ f = t.bE → (rdP m o f).isSome → rdP M o f = rdP m o f := by
    intro f hf hs'
    have hnx : t.nx ≠ f := by rcases hf with rfl | rfl; exact hd.bN_nx.symm; exact hd.bE_nx.symm
    have hin : t.inl ≠ f := by rcases hf with rfl | rfl; exact hd.bN_in.symm; exact hd.bE_in.symm
    exact keep_fld hW0 hs' (nov o f hob (fun pp h' => ⟨(hSo pp (hppm pp h')).symm, fun _ => hnx⟩)
      (hSo q hq).symm (fun _ => ⟨hnx, hin⟩) (Sep.refl o)
      (fun _ => by rcases hf with rfl | rfl; exact hd.cnt_bN; exact hd.cnt_bE))
  -- what the last three writes keep
  have hq3 : ∀ (m0 : Mem) (x : Path) (f : Ident), x.root ≠ .blk b → Sep q x → (q = x → t.nx ≠ f ∧ t.inl ≠ f) →
      Sep o x → (o = x → t.cnt ≠ f) →
      rdP (wrP (wrP (wrP m0 q t.nx .null) q t.inl (.bool false)) o t.cnt (.u32 (UInt32.ofNat rs.length - 1))) x f
        = rdP m0 x f := by
    intro m0 x f _ hqx hqx' hox hox'
    simp only [rdP]
    rw [readMem_wrP_of (fld_nov hox hox'), readMem_wrP_of (fld_nov hqx (fun e => (hqx' e).2)),
      readMem_wrP_of (fld_nov hqx (fun e => (hqx' e).1))]
  have hblk3 : ∀ (m0 : Mem), readMem
      (wrP (wrP (wrP m0 q t.nx .null) q t.inl (.bool false)) o t.cnt (.u32 (UInt32.ofNat rs.length - 1)))
        ⟨.blk b, []⟩ = readMem m0 ⟨.blk b, []⟩ := by
    intro m0
    rw [readMem_wrP_of (overlaps_root_ne (by simpa [fldPath] using hob)),
      readMem_wrP_of (overlaps_root_ne (by simpa [fldPath] using hrb q hq)),
      readMem_wrP_of (overlaps_root_ne (by simpa [fldPath] using hrb q hq))]
  have hm1q : ∀ f, rdP (t.unlink m b (chs.map (fun ch => encPtr ch.head?)) i pre post) q f = rdP m q f := by
    intro f; unfold unlink
    cases hl : pre.getLast? with
    | none => exact readMem_wrA_ne (by simpa [fldPath] using hrb q hq)
    | some pp =>
      have hne : pp ≠ q := fun e => hqpre (e ▸ List.mem_of_getLast? hl)
      rcases hS pp q (hppm pp hl) hq with e | hs
      · exact absurd e hne
      · exact rdP_wrP_sep _ hs _ _ _
  have hm1o : rdP (t.unlink m b (chs.map (fun ch => encPtr ch.head?)) i pre post) o t.cnt = rdP m o t.cnt := by
    unfold unlink
    cases hl : pre.getLast? with
    | none => exact readMem_wrA_ne (by simpa [fldPath] using hob)
    | some pp => exact readMem_wrP_of (fld_nov (hSo pp (hppm pp hl)).symm (fun _ => hd.cnt_nx.symm))
  -- the count and the flag
  have hMc : rdP M o t.cnt = some (.u32 (UInt32.ofNat rs.length - 1)) := by
    rw [← hM]; unfold removed
    refine rdP_wrP_self ?_ _
    rcases hSo q hq with e | hs
    · subst e; rw [rdP_wrP_fld _ _ hd.cnt_in, rdP_wrP_fld _ _ hd.cnt_nx, hm1o, hcnt]; rfl
    · rw [rdP_wrP_sep _ (by rw [overlaps_symm]; exact hs), rdP_wrP_sep _ (by rw [overlaps_symm]; exact hs), hm1o, hcnt]; rfl
  have hMq : rdP M q t.inl = some (.bool false) := by
    rw [← hM]; unfold removed
    have h2 : rdP (wrP (wrP (t.unlink m b (chs.map (fun ch => encPtr ch.head?)) i pre post) q t.nx .null) q t.inl
        (.bool false)) q t.inl = some (.bool false) :=
      rdP_wrP_self (by rw [rdP_wrP_fld _ _ hd.nx_in.symm, hm1q, hfl q hq]; rfl) _
    rcases hSo q hq with e | hs
    · subst e; rw [rdP_wrP_fld _ _ hd.cnt_in.symm]; exact h2
    · rw [rdP_wrP_sep _ hs]; exact h2
  -- every row is placed, so its key and stored hash are readable
  have hplace : ∀ x ∈ rs, ∃ i', ∃ h' : i' < chs.length, x ∈ chs[i'] ∧ t.Placed m (2 ^ j) i' x := fun x hx => by
    obtain ⟨i', h', hx'⟩ := Th.mem_chain hperm hx
    exact ⟨i', h', hx', (hchs i' h').2 x hx'⟩
  have hkeyM : ∀ x ∈ rs, t.keyN M x = t.keyN m x := fun x hx => by
    obtain ⟨_, _, _, k, hk, -⟩ := hplace x hx
    unfold keyN; rw [hk]; exact hkeyR x hx k hk
  -- the new chains
  have hpe : pre ++ post = chs[i].erase q := by
    rw [hch, List.erase_append_right _ hqpre]; simp
  let chs' := chs.set i (pre ++ post)
  have hchl' : chs'.length = 2 ^ j := by simp [chs', hchl]
  have hchain0 := (hchs i hi).1
  rw [hch] at hchain0
  have hblkM : readMem M ⟨.blk b, []⟩ = some (.arr (chs'.map (fun ch => encPtr ch.head?))) := by
    rw [← hM]; unfold removed; rw [hblk3]; unfold unlink
    cases hl : pre.getLast? with
    | none =>
      have hpre : pre = [] := List.getLast?_eq_none_iff.mp hl
      have hb' : (m.hp.get? b).isSome := by rw [← readMem_root, hblk]; rfl
      obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hb'
      rw [readMem_root]
      simp only [wrA, Heap.get?_set_self, hv0, Option.map_some, chs', List.map_set, hpre, List.nil_append]
    | some pp =>
      have hppm' := hppm pp hl
      rw [readMem_wrP_of (overlaps_root_ne (by simpa [fldPath] using hrb pp hppm')), hblk]
      have hpre : pre ≠ [] := by intro h; rw [h] at hl; simp at hl
      have hhd : (pre ++ post).head? = chs[i].head? := by
        rw [hch]; cases pre with
        | nil => exact absurd rfl hpre
        | cons x xs => rfl
      have hmi : i < (chs.map (fun ch => encPtr ch.head?)).length := by simpa using hi
      simp only [chs', List.map_set, hhd]
      rw [show encPtr chs[i].head? = (chs.map (fun ch => encPtr ch.head?))[i] by simp, List.set_getElem_self hmi]
  -- a row off the footprint keeps its link
  have hnxM : ∀ x ∈ rs, x ≠ q → (∀ pp, pre.getLast? = some pp → pp ≠ x) → (rdP m x t.nx).isSome →
      rdP M x t.nx = rdP m x t.nx := fun x hx hxq hxp hs' =>
    keep_fld hW0 hs' (nov x t.nx (hrb x hx) (fun pp h' => ⟨hS _ _ (hppm pp h') hx, fun e => absurd e (hxp pp h')⟩)
      (hS _ _ hq hx) (fun e => absurd e.symm hxq) (hSo x hx) (fun _ => hd.cnt_nx))
  have hchs' : ∀ i' (h' : i' < chs'.length), Chain M t.nx chs'[i'].head? chs'[i'] ∧
      ∀ r ∈ chs'[i'], t.Placed M (2 ^ j) i' r := by
    intro i' h'
    have h'' : i' < chs.length := by simpa [chs'] using h'
    have hsub : ∀ r ∈ chs'[i'], r ∈ chs[i'] := by
      intro r hr
      rw [List.getElem_set] at hr
      split at hr
      · rename_i e; subst e; rw [hch]; rcases List.mem_append.mp hr with h | h <;> simp [h]
      · exact hr
    refine ⟨?_, fun r hr => ?_⟩
    · rw [List.getElem_set]
      split
      · rename_i e; subst e
        rcases List.eq_nil_or_concat pre with hpre | ⟨pre', pp, hpre⟩
        · subst hpre
          refine hchain0.remove_head (fun x hx => hnxM x (hcm x (by simp [hx])) ?_ ?_ ?_)
          · intro e; subst e; simp at hndc; exact hndc.1 hx
          · intro pp h'; simp at h'
          · exact hchain0.readable x (by simp [hx])
        · rw [List.concat_eq_append] at hpre
          subst hpre
          have hl : (pre' ++ [pp]).getLast? = some pp := by simp
          have hchn : Chain m t.nx (pre' ++ pp :: q :: post).head? (pre' ++ pp :: q :: post) := by simpa using hchain0
          have hnd' : (pre' ++ pp :: q :: post).Nodup := by simpa using hndc
          have hnd2 := hnd'
          rw [List.nodup_append] at hnd2
          obtain ⟨-, hnd3, hdisj⟩ := hnd2
          have hpp_post : pp ∉ q :: post := (List.nodup_cons.mp hnd3).1
          have hq_post : q ∉ post := (List.nodup_cons.mp (List.nodup_cons.mp hnd3).2).1
          have hppnx : rdP M pp t.nx = some (encPtr post.head?) := by
            have hppm' := hppm pp hl
            have hne : pp ≠ q := fun e => hpp_post (by simp [e])
            rw [← hM]; unfold removed
            rw [hq3 _ pp t.nx (hrb pp hppm') (hS _ _ hq hppm') (fun e => absurd e.symm hne) (hSo pp hppm')
              (fun _ => hd.cnt_nx)]
            unfold unlink; rw [hl]
            exact rdP_wrP_self (hchn.readable pp (by simp)) _
          have := hchn.remove_after (m' := M) (fun x hx => ?_) hppnx
          · simpa using this
          · have hxpp : ∀ pp', (pre' ++ [pp]).getLast? = some pp' → pp' ≠ x := by
              intro pp' h' e; rw [hl] at h'; cases h'; subst e
              rcases List.mem_append.mp hx with hx | hx
              · exact hdisj _ hx _ (by simp) rfl
              · exact hpp_post (by simp [hx])
            have hxq : x ≠ q := by
              intro e; subst e
              rcases List.mem_append.mp hx with hx | hx
              · exact hdisj _ hx _ (by simp) rfl
              · exact hq_post hx
            exact hnxM x (hcm x (by rcases List.mem_append.mp hx with h | h <;> simp [h])) hxq hxpp
              (hchn.readable x (by rcases List.mem_append.mp hx with h | h <;> simp [h]))
      · rename_i hne
        refine ((hchs i' h'').1).keep (fun x hx => hnxM x (Th.chain_mem hperm h'' hx) ?_ ?_
          ((hchs i' h'').1.readable x hx))
        · intro e; subst e; exact hne (chains_disj hi h'' hndf hqi hx)
        · intro pp h' e; subst e
          exact hne (chains_disj hi h'' hndf (by rw [hch]; simp [List.mem_of_getLast? h']) hx)
    · obtain ⟨kv, hk, hh, hm'⟩ := (hchs i' h'').2 r (hsub r hr)
      have hrm := Th.chain_mem hperm h'' (hsub r hr)
      exact ⟨kv, hkeyR r hrm kv hk,
        by rw [hrowk r hrm t.hv (Or.inr rfl) (by rw [hh]; rfl)]; exact hh, hm'⟩
  have hlenE : (rs.erase q).length = rs.length - 1 := List.length_erase_of_mem hq
  have hpos : 1 ≤ rs.length := List.length_pos_of_mem hq
  refine ⟨⟨2 ^ j, chs', ?_, ?_, Or.inr ⟨⟨j, hj2, hj30, rfl⟩, b, ?_, ⟨hblkM, hchl', hchs'⟩, hob,
      fun r hr => hrb r (List.mem_of_mem_erase hr)⟩, ?_, hnd.erase q, ?_, ?_,
      sepOn_mono hsep (fun x hx => List.mem_of_mem_erase hx), by omega⟩, ?_, ?_,
      hown' t.bE (Or.inr rfl) (by rw [hbE]; rfl), ?_, ?_, ?_, hown' t.bN (Or.inl rfl) (by rw [hbN]; rfl)⟩
  · rw [hown' t.bN (Or.inl rfl) (by rw [hbN]; rfl)]; exact hbN
  · rw [hMc, hlenE, ofNat_sub_one hpos (by omega)]
  · rw [hown' t.bE (Or.inr rfl) (by rw [hbE]; rfl)]; exact hbE
  · simp only [chs']; rw [hpe, flatten_set_erase hi hqi hndf]; exact hperm.erase q
  · intro r hr
    have hrq : r ≠ q := fun e => by subst e; exact (List.Nodup.not_mem_erase hnd) hr
    have hrm := List.mem_of_mem_erase hr
    exact (keep_fld hW0 (by rw [hfl r hrm]; rfl) (nov r t.inl (hrb r hrm)
      (fun pp h' => ⟨hS _ _ (hppm pp h') hrm, fun _ => hd.nx_in⟩) (hS _ _ hq hrm) (fun e => absurd e.symm hrq)
      (hSo r hrm) (fun _ => hd.cnt_in))).trans (hfl r hrm)
  · intro hu
    refine ((hkeys hu).sublist (List.erase_sublist ..)).imp_of_mem (fun {a b'} ha hb' hne => ?_)
    rw [hkeyM a (List.mem_of_mem_erase ha), hkeyM b' (List.mem_of_mem_erase hb')]; exact hne
  · exact hMq
  · refine hW0.mono (fun w hw => ?_)
    rcases hw with ⟨-, rfl⟩ | ⟨pp, h', rfl⟩ | rfl | rfl | rfl
    · exact Or.inr (Or.inr ⟨b, hbE, rfl⟩)
    · exact Or.inr (Or.inl ⟨pp, t.nx, hppm pp h', by simp [wFields], rfl⟩)
    · exact Or.inr (Or.inl ⟨q, t.nx, hq, by simp [wFields], rfl⟩)
    · exact Or.inr (Or.inl ⟨q, t.inl, hq, by simp [wFields], rfl⟩)
    · exact Or.inl ⟨t.cnt, by simp [parFields], rfl⟩
  · -- the removed row's link is `NULL`; its stored hash and key stay
    rw [← hM]; unfold removed
    have h2 : rdP (wrP (wrP (t.unlink m b (chs.map (fun ch => encPtr ch.head?)) i pre post) q t.nx .null) q t.inl
        (.bool false)) q t.nx = some .null := by
      rw [rdP_wrP_fld _ _ hd.nx_in]
      exact rdP_wrP_self (by rw [hm1q]; exact hchain0.readable q (by simp)) _
    rcases hSo q hq with e | hs
    · subst e; rw [rdP_wrP_fld _ _ hd.cnt_nx.symm]; exact h2
    · rw [rdP_wrP_sep _ hs]; exact h2
  · exact hrowk q hq t.hv (Or.inr rfl) (by rw [hhq]; rfl)
  · exact fun f hf => hrowk q hq f (Or.inl hf) (t.kr.readable hkq f hf)

end G

/-! ## What the representation reads -/

theorem isPtrV_encPtr (p : RbtreeC.Ptr) : IsPtrV (encPtr p) := by cases p <;> trivial

namespace G

variable (t : G)

/-- **What the representation reads**: the owner's three fields, the rows'
four, and the bucket block the owner points at (its root covers its slots). -/
def repFp (m : Mem) (o : Path) (rs : List Path) : Path → Prop := fun r =>
  (∃ f, f ∈ t.parFields ∧ r = fldPath o f) ∨ (∃ x f, x ∈ rs ∧ f ∈ t.rowFields ∧ r = fldPath x f) ∨ t.blkW m o r

/-- **`Rep` is kept by anything that keeps what it reads.** -/
theorem rep_frame {m m' : Mem} {o : Path} {rs : List Path} (hr : t.Rep m o rs)
    (hag : ∀ r, t.repFp m o rs r → readMem m' r = readMem m r) : t.Rep m' o rs := by
  obtain ⟨nb, chs, hbN, hcnt, hcase, hperm, hnd, hfl, hkeys, hsep, hlen⟩ := hr
  have hO : ∀ f, f ∈ t.parFields → rdP m' o f = rdP m o f := fun f hf => hag _ (Or.inl ⟨f, hf, rfl⟩)
  have hR : ∀ x ∈ rs, ∀ f, f ∈ t.rowFields → rdP m' x f = rdP m x f :=
    fun x hx f hf => hag _ (Or.inr (Or.inl ⟨x, f, hx, hf, rfl⟩))
  have hmem : ∀ i (h : i < chs.length), ∀ x ∈ chs[i], x ∈ rs := fun i h x hx => Th.chain_mem hperm h hx
  have hkey : ∀ x ∈ rs, t.keyN m' x = t.keyN m x := fun x hx => by
    unfold keyN; exact t.kr.frame (fun f hf => hR x hx f (by simp [rowFields, hf]))
  refine ⟨nb, chs, by rw [hO _ (by simp [parFields])]; exact hbN, by rw [hO _ (by simp [parFields])]; exact hcnt, ?_,
    hperm, hnd, fun r hr' => by rw [hR r hr' _ (by simp [rowFields])]; exact hfl r hr',
    fun hu => (hkeys hu).imp_of_mem (fun {a b} ha hb hne => by rw [hkey a ha, hkey b hb]; exact hne), hsep, hlen⟩
  rcases hcase with ⟨h1, h2, h3⟩ | ⟨hpow, b, hbE, ⟨hblk, hchl, hchs⟩, hob, hrb⟩
  · exact Or.inl ⟨h1, by rw [hO _ (by simp [parFields])]; exact h2, h3⟩
  · refine Or.inr ⟨hpow, b, by rw [hO _ (by simp [parFields])]; exact hbE, ⟨?_, hchl, fun i h => ⟨?_, fun r hr' => ?_⟩⟩,
      hob, hrb⟩
    · rw [hag _ (Or.inr (Or.inr ⟨b, hbE, rfl⟩))]; exact hblk
    · exact (hchs i h).1.keep (fun x hx => hR x (hmem i h x hx) _ (by simp [rowFields]))
    · obtain ⟨kv, h1, h3, h4⟩ := (hchs i h).2 r hr'
      exact ⟨kv, by rw [t.kr.frame (fun f hf => hR r (hmem i h r hr') f (by simp [rowFields, hf]))]; exact h1,
        by rw [hR r (hmem i h r hr') _ (by simp [rowFields])]; exact h3, h4⟩

end G

/-! ## The scalar key

`Th`'s names for the results above, as before: a scalar `Thash` is `G` with
`scalarKey` (`Th.toG`). -/

namespace Th

variable (t : Th)

abbrev Distinct : Prop := t.toG.Distinct
theorem Valid.distinct {t : Th} (hv : t.Valid) : t.Distinct := G.Valid.distinct hv
abbrev removed (m : Mem) (o q : Path) (b : Nat) (vs : List Value) (i : Nat) (pre post : List Path) (len : Nat) : Mem :=
  t.toG.removed m o q b vs i pre post len
/-- The block the owner's `buckets_elems` points at, as a footprint (its root
path covers every slot). -/
def blkW (m : Mem) (o : Path) : Path → Prop := fun w =>
  ∃ b, rdP m o t.bE = some (.ptr ⟨.blk b, []⟩) ∧ w = ⟨.blk b, []⟩

/-- **What a `Thash` operation writes**: the owner's three fields, the three
written fields of the rows `S`, and the bucket block. -/
def opW (m : Mem) (o : Path) (S : Path → Prop) : Path → Prop := fun w =>
  (∃ f, f ∈ t.parFields ∧ w = fldPath o f) ∨ (∃ a f, S a ∧ f ∈ t.wFields ∧ w = fldPath a f) ∨ t.blkW m o w

/-- **What the representation reads**: the owner's three fields, the rows'
four, and the bucket block the owner points at (its root covers its slots). -/
def repFp (m : Mem) (o : Path) (rs : List Path) : Path → Prop := fun r =>
  (∃ f, f ∈ t.parFields ∧ r = fldPath o f) ∨ (∃ x f, x ∈ rs ∧ f ∈ t.rowFields ∧ r = fldPath x f) ∨ t.blkW m o r


/-- **`Remove(o, q)`, `q` in the set**: the memory holds `rs.erase q`, `q`'s
flag is clear, and only the owner's count, the links and flags of `q` and its
predecessor, and the bucket block are written; the bucket array and its
length are as they were. -/
theorem remove_spec (hv : t.Valid) {p : Program} (hlk : lookupFun p (t.c.fn "Remove") = .ok (Thash.removeDef t.c))
    {m : Mem} {o : Path} {rs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs) {q : Path} (hq : q ∈ rs)
    (d : Nat) :
    ∃ m', callAt p d m (t.c.fn "Remove") (argsV t.c o ++ [.ptr q]) = .ok (m', none) ∧ t.Rep m' o (rs.erase q) ∧
      rdP m' q t.inl = some (.bool false) ∧ PWrites (t.opW m o (· ∈ rs)) m m' ∧ rdP m' o t.bE = rdP m o t.bE ∧
      rdP m' q t.nx = some .null ∧ rdP m' q t.hv = rdP m q t.hv ∧ rdP m' q t.key = rdP m q t.key ∧
      rdP m' o t.bN = rdP m o t.bN := by
  obtain ⟨m', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := t.toG.remove_spec hv hlk hown ((t.rep_iff).mp hr) hq d
  exact ⟨m', h1, (t.rep_iff).mpr h2, h3, h4, h5, h6, h7, h8 t.key (List.mem_cons_self ..), h9⟩

/-- **`Rep` is kept by anything that keeps what it reads.** -/
theorem rep_frame {m m' : Mem} {o : Path} {rs : List Path} (hr : t.Rep m o rs)
    (hag : ∀ r, t.repFp m o rs r → readMem m' r = readMem m r) : t.Rep m' o rs :=
  (t.rep_iff).mpr (t.toG.rep_frame ((t.rep_iff).mp hr) hag)

end Th

end Amcc.Gen.ThashC