import Amcc.Gen.Lru
import Amcc.Gen.LlistProof

/-!
# `amcc.lru`: call specifications (card `lru`)

Proved once for any `Llist` field `c : FieldCtx`:

* `touch_spec` (`agefld = none`): moves `q ∈ qs` to the tail (`touchL qs q`),
  writing only `Llist.fp c o (· ∈ qs)`.
* `touch_age_spec` (`agefld = some af`): sets `q->af = now` and moves `q` to
  the tail, writing only `fldPath q af` and `Llist.fp c o (· ∈ qs)`.
* `touch_age_aged`: combines `touch_age_spec` with `touch_aged` to preserve the
  `Aged` invariant in memory.
* `makeRoom_after`: given `Delete` taking `I m (q :: qs)` to `I m' qs`,
  `MakeRoom` returns `makeRoomCount qs.length max` and establishes
  `I m' (makeRoomL qs max)`.
* `expire_after`: given `Delete` taking `I m (q :: qs)` to `I m' qs` and every
  row's `agefld` reading `age q`, `Expire(cutoff)` returns
  `expireCount age cutoff qs` and establishes `I m' (expireL age cutoff qs)`.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.Lru

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen Amcc.Containers

private theorem gss {e : Env} {x : Ident} {v : Value} (h : (e.get? x).isSome) :
    (e.set x v).get? x = some v := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  rw [Env.get?_set_self, hw]; rfl

private theorem prevB_mem_aux {α : Type} [DecidableEq α] :
    ∀ (p : Option α) (xs : List α) (q x : α),
      prevB p xs q = some x → p = some x ∨ x ∈ xs
  | _, [], _, _, h => by cases h
  | p, a :: rest, q, x, h => by
    simp only [prevB] at h
    by_cases he : a = q
    · rw [if_pos he] at h; exact Or.inl h
    · rw [if_neg he] at h
      rcases prevB_mem_aux (some a) rest q x h with h1 | h2
      · cases h1; exact Or.inr List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem _ h2)

private theorem prevB_mem {α : Type} [DecidableEq α] {xs : List α} {q x : α}
    (h : prevB none xs q = some x) : x ∈ xs :=
  (prevB_mem_aux none xs q x h).resolve_left (by simp)

/-! ## `Touch` -/

section touch

variable {c : FieldCtx} {o q : Path} {m : Mem} {qs : List Path}

private theorem touch_frame_none (hown : OwnerAt c o) :
    ∃ loc, buildFrame m (touchDef c none) (argsV c o ++ [.ptr q]) = .ok loc ∧
      (c.glob = none → loc.get? "parent" = some (.ptr o)) ∧
      loc.get? "row" = some (.ptr q) := by
  unfold OwnerAt at hown
  unfold argsV
  cases hc : c.glob with
  | none =>
    refine ⟨[("parent", .ptr o), ("row", .ptr q)], ?_, fun _ => rfl, rfl⟩
    simp [buildFrame, bindParams, touchDef, FieldCtx.fnP, FieldCtx.params, FieldCtx.parentL,
      FieldCtx.args, hc, stmtMentions, lvalMentions, exprMentions, blk, call, rv,
      Stmt.block, List.foldlM, ptrT, bind, Except.bind, pure, Except.pure]
  | some g =>
    refine ⟨[("row", .ptr q)], ?_, (fun h => by cases h), rfl⟩
    simp [buildFrame, bindParams, touchDef, FieldCtx.fnP, FieldCtx.params, FieldCtx.parentL,
      FieldCtx.args, hc, stmtMentions, lvalMentions, exprMentions, blk, call, rv,
      Stmt.block, List.foldlM, ptrT, bind, Except.bind, pure, Except.pure]

private theorem touch_frame_age (af : Ident) (now : UInt64) (hown : OwnerAt c o) :
    ∃ loc, buildFrame m (touchDef c (some af)) (argsV c o ++ [.ptr q, .u64 now]) = .ok loc ∧
      (c.glob = none → loc.get? "parent" = some (.ptr o)) ∧
      loc.get? "row" = some (.ptr q) ∧ loc.get? "now" = some (.u64 now) := by
  unfold OwnerAt at hown
  unfold argsV
  cases hc : c.glob with
  | none =>
    refine ⟨[("parent", .ptr o), ("row", .ptr q), ("now", .u64 now)], ?_, fun _ => rfl, rfl, rfl⟩
    simp [buildFrame, bindParams, touchDef, FieldCtx.fnP, FieldCtx.params, FieldCtx.parentL,
      FieldCtx.args, hc, stmtMentions, lvalMentions, exprMentions, blk, call, set, fx, rv,
      Stmt.block, List.foldlM, ptrT, bind, Except.bind, pure, Except.pure]
  | some g =>
    refine ⟨[("row", .ptr q), ("now", .u64 now)], ?_, (fun h => by cases h), rfl, rfl⟩
    simp [buildFrame, bindParams, touchDef, FieldCtx.fnP, FieldCtx.params, FieldCtx.parentL,
      FieldCtx.args, hc, stmtMentions, lvalMentions, exprMentions, blk, call, set, fx, rv,
      Stmt.block, List.foldlM, ptrT, bind, Except.bind, pure, Except.pure]

private theorem touch_args_eval {loc : Env}
    (hpar : c.glob = none → loc.get? "parent" = some (.ptr o))
    (hrow : loc.get? "row" = some (.ptr q)) :
    (c.args ++ [rv "row"]).mapM (evalExpr (m.toStore loc)) = .ok (argsV c o ++ [.ptr q]) := by
  unfold FieldCtx.args argsV
  cases hc : c.glob with
  | none =>
    simp only [List.cons_append, List.nil_append]
    exact mapM_evalExpr_cons (ev_var (hpar hc)) (mapM_evalExpr_cons (ev_var hrow) rfl)
  | some _ =>
    simp only [List.nil_append]
    exact mapM_evalExpr_cons (ev_var hrow) rfl

private theorem sepOn_cons_erase {qs : List Path} {q : Path}
    (hsep : Llist.SepOn o (· ∈ qs)) (hq : q ∈ qs) :
    Llist.SepOn o (· ∈ q :: qs.erase q) :=
  hsep.mono (fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hm
    · exact hq
    · exact List.mem_of_mem_erase hm)

/-- **`Touch` (without `agefld`)**: moves `q ∈ qs` to the tail (`touchL qs q`), writing only
`Llist.fp c o (· ∈ qs)`. -/
theorem touch_spec (c : FieldCtx) (p : Program) (hv : Llist.Valid c)
    (hlk : lookupFun p (c.fn "Touch") = .ok (touchDef c none))
    (hlkR : lookupFun p (c.fn "Remove") = .ok (Llist.removeDef c))
    (hlkI : lookupFun p (c.fn "Insert") = .ok (Llist.insertDef c))
    {o q : Path} {m : Mem} {qs : List Path}
    (hown : OwnerAt c o) (hr : Llist.Rep c m o qs) (hq : q ∈ qs) (d : Nat) :
    ∃ m', callAt p (d + 1) m (c.fn "Touch") (argsV c o ++ [.ptr q]) = .ok (m', none) ∧
      Llist.Rep c m' o (touchL qs q) ∧ PWrites (Llist.fp c o (· ∈ qs)) m m' := by
  obtain ⟨loc, hfr, hpar, hrow⟩ := touch_frame_none (m := m) (q := q) hown
  have ⟨_, hc, _, hsep⟩ := hr
  obtain ⟨m1, hcR, hr1, hek1, hw1⟩ := Llist.rep_remove hv hlkR hown hr hq d
  have hnotmem : q ∉ qs.erase q := hc.nodup.not_mem_erase (a := q)
  have hsep1 : Llist.SepOn o (· ∈ q :: qs.erase q) := sepOn_cons_erase hsep hq
  obtain ⟨m2, hcI, hr2, hw2⟩ := Llist.rep_insert hv hlkI hown hr1 hnotmem hek1 rfl hsep1 d
  have hfp1 : PWrites (Llist.fp c o (· ∈ qs)) m m1 :=
    hw1.mono (Llist.fp_mono (fun x hx => by
      rcases hx with rfl | hx | hx
      · exact hq
      · exact prevB_mem hx
      · exact nextAfter_mem hx))
  have hfp2 : PWrites (Llist.fp c o (· ∈ qs)) m1 m2 :=
    hw2.mono (Llist.fp_mono (fun x hx => by
      rcases hx with rfl | hx
      · exact hq
      · exact List.mem_of_mem_erase (List.mem_of_getLast? hx)))
  have hbody : (touchDef c none).body = Stmt.block
      [call (c.fn "Remove") (c.args ++ [rv "row"]), call (c.fn "Insert") (c.args ++ [rv "row"])] := rfl
  refine callAt_none (P := fun m' => Llist.Rep c m' o (touchL qs q) ∧ PWrites (Llist.fp c o (· ∈ qs)) m m')
    hlk hfr hbody ?_
  refine ex_call (touch_args_eval hpar hrow) hcR ?_
  refine ex_call (touch_args_eval hpar hrow) hcI ?_
  exact ex_nil ⟨rfl, hr2, hfp1.trans hfp2⟩

private theorem fld_disj_llist_fp {af : Ident}
    (hownF : af ∉ Llist.ownerNames c) (hrowF : af ∉ Llist.rowNames c)
    (hsep : Llist.SepOn o (· ∈ qs)) (hq : q ∈ qs) :
    ∀ w, Llist.fp c o (· ∈ qs) w → (fldPath q af).overlaps w = false := by
  rintro w (⟨f, hf, rfl⟩ | ⟨x, f, hx, hf, rfl⟩)
  · by_cases e : q = o
    · subst e; exact fldPath_ne_disjoint (fun he => hownF (he ▸ hf))
    · exact fldPath_disjoint ((hsep q o (Or.inr hq) (Or.inl rfl)).resolve_left e)
  · by_cases e : q = x
    · subst e; exact fldPath_ne_disjoint (fun he => hrowF (he ▸ hf))
    · exact fldPath_disjoint ((hsep q x (Or.inr hq) (Or.inr hx)).resolve_left e)

/-- **`Touch` (with `agefld`)**: writes `q->af = now`, then moves `q ∈ qs` to the tail
(`touchL qs q`), keeping `q->af = now` and writing only `fldPath q af` and `Llist.fp c o (· ∈ qs)`. -/
theorem touch_age_spec (c : FieldCtx) (p : Program) (af : Ident) (hv : Llist.Valid c)
    (hownF : af ∉ Llist.ownerNames c) (hrowF : af ∉ Llist.rowNames c)
    (hlk : lookupFun p (c.fn "Touch") = .ok (touchDef c (some af)))
    (hlkR : lookupFun p (c.fn "Remove") = .ok (Llist.removeDef c))
    (hlkI : lookupFun p (c.fn "Insert") = .ok (Llist.insertDef c))
    {o q : Path} {m : Mem} {qs : List Path}
    (hown : OwnerAt c o) (hr : Llist.Rep c m o qs) (hq : q ∈ qs)
    (haf : (rdP m q af).isSome) (now : UInt64) (d : Nat) :
    ∃ m', callAt p (d + 1) m (c.fn "Touch") (argsV c o ++ [.ptr q, .u64 now]) = .ok (m', none) ∧
      Llist.Rep c m' o (touchL qs q) ∧ rdP m' q af = some (.u64 now) ∧
      PWrites (fun w => w = fldPath q af ∨ Llist.fp c o (· ∈ qs) w) m m' := by
  obtain ⟨loc, hfr, hpar, hrow, hnow⟩ := touch_frame_age (m := m) (q := q) af now hown
  have ⟨_, hc, he, hsep⟩ := hr
  obtain ⟨w0, hw0⟩ := Option.isSome_iff_exists.mp haf
  let m0 := wrP m q af (.u64 now)
  have hdisj : ∀ w, Llist.fp c o (· ∈ qs) w → (fldPath q af).overlaps w = false :=
    fld_disj_llist_fp hownF hrowF hsep hq
  have hw0p : PWrites (fun w => w = fldPath q af) m m0 :=
    (PWrites.refl (fun w => w = fldPath q af) m).wrP rfl (.u64 now)
  have hr0 : Llist.Rep c m0 o qs :=
    Llist.rep_reads o qs m m0 (fun w hw => hw0p.2 w (fun u hu => by
      subst hu; exact hdisj w hw) (by
      rcases hw with ⟨f, hf, rfl⟩ | ⟨x, f, hx, hf, rfl⟩
      · simp only [Llist.ownerNames, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl
        · rw [show readMem m (fldPath o (c.pfN "head")) = rdP m o (c.pfN "head") from rfl, he.1.1]; rfl
        · rw [show readMem m (fldPath o (c.pfN "tail")) = rdP m o (c.pfN "tail") from rfl, he.1.2.1]; rfl
        · rw [show readMem m (fldPath o (c.pfN "n")) = rdP m o (c.pfN "n") from rfl, he.1.2.2]; rfl
      · simp only [Llist.rowNames, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl
        · rw [show readMem m (fldPath x (Llist.nextF c)) = rdP m x (Llist.nextF c) from rfl, (he.2 x hx).1]; rfl
        · rw [show readMem m (fldPath x (Llist.prevF c)) = rdP m x (Llist.prevF c) from rfl, (he.2 x hx).2.1]; rfl
        · rw [show readMem m (fldPath x (Llist.inF c)) = rdP m x (Llist.inF c) from rfl, (he.2 x hx).2.2]; rfl)) hr
  have haf0 : rdP m0 q af = some (.u64 now) := by
    simp only [m0, rdP_wrP (Sep.refl q), haf, and_self, if_true]
  obtain ⟨m1, hcR, hr1, hek1, hw1⟩ := Llist.rep_remove hv hlkR hown hr0 hq d
  have hnotmem : q ∉ qs.erase q := hc.nodup.not_mem_erase (a := q)
  have hsep1 : Llist.SepOn o (· ∈ q :: qs.erase q) := sepOn_cons_erase hsep hq
  obtain ⟨m2, hcI, hr2, hw2⟩ := Llist.rep_insert hv hlkI hown hr1 hnotmem hek1 rfl hsep1 d
  have hfp1 : PWrites (Llist.fp c o (· ∈ qs)) m0 m1 :=
    hw1.mono (Llist.fp_mono (fun x hx => by
      rcases hx with rfl | hx | hx
      · exact hq
      · exact prevB_mem hx
      · exact nextAfter_mem hx))
  have hfp2 : PWrites (Llist.fp c o (· ∈ qs)) m1 m2 :=
    hw2.mono (Llist.fp_mono (fun x hx => by
      rcases hx with rfl | hx
      · exact hq
      · exact List.mem_of_mem_erase (List.mem_of_getLast? hx)))
  have hfp12 : PWrites (Llist.fp c o (· ∈ qs)) m0 m2 := hfp1.trans hfp2
  have haf2 : rdP m2 q af = some (.u64 now) := by
    show readMem m2 (fldPath q af) = some (.u64 now)
    rw [hfp12.2 (fldPath q af) (fun w hw => by rw [overlaps_symm]; exact hdisj w hw)
      (by show (rdP m0 q af).isSome; rw [haf0]; rfl)]
    exact haf0
  have hallW : PWrites (fun w => w = fldPath q af ∨ Llist.fp c o (· ∈ qs) w) m m2 :=
    (hw0p.mono (fun _ h => Or.inl h)).trans (hfp12.mono (fun _ h => Or.inr h))
  have hbody : (touchDef c (some af)).body = Stmt.block
      [set (fx "row" af) (rv "now"),
       call (c.fn "Remove") (c.args ++ [rv "row"]),
       call (c.fn "Insert") (c.args ++ [rv "row"])] := rfl
  refine callAt_none (P := fun m' => Llist.Rep c m' o (touchL qs q) ∧ rdP m' q af = some (.u64 now) ∧
      PWrites (fun w => w = fldPath q af ∨ Llist.fp c o (· ∈ qs) w) m m')
    hlk hfr hbody ?_
  refine ex_cons (x_set_pq hrow hw0 (ev_var hnow)) ?_
  refine ex_call (touch_args_eval hpar hrow) hcR ?_
  refine ex_call (touch_args_eval hpar hrow) hcI ?_
  exact ex_nil ⟨rfl, hr2, haf2, hallW⟩

/-- **`touch_age_aged`**: if every row `x ∈ qs` holds timestamp `age x` and `qs` is `Aged`,
calling `Touch(row, now)` with `now ≥` every other row's timestamp preserves `Aged` in memory. -/
theorem touch_age_aged (c : FieldCtx) (p : Program) (af : Ident) (hv : Llist.Valid c)
    (hownF : af ∉ Llist.ownerNames c) (hrowF : af ∉ Llist.rowNames c)
    (hlk : lookupFun p (c.fn "Touch") = .ok (touchDef c (some af)))
    (hlkR : lookupFun p (c.fn "Remove") = .ok (Llist.removeDef c))
    (hlkI : lookupFun p (c.fn "Insert") = .ok (Llist.insertDef c))
    {o q : Path} {m : Mem} {qs : List Path}
    (hown : OwnerAt c o) (hr : Llist.Rep c m o qs) (hq : q ∈ qs)
    {age : Path → Nat} (hage : ∀ x ∈ qs, rdP m x af = some (.u64 (UInt64.ofNat (age x))) ∧ age x < 2 ^ 64)
    (haged : Aged age qs) {now : UInt64} (hle : ∀ x ∈ qs, x ≠ q → age x ≤ now.toNat) (d : Nat) :
    ∃ m', callAt p (d + 1) m (c.fn "Touch") (argsV c o ++ [.ptr q, .u64 now]) = .ok (m', none) ∧
      Llist.Rep c m' o (touchL qs q) ∧
      Aged (fun x => if x = q then now.toNat else age x) (touchL qs q) ∧
      ∀ x ∈ touchL qs q, rdP m' x af = some (.u64 (if x = q then now else UInt64.ofNat (age x))) := by
  have hafq : (rdP m q af).isSome := by rw [(hage q hq).1]; rfl
  have ⟨_, hc, _, hsep⟩ := hr
  obtain ⟨m', hcall, hr', haf', hw⟩ := touch_age_spec c p af
    hv hownF hrowF hlk hlkR hlkI hown hr hq hafq now d
  refine ⟨m', hcall, hr', touch_aged haged hc.nodup hle, fun x hx => ?_⟩
  by_cases ex : x = q
  · subst ex; simpa using haf'
  · simp only [if_neg ex]
    have hxm : x ∈ qs := by
      unfold touchL at hx
      rcases List.mem_append.mp hx with h1 | h1
      · exact List.mem_of_mem_erase h1
      · simp at h1; exact absurd h1 ex
    have hdisj : ∀ w, (w = fldPath q af ∨ Llist.fp c o (· ∈ qs) w) → w.overlaps (fldPath x af) = false := by
      rintro w (rfl | hw)
      · exact fldPath_disjoint ((hsep q x (Or.inr hq) (Or.inr hxm)).resolve_left (Ne.symm ex))
      · rw [overlaps_symm]; exact fld_disj_llist_fp hownF hrowF hsep hxm w hw
    show readMem m' (fldPath x af) = _
    rw [hw.2 (fldPath x af) hdisj (by show (rdP m x af).isSome; rw [(hage x hxm).1]; rfl)]
    exact (hage x hxm).1

end touch

/-! ## `MakeRoom` -/

section makeRoom

variable {c : FieldCtx} {maxfld del : Ident}

theorem makeRoomDef_body : (makeRoomDef c maxfld del).body = Stmt.block
    [ set (lv "_k") (c.rpf "n")
    , set (lv "_max") (.rd (fx "parent" maxfld))
    , loopW "_i" (.var "_k") (land (lt (u32l 0) (c.rpf "n")) (le (rv "_max") (c.rpf "n")))
        [ callTo "_r" (c.fn "First") c.args
        , call del [rv "_r"]
        , set (lv "_del") (add (rv "_del") (u32l 1)) ]
    , ret (rv "_del") ] := rfl

/-- **`MakeRoom()`**: given `Delete` taking `I m (q :: qs)` to `I m' qs`, deletes
`makeRoomCount qs.length max` oldest rows and returns that count. -/
theorem makeRoom_after {p : Program}
    (hlk : lookupFun p (c.fn "MakeRoom") = .ok (makeRoomDef c maxfld del))
    (hlkF : lookupFun p (c.fn "First") = .ok (Llist.firstDef c))
    {o : Path} (hown : OwnerAt c o) {d : Nat}
    (I : Mem → List Path → Prop) (hI : ∀ m qs, I m qs → Llist.Rep c m o qs)
    (hD : ∀ m q qs, I m (q :: qs) → ∃ m', callAt p d m del [.ptr q] = .ok (m', none) ∧ I m' qs)
    {m : Mem} {qs : List Path} {maxV : UInt32} (h0 : I m qs) (hlen : qs.length < 2 ^ 32)
    (hmax : rdP m o maxfld = some (.u32 maxV)) :
    ∃ m', callAt p (d + 1) m (c.fn "MakeRoom") (argsV c o) =
        .ok (m', some (.u32 (UInt32.ofNat (makeRoomCount qs.length maxV.toNat)))) ∧
      I m' (makeRoomL qs maxV.toNat) := by
  obtain ⟨s, hc, he, -⟩ := hI m qs h0
  have hfr := frame_fnPV (c := c) (m := m) hown (he.glob hown) (op := "MakeRoom") (ps := [])
    (r := some (.scalar .u32)) (ls := [u32L "_k", u32L "_max", u32L "_i", u32L "_del", ptrL "_r" c.elem])
    (body := [ set (lv "_k") (c.rpf "n")
             , set (lv "_max") (.rd (fx "parent" maxfld))
             , loopW "_i" (.var "_k") (land (lt (u32l 0) (c.rpf "n")) (le (rv "_max") (c.rpf "n")))
                 [ callTo "_r" (c.fn "First") c.args
                 , call del [rv "_r"]
                 , set (lv "_del") (add (rv "_del") (u32l 1)) ]
             , ret (rv "_del") ])
    rfl (by
      intro ld hld
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := []) rfl
  rw [List.append_nil] at hfr
  generalize hloc : frameOfV c o [] [] [u32L "_k", u32L "_max", u32L "_i", u32L "_del", ptrL "_r" c.elem] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have hk : (loc.get? "_k").isSome := by rw [← hloc]; frame_get hown
  have hmx : (loc.get? "_max").isSome := by rw [← hloc]; frame_get hown
  have hdel0 : loc.get? "_del" = some (.u32 0) := by rw [← hloc]; frame_get hown
  have hr0 : (loc.get? "_r").isSome := by rw [← hloc]; frame_get hown
  have hn : rdP m o (c.pfN "n") = some (.u32 (UInt32.ofNat qs.length)) := by
    rw [he.1.2.2, ← Llist.vlens_par, hc.count]
  let n := qs.length
  let k0 := makeRoomCount n maxV.toNat
  have hk0_le : k0 ≤ n := by unfold k0 makeRoomCount; split <;> omega
  have hnk : (UInt32.ofNat n).toNat = n :=
    UInt32.toNat_ofNat_of_lt' (by change n < 2 ^ 32; omega)
  let l1 := loc.set "_k" (.u32 (UInt32.ofNat n))
  let l2 := l1.set "_max" (.u32 maxV)
  have h2p : l2.get? "parent" = some (.ptr o) := by
    simp only [l2, l1]; rw [Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide)]; exact hpar
  have h2k : l2.get? "_k" = some (.u32 (UInt32.ofNat n)) := by
    simp only [l2, l1]; rw [Env.get?_set_ne _ (by decide)]; exact gss hk
  have h2m : l2.get? "_max" = some (.u32 maxV) := gss (get?_set_isSome hmx)
  have h2d : l2.get? "_del" = some (.u32 0) := by
    simp only [l2, l1]; rw [Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide)]; exact hdel0
  have h2r : (l2.get? "_r").isSome := get?_set_isSome (get?_set_isSome hr0)
  let J : Nat → CSubset.Store → Prop := fun i σ => ∃ mi l, σ = mi.toStore l ∧
    l.get? "parent" = some (.ptr o) ∧ l.get? "_max" = some (.u32 maxV) ∧
    l.get? "_del" = some (.u32 (UInt32.ofNat i)) ∧ (l.get? "_r").isSome ∧
    I mi (qs.drop i) ∧ i ≤ k0
  let E : CSubset.Store → Prop := fun σ => ∃ mi l, σ = mi.toStore l ∧
    l.get? "_del" = some (.u32 (UInt32.ofNat k0)) ∧ I mi (qs.drop k0)
  obtain ⟨m', _, hcall, rfl, hI'⟩ := callAt_some (P := fun m' v => v = .u32 (UInt32.ofNat k0) ∧ I m' (qs.drop k0))
    hlk hfr makeRoomDef_body (by
      refine s_var hk (ev_pq hpar hn) ?_
      refine s_var (get?_set_isSome hmx) (ev_pq (by rw [Env.get?_set_ne _ (by decide)]; exact hpar) hmax) ?_
      change Ex p (cl p (d + 1)) _ (m.toStore l2) _
      refine ex_forW_inv (evalIndex_var h2k) J E (fun i σ hi hJ => ?_) (fun σ hJ => ?_)
        ⟨m, l2, rfl, h2p, h2m, h2d, h2r, by simpa using h0, Nat.zero_le _⟩ (fun σ' hE => ?_)
      · rw [hnk] at hi
        obtain ⟨mi, l, rfl, hlp, hlm, hld, hlr, hIi, hik⟩ := hJ
        rw [toStore_setLocal]
        let li := l.set "_i" (.u32 (UInt32.ofNat i))
        have hli : ∀ y, y ≠ "_i" → li.get? y = l.get? y := fun y hy => by simp only [li]; rw [Env.get?_set_ne _ hy]
        have hlp' : li.get? "parent" = some (.ptr o) := by rw [hli _ (by decide)]; exact hlp
        have hlm' : li.get? "_max" = some (.u32 maxV) := by rw [hli _ (by decide)]; exact hlm
        have hld' : li.get? "_del" = some (.u32 (UInt32.ofNat i)) := by rw [hli _ (by decide)]; exact hld
        have hlr' : (li.get? "_r").isSome := by rw [hli _ (by decide)]; exact hlr
        obtain ⟨si, hci, hei, -⟩ := hI mi (qs.drop i) hIi
        have hni : rdP mi o (c.pfN "n") = some (.u32 (UInt32.ofNat (qs.drop i).length)) := by
          rw [hei.1.2.2, ← Llist.vlens_par, hci.count]
        have hlen_i : (qs.drop i).length = n - i := by simp [n]
        have hni_nat : (UInt32.ofNat (qs.drop i).length).toNat = n - i := by
          rw [hlen_i]; exact UInt32.toNat_ofNat_of_lt' (by change n - i < 2 ^ 32; omega)
        have hpos_ev : evalExpr (mi.toStore li) (lt (u32l 0) (c.rpf "n")) = .ok (.bool true) := by
          refine (ev_bin_ok (by decide) (by decide) rfl (ev_pq hlp' hni) rfl).trans ?_
          simp only [UInt32.lt_iff_toNat_lt, hni_nat]
          change Except.ok (Value.bool (decide (0 < n - i))) = Except.ok (Value.bool true)
          simp; omega
        have hle_ev : evalExpr (mi.toStore li) (le (rv "_max") (c.rpf "n")) =
            .ok (.bool (decide (maxV.toNat ≤ n - i))) := by
          refine (ev_bin_ok (by decide) (by decide) (ev_var hlm') (ev_pq hlp' hni) rfl).trans ?_
          simp only [UInt32.le_iff_toNat_le, hni_nat]
        have hguard : evalExpr (mi.toStore li) (land (lt (u32l 0) (c.rpf "n")) (le (rv "_max") (c.rpf "n"))) =
            .ok (.bool (decide (maxV.toNat ≤ n - i))) := by
          simp only [land, evalExpr, hpos_ev, hle_ev, bind, Except.bind]
        by_cases hlt : i < k0
        · have hcond : maxV.toNat ≤ n - i := by unfold k0 makeRoomCount at hlt; split at hlt <;> omega
          rw [decide_eq_true hcond] at hguard
          obtain ⟨q, rest, hqr⟩ : ∃ q rest, qs.drop i = q :: rest :=
            List.exists_cons_of_ne_nil (by simp [n] at *; omega)
          rw [hqr] at hIi
          have hF := Llist.rep_first hlkF hown (hI _ _ hIi) d
          rw [List.head?_cons] at hF
          refine Or.inr ⟨hguard, ?_⟩
          refine ex_call_to hlr' (Llist.args_own (fun _ => hlp')) hF ?_
          obtain ⟨m1, hc1, hI1⟩ := hD mi q rest hIi
          have hrq : (li.set "_r" (Llist.encP (some q))).get? "_r" = some (.ptr q) := gss hlr'
          have hlp1 : (li.set "_r" (Llist.encP (some q))).get? "parent" = some (.ptr o) := by
            rw [Env.get?_set_ne _ (by decide)]; exact hlp'
          have hlm1 : (li.set "_r" (Llist.encP (some q))).get? "_max" = some (.u32 maxV) := by
            rw [Env.get?_set_ne _ (by decide)]; exact hlm'
          have hld1 : (li.set "_r" (Llist.encP (some q))).get? "_del" = some (.u32 (UInt32.ofNat i)) := by
            rw [Env.get?_set_ne _ (by decide)]; exact hld'
          refine ex_call (args1 (ev_var hrq)) hc1 ?_
          have hinc : evalExpr (m1.toStore (li.set "_r" (Llist.encP (some q)))) (add (rv "_del") (u32l 1)) =
              .ok (.u32 (UInt32.ofNat (i + 1))) := by
            refine (ev_bin_ok (by decide) (by decide) (ev_var hld1) rfl rfl).trans ?_
            congr 2
            apply UInt32.toNat_inj.mp
            rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by change i < 2 ^ 32; omega),
                show (1 : Nat).toUInt32.toNat = 1 from rfl,
                UInt32.toNat_ofNat_of_lt' (by change i + 1 < 2 ^ 32; omega)]
            exact Nat.mod_eq_of_lt (by change i + 1 < 2 ^ 32; omega)
          refine s_var (by rw [hld1]; rfl) hinc (ex_nil ⟨rfl, m1, _, rfl, ?_, ?_, ?_, ?_, ?_, by omega⟩)
          · rw [Env.get?_set_ne _ (by decide)]; exact hlp1
          · rw [Env.get?_set_ne _ (by decide)]; exact hlm1
          · exact gss (by rw [hld1]; rfl)
          · rw [Env.get?_set_ne _ (by decide), hrq]; rfl
          · rw [← List.tail_drop, hqr]; exact hI1
        · have hieq : i = k0 := by omega
          have hcond : ¬ (maxV.toNat ≤ n - i) := by
            unfold k0 makeRoomCount at hieq
            split at hieq <;> omega
          rw [decide_eq_false hcond] at hguard
          refine Or.inl ⟨hguard, mi, li, rfl, ?_, ?_⟩
          · rw [hld', hieq]
          · rw [← hieq]; exact hIi
      · obtain ⟨mi, l, rfl, -, -, hld, -, hIi, hik⟩ := hJ
        rw [hnk] at hIi hld hik
        have hkeq : k0 = n := by omega
        rw [toStore_setLocal]
        refine ⟨mi, _, rfl, ?_, hkeq ▸ hIi⟩
        rw [Env.get?_set_ne _ (by decide), hld, hkeq]
      · obtain ⟨mi, l, rfl, hld, hIi⟩ := hE
        exact ex_ret (x_ret_some (ev_var hld)) ⟨.u32 (UInt32.ofNat k0), rfl, rfl, hIi⟩)
  exact ⟨m', hcall, hI'⟩

end makeRoom

/-! ## `Expire` -/

section expire

variable {c : FieldCtx} {agefld del : Ident}

theorem expireDef_body : (expireDef c agefld del).body = Stmt.block
    [ set (lv "_k") (c.rpf "n")
    , callTo "_r" (c.fn "First") c.args
    , loopW "_i" (.var "_k") (land (notNull "_r" c.elem) (lt (rf "_r" agefld) (rv "cutoff")))
        [ call del [rv "_r"]
        , set (lv "_del") (add (rv "_del") (u32l 1))
        , callTo "_r" (c.fn "First") c.args ]
    , ret (rv "_del") ] := rfl

private theorem takeWhile_drop_lt {α : Type} (p : α → Bool) :
    ∀ (qs : List α) (i : Nat), i < (qs.takeWhile p).length →
      ∃ q rest, qs.drop i = q :: rest ∧ p q = true
  | [], _, h => by simp at h
  | a :: xs, 0, h => by
    simp only [List.takeWhile_cons] at h
    split at h
    · next ha => exact ⟨a, xs, rfl, ha⟩
    · simp at h
  | a :: xs, i + 1, h => by
    simp only [List.takeWhile_cons] at h
    split at h
    · simp only [List.length_cons] at h
      exact takeWhile_drop_lt p xs i (by omega)
    · simp at h

private theorem drop_takeWhile_len {α : Type} (p : α → Bool) :
    ∀ (qs : List α), qs.drop (qs.takeWhile p).length = qs.dropWhile p
  | [] => rfl
  | a :: xs => by
    simp only [List.takeWhile_cons, List.dropWhile_cons]
    cases p a with
    | false => rfl
    | true => exact drop_takeWhile_len p xs

private theorem head_dropWhile_false {α : Type} (p : α → Bool) :
    ∀ (qs : List α) (q : α), (qs.dropWhile p).head? = some q → p q = false
  | [], _, h => by cases h
  | a :: xs, q, h => by
    simp only [List.dropWhile_cons] at h
    cases ha : p a with
    | false =>
      rw [ha] at h
      cases h
      exact ha
    | true =>
      rw [ha] at h
      exact head_dropWhile_false p xs q h

private theorem takeWhile_length_le {α : Type} (p : α → Bool) :
    ∀ (qs : List α), (qs.takeWhile p).length ≤ qs.length
  | [] => Nat.le_refl _
  | a :: xs => by
    simp only [List.takeWhile_cons, List.length_cons]
    split
    · simp only [List.length_cons]; have := takeWhile_length_le p xs; omega
    · exact Nat.zero_le _

/-- **`Expire(cutoff)`**: given `Delete` taking `I m (q :: qs)` to `I m' qs` and every row's
`agefld` holding `age q`, deletes the prefix of rows with `age q < cutoff` and returns the
number deleted. -/
theorem expire_after {p : Program}
    (hlk : lookupFun p (c.fn "Expire") = .ok (expireDef c agefld del))
    (hlkF : lookupFun p (c.fn "First") = .ok (Llist.firstDef c))
    {o : Path} (hown : OwnerAt c o) {d : Nat}
    (age : Path → UInt64)
    (I : Mem → List Path → Prop)
    (hI : ∀ m qs, I m qs → Llist.Rep c m o qs)
    (hAge : ∀ m qs, I m qs → ∀ q ∈ qs, rdP m q agefld = some (.u64 (age q)))
    (hD : ∀ m q qs, I m (q :: qs) → ∃ m', callAt p d m del [.ptr q] = .ok (m', none) ∧ I m' qs)
    {m : Mem} {qs : List Path} (cutoff : UInt64) (h0 : I m qs) (hlen : qs.length < 2 ^ 32) :
    ∃ m', callAt p (d + 1) m (c.fn "Expire") (argsV c o ++ [.u64 cutoff]) =
        .ok (m', some (.u32 (UInt32.ofNat (expireCount (fun q => (age q).toNat) cutoff.toNat qs)))) ∧
      I m' (expireL (fun q => (age q).toNat) cutoff.toNat qs) := by
  obtain ⟨s, hc, he, -⟩ := hI m qs h0
  have hfr := frame_fnPV (c := c) (m := m) hown (he.glob hown) (op := "Expire")
    (ps := [("cutoff", .scalar .u64)]) (r := some (.scalar .u32))
    (ls := [u32L "_k", u32L "_i", u32L "_del", ptrL "_r" c.elem])
    (body := [ set (lv "_k") (c.rpf "n")
             , callTo "_r" (c.fn "First") c.args
             , loopW "_i" (.var "_k") (land (notNull "_r" c.elem) (lt (rf "_r" agefld) (rv "cutoff")))
                 [ call del [rv "_r"]
                 , set (lv "_del") (add (rv "_del") (u32l 1))
                 , callTo "_r" (c.fn "First") c.args ]
             , ret (rv "_del") ])
    rfl (by
      intro ld hld
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl | rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := [.u64 cutoff]) rfl
  generalize hloc : frameOfV c o [("cutoff", .scalar .u64)] [.u64 cutoff]
    [u32L "_k", u32L "_i", u32L "_del", ptrL "_r" c.elem] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have hcut : loc.get? "cutoff" = some (.u64 cutoff) := by rw [← hloc]; frame_get hown
  have hk : (loc.get? "_k").isSome := by rw [← hloc]; frame_get hown
  have hdel0 : loc.get? "_del" = some (.u32 0) := by rw [← hloc]; frame_get hown
  have hr0 : (loc.get? "_r").isSome := by rw [← hloc]; frame_get hown
  have hn : rdP m o (c.pfN "n") = some (.u32 (UInt32.ofNat qs.length)) := by
    rw [he.1.2.2, ← Llist.vlens_par, hc.count]
  let pred : Path → Bool := fun q => decide ((age q).toNat < cutoff.toNat)
  let n := qs.length
  let k0 := (qs.takeWhile pred).length
  have hk0_le : k0 ≤ n := takeWhile_length_le pred qs
  have hnk : (UInt32.ofNat n).toNat = n :=
    UInt32.toNat_ofNat_of_lt' (by change n < 2 ^ 32; omega)
  let l1 := loc.set "_k" (.u32 (UInt32.ofNat n))
  let l2 := l1.set "_r" (Llist.encP qs.head?)
  have h2p : l2.get? "parent" = some (.ptr o) := by
    simp only [l2, l1]; rw [Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide)]; exact hpar
  have h2c : l2.get? "cutoff" = some (.u64 cutoff) := by
    simp only [l2, l1]; rw [Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide)]; exact hcut
  have h2k : l2.get? "_k" = some (.u32 (UInt32.ofNat n)) := by
    simp only [l2, l1]; rw [Env.get?_set_ne _ (by decide)]; exact gss hk
  have h2d : l2.get? "_del" = some (.u32 0) := by
    simp only [l2, l1]; rw [Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide)]; exact hdel0
  have h2r : l2.get? "_r" = some (Llist.encP qs.head?) := gss (get?_set_isSome hr0)
  let J : Nat → CSubset.Store → Prop := fun i σ => ∃ mi l, σ = mi.toStore l ∧
    l.get? "parent" = some (.ptr o) ∧ l.get? "cutoff" = some (.u64 cutoff) ∧
    l.get? "_del" = some (.u32 (UInt32.ofNat i)) ∧
    l.get? "_r" = some (Llist.encP (qs.drop i).head?) ∧
    I mi (qs.drop i) ∧ i ≤ k0
  let E : CSubset.Store → Prop := fun σ => ∃ mi l, σ = mi.toStore l ∧
    l.get? "_del" = some (.u32 (UInt32.ofNat k0)) ∧ I mi (qs.dropWhile pred)
  obtain ⟨m', _, hcall, rfl, hI'⟩ := callAt_some (P := fun m' v => v = .u32 (UInt32.ofNat k0) ∧ I m' (qs.dropWhile pred))
    hlk hfr expireDef_body (by
      refine s_var hk (ev_pq hpar hn) ?_
      have hF0 := Llist.rep_first hlkF hown (hI m qs h0) d
      refine ex_call_to (get?_set_isSome hr0) (Llist.args_own (fun _ => by rw [Env.get?_set_ne _ (by decide)]; exact hpar)) hF0 ?_
      change Ex p (cl p (d + 1)) _ (m.toStore l2) _
      refine ex_forW_inv (evalIndex_var h2k) J E (fun i σ hi hJ => ?_) (fun σ hJ => ?_)
        ⟨m, l2, rfl, h2p, h2c, h2d, by simpa using h2r, by simpa using h0, Nat.zero_le _⟩ (fun σ' hE => ?_)
      · rw [hnk] at hi
        obtain ⟨mi, l, rfl, hlp, hlc, hld, hlr, hIi, hik⟩ := hJ
        rw [toStore_setLocal]
        let li := l.set "_i" (.u32 (UInt32.ofNat i))
        have hli : ∀ y, y ≠ "_i" → li.get? y = l.get? y := fun y hy => by simp only [li]; rw [Env.get?_set_ne _ hy]
        have hlp' : li.get? "parent" = some (.ptr o) := by rw [hli _ (by decide)]; exact hlp
        have hlc' : li.get? "cutoff" = some (.u64 cutoff) := by rw [hli _ (by decide)]; exact hlc
        have hld' : li.get? "_del" = some (.u32 (UInt32.ofNat i)) := by rw [hli _ (by decide)]; exact hld
        have hlr' : li.get? "_r" = some (Llist.encP (qs.drop i).head?) := by rw [hli _ (by decide)]; exact hlr
        by_cases hlt : i < k0
        · obtain ⟨q, rest, hqr, hpq⟩ := takeWhile_drop_lt pred qs i hlt
          rw [hqr, List.head?_cons] at hlr'
          rw [hqr] at hIi
          have haq : rdP mi q agefld = some (.u64 (age q)) := hAge mi (q :: rest) hIi q List.mem_cons_self
          have hage_lt : (age q).toNat < cutoff.toNat := of_decide_eq_true hpq
          have hnn : evalExpr (mi.toStore li) (notNull "_r" c.elem) = .ok (.bool true) := by
            simp only [notNull, rv, nul, ne]; rw [ev_ne_null hlr']; rfl
          have hlt_ev : evalExpr (mi.toStore li) (lt (rf "_r" agefld) (rv "cutoff")) = .ok (.bool true) := by
            refine (ev_bin_ok (by decide) (by decide) (ev_pq hlr' haq) (ev_var hlc') rfl).trans ?_
            simp [UInt64.lt_iff_toNat_lt, hage_lt]
          have hguard : evalExpr (mi.toStore li) (land (notNull "_r" c.elem) (lt (rf "_r" agefld) (rv "cutoff"))) =
              .ok (.bool true) := by
            simp only [land, evalExpr, hnn, hlt_ev, bind, Except.bind]
          obtain ⟨m1, hc1, hI1⟩ := hD mi q rest hIi
          refine Or.inr ⟨hguard, ?_⟩
          refine ex_call (args1 (ev_var hlr')) hc1 ?_
          have hinc : evalExpr (m1.toStore li) (add (rv "_del") (u32l 1)) = .ok (.u32 (UInt32.ofNat (i + 1))) := by
            refine (ev_bin_ok (by decide) (by decide) (ev_var hld') rfl rfl).trans ?_
            congr 2
            apply UInt32.toNat_inj.mp
            rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by change i < 2 ^ 32; omega),
                show (1 : Nat).toUInt32.toNat = 1 from rfl,
                UInt32.toNat_ofNat_of_lt' (by change i + 1 < 2 ^ 32; omega)]
            exact Nat.mod_eq_of_lt (by change i + 1 < 2 ^ 32; omega)
          refine s_var (by rw [hld']; rfl) hinc ?_
          have hF1 := Llist.rep_first hlkF hown (hI m1 rest hI1) d
          have hlp1 : (li.set "_del" (.u32 (UInt32.ofNat (i + 1)))).get? "parent" = some (.ptr o) := by
            rw [Env.get?_set_ne _ (by decide)]; exact hlp'
          have hlr1 : ((li.set "_del" (.u32 (UInt32.ofNat (i + 1)))).get? "_r").isSome := by
            rw [Env.get?_set_ne _ (by decide), hlr']; rfl
          refine ex_call_to hlr1 (Llist.args_own (fun _ => hlp1)) hF1 ?_
          refine ex_nil ⟨rfl, m1, _, rfl, ?_, ?_, ?_, ?_, ?_, by omega⟩
          · rw [Env.get?_set_ne _ (by decide)]; exact hlp1
          · rw [Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide)]; exact hlc'
          · rw [Env.get?_set_ne _ (by decide)]; exact gss (by rw [hld']; rfl)
          · rw [← List.tail_drop, hqr, List.tail_cons]; exact gss hlr1
          · rw [← List.tail_drop, hqr]; exact hI1
        · have hieq : i = k0 := by omega
          have hdw : qs.drop i = qs.dropWhile pred := by rw [hieq]; exact drop_takeWhile_len pred qs
          rw [hdw] at hlr' hIi
          cases hhd : (qs.dropWhile pred).head? with
          | none =>
            rw [hhd] at hlr'
            have hnn : evalExpr (mi.toStore li) (notNull "_r" c.elem) = .ok (.bool false) := by
              simp only [notNull, rv, nul, ne]; rw [ev_ne_null hlr']; rfl
            have hguard : evalExpr (mi.toStore li) (land (notNull "_r" c.elem) (lt (rf "_r" agefld) (rv "cutoff"))) =
                .ok (.bool false) := by
              simp only [land, evalExpr, hnn, bind, Except.bind]
            exact Or.inl ⟨hguard, mi, li, rfl, hieq ▸ hld', hIi⟩
          | some q =>
            rw [hhd] at hlr'
            have hqm : q ∈ qs.dropWhile pred := List.mem_of_head? hhd
            have haq : rdP mi q agefld = some (.u64 (age q)) := hAge mi _ hIi q hqm
            have hpfalse : pred q = false := head_dropWhile_false pred qs q hhd
            have hge : ¬ ((age q).toNat < cutoff.toNat) := of_decide_eq_false hpfalse
            have hnn : evalExpr (mi.toStore li) (notNull "_r" c.elem) = .ok (.bool true) := by
              simp only [notNull, rv, nul, ne]; rw [ev_ne_null hlr']; rfl
            have hlt_ev : evalExpr (mi.toStore li) (lt (rf "_r" agefld) (rv "cutoff")) = .ok (.bool false) := by
              refine (ev_bin_ok (by decide) (by decide) (ev_pq hlr' haq) (ev_var hlc') rfl).trans ?_
              simp [UInt64.lt_iff_toNat_lt, hge]
            have hguard : evalExpr (mi.toStore li) (land (notNull "_r" c.elem) (lt (rf "_r" agefld) (rv "cutoff"))) =
                .ok (.bool false) := by
              simp only [land, evalExpr, hnn, hlt_ev, bind, Except.bind]
            exact Or.inl ⟨hguard, mi, li, rfl, hieq ▸ hld', hIi⟩
      · obtain ⟨mi, l, rfl, -, -, hld, -, hIi, hik⟩ := hJ
        rw [hnk] at hIi hld hik
        have hkeq : k0 = n := by omega
        have hdw : qs.drop n = qs.dropWhile pred := by rw [← hkeq]; exact drop_takeWhile_len pred qs
        rw [toStore_setLocal]
        refine ⟨mi, _, rfl, ?_, hdw ▸ hIi⟩
        rw [Env.get?_set_ne _ (by decide), hld, hkeq]
      · obtain ⟨mi, l, rfl, hld, hIi⟩ := hE
        exact ex_ret (x_ret_some (ev_var hld)) ⟨.u32 (UInt32.ofNat k0), rfl, rfl, hIi⟩)
  exact ⟨m', hcall, hI'⟩

end expire

end Amcc.Gen.Lru
