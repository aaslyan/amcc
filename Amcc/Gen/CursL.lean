import Amcc.Gen.CursA

/-!
# The list cursors (card `cursors`)

`Llist`'s `curs` and `delcurs` (`Curs.llistFuns`), on `Llist.Rep`. The
cursor at `cp` stands for the rest of the walk:

* `LCur m cp v rest`: `rest` is a suffix of the list `v` and the cursor's
  `row` is its head (`NULL` when empty). `Next` follows the row's link.
* `DCur m cp v rest` (`delcurs`): empty with `row = NULL`, or `x :: r` with
  `r` a suffix of `v`, `x ∉ r`, `row = x` and `next = r`'s head, read when
  the cursor came to `x`. `x` need not be in `v`: the body may take the
  current row out (`dcur_erase`), and `Next` goes on from `next`.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.Curs

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.Llist (encP Rep)
open Amcc.Containers (nextAfter nextAfter_mid)

variable {c : FieldCtx} {k : String}

/-- **The list cursor at `cp` has the rest `rest` of the list `v` to walk.** -/
def LCur (m : Mem) (cp : Path) (v rest : List Path) : Prop :=
  rest <:+ v ∧ rdP m cp "row" = some (encP rest.head?)

/-- **The `delcurs` at `cp` has the rest `rest` to walk**, `v` the list now. -/
def DCur (m : Mem) (cp : Path) (v rest : List Path) : Prop :=
  (rdP m cp "next").isSome ∧
    ((rest = [] ∧ rdP m cp "row" = some .null) ∨
     ∃ x r, rest = x :: r ∧ r <:+ v ∧ x ∉ r ∧ rdP m cp "row" = some (.ptr x) ∧
       rdP m cp "next" = some (encP r.head?))

theorem LCur.frame {m m' : Mem} {cp : Path} {v rest : List Path} (h : LCur m cp v rest)
    (hr : rdP m' cp "row" = rdP m cp "row") : LCur m' cp v rest := ⟨h.1, hr.trans h.2⟩

theorem DCur.frame {m m' : Mem} {cp : Path} {v rest : List Path} (h : DCur m cp v rest)
    (hr : rdP m' cp "row" = rdP m cp "row") (hn : rdP m' cp "next" = rdP m cp "next") : DCur m' cp v rest := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by rw [hn]; exact h1, ?_⟩
  rcases h2 with ⟨e, h⟩ | ⟨x, r, e, h3, h4, h5, h6⟩
  · exact Or.inl ⟨e, hr.trans h⟩
  · exact Or.inr ⟨x, r, e, h3, h4, hr.trans h5, hn.trans h6⟩

theorem suffix_erase {r v : List Path} {x : Path} (h : r <:+ v) (hx : x ∉ r) : r <:+ v.erase x := by
  obtain ⟨pre, rfl⟩ := h
  by_cases hp : x ∈ pre
  · rw [List.erase_append_left _ hp]; exact List.suffix_append _ _
  · rw [List.erase_append_right _ hp, List.erase_of_not_mem hx]; exact List.suffix_append _ _

/-- **`delcurs`: the body may take the current row out.** The cursor on `v`
stands for the same rest on `v.erase x`. -/
theorem dcur_erase {m : Mem} {cp : Path} {v r : List Path} {x : Path} (h : DCur m cp v (x :: r)) :
    DCur m cp (v.erase x) (x :: r) := by
  obtain ⟨h1, h2 | ⟨y, r', e, h3, h4, h5, h6⟩⟩ := h
  · cases h2.1
  · obtain ⟨rfl, rfl⟩ := List.cons.inj e
    exact ⟨h1, Or.inr ⟨_, _, rfl, suffix_erase h3 h4, h4, h5, h6⟩⟩

/-- On a list without repeats, the row after a row of a suffix `x :: r` is `r`'s head. -/
theorem next_of_suffix {v r : List Path} {x : Path} (hs : (x :: r) <:+ v) (hnd : v.Nodup) :
    nextAfter v x = r.head? := by
  obtain ⟨pre, rfl⟩ := hs; exact nextAfter_mid hnd

theorem rep_nodup {m : Mem} {o : Path} {v : List Path} (hr : Rep c m o v) : v.Nodup := by
  obtain ⟨s, hc, -⟩ := hr; exact hc.nodup

theorem ev_ne_encP {m : Mem} {loc : Env} {cp : Path} {x : Option Path} (hcu : loc.get? "curs" = some (.ptr cp))
    (h : rdP m cp "row" = some (encP x)) (e : Ident) :
    evalExpr (m.toStore loc) (ne (rc "row") (nul e)) = .ok (.bool x.isSome) := by
  refine (ev_bin (by decide) (by decide) (ev_pq hcu h) rfl).trans ?_
  cases x <;> rfl

theorem ev_notNull_encP {m : Mem} {loc : Env} {x : Ident} {q : Option Path} (h : loc.get? x = some (encP q)) (e : Ident) :
    evalExpr (m.toStore loc) (notNull x e) = .ok (.bool q.isSome) := by
  refine (ev_bin (by decide) (by decide) (ev_var h) rfl).trans ?_
  cases q <;> rfl

/-- `Reset`'s frame, a body naming `parent` only through the owner's
arguments (none under the root): the cursor, the owner, the locals `NULL`. -/
def frameR (c : FieldCtx) (o cp : Path) (ls : List LocalDef) : Env := match c.glob with
  | some _ => ("curs", .ptr cp) :: nl ls
  | none => ("curs", .ptr cp) :: ("parent", .ptr o) :: nl ls

theorem frame_resetN {m : Mem} {cp o : Path} {ls : List LocalDef} {body : List Stmt}
    (hm : c.glob.isSome → stmtMentions "parent" (blk body) = false) (hls : ∀ ld ∈ ls, ∃ t, ld.init = .null t) :
    buildFrame m (resetDef c k ls body) (.ptr cp :: argsV c o) = .ok (frameR c o cp ls) := by
  unfold frameR
  cases hc : c.glob with
  | none =>
    simp only [resetDef, buildFrame, FieldCtx.params, FieldCtx.parentL, argsV, hc]
    simp only [bindParams, bind, Except.bind, ite_self, List.nil_append]
    refine (foldlM_nulls (fun acc ld ⟨t, ht⟩ => by simp [ht]) ls _ hls).trans ?_
    simp
  | some g =>
    have h0 := hm (by rw [hc]; rfl)
    simp only [resetDef, buildFrame, FieldCtx.params, FieldCtx.parentL, argsV, hc, h0, Bool.false_eq_true,
      if_false, List.nil_append]
    simp only [bindParams, bind, Except.bind]
    refine (foldlM_nulls (fun acc ld ⟨t, ht⟩ => by simp [ht]) ls _ hls).trans ?_
    simp

theorem frameR_curs (o cp : Path) (ls : List LocalDef) : (frameR c o cp ls).get? "curs" = some (.ptr cp) := by
  unfold frameR; cases c.glob <;> rfl

theorem frameR_parent {o cp : Path} (ls : List LocalDef) (h : c.glob = none) :
    (frameR c o cp ls).get? "parent" = some (.ptr o) := by
  unfold frameR; rw [h]; rfl

theorem frameR_r (o cp : Path) (e : Ident) (ls : List LocalDef) :
    (frameR c o cp (ptrL "_r" e :: ls)).get? "_r" = some .null := by
  unfold frameR; cases c.glob <;> rfl

theorem frameR_n (o cp : Path) (e e' : Ident) :
    (frameR c o cp [ptrL "_r" e, ptrL "_n" e']).get? "_n" = some .null := by
  unfold frameR; cases c.glob <;> rfl

theorem frameC_curs (cp : Path) (ls : List LocalDef) : Env.get? ([("curs", Value.ptr cp)] ++ nlv ls) "curs" = some (Value.ptr cp) := rfl

/-! ## `curs` -/

/-- **`Reset(curs, o)`**: the rest is the whole list; only `row` is written. -/
theorem lReset_spec {p : Program} (hlk : lookupFun p (fnN c k "Reset") = .ok (lResetDef c k false))
    (hlkF : lookupFun p (c.fn "First") = .ok (Llist.firstDef c))
    {m : Mem} {cp o : Path} {v : List Path} (hown : OwnerAt c o) (hr : Rep c m o v)
    (hok : (rdP m cp "row").isSome) (d : Nat) :
    ∃ m', callAt p (d + 1) m (fnN c k "Reset") (.ptr cp :: argsV c o) = .ok (m', none) ∧ LCur m' cp v v ∧
      CW cp ["row"] m m' := by
  have hfr : buildFrame m (lResetDef c k false) (.ptr cp :: argsV c o) = .ok (frameR c o cp [ptrL "_r" c.elem]) :=
    frame_resetN (fun h => by
      obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp h
      simp only [FieldCtx.args, hg]; rfl) (by simp [ptrL, nul])
  obtain ⟨w0, hw0⟩ := Option.isSome_iff_exists.mp hok
  let loc := frameR c o cp [ptrL "_r" c.elem]
  have hr1 : (loc.set "_r" (encP v.head?)).get? "_r" = some (encP v.head?) := by
    rw [Env.get?_set_self, frameR_r]; rfl
  have hcu : (loc.set "_r" (encP v.head?)).get? "curs" = some (.ptr cp) := by
    rw [Env.get?_set_ne _ (by decide), frameR_curs]
  obtain ⟨m', hc, rfl⟩ := callAt_none (P := fun m' => m' = wrP m cp "row" (encP v.head?)) hlk hfr rfl
    (ex_call_to (by rw [frameR_r]; rfl) (Llist.args_own (fun h => frameR_parent _ h)) (Llist.rep_first hlkF hown hr d)
      (ex_cons (x_set_pq hcu hw0 (ev_var hr1)) (ex_nil ⟨rfl, rfl⟩)))
  exact ⟨_, hc, ⟨List.suffix_refl _, rdP_wrP_self hok _⟩, CW.wrP (by simp) m _⟩

/-- **`ValidQ(curs)`**: whether the rest is non-empty; nothing is written. -/
theorem lValidQ_spec {p : Program} (hlk : lookupFun p (fnN c k "ValidQ") = .ok (lValidQDef c k))
    {m : Mem} {cp : Path} {v rest : List Path} (hc : LCur m cp v rest) (d : Nat) :
    callAt p d m (fnN c k "ValidQ") [.ptr cp] = .ok (m, some (.bool !rest.isEmpty)) := by
  have hfr := frame_fnC0 (c := c) (k := k) (m := m) (cp := cp) (op := "ValidQ") (r := some (.scalar .bool))
    (ls := []) (body := [ret (ne (rc "row") c.enul)]) rfl (by simp)
  refine callAt_val hlk hfr rfl (ex_ret (x_ret_some ((ev_ne_encP (frameC_curs cp []) hc.2 _).trans ?_)) ⟨rfl, rfl⟩)
  cases rest <;> rfl

/-- **`Access(curs)`**, the rest non-empty: its head; nothing is written. -/
theorem lAccess_spec {p : Program} (hlk : lookupFun p (fnN c k "Access") = .ok (lAccessDef c k))
    {m : Mem} {cp : Path} {v r : List Path} {x : Path} (hrow : rdP m cp "row" = some (.ptr x)) (d : Nat) :
    callAt p d m (fnN c k "Access") [.ptr cp] = .ok (m, some (.ptr x)) := by
  have hfr := frame_fnC0 (c := c) (k := k) (m := m) (cp := cp) (op := "Access") (r := some c.eT)
    (ls := []) (body := [ret (rc "row")]) rfl (by simp)
  exact callAt_val hlk hfr rfl (ex_ret (x_ret_some (ev_pq (frameC_curs cp []) hrow)) ⟨rfl, rfl⟩)

/-- **`Next(curs)`**, the rest `x :: r`: the rest is `r`; only `row` is written. -/
theorem lNext_spec {p : Program} (hlk : lookupFun p (fnN c k "Next") = .ok (lNextDef c k false))
    (hlkN : lookupFun p (c.fn "Next") = .ok (Llist.nextDef c))
    {m : Mem} {cp o : Path} {v r : List Path} {x : Path} (hr : Rep c m o v) (hc : LCur m cp v (x :: r)) (d : Nat) :
    ∃ m', callAt p (d + 1) m (fnN c k "Next") [.ptr cp] = .ok (m', none) ∧ LCur m' cp v r ∧ CW cp ["row"] m m' := by
  obtain ⟨hs, hrow⟩ := hc
  have hx : x ∈ v := hs.subset (List.mem_cons_self ..)
  have hnx := next_of_suffix hs (rep_nodup hr)
  have hfr := frame_fnC0 (c := c) (k := k) (m := m) (cp := cp) (op := "Next") (r := none)
    (ls := [ptrL "_r" c.elem, ptrL "_n" c.elem])
    (body := [set (lv "_r") (rc "row"), callTo "_n" (c.fn "Next") [rv "_r"], set (cf "row") (rv "_n")]) rfl
    (by simp [ptrL, nul, ConstInit])
  let loc : Env := [("curs", Value.ptr cp)] ++ nlv [ptrL "_r" c.elem, ptrL "_n" c.elem]
  let l1 := loc.set "_r" (.ptr x)
  let l2 := l1.set "_n" (encP r.head?)
  have h1r : l1.get? "_r" = some (.ptr x) := rfl
  have h2n : l2.get? "_n" = some (encP r.head?) := by simp [l2, l1, loc, Env.set, Env.get?, nlv, ptrL]
  have h2c : l2.get? "curs" = some (.ptr cp) := by simp [l2, l1, loc, Env.set, Env.get?, nlv, ptrL]
  obtain ⟨m', hc', rfl⟩ := callAt_none (P := fun m' => m' = wrP m cp "row" (encP r.head?)) hlk hfr rfl
    (ex_cons (x_set_var rfl (ev_pq rfl hrow))
      (ex_call_to (by rfl) (args1 (ev_var h1r)) ((Llist.rep_next hlkN hr hx d).trans (by rw [hnx]))
        (ex_cons (x_set_pq h2c hrow (ev_var h2n)) (ex_nil ⟨rfl, rfl⟩))))
  exact ⟨_, hc', ⟨(List.suffix_cons x r).trans hs, rdP_wrP_self (by rw [hrow]; rfl) _⟩, CW.wrP (by simp) m _⟩

/-! ## `delcurs` -/

theorem DCur.row {m : Mem} {cp : Path} {v rest : List Path} (h : DCur m cp v rest) :
    rdP m cp "row" = some (encP rest.head?) := by
  rcases h.2 with ⟨rfl, h'⟩ | ⟨x, r, rfl, -, -, h', -⟩ <;> exact h'

/-- **`delcurs` `Reset(curs, o)`**: the rest is the whole list; only `row`
and `next` are written. -/
theorem dReset_spec {p : Program} (hlk : lookupFun p (fnN c k "Reset") = .ok (lResetDef c k true))
    (hlkF : lookupFun p (c.fn "First") = .ok (Llist.firstDef c))
    (hlkN : lookupFun p (c.fn "Next") = .ok (Llist.nextDef c))
    {m : Mem} {cp o : Path} {v : List Path} (hown : OwnerAt c o) (hr : Rep c m o v)
    (hok : (rdP m cp "row").isSome) (hokn : (rdP m cp "next").isSome) (d : Nat) :
    ∃ m', callAt p (d + 1) m (fnN c k "Reset") (.ptr cp :: argsV c o) = .ok (m', none) ∧ DCur m' cp v v ∧
      CW cp ["row", "next"] m m' := by
  have hfr : buildFrame m (lResetDef c k true) (.ptr cp :: argsV c o) =
      .ok (frameR c o cp [ptrL "_r" c.elem, ptrL "_n" c.elem]) :=
    frame_resetN (fun h => by
      obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp h
      simp only [FieldCtx.args, hg]; rfl) (by simp [ptrL, nul])
  obtain ⟨w0, hw0⟩ := Option.isSome_iff_exists.mp hok
  obtain ⟨n0, hn0⟩ := Option.isSome_iff_exists.mp hokn
  have hnd := rep_nodup hr
  let loc := frameR c o cp [ptrL "_r" c.elem, ptrL "_n" c.elem]
  let l1 := loc.set "_r" (encP v.head?)
  have hr1 : l1.get? "_r" = some (encP v.head?) := by simp only [l1]; rw [Env.get?_set_self, frameR_r]; rfl
  have hcu : l1.get? "curs" = some (.ptr cp) := by simp only [l1]; rw [Env.get?_set_ne _ (by decide), frameR_curs]
  have hn1 : (l1.get? "_n").isSome := by simp only [l1]; rw [Env.get?_set_ne _ (by decide), frameR_n]; rfl
  refine callAt_none (P := fun m' => DCur m' cp v v ∧ CW cp ["row", "next"] m m') hlk hfr rfl
    (ex_call_to (by rw [frameR_r]; rfl) (Llist.args_own (fun h => frameR_parent _ h)) (Llist.rep_first hlkF hown hr d) ?_)
  refine ex_whenB (ev_notNull_encP hr1 _) (fun ht => ?_) (fun hf => ?_)
  · cases v with
    | nil => cases ht
    | cons x r =>
      have hx : x ∉ r := (List.nodup_cons.mp hnd).1
      have hnx : nextAfter (x :: r) x = r.head? := by simp [nextAfter]
      let l2 := l1.set "_n" (encP r.head?)
      have h2n : l2.get? "_n" = some (encP r.head?) := by
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hn1; simp only [l2]; rw [Env.get?_set_self, hw]; rfl
      have h2c : l2.get? "curs" = some (.ptr cp) := by simp only [l2]; rw [Env.get?_set_ne _ (by decide)]; exact hcu
      have h2r : l2.get? "_r" = some (.ptr x) := by simp only [l2]; rw [Env.get?_set_ne _ (by decide)]; exact hr1
      let m1 := wrP m cp "next" (encP r.head?)
      have hw1 : rdP m1 cp "row" = some w0 := by rw [rdP_wrP_fld m cp (by decide)]; exact hw0
      refine ex_call_to hn1 (args1 (ev_var hr1)) ((Llist.rep_next hlkN hr (List.mem_cons_self ..) d).trans
        (by rw [hnx])) (ex_cons (x_set_pq h2c hn0 (ev_var h2n)) (ex_cons (x_set_pq h2c hw1 (ev_var h2r))
          (ex_nil ⟨rfl, ?_, ?_⟩)))
      · refine ⟨by rw [Mem.toStore_toMem, rdP_wrP_fld _ cp (by decide), rdP_wrP_self (by rw [hn0]; rfl)]; rfl,
          Or.inr ⟨x, r, rfl, List.suffix_cons x r, hx, ?_, ?_⟩⟩
        · exact rdP_wrP_self (by rw [hw1]; rfl) _
        · rw [Mem.toStore_toMem, rdP_wrP_fld _ cp (by decide)]; exact rdP_wrP_self (by rw [hn0]; rfl) _
      · exact (CW.wrP (by simp) m _).trans (CW.wrP (by simp) m1 _)
  · cases v with
    | cons x r => cases hf
    | nil =>
      refine ex_cons (x_set_pq hcu hw0 (ev_var hr1)) (ex_nil ⟨rfl, ?_, CW.wrP (by simp) m _⟩)
      exact ⟨by rw [Mem.toStore_toMem, rdP_wrP_fld _ cp (by decide), hn0]; rfl,
        Or.inl ⟨rfl, rdP_wrP_self (by rw [hw0]; rfl) _⟩⟩

/-- **`delcurs` `ValidQ(curs)`**: whether the rest is non-empty. -/
theorem dValidQ_spec {p : Program} (hlk : lookupFun p (fnN c k "ValidQ") = .ok (lValidQDef c k))
    {m : Mem} {cp : Path} {v rest : List Path} (hc : DCur m cp v rest) (d : Nat) :
    callAt p d m (fnN c k "ValidQ") [.ptr cp] = .ok (m, some (.bool !rest.isEmpty)) := by
    have hfr := frame_fnC0 (c := c) (k := k) (m := m) (cp := cp) (op := "ValidQ") (r := some (.scalar .bool))
      (ls := []) (body := [ret (ne (rc "row") c.enul)]) rfl (by simp)
    refine callAt_val hlk hfr rfl (ex_ret (x_ret_some ((ev_ne_encP (frameC_curs cp []) hc.row _).trans ?_)) ⟨rfl, rfl⟩)
    cases rest <;> rfl

/-- **`delcurs` `Access(curs)`**, the rest `x :: r`: `x`. -/
theorem dAccess_spec {p : Program} (hlk : lookupFun p (fnN c k "Access") = .ok (lAccessDef c k))
    {m : Mem} {cp : Path} {v r : List Path} {x : Path} (hc : DCur m cp v (x :: r)) (d : Nat) :
    callAt p d m (fnN c k "Access") [.ptr cp] = .ok (m, some (.ptr x)) :=
  lAccess_spec (v := v) (r := r) hlk hc.row d

/-- **`delcurs` `Next(curs)`**, the rest `x :: r` (`x` in the list or taken
out of it, `dcur_erase`): the rest is `r`; only `row` and `next` are written. -/
theorem dNext_spec {p : Program} (hlk : lookupFun p (fnN c k "Next") = .ok (lNextDef c k true))
    (hlkN : lookupFun p (c.fn "Next") = .ok (Llist.nextDef c))
    {m : Mem} {cp o : Path} {v r : List Path} {x : Path} (hr : Rep c m o v) (hc : DCur m cp v (x :: r)) (d : Nat) :
    ∃ m', callAt p (d + 1) m (fnN c k "Next") [.ptr cp] = .ok (m', none) ∧ DCur m' cp v r ∧
      CW cp ["row", "next"] m m' := by
  obtain ⟨hokn, h2 | ⟨y, r', e, hs, hy, hrow, hnext⟩⟩ := hc
  · cases h2.1
  obtain ⟨rfl, rfl⟩ := List.cons.inj e
  obtain ⟨n0, hn0⟩ := Option.isSome_iff_exists.mp hokn
  have hnd := rep_nodup hr
  have hfr := frame_fnC0 (c := c) (k := k) (m := m) (cp := cp) (op := "Next") (r := none)
    (ls := [ptrL "_r" c.elem, ptrL "_n" c.elem])
    (body := [set (lv "_r") (rc "next")] ++ lPrefetch c ++ [set (cf "row") (rv "_r")]) rfl
    (by simp [ptrL, nul, ConstInit])
  let loc : Env := [("curs", Value.ptr cp)] ++ nlv [ptrL "_r" c.elem, ptrL "_n" c.elem]
  let l1 := loc.set "_r" (encP r.head?)
  have h1r : l1.get? "_r" = some (encP r.head?) := rfl
  have h1c : l1.get? "curs" = some (.ptr cp) := rfl
  refine callAt_none (P := fun m' => DCur m' cp v r ∧ CW cp ["row", "next"] m m') hlk hfr rfl
    (ex_cons (x_set_var rfl (ev_pq rfl hnext)) ?_)
  obtain ⟨w0, hw0⟩ : ∃ w, rdP m cp "row" = some w := ⟨_, hrow⟩
  refine ex_whenB (ev_notNull_encP h1r _) (fun ht => ?_) (fun hf => ?_)
  · cases r with
    | nil => cases ht
    | cons z r'' =>
      have hzs : (z :: r'') <:+ v := hs
      have hz : z ∉ r'' := (List.nodup_cons.mp (hnd.sublist hzs.sublist)).1
      have hnx := next_of_suffix hzs hnd
      let l2 := l1.set "_n" (encP r''.head?)
      have h2n : l2.get? "_n" = some (encP r''.head?) := rfl
      have h2c : l2.get? "curs" = some (.ptr cp) := rfl
      have h2r : l2.get? "_r" = some (.ptr z) := rfl
      let m1 := wrP m cp "next" (encP r''.head?)
      have hw1 : rdP m1 cp "row" = some w0 := by rw [rdP_wrP_fld m cp (by decide)]; exact hw0
      refine ex_call_to rfl (args1 (ev_var h1r)) ((Llist.rep_next hlkN hr (hzs.subset (List.mem_cons_self ..)) d).trans
        (by rw [hnx])) (ex_cons (x_set_pq h2c hn0 (ev_var h2n)) (ex_cons (x_set_pq h2c hw1 (ev_var h2r))
          (ex_nil ⟨rfl, ?_, ?_⟩)))
      · refine ⟨by rw [Mem.toStore_toMem, rdP_wrP_fld _ cp (by decide), rdP_wrP_self (by rw [hn0]; rfl)]; rfl,
          Or.inr ⟨z, r'', rfl, (List.suffix_cons z r'').trans hzs, hz, ?_, ?_⟩⟩
        · exact rdP_wrP_self (by rw [hw1]; rfl) _
        · rw [Mem.toStore_toMem, rdP_wrP_fld _ cp (by decide)]; exact rdP_wrP_self (by rw [hn0]; rfl) _
      · exact (CW.wrP (by simp) m _).trans (CW.wrP (by simp) m1 _)
  · cases r with
    | cons z r'' => cases hf
    | nil =>
      refine ex_cons (x_set_pq h1c hw0 (ev_var h1r)) (ex_nil ⟨rfl, ?_, CW.wrP (by simp) m _⟩)
      exact ⟨by rw [Mem.toStore_toMem, rdP_wrP_fld _ cp (by decide), hn0]; rfl,
        Or.inl ⟨rfl, rdP_wrP_self (by rw [hw0]; rfl) _⟩⟩

/-- **The list is kept by the cursor's writes**, when the cursor's fields
are apart from what the list reads. -/
theorem lkeeps {m m' : Mem} {o cp : Path} {v : List Path} {fs : List Ident} (hr : Rep c m o v)
    (hw : CW cp fs m m') (hsep : ∀ r, Llist.fp c o (· ∈ v) r → ∀ f ∈ fs, (fldPath cp f).overlaps r = false) :
    Rep c m' o v :=
  Llist.rep_reads o v m m' (fun r h => hw r (hsep r h)) hr

end Amcc.Gen.Curs
