import Amcc.View.Tactic

/-!
# An index's count, and a walk over an index from `First` to `NULL`

A C programmer walks an index with a cursor loop:

    for (it = Customer_zd_cart_First(cust); it != NULL; it = Customer_zd_cart_Next(it)) { ... }

The C subset's loops are bounded, so a front end reads it with the index's count
as the bound:

    it = Customer_zd_cart_First(cust);
    _n = cust->zd_cart_n;
    for (_i = 0; _i < _n && it != NULL; ++_i) { ...; it = Customer_zd_cart_Next(it); }

Two facts make such a loop provable on the database:

* the count field of an index's owner holds the length of the owner's list
  (`abs_cnt`, from each index kind's `VIx.cntRead`), so `_n` is that length
  (`veval_cnt` through a pointer to the owner, `veval_cnt_root` for an index the
  root owns);
* a read-only walk over a list, by an invariant on the locals after the rows
  walked so far (`vexr_walk`): `vexr_cursor_while` without its fixed body shape.
  It asks that the list has no row twice: `llist_ix_nodup` for a list,
  `rbtree_ix_nodup` (here) for a tree.

Everything here is stated for every schema; nothing changes what is proved
elsewhere.
-/

namespace Amcc.View

open CSubset Amcc.Logic Amcc.Gen Amcc.Exec Amcc.Containers
open Amcc.Gen.Tpool (rowP encR)

variable {p : Program} {V : VSch p} {q : Program} {s : State V.np V.ni} {loc : Env}
  {Q : Env → Outcome → Prop} {as : List Stmt}

/-! ## The count -/

/-- **An index's count field holds the length of its list**, at each owner, in every
memory that holds the database. -/
theorem abs_cnt {m : Mem} (hA : V.Abs m s) {k : Fin V.ni} {o : Obj} (ho : V.Owner s k o)
    {f : Ident} (hf : (V.ix k).cntF = some f) :
    rdP m o.path f = some (.u32 (UInt32.ofNat (s.ix k o).length)) := by
  obtain ⟨F, hAF⟩ := hA
  have h := (V.ix k).cntRead (V.key s k) m o.path ((s.ix k o).map rowP) f hf (hAF.rep k o ho)
  simpa using h

/-- **Reading the count through a pointer to its owner**, `cust->zd_cart_n`: the length
of the owner's list. -/
theorem veval_cnt {x f : Ident} {k : Fin V.ni} {o : Obj} (hx : loc.get? x = some (.ptr o.path))
    (ho : V.Owner s k o) (hf : (V.ix k).cntF = some f) :
    V.VEval s loc (.rd (.fld (.deref x) f)) (.u32 (UInt32.ofNat (s.ix k o).length)) :=
  fun _ hA => ev_pq hx (abs_cnt hA ho hf)

/-- **Reading the count of an index the root owns**, `g_Storefront.rb_prod_n`. -/
theorem veval_cnt_root {k : Fin V.ni} (ho : V.Owner s k (.glob V.g)) {f : Ident}
    (hf : (V.ix k).cntF = some f) :
    V.VEval s loc (.rd (.fld (.glob V.g) f)) (.u32 (UInt32.ofNat (s.ix k (.glob V.g)).length)) :=
  fun m hA => ev_glob (by rw [← rdP_glob]; exact abs_cnt hA ho hf)

/-! ## A tree's list has no row twice -/

/-- **A tree index's list has no row twice**, from the tree model's shape invariant
(`IsTree.nodup`), as `llist_ix_nodup` is for a list. -/
theorem rbtree_ix_nodup {k : Fin V.ni} {o : Obj} (ho : V.Owner s k o) {t : Amcc.Gen.RbtreeC.Tr}
    (hR : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → t.Rep m o v)
    {m : Mem} (hA : V.Abs m s) : (s.ix k o).Nodup := by
  obtain ⟨_, hAF⟩ := hA
  obtain ⟨⟨⟨tr, htr, e⟩, -, -⟩, -, -, -⟩ := hR _ _ _ _ (hAF.rep k o ho)
  simp only [if_true] at e
  exact nodup_of_map_rowP (e ▸ htr.nodup)

/-! ## `||` and `&&`

Their right operand is evaluated only when needed, so `veval_bin` does not cover
them; these four do, and `veval_tac` tries them (below). -/

theorem veval_lor_true {a b : Expr} (ha : V.VEval s loc a (.bool true)) :
    V.VEval s loc (.bin .lor a b) (.bool true) :=
  fun m hA => by simp only [evalExpr, ha m hA, bind, Except.bind]

theorem veval_lor_false {a b : Expr} {y : Bool} (ha : V.VEval s loc a (.bool false))
    (hb : V.VEval s loc b (.bool y)) : V.VEval s loc (.bin .lor a b) (.bool y) :=
  fun m hA => by simp only [evalExpr, ha m hA, hb m hA, bind, Except.bind]

theorem veval_land_false {a b : Expr} (ha : V.VEval s loc a (.bool false)) :
    V.VEval s loc (.bin .land a b) (.bool false) :=
  fun m hA => by simp only [evalExpr, ha m hA, bind, Except.bind]

theorem veval_land_true {a b : Expr} {y : Bool} (ha : V.VEval s loc a (.bool true))
    (hb : V.VEval s loc b (.bool y)) : V.VEval s loc (.bin .land a b) (.bool y) :=
  fun m hA => by simp only [evalExpr, ha m hA, hb m hA, bind, Except.bind]

/-- `veval_tac` with `||` and `&&`: the left operand's value decides which rule applies. -/
macro_rules
  | `(tactic| veval_tac) =>
    `(tactic| first
      | (apply veval_lor_true; veval_tac)
      | (apply veval_lor_false <;> veval_tac)
      | (apply veval_land_false; veval_tac)
      | (apply veval_land_true <;> veval_tac))

/-- `veval_tac_scoped` with `||` and `&&`. -/
macro_rules
  | `(tactic| veval_tac_scoped) =>
    `(tactic| first
      | (apply veval_lor_true; veval_tac_scoped)
      | (apply veval_lor_false <;> veval_tac_scoped)
      | (apply veval_land_false; veval_tac_scoped)
      | (apply veval_land_true <;> veval_tac_scoped))

/-! ## The walk -/

/-- **A walk over a list, read-only.** The loop

    for (iVar = 0; iVar < bd && itVar != NULL; ++iVar) { body; itVar = nextFn(itVar); }

over the rows `cs` (no row twice; `nextFn` steps from each to the next), from locals
`loc` where `bd` reads a bound that covers the list, by an invariant `A i loc` on the
locals after the first `i` rows: `itVar` there is the row after them, the loop counter
is not part of it, and the body, run on row `i` with `itVar` left at that row, ends
where `A (i + 1)` holds once `itVar` steps. After the walk, `A cs.length`. -/
theorem vexr_walk (hE : ExtOf p q) {d B : Nat} {cs : List Nat} (hnd : cs.Nodup) (hlen : cs.length ≤ B)
    (itVar iVar nextFn : Ident) (elemTy : Ty) (bd : Index) (body : List Stmt) (A : Nat → Env → Prop)
    (hbd : ∀ m, V.Abs m s → evalIndex (m.toStore loc) bd = .ok B)
    (h0 : A 0 loc)
    (hit : ∀ i loc', A i loc' → loc'.get? itVar = some (encR (cs.drop i).head?))
    (hiv : ∀ i loc' v, A i loc' → A i (loc'.set iVar v))
    (hnext : ∀ ci ∈ cs, ∀ m, V.Abs m s →
      callAt p d m nextFn [.ptr (rowP ci)] = .ok (m, some (encR (nextAfter cs ci))))
    (hbody : ∀ i (hi : i < cs.length) loc', A i loc' →
      V.VExR q (cl q (d + 1)) body s loc' (fun loc'' o => o = .normal ∧
        loc''.get? itVar = some (.ptr (rowP cs[i])) ∧
        A (i + 1) (loc''.set itVar (encR (cs.drop (i + 1)).head?))))
    (hk : ∀ loc', A cs.length loc' → V.VExR q (cl q (d + 1)) as s loc' Q) :
    V.VExR q (cl q (d + 1))
      (.forW iVar bd (.bin .ne (.rd (.var itVar)) (.null elemTy))
          (Stmt.block (body ++ [.call (some itVar) nextFn [.rd (.var itVar)]])) :: as) s loc Q := by
  refine vexr_forW (n := B) hbd (fun i loc' => i ≤ cs.length ∧ A i loc') (fun loc' => A cs.length loc')
    ⟨Nat.zero_le _, h0⟩ (fun i loc' _ ⟨hi_le, hAi⟩ => ?_) (fun loc' ⟨hi_le, hAi⟩ => ?_) hk
  · have hA' := hiv i loc' (.u32 (UInt32.ofNat i)) hAi
    have hget := hit i _ hA'
    rcases Nat.lt_or_eq_of_le hi_le with hi | rfl
    · -- a row left: the guard holds, the body runs, the cursor steps
      have hd : (cs.drop i).head? = some cs[i] := drop_head?_of_lt hi
      rw [hd, encR] at hget
      refine Or.inr ⟨veval_bin (by decide) (by decide) (veval_var hget) (veval_of (fun _ => rfl)) rfl, ?_⟩
      refine vexr_append (hbody i hi _ hA') ?_
      rintro loc1 ⟨hit1, hA1⟩
      refine vexr_call_read hE (by rw [hit1]; rfl) (vargs_cons (veval_var hit1) vargs_nil)
        (hnext cs[i] (List.getElem_mem hi)) ?_
      rw [nextAfter_getElem_of_nodup hnd hi]
      exact vexr_nil ⟨rfl, hi, hA1⟩
    · -- no row left: the cursor is NULL and the guard fails
      rw [List.drop_length, List.head?_nil, encR] at hget
      exact Or.inl ⟨veval_bin (by decide) (by decide) (veval_var hget) (veval_of (fun _ => rfl)) rfl, hA'⟩
  · have hBeq : B = cs.length := Nat.le_antisymm hi_le hlen
    subst hBeq
    exact hiv _ loc' _ hAi

end Amcc.View
