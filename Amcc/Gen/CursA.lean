import Amcc.Gen.Curs
import Amcc.Gen.Calls
import Amcc.Gen.LlistProof
import Amcc.Logic.Ex

/-!
# Cursors over an array (card `cursors`)

The four functions of an array's cursor (`Curs.arrFuns`), proved once for
every array whose `N` and `qFind` meet their specifications: `N` returns
the length of a list `v`, and `qFind(i)` for `i < |v|` returns some value
`at i` (the address of element `i`: a row pointer for `Ptrary`, an element
address for `Lary`, `Tary`, `Inlary`). The cursor at `cp` stands for the
rest of the walk, `ACur m cp o v rest`: it holds the owner `o` and an index
`i ≤ |v|`, and `rest = v.drop i`.

`Reset` makes the rest all of `v`; `ValidQ` says whether it is non-empty;
`Access` gives the head's address; `Next` drops the head. `Reset` and `Next`
write only the cursor's fields (`CW`).
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.Curs

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen

/-! ## What a cursor function writes -/

/-- **Only the cursor's fields `fs` changed** from `m` to `m'`: every path
that overlaps none of them reads the same. -/
def CW (cp : Path) (fs : List Ident) (m m' : Mem) : Prop :=
  ∀ r, (∀ f ∈ fs, (fldPath cp f).overlaps r = false) → readMem m' r = readMem m r

theorem CW.refl (cp : Path) (fs : List Ident) (m : Mem) : CW cp fs m m := fun _ _ => rfl

theorem CW.trans {cp : Path} {fs : List Ident} {m₁ m₂ m₃ : Mem} (h₁ : CW cp fs m₁ m₂) (h₂ : CW cp fs m₂ m₃) :
    CW cp fs m₁ m₃ := fun r hr => (h₂ r hr).trans (h₁ r hr)

theorem CW.wrP {cp : Path} {fs : List Ident} {f : Ident} (hf : f ∈ fs) (m : Mem) (w : Value) :
    CW cp fs m (Amcc.Logic.wrP m cp f w) := fun r hr => readMem_wrP_of (hr f hf)

theorem CW.mono {cp : Path} {fs gs : List Ident} (h : ∀ f ∈ fs, f ∈ gs) {m m' : Mem} (hw : CW cp fs m m') :
    CW cp gs m m' := fun r hr => hw r (fun f hf => hr f (h f hf))

/-! ## The array cursor -/

/-- The cursor at `cp` holds the owner `o` and the index `i`. -/
def AIdx (m : Mem) (cp o : Path) (i : Nat) : Prop :=
  rdP m cp "parent" = some (.ptr o) ∧ rdP m cp "index" = some (.u32 (UInt32.ofNat i))

/-- **The array cursor at `cp`, on the owner `o` whose array is `v`, has the
rest `rest` to walk**: `rest = v.drop i` for its index `i ≤ |v|`. -/
def ACur {β : Type} (m : Mem) (cp o : Path) (v : List β) (rest : List β) : Prop :=
  ∃ i, AIdx m cp o i ∧ i ≤ v.length ∧ rest = v.drop i

/-- A cursor whose two fields can be written (a zero cursor, any cursor). -/
def AOk (m : Mem) (cp : Path) : Prop := (rdP m cp "parent").isSome ∧ (rdP m cp "index").isSome

theorem ACur.ok {β : Type} {m : Mem} {cp o : Path} {v rest : List β} (h : ACur m cp o v rest) : AOk m cp := by
  obtain ⟨i, ⟨h1, h2⟩, -⟩ := h; exact ⟨by rw [h1]; rfl, by rw [h2]; rfl⟩

/-- The cursor is kept by anything that keeps its two fields. -/
theorem ACur.frame {β : Type} {m m' : Mem} {cp o : Path} {v rest : List β} (h : ACur m cp o v rest)
    (hp : rdP m' cp "parent" = rdP m cp "parent") (hi : rdP m' cp "index" = rdP m cp "index") :
    ACur m' cp o v rest := by
  obtain ⟨i, ⟨h1, h2⟩, h3⟩ := h; exact ⟨i, ⟨hp.trans h1, hi.trans h2⟩, h3⟩

variable {c : FieldCtx} {k : String}

theorem ne_parent_index : ("parent" : Ident) ≠ "index" := by decide

/-- `Reset`'s frame: `curs` is the cursor, `parent` the owner. -/
theorem frame_reset {m : Mem} {cp o : Path} (hown : OwnerAt c o)
    (hg : ∀ g, c.glob = some g → ∃ v, Env.get? m.glb g = some v) :
    ∃ loc, buildFrame m (aResetDef c k) (.ptr cp :: argsV c o) = .ok loc ∧
      loc.get? "curs" = some (.ptr cp) ∧ loc.get? "parent" = some (.ptr o) := by
  unfold OwnerAt at hown
  cases hc : c.glob with
  | none =>
    refine ⟨[("curs", .ptr cp), ("parent", .ptr o)], ?_, rfl, rfl⟩
    simp only [aResetDef, resetDef, buildFrame, FieldCtx.params, FieldCtx.parentL, argsV, hc]
    rfl
  | some g =>
    rw [hc] at hown; subst hown
    obtain ⟨v, hv⟩ := hg g hc
    refine ⟨[("curs", .ptr cp), ("parent", .ptr ⟨.glob g, []⟩)], ?_, rfl, rfl⟩
    have hm : stmtMentions "parent" (blk [set (cf "parent") (rv "parent"), set (cf "index") (u32l 0)]) = true := rfl
    simp only [aResetDef, resetDef, buildFrame, FieldCtx.params, FieldCtx.parentL, argsV, hc, hm, if_true]
    simp only [bindParams, List.foldlM, bind, Except.bind, List.append_nil, List.nil_append]
    rw [ev_addr_glob hv]; rfl

/-- **`Reset(curs, o)`**: the rest is all of `v`; only the cursor's two
fields are written. -/
theorem aReset_spec {β : Type} {p : Program} (hlk : lookupFun p (fnN c k "Reset") = .ok (aResetDef c k))
    {m : Mem} {cp o : Path} (hown : OwnerAt c o) (hg : ∀ g, c.glob = some g → ∃ v, Env.get? m.glb g = some v)
    (hok : AOk m cp) (v : List β) (d : Nat) :
    ∃ m', callAt p d m (fnN c k "Reset") (.ptr cp :: argsV c o) = .ok (m', none) ∧ ACur m' cp o v v ∧
      CW cp ["parent", "index"] m m' := by
  obtain ⟨loc, hfr, hcu, hpa⟩ := frame_reset (k := k) (cp := cp) hown hg
  obtain ⟨w1, hw1⟩ := Option.isSome_iff_exists.mp hok.1
  obtain ⟨w2, hw2⟩ := Option.isSome_iff_exists.mp hok.2
  let m1 := wrP m cp "parent" (.ptr o)
  have hw2' : rdP m1 cp "index" = some w2 := by rw [rdP_wrP_fld m cp ne_parent_index.symm]; exact hw2
  let m2 := wrP m1 cp "index" (.u32 (UInt32.ofNat 0))
  have hp2 : rdP m2 cp "parent" = some (.ptr o) := by
    rw [rdP_wrP_fld m1 cp ne_parent_index]; exact rdP_wrP_self (by rw [hw1]; rfl) _
  have hi2 : rdP m2 cp "index" = some (.u32 (UInt32.ofNat 0)) := rdP_wrP_self (by rw [hw2']; rfl) _
  obtain ⟨m', hc, rfl⟩ := callAt_none (P := fun m' => m' = m2) hlk hfr rfl
    (ex_cons (x_set_pq hcu hw1 (ev_var hpa))
      (ex_cons (x_set_pq hcu hw2' (by rfl)) (ex_nil ⟨rfl, rfl⟩)))
  exact ⟨_, hc, ⟨0, ⟨hp2, hi2⟩, Nat.zero_le _, rfl⟩,
    (CW.wrP (by simp) m _).trans (CW.wrP (by simp) m1 _)⟩

/-- The frame of a function of the cursor alone whose body names `parent`. -/
theorem frame_fnC {m : Mem} {cp o : Path} (hown : OwnerAt c o)
    (hg : ∀ g, c.glob = some g → ∃ v, Env.get? m.glb g = some v)
    (hpar : rdP m cp "parent" = some (.ptr o))
    {op : String} {r : Option ValTy} {ls : List LocalDef} {body : List Stmt}
    (hm : stmtMentions "parent" (blk body) = true) (hls : ∀ ld ∈ ls, ConstInit ld.init) :
    buildFrame m (fnC c k op r ls body) [.ptr cp] = .ok ([("curs", .ptr cp), ("parent", .ptr o)] ++ nlv ls) := by
  unfold OwnerAt at hown
  have hcu : Env.get? [("curs", Value.ptr cp)] "curs" = some (.ptr cp) := rfl
  cases hc : c.glob with
  | none =>
    simp only [fnC, buildFrame, hm, if_true, parentC, hc, List.singleton_append, List.foldlM_cons]
    simp only [bindParams, bind, Except.bind]
    rw [show evalExpr (m.toStore [("curs", Value.ptr cp)]) (rc "parent") = .ok (.ptr o) from ev_pq hcu hpar]
    simp only
    refine (foldlM_consts (fun acc ld h => by simp [ev_initV h]) ls _ hls).trans ?_
    simp
  | some g =>
    rw [hc] at hown; subst hown
    obtain ⟨v, hv⟩ := hg g hc
    simp only [fnC, buildFrame, hm, if_true, parentC, hc, List.singleton_append, List.foldlM_cons]
    simp only [bindParams, bind, Except.bind]
    rw [ev_addr_glob hv]
    simp only
    refine (foldlM_consts (fun acc ld h => by simp [ev_initV h]) ls _ hls).trans ?_
    simp

/-- The frame of a function of the cursor alone whose body does not name `parent`. -/
theorem frame_fnC0 {m : Mem} {cp : Path} {op : String} {r : Option ValTy} {ls : List LocalDef}
    {body : List Stmt} (hm : stmtMentions "parent" (blk body) = false) (hls : ∀ ld ∈ ls, ConstInit ld.init) :
    buildFrame m (fnC c k op r ls body) [.ptr cp] = .ok ([("curs", .ptr cp)] ++ nlv ls) := by
  simp only [fnC, buildFrame, hm, Bool.false_eq_true, if_false, List.nil_append]
  simp only [bindParams, bind, Except.bind]
  exact (foldlM_consts (fun acc ld h => by simp [ev_initV h]) ls _ hls)

theorem u32_lt_iff {i n : Nat} (hi : i ≤ n) (hn : n < 2 ^ 32) :
    (UInt32.ofNat i < UInt32.ofNat n) = (i < n) := by
  have h1 : (UInt32.ofNat i).toNat = i := by rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have h2 : (UInt32.ofNat n).toNat = n := by rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt hn
  rw [UInt32.lt_iff_toNat_lt, h1, h2]

theorem drop_isEmpty {β : Type} {v : List β} {i : Nat} (hi : i ≤ v.length) :
    decide (i < v.length) = !(v.drop i).isEmpty := by
  by_cases h : i < v.length
  · have : (v.drop i).isEmpty = false := by
      rw [List.isEmpty_eq_false_iff]; intro e; rw [List.drop_eq_nil_iff] at e; omega
    simp [h, this]
  · have : (v.drop i).isEmpty = true := by rw [List.isEmpty_iff, List.drop_eq_nil_iff]; omega
    simp [h, this]

/-- The `ValidQ` body, from `N`'s answer. -/
theorem validQ_body {β : Type} {p : Program} {m : Mem} {loc : Env} {cp o : Path} {v rest : List β}
    {nArgs : List Expr} {nV : List Value} (hcu : loc.get? "curs" = some (.ptr cp))
    (h_n : loc.get? "_n" = some (.u32 0))
    (hargs : nArgs.mapM (evalExpr (m.toStore loc)) = .ok nV)
    (hl : v.length < 2 ^ 32) (hN : ∀ d, callAt p d m (c.fn "N") nV = .ok (m, some (.u32 (UInt32.ofNat v.length))))
    (hc : ACur m cp o v rest) (d : Nat) :
    Ex p (cl p (d + 1)) [callTo "_n" (c.fn "N") nArgs, ret (lt (rc "index") (rv "_n"))] (m.toStore loc)
      (fun σ o => σ.toMem = m ∧ outV o = some (.bool !rest.isEmpty)) := by
  obtain ⟨i, ⟨-, hix⟩, hile, rfl⟩ := hc
  refine ex_call_to (by rw [h_n]; rfl) hargs (hN d) (ex_ret (x_ret_some ?_) ⟨rfl, rfl⟩)
  refine ev_bin_ok (by decide) (by decide) (ev_pq (by rw [Env.get?_set_ne _ (by decide)]; exact hcu) hix)
    (ev_var (by rw [Env.get?_set_self, h_n]; rfl)) ?_
  simp only [evalBin, u32_lt_iff hile hl]
  rw [← drop_isEmpty hile]

/-- **`ValidQ(curs)`**, `N` taking the owner: whether the rest is non-empty;
nothing is written. -/
theorem aValidQ_spec {β : Type} {p : Program}
    (hlk : lookupFun p (fnN c k "ValidQ") = .ok (aValidQDef c k c.args))
    {m : Mem} {cp o : Path} (hown : OwnerAt c o) (hg : ∀ g, c.glob = some g → ∃ v, Env.get? m.glb g = some v)
    {v rest : List β} (hl : v.length < 2 ^ 32)
    (hN : ∀ d, callAt p d m (c.fn "N") (argsV c o) = .ok (m, some (.u32 (UInt32.ofNat v.length))))
    (hc : ACur m cp o v rest) (d : Nat) :
    callAt p (d + 1) m (fnN c k "ValidQ") [.ptr cp] = .ok (m, some (.bool !rest.isEmpty)) := by
  have hpar := hc.choose_spec.1.1
  cases hcg : c.glob with
  | none =>
    have hm : stmtMentions "parent" (blk [callTo "_n" (c.fn "N") c.args, ret (lt (rc "index") (rv "_n"))]) = true := by
      simp only [FieldCtx.args, hcg]; rfl
    have hfr := frame_fnC (k := k) (op := "ValidQ") (r := some (.scalar .bool)) (ls := [u32L "_n"]) hown hg hpar hm
      (by simp [u32L, LocalDef.zeroed, ConstInit])
    refine callAt_val hlk hfr rfl (validQ_body rfl rfl (Llist.args_own (fun _ => rfl)) hl hN hc d)
  | some g =>
    have hm : stmtMentions "parent" (blk [callTo "_n" (c.fn "N") c.args, ret (lt (rc "index") (rv "_n"))]) = false := by
      simp only [FieldCtx.args, hcg]; rfl
    have hfr := frame_fnC0 (c := c) (k := k) (m := m) (cp := cp) (op := "ValidQ") (r := some (.scalar .bool))
      (ls := [u32L "_n"]) hm (by simp [u32L, LocalDef.zeroed, ConstInit])
    have hargs : c.args.mapM (evalExpr (m.toStore ([("curs", .ptr cp)] ++ nlv [u32L "_n"]))) = .ok (argsV c o) := by
      simp only [FieldCtx.args, argsV, hcg]; rfl
    exact callAt_val hlk hfr rfl (validQ_body rfl rfl hargs hl hN hc d)

/-- **`ValidQ(curs)`**, `N` taking nothing (a fixed `Inlary`). -/
theorem aValidQ0_spec {β : Type} {p : Program}
    (hlk : lookupFun p (fnN c k "ValidQ") = .ok (aValidQDef c k []))
    {m : Mem} {cp o : Path} {v rest : List β} (hl : v.length < 2 ^ 32)
    (hN : ∀ d, callAt p d m (c.fn "N") [] = .ok (m, some (.u32 (UInt32.ofNat v.length))))
    (hc : ACur m cp o v rest) (d : Nat) :
    callAt p (d + 1) m (fnN c k "ValidQ") [.ptr cp] = .ok (m, some (.bool !rest.isEmpty)) := by
  have hm : stmtMentions "parent" (blk [callTo "_n" (c.fn "N") [], ret (lt (rc "index") (rv "_n"))]) = false := by
      rfl
  have hfr := frame_fnC0 (c := c) (k := k) (m := m) (cp := cp) (op := "ValidQ") (r := some (.scalar .bool))
    (ls := [u32L "_n"]) hm (by simp [u32L, LocalDef.zeroed, ConstInit])
  exact callAt_val hlk hfr rfl (validQ_body rfl rfl rfl hl hN hc d)

/-- **`Access(curs)`**, the rest non-empty: `qFind` at the cursor's index
`i`, the rest being `v.drop i`; nothing is written. -/
theorem aAccess_spec {β : Type} {p : Program}
    (hlk : lookupFun p (fnN c k "Access") = .ok (aAccessDef c k))
    {m : Mem} {cp o : Path} (hown : OwnerAt c o) (hg : ∀ g, c.glob = some g → ∃ v, Env.get? m.glb g = some v)
    {v : List β} {x : β} {rest : List β} {at_ : Nat → Value}
    (hQ : ∀ i, i < v.length → ∀ d, callAt p d m (c.fn "qFind") (argsV c o ++ [.u32 (UInt32.ofNat i)]) =
      .ok (m, some (at_ i)))
    (hc : ACur m cp o v (x :: rest)) (d : Nat) :
    ∃ i, i < v.length ∧ x :: rest = v.drop i ∧
      callAt p (d + 1) m (fnN c k "Access") [.ptr cp] = .ok (m, some (at_ i)) := by
  obtain ⟨i, ⟨hpar, hix⟩, hile, hdr⟩ := hc
  have hlt : i < v.length := by
    rcases Nat.lt_or_ge i v.length with h | h
    · exact h
    · rw [List.drop_eq_nil_of_le h] at hdr; cases hdr
  refine ⟨i, hlt, hdr, ?_⟩
  let body := [set (lv "_i") (rc "index"), callTo "_r" (c.fn "qFind") (c.args ++ [rv "_i"]), ret (rv "_r")]
  have go : ∀ loc : Env, loc.get? "curs" = some (.ptr cp) → loc.get? "_i" = some (.u32 0) →
      loc.get? "_r" = some .null →
      (∀ loc' : Env, (∀ y, y ≠ "_i" → loc'.get? y = loc.get? y) → ∀ w, loc'.get? "_i" = some w →
        (c.args ++ [rv "_i"]).mapM (evalExpr (m.toStore loc')) = .ok (argsV c o ++ [w])) →
      Ex p (cl p (d + 1)) body (m.toStore loc) (fun σ o => σ.toMem = m ∧ outV o = some (at_ i)) := by
    intro loc hcu hi hr hargs
    have hi1 : (loc.set "_i" (.u32 (UInt32.ofNat i))).get? "_i" = some (.u32 (UInt32.ofNat i)) := by
      rw [Env.get?_set_self, hi]; rfl
    have hr1 : ((loc.set "_i" (.u32 (UInt32.ofNat i))).get? "_r").isSome := by
      rw [Env.get?_set_ne _ (by decide), hr]; rfl
    have ha := hargs (loc.set "_i" (.u32 (UInt32.ofNat i))) (fun y hy => Env.get?_set_ne _ hy _)
    refine ex_cons (x_set_var hi (ev_pq hcu hix)) ?_
    refine ex_call_to hr1 ?_ (hQ i hlt d) (ex_ret (x_ret_some (ev_var ?_)) ⟨rfl, rfl⟩)
    · exact ha (.u32 (UInt32.ofNat i)) hi1
    · rw [Env.get?_set_self, Env.get?_set_ne _ (by decide), hr]; rfl
  cases hcg : c.glob with
  | none =>
    have hm : stmtMentions "parent" (blk body) = true := by
      simp only [body, FieldCtx.args, hcg]; rfl
    have hfr := frame_fnC (k := k) (op := "Access") (r := some c.eT) (ls := [u32L "_i", ptrL "_r" c.elem]) hown hg
      hpar hm (by simp [u32L, ptrL, nul, LocalDef.zeroed, ConstInit])
    refine callAt_val hlk hfr rfl (go _ rfl rfl rfl (fun loc' h w hw => ?_))
    simp only [FieldCtx.args, argsV, hcg]
    exact mapM_evalExpr_cons (ev_var (by rw [h "parent" (by decide)]; rfl)) (mapM_evalExpr_cons (ev_var hw) rfl)
  | some g =>
    have hm : stmtMentions "parent" (blk body) = false := by
      simp only [body, FieldCtx.args, hcg]; rfl
    have hfr := frame_fnC0 (c := c) (k := k) (m := m) (cp := cp) (op := "Access") (r := some c.eT)
      (ls := [u32L "_i", ptrL "_r" c.elem]) hm (by simp [u32L, ptrL, nul, LocalDef.zeroed, ConstInit])
    refine callAt_val hlk hfr rfl (go _ rfl rfl rfl (fun loc' _ w hw => ?_))
    simp only [FieldCtx.args, argsV, hcg, List.nil_append]
    exact mapM_evalExpr_cons (ev_var hw) rfl

/-- **`Next(curs)`**, the rest non-empty: the rest loses its head; only the
index is written. -/
theorem aNext_spec {β : Type} {p : Program} (hlk : lookupFun p (fnN c k "Next") = .ok (aNextDef c k))
    {m : Mem} {cp o : Path} {v : List β} {x : β} {rest : List β} (hl : v.length < 2 ^ 32)
    (hc : ACur m cp o v (x :: rest)) (d : Nat) :
    ∃ m', callAt p d m (fnN c k "Next") [.ptr cp] = .ok (m', none) ∧ ACur m' cp o v rest ∧
      CW cp ["index"] m m' := by
  obtain ⟨i, ⟨hpar, hix⟩, hile, hdr⟩ := hc
  have hlt : i < v.length := by
    rcases Nat.lt_or_ge i v.length with h | h
    · exact h
    · rw [List.drop_eq_nil_of_le h] at hdr; cases hdr
  have hm : stmtMentions "parent" (blk [set (cf "index") (add (rc "index") (u32l 1))]) = false := by
      rfl
  have hfr := frame_fnC0 (c := c) (k := k) (m := m) (cp := cp) (op := "Next") (r := none) (ls := []) hm
    (by simp)
  let m' := wrP m cp "index" (.u32 (UInt32.ofNat (i + 1)))
  have hcu : Env.get? ([("curs", Value.ptr cp)] ++ nlv []) "curs" = some (.ptr cp) := rfl
  obtain ⟨m'', hc', rfl⟩ := callAt_none (P := fun m'' => m'' = m') hlk hfr rfl
    (ex_cons (x_set_pq hcu hix (ev_bin_ok (by decide) (by decide) (ev_pq hcu hix) rfl
      (by simp only [evalBin]; rw [show Nat.toUInt32 1 = 1 from rfl, Llist.ListLens.uint32_ofNat_succ]))) (ex_nil ⟨rfl, rfl⟩))
  refine ⟨_, hc', ⟨i + 1, ⟨by rw [rdP_wrP_fld m cp ne_parent_index]; exact hpar, rdP_wrP_self (by rw [hix]; rfl) _⟩,
    hlt, ?_⟩, CW.wrP (by simp) m _⟩
  rw [List.drop_eq_getElem_cons hlt] at hdr
  rw [(List.cons.inj hdr).2]

end Amcc.Gen.Curs
