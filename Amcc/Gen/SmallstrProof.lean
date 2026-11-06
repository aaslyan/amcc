import Amcc.Gen.InlaryProof

/-!
# `Smallstr` (`rpascal`): the four calls on the row's string

An `rpascal` field `f` of capacity `N` on struct `C` is the array
`uint8_t f[N+1]` and the count byte `n_f`, both on the row
(`Templates/Smallstr.lean`). `Rep f N m o v` says the row at `o` holds the
string `v`: the array is `N + 1` bytes, the count is `|v| ≤ N`, and the first
`|v|` bytes are `v` (`absRpascal`, `RpascalInv`).

* `init_spec`, `init_rep`: `Init` sets the count to 0; the row holds `[]`.
* `n_spec`: `N` returns `|v|`; `max_spec`: `Max` returns `N`.
* `add_room`: below `N`, `Add(c)` makes the row hold `v ++ [c]`.
* `add_full`: at `N`, `Add(c)` changes nothing.
* `add_spec`: both outcomes, as the model's `addM`.

Every write is to `f` or `n_f` of the row (`Foot`, `init_writes`, the
`PWrites` in `add_room`). The laws: `n_init`, `n_add`, `n_le_max`, and
`add_keeps_prefix` (the bytes before the count are never altered).
-/

namespace Amcc.Gen.Smallstr

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Templates.Smallstr (Str absRpascal RpascalInv names initDef sizeDef maxDef addDef)

/-! ## The model -/

/-- `Add(c)` on the value: appended when there is room, else unchanged. -/
def addM (N : Nat) (v : Str) (c : UInt8) : Str := if v.length < N then v ++ [c] else v

/-! ## The representation -/

/-- The count byte's name, `n_<f>`. -/
def cntF (fld : Ident) : Ident := "n_" ++ fld

theorem names_count (owner fld : Ident) : (names owner fld).count = cntF fld := rfl

/-- **The row at `o` holds the string `v`** in its field `fld` of capacity `N`:
the bytes `bs` and the count `k` satisfy the invariant and denote `v`. -/
def Rep (fld : Ident) (N : Nat) (m : Mem) (o : Path) (v : Str) : Prop :=
  ∃ (bs : Str) (k : UInt8), rdP m o fld = some (.arr (bs.map .u8)) ∧
    rdP m o (cntF fld) = some (.u8 k) ∧ RpascalInv N bs k.toNat ∧ absRpascal bs k.toNat = v

/-- What the calls write: the row's array and count byte. -/
def Foot (o : Path) (fld : Ident) (q : Path) : Prop :=
  q = fldPath o fld ∨ q = fldPath o (cntF fld)

variable {owner fld : Ident} {N : Nat} {p : Program}

/-! ## Helpers -/

theorem cnt_ne (fld : Ident) : cntF fld ≠ fld := by
  intro h; have := congrArg String.length h; simp [cntF] at this; exact absurd this (by decide)

/-- One more step at the end of a path: write the step's container. -/
theorem setPath_snoc {s : PathStep} {w u' : Value} :
    ∀ {ss : List PathStep} {v u : Value}, v.getPath ss = some u → u.setStep s w = some u' →
      v.setPath (ss ++ [s]) w = v.setPath ss u'
  | [], v, u, hg, hs => by
    simp only [Value.getPath, Option.some.injEq] at hg; subst hg
    have hget : (v.getStep s).isSome := by
      cases v <;> cases s <;> simp_all [Value.setStep, Value.getStep]
    obtain ⟨v1, hv1⟩ := Option.isSome_iff_exists.mp hget
    simp [Value.setPath, hv1, hs]
  | t :: ss, v, u, hg, hs => by
    simp only [Value.getPath] at hg
    simp only [List.cons_append, Value.setPath]
    cases ht : v.getStep t with
    | none => rfl
    | some v1 => rw [ht] at hg; simp only; rw [setPath_snoc hg hs]

/-- `row->f[i] = e`, into the inline array `f` of the row at `q`: the field
now holds the array with element `i` replaced. -/
theorem x_set_fidx {c : Stmt → Store → Except Err (Store × Outcome)} {m : Mem} {loc : Env}
    {x f i : Ident} {q : Path} {vs : List Value} {k : UInt32} {e : Expr} {w : Value}
    (hx : loc.get? x = some (.ptr q)) (hf : rdP m q f = some (.arr vs))
    (hi : loc.get? i = some (.u32 k)) (hk : k.toNat < vs.length)
    (he : evalExpr (m.toStore loc) e = .ok w) :
    execAt p c (.assign (.idx (.fld (.deref x) f) (.var i)) e) (m.toStore loc)
      = .ok ((wrP m q f (.arr (vs.set k.toNat w))).toStore loc, .normal) := by
  have hro : q.root.isRo = false := readMem_not_isRo (p := fldPath q f) hf
  have hr : (m.toStore loc).readPath (fldPath q f) = some (.arr vs) := readPath_of_readMem hf
  obtain ⟨v, hv⟩ : ∃ v, (m.toStore loc).rootVal q.root = some v := by
    simp only [Store.readPath, fldPath] at hr
    cases h : (m.toStore loc).rootVal q.root with
    | none => simp [h] at hr
    | some v => exact ⟨v, rfl⟩
  have hgp : v.getPath (q.steps ++ [.fld f]) = some (.arr vs) := by
    simp only [Store.readPath, fldPath, hv] at hr; exact hr
  have hset : (Value.arr vs).setStep (.idx k.toNat) w = some (.arr (vs.set k.toNat w)) := by
    simp [Value.setStep, hk]
  obtain ⟨σ, hσ⟩ := Store.writePath_isSome (w := .arr (vs.set k.toNat w))
    (readPath_of_readMem hf)
  have hw := writePath_toStore (loc := loc) hσ
  have hwrP : wrP m q f (.arr (vs.set k.toNat w)) = σ.toMem := by unfold wrP; rw [hσ]
  have hw2 : (m.toStore loc).writePath ⟨q.root, q.steps ++ [.fld f] ++ [.idx k.toNat]⟩ w =
      some (σ.toMem.toStore loc) := by
    rw [← hw]; simp only [Store.writePath, fldPath, hv, setPath_snoc hgp hset]
  rw [execAt_assign']
  simp only [Mem.toStore] at hv hr he hw2
  simp only [resolve, evalIndex, Store.getLocal, Mem.toStore, hx, hi, bind, Except.bind]
  simp only [fldPath] at hr
  rw [hv]; simp only
  rw [hr]; simp only
  rw [hr]; simp only [hk, if_true]
  rw [he]; simp only [writeLoc, hro, Bool.false_eq_true, ↓reduceIte]
  rw [hw2, hwrP]

/-- The count is the length of the string, and within the capacity. -/
theorem Rep.length_le {m : Mem} {o : Path} {v : Str} (hR : Rep fld N m o v) : v.length ≤ N := by
  obtain ⟨bs, k, -, -, hI, rfl⟩ := hR
  simp only [absRpascal, List.length_take]; have := hI.count; omega

/-! ## The calls -/

theorem ev_cast {m : Mem} {loc : Env} {t : ScalarTy} {a : Expr} {va : Value}
    (ha : evalExpr (m.toStore loc) a = .ok va) :
    evalExpr (m.toStore loc) (.cast t a) = evalCast t va := by
  simp only [evalExpr, ha, bind, Except.bind]

/-- The memory `Add(c)` leaves when the count `k` is below the capacity. -/
def addMem (m : Mem) (o : Path) (fld : Ident) (bs : Str) (k c : UInt8) : Mem :=
  wrP (wrP m o fld (.arr ((bs.map .u8).set k.toNat (.u8 c)))) o (cntF fld)
    (.u8 (k.toUInt32 + 1).toUInt8)

theorem absRpascal_length {bs : Str} {n : Nat} (hI : RpascalInv N bs n) :
    (absRpascal bs n).length = n := by
  simp only [absRpascal, List.length_take, hI.size]; have := hI.count; omega

theorem take_set_succ {α : Type} (c : α) :
    ∀ (bs : List α) (k : Nat), k < bs.length → (bs.set k c).take (k + 1) = bs.take k ++ [c]
  | [], _, h => by simp at h
  | b :: bs, 0, _ => by simp
  | b :: bs, k + 1, h => by
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at h
    simp [take_set_succ c bs k h]

theorem cnt_succ {k : UInt8} (h : k.toNat < 255) :
    ((k.toUInt32 + 1).toUInt8).toNat = k.toNat + 1 := by
  simp; omega

/-- After `Add(c)` below the capacity, the row holds `v ++ [c]`. -/
theorem addMem_rep (hN : N < 256) {m : Mem} {o : Path} {bs : Str} {k : UInt8}
    (hA : rdP m o fld = some (.arr (bs.map .u8))) (hc : rdP m o (cntF fld) = some (.u8 k))
    (hI : RpascalInv N bs k.toNat) (hk : k.toNat < N) (c : UInt8) :
    Rep fld N (addMem m o fld bs k c) o (absRpascal bs k.toNat ++ [c]) := by
  have hc1 :
      rdP (wrP m o fld (.arr ((bs.map .u8).set k.toNat (.u8 c)))) o (cntF fld) = some (.u8 k) := by
    rw [rdP_wrP_fld _ _ (cnt_ne fld)]; exact hc
  refine ⟨bs.set k.toNat c, (k.toUInt32 + 1).toUInt8, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · unfold addMem
    rw [rdP_wrP_fld _ _ (cnt_ne fld).symm, rdP_wrP_self (by rw [hA]; rfl), List.map_set]
  · exact rdP_wrP_self (by rw [hc1]; rfl) _
  · rw [List.length_set]; exact hI.size
  · rw [cnt_succ (by omega)]; omega
  · rw [cnt_succ (by omega)]
    exact take_set_succ c bs k.toNat (by rw [hI.size]; omega)

theorem addMem_writes (m : Mem) (o : Path) (bs : Str) (k c : UInt8) :
    PWrites (Foot o fld) m (addMem m o fld bs k c) :=
  ((PWrites.refl (Foot o fld) m).wrP (q := o) (f := fld) (Or.inl rfl) _).wrP
    (q := o) (f := cntF fld) (Or.inr rfl) _

/-- Byte `i` of the row's array. -/
theorem readMem_elemP (m : Mem) (o : Path) (f : Ident) (i : Nat) :
    readMem m (Inlary.elemP o f i) = (rdP m o f).bind (fun a => a.getStep (.idx i)) := by
  simp only [readMem, rdP, Store.readPath, Inlary.elemP, fldPath]
  split
  · rfl
  · cases (m.toStore []).rootVal o.root with
    | none => rfl
    | some v =>
      simp only
      rw [show o.steps ++ [PathStep.fld f, .idx i] = (o.steps ++ [.fld f]) ++ [.idx i] by simp,
        getPath_append]
      cases v.getPath (o.steps ++ [.fld f]) with
      | none => rfl
      | some u =>
        simp only [Option.bind_some, Value.getPath]
        cases u.getStep (.idx i) <;> rfl

theorem cnt_elem_disj (o : Path) (i : Nat) :
    (fldPath o (cntF fld)).overlaps (Inlary.elemP o fld i) = false := by
  have hd : Disj [PathStep.fld (cntF fld)] [.fld fld, .idx i] := by
    unfold Disj; simp [List.cons_prefix_cons, cnt_ne fld]
  have := overlaps_pathApp (P := o) (fs := []) hd
  simpa [pathApp, fldPath, Inlary.elemP] using this

/-- `Add(c)` below the capacity keeps the bytes before the count. -/
theorem addMem_prefix {m : Mem} {o : Path} {bs : Str} {k : UInt8}
    (hA : rdP m o fld = some (.arr (bs.map .u8))) (c : UInt8) {i : Nat} (hi : i < k.toNat) :
    readMem (addMem m o fld bs k c) (Inlary.elemP o fld i) = readMem m (Inlary.elemP o fld i) := by
  unfold addMem
  rw [readMem_wrP_of (cnt_elem_disj o i), readMem_elemP, readMem_elemP,
    rdP_wrP_self (by rw [hA]; rfl), hA]
  simp only [Option.bind_some, Value.getStep]
  rw [List.getElem?_set_ne (by omega)]

/-- `Add(c)` runs: below the capacity it writes byte `k` and the count,
else nothing. -/
theorem add_exec
    (hlk : lookupFun p (names owner fld).add = .ok (addDef (names owner fld) owner fld N))
    (hN : N < 256) {m : Mem} {o : Path} {bs : Str} {k : UInt8}
    (hA : rdP m o fld = some (.arr (bs.map .u8))) (hc : rdP m o (cntF fld) = some (.u8 k))
    (hI : RpascalInv N bs k.toNat) (c : UInt8) (d : Nat) :
    callAt p d m (names owner fld).add [.ptr o, .u8 c] =
      .ok (if k.toNat < N then addMem m o fld bs k c else m, none) := by
  have hfr : buildFrame m (addDef (names owner fld) owner fld N) [.ptr o, .u8 c] =
      .ok [("row", .ptr o), ("c", .u8 c), ("_i", .u32 0)] := rfl
  obtain ⟨loc, hloc⟩ : ∃ loc : Env, [("row", .ptr o), ("c", .u8 c), ("_i", .u32 0)] = loc :=
    ⟨_, rfl⟩
  rw [hloc] at hfr
  have hrow : loc.get? "row" = some (.ptr o) := by rw [← hloc]; rfl
  have hch : loc.get? "c" = some (.u8 c) := by rw [← hloc]; rfl
  have h_i : loc.get? "_i" = some (.u32 0) := by rw [← hloc]; rfl
  have hkN : (UInt32.ofNat N).toNat = N := by
    rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hk32 : k.toUInt32.toNat = k.toNat := by simp
  -- `_i = (uint32_t)row->n_f`
  have hx1 : ∀ cc,
      execAt p cc (.assign (.var "_i") (.cast .u32 (.rd (.fld (.deref "row") (cntF fld)))))
      (m.toStore loc) = .ok (m.toStore (loc.set "_i" (.u32 k.toUInt32)), .normal) := fun cc =>
    x_set_var h_i (by rw [ev_cast (ev_pq hrow hc)]; rfl)
  obtain ⟨l1, hl1⟩ : ∃ l1 : Env, loc.set "_i" (.u32 k.toUInt32) = l1 := ⟨_, rfl⟩
  rw [hl1] at hx1
  have hrow1 : l1.get? "row" = some (.ptr o) := by
    rw [← hl1, Env.get?_set_ne _ (by decide)]; exact hrow
  have hch1 : l1.get? "c" = some (.u8 c) := by
    rw [← hl1, Env.get?_set_ne _ (by decide)]; exact hch
  have hi1 : l1.get? "_i" = some (.u32 k.toUInt32) := by
    rw [← hl1, Env.get?_set_self, h_i]; rfl
  have hlt : evalExpr (m.toStore l1) (.bin .lt (.rd (.var "_i")) (.lit (.u32 (UInt32.ofNat N)))) =
      .ok (.bool (decide (k.toNat < N))) := by
    refine (ev_bin_ok (by decide) (by decide) (ev_var hi1) rfl rfl).trans ?_
    simp [UInt32.lt_iff_toNat_lt, hkN]
  have hx : ∀ cc, execAt p cc (addDef (names owner fld) owner fld N).body (m.toStore loc) =
      .ok ((if k.toNat < N then addMem m o fld bs k c else m).toStore l1, .normal) := by
    intro cc
    refine (x_seq (hx1 cc)).trans ?_
    by_cases hlt' : k.toNat < N
    · simp only [hlt', if_true]
      refine (x_cond_true (hlt.trans (by simp [hlt']))).trans ?_
      have hlen : k.toUInt32.toNat < (bs.map Value.u8).length := by
        rw [List.length_map, hI.size, hk32]; omega
      refine (x_seq (x_set_fidx hrow1 hA hi1 hlen (ev_var hch1))).trans ?_
      rw [hk32]
      refine x_set_pq hrow1 (w0 := .u8 k) ?_ ?_
      · show rdP _ o (cntF fld) = _
        rw [rdP_wrP_fld _ _ (cnt_ne fld)]; exact hc
      · refine ev_cast (ev_bin_ok (by decide) (by decide) (ev_var hi1) rfl rfl) |>.trans rfl
    · simp only [hlt', if_false]
      exact (x_cond_false (hlt.trans (by simp [hlt']))).trans rfl
  simp only [callAt, hlk, hfr, execStmt_of_forall hx d, bind, Except.bind]
  rfl


/-- **`Init()`**: the count byte is 0. -/
theorem init_spec (hlk : lookupFun p (names owner fld).init = .ok (initDef (names owner fld) owner))
    {m : Mem} {o : Path} {w0 : Value} (hc : rdP m o (cntF fld) = some w0) (d : Nat) :
    callAt p d m (names owner fld).init [.ptr o] = .ok (wrP m o (cntF fld) (.u8 0), none) := by
  have hfr : buildFrame m (initDef (names owner fld) owner) [.ptr o] = .ok [("row", .ptr o)] := rfl
  have hx : ∀ cc,
      execAt p cc (initDef (names owner fld) owner).body (m.toStore [("row", .ptr o)]) =
      .ok ((wrP m o (cntF fld) (.u8 0)).toStore [("row", .ptr o)], .normal) := fun cc =>
    x_set_pq (x := "row") rfl hc rfl
  simp only [callAt, hlk, hfr, execStmt_of_forall hx d, bind, Except.bind]
  rfl

/-- After `Init`, the row holds `[]`: any `N + 1` bytes with a count of 0. -/
theorem init_rep {m : Mem} {o : Path} {bs : Str} (hA : rdP m o fld = some (.arr (bs.map .u8)))
    (hlen : bs.length = N + 1) {w0 : Value} (hc : rdP m o (cntF fld) = some w0) :
    Rep fld N (wrP m o (cntF fld) (.u8 0)) o [] := by
  have hc' : rdP (wrP m o (cntF fld) (.u8 0)) o (cntF fld) = some (.u8 0) :=
    rdP_wrP_self (by rw [hc]; rfl) _
  refine ⟨bs, 0, ?_, hc', ⟨hlen, by simp⟩, by simp [absRpascal]⟩
  rw [rdP_wrP_fld _ _ (cnt_ne fld).symm]; exact hA

/-- `Init`'s footprint: the count byte. -/
theorem init_writes (m : Mem) (o : Path) (w : Value) :
    PWrites (Foot o fld) m (wrP m o (cntF fld) w) :=
  (PWrites.refl (Foot o fld) m).wrP (q := o) (f := cntF fld) (Or.inr rfl) w

/-- **`N()`**: the length of the string; memory unchanged. -/
theorem n_spec (hlk : lookupFun p (names owner fld).size = .ok (sizeDef (names owner fld) owner))
    {m : Mem} {o : Path} {v : Str} (hR : Rep fld N m o v) (d : Nat) :
    callAt p d m (names owner fld).size [.ptr o] = .ok (m, some (.u8 v.length.toUInt8)) := by
  obtain ⟨bs, k, -, hc, hI, rfl⟩ := hR
  have hk : (absRpascal bs k.toNat).length.toUInt8 = k := by
    simp only [absRpascal, List.length_take, hI.size]
    rw [Nat.min_eq_left (by have := hI.count; omega)]; simp
  rw [hk]
  exact callAt_ret_read hlk rfl rfl (ev_pq (x := "row") rfl hc) d

/-- **`Max()`**: the capacity; memory unchanged. -/
theorem max_spec (hlk : lookupFun p (names owner fld).max = .ok (maxDef (names owner fld) N))
    (m : Mem) (d : Nat) :
    callAt p d m (names owner fld).max [] = .ok (m, some (.u32 (UInt32.ofNat N))) :=
  callAt_ret_read hlk rfl rfl rfl d

/-- **`Add(c)`, room**: the row holds `v ++ [c]`; only the row's array and
count byte are written. -/
theorem add_room
    (hlk : lookupFun p (names owner fld).add = .ok (addDef (names owner fld) owner fld N))
    (hN : N < 256) {m : Mem} {o : Path} {v : Str} (hR : Rep fld N m o v) (hv : v.length < N)
    (c : UInt8) (d : Nat) :
    ∃ m', callAt p d m (names owner fld).add [.ptr o, .u8 c] = .ok (m', none) ∧
      Rep fld N m' o (v ++ [c]) ∧ PWrites (Foot o fld) m m' := by
  obtain ⟨bs, k, hA, hc, hI, rfl⟩ := hR
  rw [absRpascal_length hI] at hv
  refine ⟨addMem m o fld bs k c, ?_, addMem_rep hN hA hc hI hv c, addMem_writes m o bs k c⟩
  rw [add_exec hlk hN hA hc hI c d, if_pos hv]

/-- **`Add(c)`, full**: nothing changes. -/
theorem add_full
    (hlk : lookupFun p (names owner fld).add = .ok (addDef (names owner fld) owner fld N))
    (hN : N < 256) {m : Mem} {o : Path} {v : Str} (hR : Rep fld N m o v) (hv : v.length = N)
    (c : UInt8) (d : Nat) :
    callAt p d m (names owner fld).add [.ptr o, .u8 c] = .ok (m, none) := by
  obtain ⟨bs, k, hA, hc, hI, rfl⟩ := hR
  rw [absRpascal_length hI] at hv
  rw [add_exec hlk hN hA hc hI c d, if_neg (by omega)]

/-- **`Add(c)`**: the row holds `addM N v c`; only the row's array and count
byte are written. -/
theorem add_spec
    (hlk : lookupFun p (names owner fld).add = .ok (addDef (names owner fld) owner fld N))
    (hN : N < 256) {m : Mem} {o : Path} {v : Str} (hR : Rep fld N m o v) (c : UInt8) (d : Nat) :
    ∃ m', callAt p d m (names owner fld).add [.ptr o, .u8 c] = .ok (m', none) ∧
      Rep fld N m' o (addM N v c) ∧ PWrites (Foot o fld) m m' := by
  by_cases hv : v.length < N
  · simp only [addM, if_pos hv]; exact add_room hlk hN hR hv c d
  · simp only [addM, if_neg hv]
    exact ⟨m, add_full hlk hN hR (by have := hR.length_le; omega) c d, hR, PWrites.refl _ m⟩

/-! ## Laws and requirement properties (arithmetic in `Nat`) -/

/-- `N` after `Init` is 0. -/
theorem n_init (hlk : lookupFun p (names owner fld).size = .ok (sizeDef (names owner fld) owner))
    {m : Mem} {o : Path} {w0 : Value} (hc : rdP m o (cntF fld) = some w0) (d : Nat) :
    callAt p d (wrP m o (cntF fld) (.u8 0)) (names owner fld).size [.ptr o] =
      .ok (wrP m o (cntF fld) (.u8 0), some (.u8 0)) := by
  exact callAt_ret_read hlk rfl rfl (ev_pq (x := "row") rfl
    (rdP_wrP_self (by show (rdP m o (cntF fld)).isSome = true; rw [hc]; rfl) _)) d

/-- **`N` after `Add` below `N` is one more**, in `Nat`. -/
theorem n_add
    (hlkA : lookupFun p (names owner fld).add = .ok (addDef (names owner fld) owner fld N))
    (hlkN : lookupFun p (names owner fld).size = .ok (sizeDef (names owner fld) owner))
    (hN : N < 256) {m : Mem} {o : Path} {v : Str} (hR : Rep fld N m o v) (hv : v.length < N)
    (c : UInt8) (d : Nat) :
    ∃ m', callAt p d m (names owner fld).add [.ptr o, .u8 c] = .ok (m', none) ∧
      ∃ k : UInt8, callAt p d m' (names owner fld).size [.ptr o] = .ok (m', some (.u8 k)) ∧
        k.toNat = v.length + 1 := by
  obtain ⟨m', h1, h2, -⟩ := add_room hlkA hN hR hv c d
  refine ⟨m', h1, _, n_spec hlkN h2 d, ?_⟩
  simp; omega

/-- **`N ≤ Max`**, in `Nat`. -/
theorem n_le_max (hlkN : lookupFun p (names owner fld).size = .ok (sizeDef (names owner fld) owner))
    (hlkM : lookupFun p (names owner fld).max = .ok (maxDef (names owner fld) N))
    (hN : N < 256) {m : Mem} {o : Path} {v : Str} (hR : Rep fld N m o v) (d : Nat) :
    ∃ k : UInt8, ∃ n : UInt32,
      callAt p d m (names owner fld).size [.ptr o] = .ok (m, some (.u8 k)) ∧
      callAt p d m (names owner fld).max [] = .ok (m, some (.u32 n)) ∧
      k.toNat = v.length ∧ n.toNat = N ∧ k.toNat ≤ n.toNat := by
  have hl := hR.length_le
  refine ⟨_, _, n_spec hlkN hR d, max_spec hlkM m d, ?_, ?_, ?_⟩
  · simp; omega
  · rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  · rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; simp; omega

/-- **`Add` never alters the bytes before the count**, room or full. -/
theorem add_keeps_prefix
    (hlk : lookupFun p (names owner fld).add = .ok (addDef (names owner fld) owner fld N))
    (hN : N < 256) {m : Mem} {o : Path} {v : Str} (hR : Rep fld N m o v) (c : UInt8) (d : Nat) :
    ∃ m', callAt p d m (names owner fld).add [.ptr o, .u8 c] = .ok (m', none) ∧
      ∀ i < v.length, readMem m' (Inlary.elemP o fld i) = readMem m (Inlary.elemP o fld i) := by
  obtain ⟨bs, k, hA, hc, hI, rfl⟩ := hR
  rw [add_exec hlk hN hA hc hI c d, absRpascal_length hI]
  by_cases hk : k.toNat < N
  · exact ⟨_, by rw [if_pos hk], fun i hi => addMem_prefix hA c hi⟩
  · exact ⟨m, by rw [if_neg hk], fun _ _ => rfl⟩

end Amcc.Gen.Smallstr
