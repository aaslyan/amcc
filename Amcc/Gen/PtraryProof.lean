import Amcc.Gen.PtraryRem
import Amcc.Gen.EmptyProof

/-!
# `Ptrary`: `ScanInsertMaybe`, and the whole list (card `ptrary`)

`ScanInsertMaybe(o, q)` (`unique:N`): a scan of the array for `q`; when it
is not there, `Insert`. `scanInsertMaybe_in`: `q` in the array: `false`,
nothing written. `scanInsertMaybe_spec`: `q` not in it: `Insert`'s trap, or
`true` with `Insert`'s effect.

With `PtraryC` (`N`, `EmptyQ`, `InAryQ`, `Find`, `qFind`, `qLast`),
`PtraryGrow` (`Reserve`), `PtraryIns` (`Insert`, `InsertMaybe`) and
`PtraryRem` (`Remove`, `RemoveAll`) these are the call specifications of
every `Ptrary` function. `rep_zero`: the owner's zeros are the empty
array (a new row's `Ptrary`). `rep_frame`: what `Rep` reads.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.PtraryC

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.Rbtree (SepOn)
open Amcc.Gen.BheapC.Bh (toNat_ofNat)
open Amcc.Gen.BheapC (args_lit)

/-- A `forN` statement run by an invariant, as one statement. -/
theorem x_forN_inv {p : Program} {c : Cl} {σ : CSubset.Store} {x : Ident} {bd : Index} {ss : List Stmt} {n : Nat}
    (hb : evalIndex σ bd = .ok n) (I : Nat → CSubset.Store → Prop)
    (hstep : ∀ i σ, i < n → I i σ →
      Ex p c ss (σ.setLocal x (.u32 (UInt32.ofNat i))) (fun σ₁ o => o = .normal ∧ I (i + 1) σ₁))
    (h0 : I 0 σ) :
    ∃ σN, I n σN ∧ execAt p c (.forN x bd (Stmt.block ss)) σ = .ok (σN.setLocal x (.u32 (UInt32.ofNat n)), .normal) := by
  obtain ⟨σN, hN, hl⟩ := forLoop_inv (body := execAt p c (Stmt.block ss)) (x := x) (N := n) I
    (fun i σ hi h => by
      obtain ⟨σ₁, o, hb', rfl, h₁⟩ := hstep i σ hi h
      exact ⟨σ₁, hb', h₁⟩) n 0 σ (by omega) h0
  exact ⟨σN, hN, by rw [x_forN hb]; exact hl⟩

namespace Pa

variable (t : Pa)

/-- `ScanInsertMaybe`'s statements. -/
def scanSS : List Stmt :=
  [ set (lv "_n") (t.c.rpf "n")
  , set (lv "_a") (t.c.rpf "elems")
  , .forN "_i" (.var "_n") (blk [when (eq (.rd (Ptrary.at_ "_a" "_i")) (rv "row")) [set (lv "_f") (bl true)]])
  , when (lnot (rv "_f")) [call (t.c.fn "Insert") (t.c.args ++ [rv "row"])]
  , ret (lnot (rv "_f")) ]

/-- The scan: memory unchanged, `_f` whether `q` is in the array. -/
theorem scan_run {p : Program} {cc : Cl} {m : Mem} {o : Path} {A : List Path} {q : Path} (hr : t.Rep m o A)
    {loc : Env} (hpar : loc.get? "parent" = some (.ptr o)) (hrow : loc.get? "row" = some (.ptr q))
    (hn : (loc.get? "_n").isSome) (hi : (loc.get? "_i").isSome) (ha : (loc.get? "_a").isSome)
    (hf : loc.get? "_f" = some (.bool false)) :
    ∃ loc', (∀ ks Q, Ex p cc ks (m.toStore loc') Q → Ex p cc (t.scanSS.take 3 ++ ks) (m.toStore loc) Q) ∧
      (∀ ks, Tp p cc ks (m.toStore loc') → Tp p cc (t.scanSS.take 3 ++ ks) (m.toStore loc)) ∧
      loc'.get? "_f" = some (.bool (decide (q ∈ A))) ∧ loc'.get? "parent" = some (.ptr o) ∧
      loc'.get? "row" = some (.ptr q) := by
  have hnN := t.rep_n hr
  have hl := t.rep_len hr
  obtain ⟨wn, hwn⟩ := Option.isSome_iff_exists.mp hn
  obtain ⟨wa, hwa⟩ := Option.isSome_iff_exists.mp ha
  have hx1 := x_set_var (p := p) (c := cc) (m := m) hwn (ev_pq hpar hnN)
  generalize hl1 : loc.set "_n" (.u32 (UInt32.ofNat A.length)) = loc1 at hx1
  have h1 : ∀ y, y ≠ "_n" → loc1.get? y = loc.get? y := fun y hy => by rw [← hl1, Env.get?_set_ne _ hy]
  have h1n : loc1.get? "_n" = some (.u32 (UInt32.ofNat A.length)) := by rw [← hl1, Env.get?_set_self, hwn]; rfl
  obtain ⟨vE, hvE⟩ := Option.isSome_iff_exists.mp (show (rdP m o t.eE).isSome by
    obtain ⟨mx, -, -, hc, -⟩ := hr
    rcases hc with ⟨-, h⟩ | ⟨-, b, h, -⟩ <;> rw [h] <;> rfl)
  have hx2 := x_set_var (p := p) (c := cc) (m := m) (loc := loc1) (x := "_a")
    (by rw [h1 "_a" (by decide)]; exact hwa) (ev_pq (by rw [h1 "parent" (by decide)]; exact hpar) hvE)
  generalize hl2 : loc1.set "_a" vE = loc2 at hx2
  have h2 : ∀ y, y ≠ "_a" → loc2.get? y = loc1.get? y := fun y hy => by rw [← hl2, Env.get?_set_ne _ hy]
  have h2a : loc2.get? "_a" = some vE := by rw [← hl2, Env.get?_set_self, h1 "_a" (by decide), hwa]; rfl
  have h2n : loc2.get? "_n" = some (.u32 (UInt32.ofNat A.length)) := by rw [h2 _ (by decide)]; exact h1n
  let I : Nat → CSubset.Store → Prop := fun k σ => ∃ loc', σ = m.toStore loc' ∧
    (∀ y, y ≠ "_i" → y ≠ "_f" → loc'.get? y = loc2.get? y) ∧ (loc'.get? "_i").isSome ∧
    loc'.get? "_f" = some (.bool (decide (q ∈ A.take k)))
  obtain ⟨σN, ⟨locN, rfl, hlN, -, hfN⟩, hx3⟩ := x_forN_inv (p := p) (c := cc) (n := A.length)
    (ss := [when (eq (.rd (Ptrary.at_ "_a" "_i")) (rv "row")) [set (lv "_f") (bl true)]])
    (by rw [evalIndex_var h2n, toNat_ofNat (by omega)]) I (fun k σ hk => by
      rintro ⟨loc', rfl, hl', hi', hf'⟩
      obtain ⟨b, vs, hE, hvs, hcs⟩ := t.rep_blk hr (by omega)
      rw [hE] at hvE; cases hvE
      rw [toStore_setLocal]
      have hka : (loc'.set "_i" (.u32 (UInt32.ofNat k))).get? "_a" = some (.ptr ⟨.blk b, []⟩) := by
        rw [Env.get?_set_ne _ (by decide), hl' _ (by decide) (by decide)]; exact h2a
      have hki : (loc'.set "_i" (.u32 (UInt32.ofNat k))).get? "_i" = some (.u32 (UInt32.ofNat k)) := by
        rw [Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hi'; rw [hw]; rfl
      have hkr : (loc'.set "_i" (.u32 (UInt32.ofNat k))).get? "row" = some (.ptr q) := by
        rw [Env.get?_set_ne _ (by decide), hl' _ (by decide) (by decide), h2 _ (by decide), h1 _ (by decide)]; exact hrow
      have hkf : (loc'.set "_i" (.u32 (UInt32.ofNat k))).get? "_f" = some (.bool (decide (q ∈ A.take k))) := by
        rw [Env.get?_set_ne _ (by decide)]; exact hf'
      have hcmp : evalExpr (m.toStore (loc'.set "_i" (.u32 (UInt32.ofNat k)))) (eq (.rd (Ptrary.at_ "_a" "_i")) (rv "row")) =
          .ok (.bool (A[k] == q)) :=
        ev_bin_ok (by decide) (by decide)
          (ev_idx hka hki (by rw [← ThashC.readMem_root]; exact hvs) (by rw [toNat_ofNat (by omega)]; exact hcs k hk))
          (ev_var hkr) rfl
      have htake : q ∈ A.take (k + 1) ↔ q ∈ A.take k ∨ A[k] = q := by
        rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.mem_append, List.mem_singleton,
          eq_comm]
      refine ex_when hcmp ?_
      by_cases hkq : A[k] = q
      · simp only [hkq, beq_self_eq_true, if_true, List.cons_append, List.nil_append]
        refine ex_cons (x_set_var hkf rfl) (ex_nil ⟨rfl, _, rfl, fun y a1 a2 => ?_, ?_, ?_⟩)
        · rw [Env.get?_set_ne _ a2, Env.get?_set_ne _ a1]; exact hl' y a1 a2
        · rw [Env.get?_set_ne _ (by decide), hki]; rfl
        · rw [Env.get?_set_self, hkf]; simp [htake, hkq]
      · simp only [show (A[k] == q) = false by simpa using hkq, Bool.false_eq_true, if_false, List.nil_append]
        refine ex_nil ⟨rfl, _, rfl, fun y a1 a2 => ?_, by rw [hki]; rfl, ?_⟩
        · rw [Env.get?_set_ne _ a1]; exact hl' y a1 a2
        · rw [hkf]; simp [htake, hkq])
      ⟨loc2, rfl, fun _ _ _ => rfl, by rw [h2 _ (by decide), h1 _ (by decide)]; exact hi,
        by rw [h2 _ (by decide), h1 _ (by decide), hf]; simp⟩
  rw [toStore_setLocal] at hx3
  refine ⟨locN.set "_i" (.u32 (UInt32.ofNat A.length)), fun ks Q k => ?_, fun ks k => ?_, ?_, ?_, ?_⟩
  · exact ex_cons hx1 (ex_cons hx2 (ex_cons hx3 k))
  · exact tp_cons hx1 (tp_cons hx2 (tp_cons hx3 k))
  · rw [Env.get?_set_ne _ (by decide), hfN, List.take_length]
  · rw [Env.get?_set_ne _ (by decide), hlN _ (by decide) (by decide), h2 _ (by decide), h1 _ (by decide)]; exact hpar
  · rw [Env.get?_set_ne _ (by decide), hlN _ (by decide) (by decide), h2 _ (by decide), h1 _ (by decide)]; exact hrow

theorem scan_frame {m : Mem} {o : Path} {A : List Path} {q : Path} (hown : OwnerAt t.c o) (hr : t.Rep m o A) :
    ∃ loc, buildFrame m (Ptrary.scanInsertMaybeDef t.c) (argsV t.c o ++ [.ptr q]) = .ok loc ∧
      loc.get? "parent" = some (.ptr o) ∧ loc.get? "row" = some (.ptr q) ∧ (loc.get? "_n").isSome ∧
      (loc.get? "_i").isSome ∧ (loc.get? "_a").isSome ∧ loc.get? "_f" = some (.bool false) := by
  have hfr := frame_fnPV (c := t.c) (m := m) hown (t.rep_glob hr hown) (op := "ScanInsertMaybe") (ps := [("row", t.c.eT)])
    (r := some (.scalar .bool)) (ls := [u32L "_n", u32L "_i", Ptrary.arrL t.c "_a", boolL "_f"]) (body := t.scanSS) rfl (by
      intro ld hld
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl | rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := [.ptr q]) rfl
  refine ⟨_, hfr, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> pa_get hown

theorem scan_body : (Ptrary.scanInsertMaybeDef t.c).body = Stmt.block t.scanSS := rfl

theorem scan_split : t.scanSS = t.scanSS.take 3 ++
    [when (lnot (rv "_f")) [call (t.c.fn "Insert") (t.c.args ++ [rv "row"])], ret (lnot (rv "_f"))] := rfl

/-- **`ScanInsertMaybe(o, q)`**, `unique:N`, `q` in the array: `false`; nothing
is written. -/
theorem scanInsertMaybe_in {p : Program}
    (hlk : lookupFun p (t.c.fn "ScanInsertMaybe") = .ok (Ptrary.scanInsertMaybeDef t.c))
    {m : Mem} {o : Path} {A : List Path} {q : Path} (hown : OwnerAt t.c o) (hr : t.Rep m o A) (hq : q ∈ A) (d : Nat) :
    callAt p d m (t.c.fn "ScanInsertMaybe") (argsV t.c o ++ [.ptr q]) = .ok (m, some (.bool false)) := by
  obtain ⟨loc, hfr, hpar, hrow, hn, hi, ha, hf⟩ := t.scan_frame (q := q) hown hr
  obtain ⟨loc', hx, -, hf', -, -⟩ := t.scan_run (p := p) (cc := cl p d) hr hpar hrow hn hi ha hf
  rw [decide_eq_true hq] at hf'
  obtain ⟨m', v, hc, rfl, rfl⟩ := callAt_some (P := fun m' v => v = .bool false ∧ m' = m) hlk hfr t.scan_body (by
    rw [scan_split]
    refine hx _ _ (ex_when (ev_lnot (ev_var hf')) ?_)
    simp only [Bool.not_true, Bool.false_eq_true, if_false, List.nil_append]
    exact ex_ret (x_ret_some (ev_lnot (ev_var hf'))) ⟨_, rfl, rfl, rfl⟩)
  exact hc

/-- **`ScanInsertMaybe(o, q)`**, `unique:N`, `q` not in the array: `Insert`'s
trap, or `true` with `Insert`'s effect. -/
theorem scanInsertMaybe_spec (hv : t.Valid) {p : Program}
    (hlk : lookupFun p (t.c.fn "ScanInsertMaybe") = .ok (Ptrary.scanInsertMaybeDef t.c))
    (hlkI : lookupFun p (t.c.fn "Insert") = .ok (Ptrary.insertDef t.c t.uniq))
    (hlkR : lookupFun p (t.c.fn "Reserve") = .ok (Ptrary.reserveDef t.c)) (hu : t.uniq = false)
    {m : Mem} {o : Path} {A : List Path} {q : Path} (hown : OwnerAt t.c o) (hr : t.Rep m o A) (hf : m.Fresh)
    (hq : q ∉ A) (hcap : A.length + 1 ≤ 2 ^ 29) (d : Nat) :
    (∃ k, callAt p (d + 2) m (t.c.fn "ScanInsertMaybe") (argsV t.c o ++ [.ptr q]) = .error (.trap k) ∧
      ∀ mx0 : UInt32, rdP m o t.mX = some (.u32 mx0) → mx0.toNat < A.length + 1) ∨
    ∃ m', callAt p (d + 2) m (t.c.fn "ScanInsertMaybe") (argsV t.c o ++ [.ptr q]) = .ok (m', some (.bool true)) ∧
      t.Rep m' o (A ++ [q]) ∧ PWrites (t.opW m o (· = q)) m m' ∧ m'.Fresh ∧
      (∀ b', rdP m' o t.eE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
      ∀ mx0 : UInt32, rdP m o t.mX = some (.u32 mx0) → A.length + 1 ≤ mx0.toNat → rdP m' o t.mX = rdP m o t.mX := by
  obtain ⟨loc, hfr, hpar, hrow, hn, hi, ha, hf0⟩ := t.scan_frame (q := q) hown hr
  obtain ⟨loc', hx, hxt, hf', hpar', hrow'⟩ := t.scan_run (p := p) (cc := cl p (d + 2)) hr hpar hrow hn hi ha hf0
  rw [decide_eq_false hq] at hf'
  have hargs := args_lit (m := m) (loc := loc') hown hpar' (rv "row") (ev_var hrow')
  rcases t.insert_spec hv hlkI hlkR hown hr hf (fun h => by rw [hu] at h; cases h) hcap d with
    ⟨k, hc, hfew⟩ | ⟨m', hc, hP⟩
  · left
    obtain ⟨k', hc'⟩ := callAt_tp hlk hfr t.scan_body (by
      rw [scan_split]
      refine hxt _ (tp_when (ev_lnot (ev_var hf')) ?_)
      simp only [Bool.not_false, if_true, List.cons_append, List.nil_append]
      exact tp_call hargs hc)
    exact ⟨k', hc', hfew⟩
  · right
    obtain ⟨m'', v, hc', rfl, rfl⟩ := callAt_some (P := fun m'' v => v = .bool true ∧ m'' = m') hlk hfr t.scan_body (by
      rw [scan_split]
      refine hx _ _ (ex_when (ev_lnot (ev_var hf')) ?_)
      simp only [Bool.not_false, if_true, List.cons_append, List.nil_append]
      refine ex_call hargs hc ?_
      exact ex_ret (x_ret_some (ev_lnot (ev_var hf'))) ⟨_, rfl, rfl, rfl⟩)
    exact ⟨m'', hc', hP⟩

/-- **Zero is the empty array**: `elems` `NULL`, `n` and `max` `0` (the same
owner fields as `Tary`'s). -/
theorem rep_zero {m : Mem} {o : Path} (h : Empty.ZeroOn m o (Empty.taryZ t.c)) : t.Rep m o [] :=
  ⟨0, h.rd (z := .zero) (by simp [Empty.taryZ, Tary.nF]), h.rd (z := .zero) (by simp [Empty.taryZ, Tary.mF]),
    Or.inl ⟨rfl, h.rd (z := .null) (by simp [Empty.taryZ, Tary.eF])⟩, Nat.le_refl _, by decide,
    fun _ => ⟨List.nodup_nil, (fun r h => by cases h), fun a c ha hc => by
      rcases ha with rfl | h
      · rcases hc with rfl | h
        · exact Sep.refl _
        · cases h
      · cases h⟩⟩

/-- What `Rep` reads: the owner's fields, the rows' flags, the block. -/
def repFp (m : Mem) (o : Path) (A : List Path) (r : Path) : Prop :=
  (∃ f ∈ t.parFields, r = fldPath o f) ∨ (∃ x ∈ A, r = fldPath x t.inl) ∨ t.blkW m o r

/-- **`Rep` reads only `repFp`.** -/
theorem rep_frame {m m' : Mem} {o : Path} {A : List Path} (hr : t.Rep m o A)
    (hag : ∀ r, t.repFp m o A r → readMem m' r = readMem m r) : t.Rep m' o A := by
  obtain ⟨hb, huq⟩ := (t.rep_base).mp hr
  refine (t.rep_base).mpr ⟨t.base_frame hb (fun f hf => hag _ (Or.inl ⟨f, hf, rfl⟩))
    (fun b hE => hag _ (Or.inr (Or.inr ⟨b, hE, rfl⟩))), fun hu => ?_⟩
  obtain ⟨hnd, hfl, hsep⟩ := huq hu
  exact ⟨hnd, fun x hx => by
    show readMem m' (fldPath x t.inl) = _
    rw [hag _ (Or.inr (Or.inl ⟨x, hx, rfl⟩))]; exact hfl x hx, hsep⟩

end Pa

end Amcc.Gen.PtraryC
