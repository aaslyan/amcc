import Amcc.Gen.CcmpS
import Amcc.Gen.CcmpProof
import Amcc.Gen.FcmpProof

/-!
# A ctype's comparison with string fields, proved (card `t6b`, `fcmp`)

A row of a `ccmp` ctype with string fields (`Gen/CcmpS.lean`) holds one key
per field, `At m q fs ks`: a number for a scalar field (as `Ccmp.At`), the
string for a string field (`Smallstr.Rep`). Field by field, `c1` compares
two keys (`0`, `1`, `2`; a string by `Fcmp.cmpF`, with its case fold), and
`cmpK` is the first field's verdict that is not `1`.

The laws: `cmpK` is at most `2` (`cmpK_le`), `1` on a row and itself
(`cmpK_refl`), `2` exactly when the other way round is `0` (`cmpK_swap`),
and `0` is transitive on keys of the fields' kinds (`cmpK_trans`; `At`
gives the kinds, `At.typed`). The call specifications: `Cmp`
returns `cmpK`, `Eq` whether it is `1`, `Lt` whether it is `0`, `Min`/`Max`
the pointer it chooses; memory unchanged.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.CcmpS

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen Amcc.Gen.MemStep
open Amcc.Gen.Bitfld (ofN fbits)

/-! ## The model -/

/-- A field's key: a number, or a string. -/
inductive K where
  | n (x : Nat)
  | s (w : List UInt8)
  deriving DecidableEq, Repr

/-- One field's verdict. -/
def c1 : FK → K → K → Nat
  | .val _, .n x, .n y => if x < y then 0 else if y < x then 2 else 1
  | .str ci, .s a, .s b => Fcmp.cmpF ci a b
  | _, _, _ => 1

/-- **The comparison of two rows' keys**: the first field whose verdict is not `1`. -/
def cmpK : List (Ident × FK) → List K → List K → Nat
  | (_, k) :: fs, x :: xs, y :: ys => if c1 k x y = 1 then cmpK fs xs ys else c1 k x y
  | _, _, _ => 1

theorem c1_le (k : FK) (x y : K) : c1 k x y ≤ 2 := by
  cases k <;> cases x <;> cases y <;> simp only [c1] <;> (try split) <;> (try split) <;> (try omega)
  exact Fcmp.cmpW_le _ _

theorem cmpK_le : ∀ (fs : List (Ident × FK)) (xs ys : List K), cmpK fs xs ys ≤ 2
  | (_, k) :: fs, x :: xs, y :: ys => by
    simp only [cmpK]; split
    · exact cmpK_le fs xs ys
    · exact c1_le k x y
  | [], _, _ | _ :: _, [], _ | _ :: _, _ :: _, [] => by simp [cmpK]

theorem c1_refl (k : FK) (x : K) : c1 k x x = 1 := by
  cases k <;> cases x <;> simp [c1, Fcmp.cmpF, Fcmp.cmpW_one]

theorem cmpK_refl : ∀ (fs : List (Ident × FK)) (xs : List K), cmpK fs xs xs = 1
  | (_, k) :: fs, x :: xs => by simp [cmpK, c1_refl, cmpK_refl fs xs]
  | [], _ | _ :: _, [] => by simp [cmpK]

theorem c1_swap2 (k : FK) (x y : K) : c1 k x y = 2 ↔ c1 k y x = 0 := by
  cases k <;> cases x <;> cases y <;> simp only [c1] <;> (try decide)
  · rename_i x y
    by_cases h1 : x < y
    · have : ¬ y < x := by omega
      simp [h1, this]
    · by_cases h2 : y < x <;> simp [h1, h2]
  · exact Fcmp.cmpW_two

theorem c1_swap1 (k : FK) (x y : K) : c1 k x y = 1 ↔ c1 k y x = 1 := by
  cases k <;> cases x <;> cases y <;> simp only [c1] <;> (try decide)
  · rename_i x y
    by_cases h1 : x < y
    · have : ¬ y < x := by omega
      simp [h1, this]
    · by_cases h2 : y < x <;> simp [h1, h2]
  · simp only [Fcmp.cmpF, Fcmp.cmpW_one]; exact eq_comm

theorem cmpK_swap : ∀ (fs : List (Ident × FK)) (xs ys : List K), cmpK fs xs ys = 2 ↔ cmpK fs ys xs = 0
  | (_, k) :: fs, x :: xs, y :: ys => by
    simp only [cmpK]
    by_cases h : c1 k x y = 1
    · rw [if_pos h, if_pos ((c1_swap1 k x y).mp h)]; exact cmpK_swap fs xs ys
    · rw [if_neg h, if_neg (fun h' => h ((c1_swap1 k x y).mpr h'))]; exact c1_swap2 k x y
  | [], _, _ | _ :: _, [], _ | _ :: _, _ :: _, [] => by simp [cmpK]

/-- Keys of the fields' kinds. -/
def Typed : List (Ident × FK) → List K → Prop
  | [], [] => True
  | (_, .val _) :: fs, .n _ :: xs => Typed fs xs
  | (_, .str _) :: fs, .s _ :: xs => Typed fs xs
  | _, _ => False

theorem c1_val_trans {t : ScalarTy} {x y z : Nat} (h1 : c1 (.val t) (.n x) (.n y) ≤ 1) (h2 : c1 (.val t) (.n y) (.n z) ≤ 1) :
    (c1 (.val t) (.n x) (.n y) = 1 → c1 (.val t) (.n y) (.n z) = 1 → c1 (.val t) (.n x) (.n z) = 1) ∧
    (c1 (.val t) (.n x) (.n y) = 0 ∨ c1 (.val t) (.n y) (.n z) = 0 → c1 (.val t) (.n x) (.n z) = 0) := by
  simp only [c1] at *
  constructor
  · intro a b
    by_cases p1 : x < y <;> by_cases p2 : y < x <;> by_cases p3 : y < z <;> by_cases p4 : z < y <;>
      simp only [p1, p2, p3, p4, if_true, if_false] at a b h1 h2 <;> (try omega) <;>
      (have : ¬ x < z := by omega) <;> (have : ¬ z < x := by omega) <;> simp [*]
  · intro h
    by_cases p1 : x < y <;> by_cases p2 : y < x <;> by_cases p3 : y < z <;> by_cases p4 : z < y <;>
      simp only [p1, p2, p3, p4, if_true, if_false] at h h1 h2 <;> (try omega) <;>
      (have : x < z := by omega) <;> simp [*]

theorem c1_str_trans {ci : Bool} {a b c : List UInt8} (h1 : c1 (.str ci) (.s a) (.s b) ≤ 1) (h2 : c1 (.str ci) (.s b) (.s c) ≤ 1) :
    (c1 (.str ci) (.s a) (.s b) = 1 → c1 (.str ci) (.s b) (.s c) = 1 → c1 (.str ci) (.s a) (.s c) = 1) ∧
    (c1 (.str ci) (.s a) (.s b) = 0 ∨ c1 (.str ci) (.s b) (.s c) = 0 → c1 (.str ci) (.s a) (.s c) = 0) := by
  simp only [c1, Fcmp.cmpF] at *
  refine ⟨fun e1 e2 => ?_, fun h => ?_⟩
  · rw [Fcmp.cmpW_one] at e1 e2 ⊢; exact e1.trans e2
  · rcases (show Fcmp.cmpW (a.map (Fcmp.foldB ci)) (b.map (Fcmp.foldB ci)) = 0 ∨
        Fcmp.cmpW (a.map (Fcmp.foldB ci)) (b.map (Fcmp.foldB ci)) = 1 by omega) with e1 | e1 <;>
    rcases (show Fcmp.cmpW (b.map (Fcmp.foldB ci)) (c.map (Fcmp.foldB ci)) = 0 ∨
        Fcmp.cmpW (b.map (Fcmp.foldB ci)) (c.map (Fcmp.foldB ci)) = 1 by omega) with e2 | e2
    · exact Fcmp.cmpW_trans e1 e2
    · rw [← Fcmp.cmpW_one.mp e2]; exact e1
    · rw [Fcmp.cmpW_one.mp e1]; exact e2
    · rcases h with h | h <;> omega

/-- **`0` is transitive** on keys of the fields' kinds: with `cmpK_refl` and
`cmpK_swap`, `cmpK` is a strict weak order. -/
theorem cmpK_trans : ∀ (fs : List (Ident × FK)) {xs ys zs : List K}, Typed fs xs → Typed fs ys → Typed fs zs →
    cmpK fs xs ys = 0 → cmpK fs ys zs = 0 → cmpK fs xs zs = 0
  | [], _, _, _, _, _, _, h, _ => by simp [cmpK] at h
  | (_, .val t) :: fs, .n x :: xs, .n y :: ys, .n z :: zs, tx, ty, tz, h1, h2 => by
    simp only [cmpK] at h1 h2 ⊢
    have l1 := c1_le (.val t) (.n x) (.n y); have l2 := c1_le (.val t) (.n y) (.n z)
    by_cases a : c1 (.val t) (.n x) (.n y) = 1 <;> by_cases b : c1 (.val t) (.n y) (.n z) = 1 <;>
      simp only [a, b, if_true, if_false] at h1 h2
    · rw [if_pos ((c1_val_trans (by omega) (by omega)).1 a b)]; exact cmpK_trans fs tx ty tz h1 h2
    · rw [(c1_val_trans (by omega) (by omega)).2 (Or.inr h2)]; simp
    · rw [(c1_val_trans (by omega) (by omega)).2 (Or.inl h1)]; simp
    · rw [(c1_val_trans (by omega) (by omega)).2 (Or.inl h1)]; simp
  | (_, .str ci) :: fs, .s x :: xs, .s y :: ys, .s z :: zs, tx, ty, tz, h1, h2 => by
    simp only [cmpK] at h1 h2 ⊢
    have l1 := c1_le (.str ci) (.s x) (.s y); have l2 := c1_le (.str ci) (.s y) (.s z)
    by_cases a : c1 (.str ci) (.s x) (.s y) = 1 <;> by_cases b : c1 (.str ci) (.s y) (.s z) = 1 <;>
      simp only [a, b, if_true, if_false] at h1 h2
    · rw [if_pos ((c1_str_trans (by omega) (by omega)).1 a b)]; exact cmpK_trans fs tx ty tz h1 h2
    · rw [(c1_str_trans (by omega) (by omega)).2 (Or.inr h2)]; simp
    · rw [(c1_str_trans (by omega) (by omega)).2 (Or.inl h1)]; simp
    · rw [(c1_str_trans (by omega) (by omega)).2 (Or.inl h1)]; simp
  | (_, .val _) :: _, [], _, _, tx, _, _, _, _ | (_, .val _) :: _, .s _ :: _, _, _, tx, _, _, _, _
  | (_, .str _) :: _, [], _, _, tx, _, _, _, _ | (_, .str _) :: _, .n _ :: _, _, _, tx, _, _, _, _ => by simp [Typed] at tx
  | (_, .val _) :: _, .n _ :: _, [], _, _, ty, _, _, _ | (_, .val _) :: _, .n _ :: _, .s _ :: _, _, _, ty, _, _, _
  | (_, .str _) :: _, .s _ :: _, [], _, _, ty, _, _, _ | (_, .str _) :: _, .s _ :: _, .n _ :: _, _, _, ty, _, _, _ => by simp [Typed] at ty
  | (_, .val _) :: _, .n _ :: _, .n _ :: _, [], _, _, tz, _, _ | (_, .val _) :: _, .n _ :: _, .n _ :: _, .s _ :: _, _, _, tz, _, _
  | (_, .str _) :: _, .s _ :: _, .s _ :: _, [], _, _, tz, _, _ | (_, .str _) :: _, .s _ :: _, .s _ :: _, .n _ :: _, _, _, tz, _, _ => by simp [Typed] at tz

/-! ## The row in memory -/

/-- Row `q` holds the keys `ks`, one per field. -/
def At (m : Mem) (q : Path) : List (Ident × FK) → List K → Prop
  | [], [] => True
  | (f, .val t) :: fs, .n x :: xs => rdP m q f = some (ofN t x) ∧ x < 2 ^ fbits t ∧ At m q fs xs
  | (f, .str _) :: fs, .s w :: xs => (∃ N, Amcc.Gen.Smallstr.Rep f N m q w) ∧ At m q fs xs
  | _, _ => False

/-- A row's keys are of its fields' kinds. -/
theorem At.typed : ∀ {m : Mem} {q : Path} {fs : List (Ident × FK)} {ks : List K}, At m q fs ks → Typed fs ks
  | _, _, [], [], _ => trivial
  | _, _, (_, .val _) :: _, .n _ :: _, ⟨_, _, h⟩ => by simp only [Typed]; exact At.typed h
  | _, _, (_, .str _) :: _, .s _ :: _, ⟨_, h⟩ => by simp only [Typed]; exact At.typed h
  | _, _, [], _ :: _, h | _, _, (_, .val _) :: _, [], h | _, _, (_, .str _) :: _, [], h
  | _, _, (_, .val _) :: _, .s _ :: _, h | _, _, (_, .str _) :: _, .n _ :: _, h => by simp [At] at h

/-- The string fields' names. -/
def snames : List (Ident × FK) → List Ident
  | [] => []
  | (_, .val _) :: fs => snames fs
  | (f, .str _) :: fs => f :: snames fs

/-- What the checker guarantees: the string fields' names are distinct. -/
def Cs.Valid (cs : Cs) : Prop := (snames cs.fs).Nodup

instance (cs : Cs) : Decidable cs.Valid := by unfold Cs.Valid; infer_instance

/-- The verdicts' locals, as the calls leave them. -/
def sEnv : List (Ident × FK) → List K → List K → Env
  | (_, .val _) :: fs, _ :: xs, _ :: ys => sEnv fs xs ys
  | (f, .str ci) :: fs, .s a :: xs, .s b :: ys => (sloc f, .u8 (Fcmp.cmpF ci a b).toUInt8) :: sEnv fs xs ys
  | _, _, _ => []

/-- The verdicts' locals, zero. -/
def zEnv : List (Ident × FK) → Env
  | [] => []
  | (_, .val _) :: fs => zEnv fs
  | (f, .str _) :: fs => (sloc f, .u8 0) :: zEnv fs

/-- Every string field's verdict is in `loc`. -/
def SOk (loc : Env) : List (Ident × FK) → List K → List K → Prop
  | (_, .val _) :: fs, _ :: xs, _ :: ys => SOk loc fs xs ys
  | (f, .str ci) :: fs, .s a :: xs, .s b :: ys =>
    loc.get? (sloc f) = some (.u8 (Fcmp.cmpF ci a b).toUInt8) ∧ SOk loc fs xs ys
  | _, _, _ => True

theorem sloc_inj {f g : Ident} (h : sloc f = sloc g) : f = g := by
  simp only [sloc] at h
  have := congrArg String.toList h
  simp only [toString, String.toList_append] at this
  exact String.ext (List.append_cancel_left this)

theorem sloc_head (f : Ident) : (sloc f).toList.head? = some '_' := by
  simp only [sloc, toString, String.toList_append]; rfl

theorem sloc_ne {f : Ident} {x : Ident} (hx : x.toList.head? ≠ some '_') : sloc f ≠ x := by
  intro h; rw [← h, sloc_head] at hx; exact hx rfl

theorem get?_append_none {P R : Env} {x : Ident} (h : P.get? x = none) : (P ++ R).get? x = R.get? x := by
  induction P with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨k, w⟩ := hd
    simp only [Env.get?] at h ⊢
    split at h
    · cases h
    · simp only [List.cons_append, Env.get?]; rw [if_neg (by assumption)]; exact ih h

theorem get?_append_some {P R : Env} {x : Ident} {v : Value} (h : P.get? x = some v) : (P ++ R).get? x = some v := by
  induction P with
  | nil => cases h
  | cons hd tl ih =>
    obtain ⟨k, w⟩ := hd
    simp only [Env.get?] at h ⊢
    simp only [List.cons_append, Env.get?]
    split
    · simp_all
    · simp_all

theorem set_append_none {P R : Env} {x : Ident} {v : Value} (h : P.get? x = none) :
    (P ++ R).set x v = P ++ R.set x v := by
  induction P with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨k, w⟩ := hd
    simp only [Env.get?] at h
    split at h
    · cases h
    · simp only [List.cons_append, Env.set]; rw [if_neg (by assumption), ih h]

theorem zEnv_none {fs : List (Ident × FK)} {x : Ident} (h : ∀ f ∈ snames fs, sloc f ≠ x) : (zEnv fs).get? x = none := by
  induction fs with
  | nil => rfl
  | cons hd fs ih =>
    obtain ⟨f, k⟩ := hd
    cases k with
    | val t => exact ih (fun g hg => h g (by simp [snames, hg]))
    | str ci =>
      simp only [zEnv, Env.get?]
      rw [if_neg (h f (by simp [snames]))]
      exact ih (fun g hg => h g (by simp [snames, hg]))

/-- `x->f` as `span_cmp`'s argument, by `Fcmp.me_strOf`. -/
theorem me_str {m : Mem} {loc : Env} {x f : Ident} {o : Path} {N : Nat} {w : List UInt8}
    (hx : loc.get? x = some (.ptr o)) (hR : Amcc.Gen.Smallstr.Rep f N m o w) :
    ∃ bsf, readMem m (fldPath o f) = some (.arr (bsf.map .u8)) ∧ w.length ≤ bsf.length ∧ w.length < 4294967296 ∧
      Amcc.Gen.SpanLib.win bsf 0 w.length = w ∧ ME m loc (Fcmp.strOf x f) (.span (fldPath o f) 0 w.length) :=
  Fcmp.me_strOf ⟨"", f, false⟩ hx hR

section calls

variable {p : Program} {m : Mem} {a b : Path} {d : Nat}

/-- **The calls**: each string field's `span_cmp` into its local. -/
theorem ex_calls (hlib : lookupFun p "span_cmp" = .ok Fcmp.cmpDef) {as : List Stmt}
    {Q : CSubset.Store → Outcome → Prop} :
    ∀ (fs : List (Ident × FK)) (xs ys : List K) (P : Env),
      P.get? "lhs" = some (.ptr a) → P.get? "rhs" = some (.ptr b) →
      (∀ f ∈ snames fs, P.get? (sloc f) = none) → (snames fs).Nodup →
      At m a fs xs → At m b fs ys →
      Ex p (cl p (d + 1)) as (m.toStore (P ++ sEnv fs xs ys)) Q →
      Ex p (cl p (d + 1)) (callsSS fs ++ as) (m.toStore (P ++ zEnv fs)) Q
  | [], [], [], P, _, _, _, _, _, _, k => by simpa [sEnv, zEnv, callsSS] using k
  | (f, .val t) :: fs, .n x :: xs, .n y :: ys, P, hl, hr, hn, hd, ⟨_, _, ha⟩, ⟨_, _, hb⟩, k =>
    ex_calls hlib fs xs ys P hl hr hn hd ha hb k
  | (f, .str ci) :: fs, .s v :: xs, .s w :: ys, P, hl, hr, hn, hd, ⟨⟨Na, hRa⟩, ha⟩, ⟨⟨Nb, hRb⟩, hb⟩, k => by
    simp only [snames, List.nodup_cons] at hd
    have hnf : P.get? (sloc f) = none := hn f (by simp [snames])
    obtain ⟨bsa, h1a, h2a, h3a, h4a, h5a⟩ := me_str (m := m) (loc := P ++ zEnv ((f, .str ci) :: fs)) (x := "lhs")
      (get?_append_some hl) hRa
    obtain ⟨bsb, h1b, h2b, h3b, h4b, h5b⟩ := me_str (m := m) (loc := P ++ zEnv ((f, .str ci) :: fs)) (x := "rhs")
      (get?_append_some hr) hRb
    have hc := Fcmp.cmp_mspec (q := p) (d := d) (o := 0) (o' := 0) ci hlib h1a (by omega) h3a h1b (by omega) h3b
    rw [h4a, h4b] at hc
    simp only [callsSS, List.cons_append]
    refine ex_call_to (d := d) (by rw [get?_append_none hnf]; simp [zEnv, Env.get?]) (args3 h5a h5b (ev_lit_bool _)) hc ?_
    rw [set_append_none hnf]
    have hz : (zEnv ((f, .str ci) :: fs)).set (sloc f) (.u8 (Fcmp.cmpF ci v w).toUInt8) =
        (sloc f, .u8 (Fcmp.cmpF ci v w).toUInt8) :: zEnv fs := by simp [zEnv, Env.set]
    rw [hz, show P ++ (sloc f, Value.u8 (Fcmp.cmpF ci v w).toUInt8) :: zEnv fs =
      (P ++ [(sloc f, .u8 (Fcmp.cmpF ci v w).toUInt8)]) ++ zEnv fs by simp]
    refine ex_calls hlib fs xs ys _ (get?_append_some hl) (get?_append_some hr) (fun g hg => ?_) hd.2 ha hb ?_
    · rw [get?_append_none (hn g (by simp [snames, hg]))]
      simp only [Env.get?]
      rw [if_neg (fun e => hd.1 (by rw [sloc_inj e]; exact hg))]
    · simpa [sEnv] using k
  | [], _ :: _, _, _, _, _, _, _, h, _, _ | (_, .val _) :: _, [], _, _, _, _, _, _, h, _, _
  | (_, .str _) :: _, [], _, _, _, _, _, _, h, _, _ => by simp [At] at h
  | (_, .val _) :: _, .s _ :: _, _, _, _, _, _, _, h, _, _ | (_, .str _) :: _, .n _ :: _, _, _, _, _, _, _, h, _, _ => by
    simp [At] at h
  | [], [], _ :: _, _, _, _, _, _, _, h, _ | (_, .val _) :: _, .n _ :: _, [], _, _, _, _, _, _, h, _
  | (_, .str _) :: _, .s _ :: _, [], _, _, _, _, _, _, h, _
  | (_, .val _) :: _, .n _ :: _, .s _ :: _, _, _, _, _, _, _, h, _
  | (_, .str _) :: _, .s _ :: _, .n _ :: _, _, _, _, _, _, _, h, _ => by simp [At] at h

theorem sOk_of : ∀ (fs : List (Ident × FK)) (xs ys : List K) (P : Env),
    (∀ f ∈ snames fs, P.get? (sloc f) = none) → (snames fs).Nodup → SOk (P ++ sEnv fs xs ys) fs xs ys
  | (f, .val t) :: fs, _ :: xs, _ :: ys, P, hn, hd => sOk_of fs xs ys P hn hd
  | (f, .str ci) :: fs, .s v :: xs, .s w :: ys, P, hn, hd => by
    simp only [snames, List.nodup_cons] at hd
    refine ⟨?_, ?_⟩
    · rw [get?_append_none (hn f (by simp [snames]))]; simp [sEnv, Env.get?]
    · have := sOk_of fs xs ys (P ++ [(sloc f, .u8 (Fcmp.cmpF ci v w).toUInt8)]) (fun g hg => by
        rw [get?_append_none (hn g (by simp [snames, hg]))]
        simp only [Env.get?]
        rw [if_neg (fun e => hd.1 (by rw [sloc_inj e]; exact hg))]) hd.2
      simpa [sEnv] using this
  | [], _, _, _, _, _ => by simp [SOk]
  | (_, .val _) :: _, [], _, _, _, _ | (_, .val _) :: _, _ :: _, [], _, _, _ => by simp [SOk]
  | (_, .str _) :: _, [], _, _, _, _ | (_, .str _) :: _, _ :: _, [], _, _, _ => by simp [SOk]
  | (_, .str _) :: _, .n _ :: _, _, _, _, _ | (_, .str _) :: _, .s _ :: _, .n _ :: _, _, _, _ => by simp [SOk]

end calls

/-! ## The expressions -/

section expr

variable {m : Mem} {loc : Env} {a b : Path}

theorem ev_u8eq {x : Ident} {k : Nat} (hk : k ≤ 2) (j : Nat) (hj : j ≤ 2) (hx : loc.get? x = some (.u8 k.toUInt8)) :
    evalExpr (m.toStore loc) (eq (rv x) (Fcmp.u8l j)) = .ok (.bool (decide (k = j))) := by
  refine ev_bin_ok (by decide) (by decide) (ev_var hx) rfl ?_
  simp only [evalBin]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> rfl

/-- The scalar step's two comparisons and its equality. -/
theorem ev_scalar {f : Ident} {t : ScalarTy} {x y : Nat} (hl : loc.get? "lhs" = some (.ptr a))
    (hr : loc.get? "rhs" = some (.ptr b)) (hx : rdP m a f = some (ofN t x)) (hxl : x < 2 ^ fbits t)
    (hy : rdP m b f = some (ofN t y)) (hyl : y < 2 ^ fbits t) :
    evalExpr (m.toStore loc) (ltF false (f, .val t)) = .ok (.bool (decide (c1 (.val t) (.n x) (.n y) = 0))) ∧
    evalExpr (m.toStore loc) (ltF true (f, .val t)) = .ok (.bool (decide (c1 (.val t) (.n x) (.n y) = 2))) ∧
    evalExpr (m.toStore loc) (eqF (f, .val t)) = .ok (.bool (decide (c1 (.val t) (.n x) (.n y) = 1))) := by
  have ea := Ccmp.ev_fv hl hx hxl
  have eb := Ccmp.ev_fv hr hy hyl
  refine ⟨?_, ?_, ?_⟩
  · simp only [ltF, Bool.false_eq_true, ↓reduceIte, Amcc.Gen.lt]
    rw [ev_bin_ok (by decide) (by decide) ea eb (Ccmp.u64_lt (Ccmp.lt64 hxl) (Ccmp.lt64 hyl))]
    simp only [c1]; by_cases h1 : x < y
    · simp [h1]
    · by_cases h2 : y < x <;> simp [h1, h2]
  · simp only [ltF, ↓reduceIte, Amcc.Gen.lt]
    rw [ev_bin_ok (by decide) (by decide) eb ea (Ccmp.u64_lt (Ccmp.lt64 hyl) (Ccmp.lt64 hxl))]
    simp only [c1]; by_cases h1 : x < y
    · have : ¬ y < x := by omega
      simp [h1, this]
    · by_cases h2 : y < x <;> simp [h1, h2]
  · simp only [eqF, Amcc.Gen.eq]
    rw [ev_bin_ok (by decide) (by decide) ea eb (Ccmp.u64_eq (Ccmp.lt64 hxl) (Ccmp.lt64 hyl))]
    simp only [c1]; by_cases h1 : x < y
    · have : x ≠ y := by omega
      simp [h1, this]
    · by_cases h2 : y < x
      · have : x ≠ y := by omega
        simp [h1, h2, this]
      · have : x = y := by omega
        simp [h1, h2, this]

/-- The string step's comparisons and equality, from its local. -/
theorem ev_string {f : Ident} {ci : Bool} {v w : List UInt8}
    (hs : loc.get? (sloc f) = some (.u8 (Fcmp.cmpF ci v w).toUInt8)) :
    evalExpr (m.toStore loc) (ltF false (f, .str ci)) = .ok (.bool (decide (c1 (.str ci) (.s v) (.s w) = 0))) ∧
    evalExpr (m.toStore loc) (ltF true (f, .str ci)) = .ok (.bool (decide (c1 (.str ci) (.s v) (.s w) = 2))) ∧
    evalExpr (m.toStore loc) (eqF (f, .str ci)) = .ok (.bool (decide (c1 (.str ci) (.s v) (.s w) = 1))) := by
  have hk := Fcmp.cmpW_le (v.map (Fcmp.foldB ci)) (w.map (Fcmp.foldB ci))
  exact ⟨ev_u8eq hk 0 (by decide) hs, ev_u8eq hk 2 (by decide) hs, ev_u8eq hk 1 (by decide) hs⟩

/-- Each field's comparisons, whatever its kind. -/
theorem ev_field (hl : loc.get? "lhs" = some (.ptr a)) (hr : loc.get? "rhs" = some (.ptr b)) :
    ∀ {fk : Ident × FK} {fs : List (Ident × FK)} {x y : K} {xs ys : List K},
    At m a (fk :: fs) (x :: xs) → At m b (fk :: fs) (y :: ys) → SOk loc (fk :: fs) (x :: xs) (y :: ys) →
    (evalExpr (m.toStore loc) (ltF false fk) = .ok (.bool (decide (c1 fk.2 x y = 0))) ∧
     evalExpr (m.toStore loc) (ltF true fk) = .ok (.bool (decide (c1 fk.2 x y = 2))) ∧
     evalExpr (m.toStore loc) (eqF fk) = .ok (.bool (decide (c1 fk.2 x y = 1)))) ∧
    At m a fs xs ∧ At m b fs ys ∧ SOk loc fs xs ys
  | (f, .val t), _, .n x, .n y, _, _, ⟨hx, hxl, ha⟩, ⟨hy, hyl, hb⟩, hs =>
    ⟨ev_scalar hl hr hx hxl hy hyl, ha, hb, hs⟩
  | (f, .str ci), _, .s v, .s w, _, _, ⟨_, ha⟩, ⟨_, hb⟩, ⟨hs, hs'⟩ => ⟨ev_string hs, ha, hb, hs'⟩
  | (_, .val _), _, .s _, _, _, _, h, _, _ | (_, .str _), _, .n _, _, _, _, h, _, _ => by simp [At] at h
  | (_, .val _), _, .n _, .s _, _, _, _, h, _ | (_, .str _), _, .s _, .n _, _, _, _, h, _ => by simp [At] at h

theorem ev_cmpE (hl : loc.get? "lhs" = some (.ptr a)) (hr : loc.get? "rhs" = some (.ptr b)) :
    ∀ {fs : List (Ident × FK)} {xs ys : List K}, At m a fs xs → At m b fs ys → SOk loc fs xs ys →
      evalExpr (m.toStore loc) (cmpE fs) = .ok (.u8 (cmpK fs xs ys).toUInt8)
  | [], [], [], _, _, _ => rfl
  | fk :: fs, x :: xs, y :: ys, ha, hb, hs => by
    obtain ⟨⟨e0, e2, -⟩, ha', hb', hs'⟩ := ev_field hl hr ha hb hs
    simp only [cmpE]
    rw [Ccmp.ev_condE e0 rfl (Ccmp.ev_condE e2 rfl (ev_cmpE hl hr ha' hb' hs'))]
    obtain ⟨f, k⟩ := fk
    have := c1_le k x y
    simp only [cmpK]
    rcases (show c1 k x y = 0 ∨ c1 k x y = 1 ∨ c1 k x y = 2 by omega) with h | h | h <;> simp [h] <;> rfl
  | [], _ :: _, _, h, _, _ | [], [], _ :: _, _, h, _ => by simp [At] at h
  | _ :: _, [], _, h, _, _ => by cases ‹Ident × FK›.2 <;> simp [At] at h
  | _ :: _, _ :: _, [], _, h, _ => by cases ‹Ident × FK›.2 <;> cases ‹K› <;> simp [At] at h

theorem ev_eqE (hl : loc.get? "lhs" = some (.ptr a)) (hr : loc.get? "rhs" = some (.ptr b)) :
    ∀ {fs : List (Ident × FK)} {xs ys : List K}, At m a fs xs → At m b fs ys → SOk loc fs xs ys →
      evalExpr (m.toStore loc) (eqE fs) = .ok (.bool (decide (cmpK fs xs ys = 1)))
  | [], [], [], _, _, _ => rfl
  | fk :: fs, x :: xs, y :: ys, ha, hb, hs => by
    obtain ⟨⟨-, -, e1⟩, ha', hb', hs'⟩ := ev_field hl hr ha hb hs
    simp only [eqE, Amcc.Gen.land]
    rw [Ccmp.ev_land e1 (ev_eqE hl hr ha' hb' hs')]
    obtain ⟨f, k⟩ := fk
    simp only [cmpK]
    by_cases h : c1 k x y = 1 <;> simp [h]
  | [], _ :: _, _, h, _, _ | [], [], _ :: _, _, h, _ => by simp [At] at h
  | _ :: _, [], _, h, _, _ => by cases ‹Ident × FK›.2 <;> simp [At] at h
  | _ :: _, _ :: _, [], _, h, _ => by cases ‹Ident × FK›.2 <;> cases ‹K› <;> simp [At] at h

theorem ev_ltE (hl : loc.get? "lhs" = some (.ptr a)) (hr : loc.get? "rhs" = some (.ptr b)) (sw : Bool) :
    ∀ {fs : List (Ident × FK)} {xs ys : List K}, At m a fs xs → At m b fs ys → SOk loc fs xs ys →
      evalExpr (m.toStore loc) (ltE sw fs) = .ok (.bool (decide (cmpK fs xs ys = if sw then 2 else 0)))
  | [], [], [], _, _, _ => by cases sw <;> rfl
  | fk :: fs, x :: xs, y :: ys, ha, hb, hs => by
    obtain ⟨⟨e0, e2, e1⟩, ha', hb', hs'⟩ := ev_field hl hr ha hb hs
    simp only [ltE, Amcc.Gen.land, Amcc.Gen.lor]
    have hk := c1_le fk.2 x y
    simp only at hk
    cases sw
    · rw [Ccmp.ev_lor e0 (Ccmp.ev_land e1 (ev_ltE hl hr false ha' hb' hs'))]
      obtain ⟨f, k⟩ := fk
      simp only [cmpK]
      simp only at hk
      rcases (show c1 k x y = 0 ∨ c1 k x y = 1 ∨ c1 k x y = 2 by omega) with h | h | h <;> simp [h]
    · rw [Ccmp.ev_lor e2 (Ccmp.ev_land e1 (ev_ltE hl hr true ha' hb' hs'))]
      obtain ⟨f, k⟩ := fk
      simp only [cmpK]
      simp only at hk
      rcases (show c1 k x y = 0 ∨ c1 k x y = 1 ∨ c1 k x y = 2 by omega) with h | h | h <;> simp [h]
  | [], _ :: _, _, h, _, _ | [], [], _ :: _, _, h, _ => by simp [At] at h
  | _ :: _, [], _, h, _, _ => by cases ‹Ident × FK›.2 <;> simp [At] at h
  | _ :: _, _ :: _, [], _, h, _ => by cases ‹Ident × FK›.2 <;> cases ‹K› <;> simp [At] at h

end expr

/-! ## The call specifications -/

section specs

variable (cs : Cs) {p : Program}

theorem zEnv_fold {m : Mem} : ∀ (fs : List (Ident × FK)) (acc : Env),
    (slocals fs).foldlM
      (fun acc ld => do let v ← evalExpr (m.toStore acc) ld.init; Except.ok (acc ++ [(ld.name, v)])) acc
      = .ok (acc ++ zEnv fs)
  | [], acc => by simp [slocals, zEnv]; rfl
  | (_, .val _) :: fs, acc => by simpa [slocals, zEnv] using zEnv_fold fs acc
  | (f, .str _) :: fs, acc => by
    have ih := zEnv_fold (m := m) fs (acc ++ [(sloc f, .u8 0)])
    simp only [slocals, zEnv, List.foldlM_cons, LocalDef.zeroed, bind, Except.bind] at ih ⊢
    simp only [List.append_assoc, List.cons_append, List.nil_append] at ih
    exact ih

theorem fn2_frame {m : Mem} {a b : Path} {op : String} {r : ValTy} {e : Expr} :
    buildFrame m (fn2 cs op r e) [.ptr a, .ptr b] = .ok ([("lhs", .ptr a), ("rhs", .ptr b)] ++ zEnv cs.fs) := by
  have := zEnv_fold (m := m) cs.fs [("lhs", .ptr a), ("rhs", .ptr b)]
  simp only [buildFrame, fn2, bindParams, bind, Except.bind, pure, Except.pure] at this ⊢
  exact this

/-- The calls, then the return of `e`. -/
theorem fn2_run {op : String} {r : ValTy} {e : Expr} {res : Value} (hv : cs.Valid)
    (hlk : lookupFun p (cs.fn op) = .ok (fn2 cs op r e)) (hlib : lookupFun p "span_cmp" = .ok Fcmp.cmpDef)
    {m : Mem} {a b : Path} {xs ys : List K} (ha : At m a cs.fs xs) (hb : At m b cs.fs ys) (d : Nat)
    (he : ∀ loc, loc.get? "lhs" = some (.ptr a) → loc.get? "rhs" = some (.ptr b) → SOk loc cs.fs xs ys →
      evalExpr (m.toStore loc) e = .ok res) :
    callAt p (d + 1) m (cs.fn op) [.ptr a, .ptr b] = .ok (m, some res) := by
  have hn : ∀ f ∈ snames cs.fs, Env.get? [("lhs", .ptr a), ("rhs", .ptr b)] (sloc f) = none := by
    intro f _; simp only [Env.get?]
    rw [if_neg (sloc_ne (by decide)).symm, if_neg (sloc_ne (by decide)).symm]
  refine callAt_val hlk (fn2_frame cs) rfl ?_
  refine ex_calls (d := d) hlib cs.fs xs ys _ rfl rfl hn hv ha hb ?_
  refine ex_ret (x_ret_some (he _ (get?_append_some rfl) (get?_append_some rfl) (sOk_of _ _ _ _ hn hv))) ⟨rfl, rfl⟩

/-- **`Cmp(lhs, rhs)`**: `cmpK` of the two rows' keys — `0` below, `1`
equal, `2` above; memory unchanged. -/
theorem cmp_spec (hv : cs.Valid) (hlk : lookupFun p (cs.fn "Cmp") = .ok (cmpDef cs))
    (hlib : lookupFun p "span_cmp" = .ok Fcmp.cmpDef)
    {m : Mem} {a b : Path} {xs ys : List K} (ha : At m a cs.fs xs) (hb : At m b cs.fs ys) (d : Nat) :
    callAt p (d + 1) m (cs.fn "Cmp") [.ptr a, .ptr b] = .ok (m, some (.u8 (cmpK cs.fs xs ys).toUInt8)) :=
  fn2_run cs hv hlk hlib ha hb d (fun _ hl hr hs => ev_cmpE hl hr ha hb hs)

/-- **`Eq(lhs, rhs)`**: whether no field differs (`cmpK … = 1`). -/
theorem eq_spec (hv : cs.Valid) (hlk : lookupFun p (cs.fn "Eq") = .ok (eqDef cs))
    (hlib : lookupFun p "span_cmp" = .ok Fcmp.cmpDef)
    {m : Mem} {a b : Path} {xs ys : List K} (ha : At m a cs.fs xs) (hb : At m b cs.fs ys) (d : Nat) :
    callAt p (d + 1) m (cs.fn "Eq") [.ptr a, .ptr b] = .ok (m, some (.bool (decide (cmpK cs.fs xs ys = 1)))) :=
  fn2_run cs hv hlk hlib ha hb d (fun _ hl hr hs => ev_eqE hl hr ha hb hs)

/-- **`Lt(lhs, rhs)`**: whether `lhs` is below `rhs` (`cmpK … = 0`). -/
theorem lt_spec (hv : cs.Valid) (hlk : lookupFun p (cs.fn "Lt") = .ok (ltDef cs))
    (hlib : lookupFun p "span_cmp" = .ok Fcmp.cmpDef)
    {m : Mem} {a b : Path} {xs ys : List K} (ha : At m a cs.fs xs) (hb : At m b cs.fs ys) (d : Nat) :
    callAt p (d + 1) m (cs.fn "Lt") [.ptr a, .ptr b] = .ok (m, some (.bool (decide (cmpK cs.fs xs ys = 0)))) :=
  fn2_run cs hv hlk hlib ha hb d (fun _ hl hr hs => ev_ltE hl hr false ha hb hs)

/-- **`Min(lhs, rhs)`**: `lhs` when it is below `rhs`, else `rhs`. -/
theorem min_spec (hv : cs.Valid) (hlk : lookupFun p (cs.fn "Min") = .ok (minDef cs))
    (hlib : lookupFun p "span_cmp" = .ok Fcmp.cmpDef)
    {m : Mem} {a b : Path} {xs ys : List K} (ha : At m a cs.fs xs) (hb : At m b cs.fs ys) (d : Nat) :
    callAt p (d + 1) m (cs.fn "Min") [.ptr a, .ptr b] =
      .ok (m, some (.ptr (if cmpK cs.fs xs ys = 0 then a else b))) :=
  fn2_run cs hv hlk hlib ha hb d (fun _ hl hr hs => by
    simp only [Amcc.Gen.rv]
    rw [Ccmp.ev_condE (ev_ltE hl hr false ha hb hs) (ev_var hl) (ev_var hr)]
    by_cases h : cmpK cs.fs xs ys = 0 <;> simp [h])

/-- **`Max(lhs, rhs)`**: `lhs` when `rhs` is below it (`cmpK … = 2`), else `rhs`. -/
theorem max_spec (hv : cs.Valid) (hlk : lookupFun p (cs.fn "Max") = .ok (maxDef cs))
    (hlib : lookupFun p "span_cmp" = .ok Fcmp.cmpDef)
    {m : Mem} {a b : Path} {xs ys : List K} (ha : At m a cs.fs xs) (hb : At m b cs.fs ys) (d : Nat) :
    callAt p (d + 1) m (cs.fn "Max") [.ptr a, .ptr b] =
      .ok (m, some (.ptr (if cmpK cs.fs xs ys = 2 then a else b))) :=
  fn2_run cs hv hlk hlib ha hb d (fun _ hl hr hs => by
    simp only [Amcc.Gen.rv]
    rw [Ccmp.ev_condE (ev_ltE hl hr true ha hb hs) (ev_var hl) (ev_var hr)]
    by_cases h : cmpK cs.fs xs ys = 2 <;> simp [h])

end specs

end Amcc.Gen.CcmpS
