import Amcc.Gen.Ccmp
import Amcc.Gen.BitfldProof

/-!
# A ctype's comparison and hash: the call specifications (card `t5c`)

A row of a `ccmp` ctype (`Amcc/Gen/Ccmp.lean`) at path `q` holds the
numbers `xs`, one per field, when `At m q fs xs`: field `i` reads
`ofN tᵢ xsᵢ` and `xsᵢ` fits its type. On those lists:

* `cmpL xs ys`: `0`, `1` or `2` — the first field that differs decides;
  `1` when none does.
* `ltL xs ys`: the strict lexicographic order.
* `hashL h xs`: the fields mixed into `h` in order (`mixN`).

The laws: `cmpL` is `1` exactly when the lists are equal (`cmpL_one`), `0`
exactly when `ltL xs ys` (`cmpL_zero`), `2` exactly when `ltL ys xs`
(`cmpL_two`); `ltL` is irreflexive, transitive and total on lists of one
length (`ltL_irrefl`, `ltL_trans`, `ltL_total`), so it is a strict total
order. The call specifications say each emitted function computes its model:
`Cmp` is `cmpL`, `Eq` is `xs = ys`, `Lt` is `ltL`, `Min`/`Max` are the
pointer `ltL` chooses, `Hash` is `hashL`; `Update`, `UpdateMin`,
`UpdateMax` leave `lhs` holding `rhs`'s fields when they say so
(`wrAll`), and the memory as it was otherwise. With `Sep lhs rhs` (the same
row, or two rows apart) for the writers.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.Ccmp

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.Bitfld (ofN fbits cast_ofN ev_castB)

/-! ## The model -/

/-- The three-way comparison of two lists of numbers. -/
def cmpL : List Nat → List Nat → Nat
  | x :: xs, y :: ys => if x < y then 0 else if y < x then 2 else cmpL xs ys
  | _, _ => 1

/-- The strict lexicographic order. -/
def ltL : List Nat → List Nat → Bool
  | x :: xs, y :: ys => decide (x < y) || (x == y && ltL xs ys)
  | _, _ => false

/-- One field mixed into the hash. -/
def mixN (h : UInt32) (x : Nat) : UInt32 :=
  (((h.toUInt64 ^^^ x.toUInt64) * 0x9E3779B97F4A7C15) >>> 32).toUInt32

/-- The fields mixed into `h`, in order. -/
def hashL (h : UInt32) : List Nat → UInt32
  | [] => h
  | x :: xs => hashL (mixN h x) xs

/-! ## The laws -/

theorem cmpL_one : ∀ {xs ys : List Nat}, xs.length = ys.length → (cmpL xs ys = 1 ↔ xs = ys)
  | [], [], _ => by simp [cmpL]
  | x :: xs, y :: ys, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [cmpL, List.cons.injEq]
    by_cases h1 : x < y
    · simp [h1]; omega
    · by_cases h2 : y < x
      · simp [h1, h2]; omega
      · simp only [h1, h2, if_false]; rw [cmpL_one h]; constructor
        · intro e; exact ⟨by omega, e⟩
        · intro e; exact e.2
  | [], _ :: _, h | _ :: _, [], h => by simp at h

theorem cmpL_zero : ∀ {xs ys : List Nat}, cmpL xs ys = 0 ↔ ltL xs ys = true
  | [], _ => by simp [cmpL, ltL]
  | _ :: _, [] => by simp [cmpL, ltL]
  | x :: xs, y :: ys => by
    simp only [cmpL, ltL]
    by_cases h1 : x < y
    · simp [h1]
    · by_cases h2 : y < x
      · simp [h1, h2]; omega
      · have : x = y := by omega
        subst this; simp [cmpL_zero]

theorem cmpL_two : ∀ {xs ys : List Nat}, cmpL xs ys = 2 ↔ ltL ys xs = true
  | [], _ => by simp [cmpL, ltL]
  | _ :: _, [] => by simp [cmpL, ltL]
  | x :: xs, y :: ys => by
    simp only [cmpL, ltL]
    by_cases h1 : x < y
    · simp [h1]; omega
    · by_cases h2 : y < x
      · simp [h1, h2]
      · have : x = y := by omega
        subst this; simp [cmpL_two]

theorem cmpL_le : ∀ (xs ys : List Nat), cmpL xs ys ≤ 2
  | x :: xs, y :: ys => by
    simp only [cmpL]; split
    · omega
    · split
      · omega
      · exact cmpL_le xs ys
  | [], _ => by simp [cmpL]
  | _ :: _, [] => by simp [cmpL]

theorem ltL_irrefl : ∀ (xs : List Nat), ltL xs xs = false
  | [] => rfl
  | x :: xs => by simp [ltL, ltL_irrefl xs]

theorem ltL_trans : ∀ {xs ys zs : List Nat}, ltL xs ys = true → ltL ys zs = true → ltL xs zs = true
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
    simp only [ltL, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h1 h2 ⊢
    rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨rfl, h2⟩
    · exact Or.inl (by omega)
    · exact Or.inl h1
    · exact Or.inl h2
    · exact Or.inr ⟨rfl, ltL_trans h1 h2⟩
  | [], _, _, h, _ => by simp [ltL] at h
  | _ :: _, [], _, h, _ => by simp [ltL] at h
  | _ :: _, _ :: _, [], _, h => by simp [ltL] at h

theorem ltL_total : ∀ {xs ys : List Nat}, xs.length = ys.length → xs = ys ∨ ltL xs ys = true ∨ ltL ys xs = true
  | [], [], _ => Or.inl rfl
  | x :: xs, y :: ys, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [ltL, List.cons.injEq, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
    by_cases h1 : x < y
    · exact Or.inr (Or.inl (Or.inl h1))
    · by_cases h2 : y < x
      · exact Or.inr (Or.inr (Or.inl h2))
      · have e : x = y := by omega
        rcases ltL_total h with h3 | h3 | h3
        · exact Or.inl ⟨e, h3⟩
        · exact Or.inr (Or.inl (Or.inr ⟨e, h3⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨e.symm, h3⟩))
  | [], _ :: _, h | _ :: _, [], h => by simp at h

theorem ltL_asymm {xs ys : List Nat} (h : ltL xs ys = true) : ltL ys xs = false := by
  cases e : ltL ys xs
  · rfl
  · have := ltL_trans h e; rw [ltL_irrefl] at this; cases this

/-! ## The row in memory -/

/-- Row `q` holds the numbers `xs`, one per field. -/
def At (m : Mem) (q : Path) : List (Ident × ScalarTy) → List Nat → Prop
  | [], [] => True
  | (f, t) :: fs, x :: xs => rdP m q f = some (ofN t x) ∧ x < 2 ^ fbits t ∧ At m q fs xs
  | _, _ => False

theorem At.length : ∀ {m : Mem} {q : Path} {fs : List (Ident × ScalarTy)} {xs : List Nat}, At m q fs xs →
    xs.length = fs.length
  | _, _, [], [], _ => rfl
  | _, _, (_, _) :: _, _ :: _, h => by simp only [List.length_cons]; rw [At.length h.2.2]
  | _, _, [], _ :: _, h | _, _, _ :: _, [], h => by simp [At] at h

/-- `lhs`'s fields made `ys`, one write per field. -/
def wrAll (m : Mem) (q : Path) : List (Ident × ScalarTy) → List Nat → Mem
  | (f, t) :: fs, y :: ys => wrAll (wrP m q f (ofN t y)) q fs ys
  | _, _ => m

/-- What the checker guarantees: the fields have distinct names. -/
def Cc.Valid (cc : Cc) : Prop := (cc.fs.map Prod.fst).Nodup

instance (cc : Cc) : Decidable cc.Valid := by unfold Cc.Valid; infer_instance

/-! ## The expressions -/

section expr
variable {m : Mem} {loc : Env}

theorem fbits_le (t : ScalarTy) : fbits t ≤ 64 := by cases t <;> simp [fbits, Dmmeta.bitfldBits]

theorem lt64 {t : ScalarTy} {x : Nat} (h : x < 2 ^ fbits t) : x < 2 ^ 64 :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (fbits_le t))

theorem ev_fv {x f : Ident} {q : Path} {t : ScalarTy} {v : Nat} (hx : loc.get? x = some (.ptr q))
    (hf : rdP m q f = some (ofN t v)) (hv : v < 2 ^ fbits t) :
    evalExpr (m.toStore loc) (fv x f) = .ok (.u64 v.toUInt64) :=
  (ev_castB (ev_pq hx hf)).trans (cast_ofN .u64 hv)

theorem u64_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    evalBin .lt (.u64 a.toUInt64) (.u64 b.toUInt64) = .ok (.bool (decide (a < b))) := by
  simp only [evalBin, Except.ok.injEq, Value.bool.injEq, decide_eq_decide]
  rw [UInt64.lt_iff_toNat_lt]; simp [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem u64_eq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    evalBin .eq (.u64 a.toUInt64) (.u64 b.toUInt64) = .ok (.bool (a == b)) := by
  simp only [evalBin, Except.ok.injEq, Value.bool.injEq]
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]
  constructor
  · intro h; have := congrArg UInt64.toNat h; simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
  · intro h; rw [h]

theorem ev_lor {a b : Expr} {x y : Bool} (ha : evalExpr (m.toStore loc) a = .ok (.bool x))
    (hb : evalExpr (m.toStore loc) b = .ok (.bool y)) :
    evalExpr (m.toStore loc) (.bin .lor a b) = .ok (.bool (x || y)) := by
  cases x <;> simp only [evalExpr, ha, hb, bind, Except.bind] <;> rfl

theorem ev_land {a b : Expr} {x y : Bool} (ha : evalExpr (m.toStore loc) a = .ok (.bool x))
    (hb : evalExpr (m.toStore loc) b = .ok (.bool y)) :
    evalExpr (m.toStore loc) (.bin .land a b) = .ok (.bool (x && y)) := by
  cases x <;> simp only [evalExpr, ha, hb, bind, Except.bind] <;> rfl

theorem ev_condE {c a b : Expr} {x : Bool} {va vb : Value} (hc : evalExpr (m.toStore loc) c = .ok (.bool x))
    (ha : evalExpr (m.toStore loc) a = .ok va) (hb : evalExpr (m.toStore loc) b = .ok vb) :
    evalExpr (m.toStore loc) (.cond c a b) = .ok (if x then va else vb) := by
  cases x <;> simp only [evalExpr, hc, ha, hb, bind, Except.bind] <;> rfl

variable {a b : Ident} {qa qb : Path} (ha : loc.get? a = some (.ptr qa)) (hb : loc.get? b = some (.ptr qb))
include ha hb

/-- **`cmpE` computes `cmpL`.** -/
theorem ev_cmpE : ∀ {fs : List (Ident × ScalarTy)} {xs ys : List Nat}, At m qa fs xs → At m qb fs ys →
    evalExpr (m.toStore loc) (cmpE a b fs) = .ok (.u8 (cmpL xs ys).toUInt8)
  | [], [], [], _, _ => rfl
  | (f, t) :: fs, x :: xs, y :: ys, ⟨hx, hxl, hxs⟩, ⟨hy, hyl, hys⟩ => by
    have e1 := ev_bin_ok (by decide) (by decide) (ev_fv ha hx hxl) (ev_fv hb hy hyl) (u64_lt (lt64 hxl) (lt64 hyl))
    have e2 := ev_bin_ok (by decide) (by decide) (ev_fv hb hy hyl) (ev_fv ha hx hxl) (u64_lt (lt64 hyl) (lt64 hxl))
    have e3 := ev_cmpE hxs hys
    simp only [cmpE, Amcc.Gen.lt]
    rw [ev_condE e1 rfl (ev_condE e2 rfl e3)]
    simp only [cmpL]
    by_cases h1 : x < y
    · simp [h1]
    · by_cases h2 : y < x
      · simp [h1, h2]
      · simp [h1, h2]
  | [], _ :: _, _, h, _ | [], _, _ :: _, _, h | (_, _) :: _, [], _, h, _ | (_, _) :: _, _, [], _, h => by
    simp [At] at h

/-- **`eqE` computes equality.** -/
theorem ev_eqE : ∀ {fs : List (Ident × ScalarTy)} {xs ys : List Nat}, At m qa fs xs → At m qb fs ys →
    evalExpr (m.toStore loc) (eqE a b fs) = .ok (.bool (decide (xs = ys)))
  | [], [], [], _, _ => rfl
  | (f, t) :: fs, x :: xs, y :: ys, ⟨hx, hxl, hxs⟩, ⟨hy, hyl, hys⟩ => by
    have e1 := ev_bin_ok (by decide) (by decide) (ev_fv ha hx hxl) (ev_fv hb hy hyl) (u64_eq (lt64 hxl) (lt64 hyl))
    simp only [eqE, Amcc.Gen.eq, Amcc.Gen.land]
    rw [ev_land e1 (ev_eqE hxs hys)]
    by_cases hxy : x = y <;> simp [hxy]
  | [], _ :: _, _, h, _ | [], _, _ :: _, _, h | (_, _) :: _, [], _, h, _ | (_, _) :: _, _, [], _, h => by
    simp [At] at h

/-- **`ltE` computes `ltL`.** -/
theorem ev_ltE : ∀ {fs : List (Ident × ScalarTy)} {xs ys : List Nat}, At m qa fs xs → At m qb fs ys →
    evalExpr (m.toStore loc) (ltE a b fs) = .ok (.bool (ltL xs ys))
  | [], [], [], _, _ => rfl
  | (f, t) :: fs, x :: xs, y :: ys, ⟨hx, hxl, hxs⟩, ⟨hy, hyl, hys⟩ => by
    have e1 := ev_bin_ok (by decide) (by decide) (ev_fv ha hx hxl) (ev_fv hb hy hyl) (u64_lt (lt64 hxl) (lt64 hyl))
    have e2 := ev_bin_ok (by decide) (by decide) (ev_fv ha hx hxl) (ev_fv hb hy hyl) (u64_eq (lt64 hxl) (lt64 hyl))
    simp only [ltE, Amcc.Gen.lt, Amcc.Gen.eq, Amcc.Gen.land, Amcc.Gen.lor]
    rw [ev_lor e1 (ev_land e2 (ev_ltE hxs hys))]
    rfl
  | [], _ :: _, _, h, _ | [], _, _ :: _, _, h | (_, _) :: _, [], _, h, _ | (_, _) :: _, _, [], _, h => by
    simp [At] at h

end expr

/-! ## What the writers leave -/

theorem At.congr : ∀ {m m' : Mem} {q : Path} {fs : List (Ident × ScalarTy)} {xs : List Nat},
    (∀ g ∈ fs.map Prod.fst, rdP m' q g = rdP m q g) → At m q fs xs → At m' q fs xs
  | _, _, _, [], [], _, _ => trivial
  | _, _, _, (f, _) :: _, _ :: _, h, ⟨h1, h2, h3⟩ =>
    ⟨by rw [h f (by simp)]; exact h1, h2, At.congr (fun g hg => h g (by simp [hg])) h3⟩
  | _, _, _, [], _ :: _, _, h | _, _, _, _ :: _, [], _, h => by simp [At] at h

/-- A field not written keeps its value. -/
theorem wrAll_keep : ∀ {m : Mem} {q : Path} {fs : List (Ident × ScalarTy)} {ys : List Nat} {g : Ident},
    (∀ f ∈ fs.map Prod.fst, f ≠ g) → rdP (wrAll m q fs ys) q g = rdP m q g
  | _, _, [], _, _, _ => rfl
  | _, _, (_, _) :: _, [], _, _ => rfl
  | m, q, (f, t) :: fs, y :: ys, g, h => by
    simp only [wrAll]
    rw [wrAll_keep (fun f' hf' => h f' (by simp [hf']))]
    exact rdP_wrP_fld _ _ (fun e => h f (by simp) e.symm) _

/-- **`lhs` holds `ys` after the copy.** -/
theorem at_wrAll : ∀ {m : Mem} {q : Path} {fs : List (Ident × ScalarTy)} {xs ys : List Nat},
    (fs.map Prod.fst).Nodup → At m q fs xs → At m q fs ys → At (wrAll m q fs ys) q fs ys
  | _, _, [], [], [], _, _, _ => trivial
  | m, q, (f, t) :: fs, x :: xs, y :: ys, hn, ⟨hx, _, hxs⟩, ⟨_, hyl, hys⟩ => by
    simp only [List.map_cons, List.nodup_cons] at hn
    have hne : ∀ g ∈ fs.map Prod.fst, g ≠ f := fun g hg e => hn.1 (e ▸ hg)
    have hk : ∀ g ∈ fs.map Prod.fst, rdP (wrP m q f (ofN t y)) q g = rdP m q g :=
      fun g hg => rdP_wrP_fld _ _ (hne g hg) _
    have ih := at_wrAll hn.2 (At.congr hk hxs) (At.congr hk hys)
    refine ⟨?_, hyl, ih⟩
    simp only [wrAll]
    rw [wrAll_keep (fun g hg e => hne g hg e)]
    exact rdP_wrP_self (by rw [hx]; rfl) _
  | _, _, [], _ :: _, _, _, h, _ | _, _, _ :: _, [], _, _, h, _ | _, _, [], _, _ :: _, _, _, h
  | _, _, _ :: _, _, [], _, _, h => by simp [At] at h

/-- **The copy writes `lhs`'s fields and nothing else.** -/
theorem wrAll_frame : ∀ {m : Mem} {q : Path} {fs : List (Ident × ScalarTy)} {ys : List Nat} {P : Path},
    (∀ f ∈ fs.map Prod.fst, (fldPath q f).overlaps P = false) → readMem (wrAll m q fs ys) P = readMem m P
  | _, _, [], _, _, _ => rfl
  | _, _, (_, _) :: _, [], _, _ => rfl
  | m, q, (f, t) :: fs, y :: ys, P, h => by
    simp only [wrAll]
    rw [wrAll_frame (fun g hg => h g (by simp [hg])), readMem_wrP_of (h f (by simp))]

/-- `rhs` (`Sep` from `lhs`) keeps its fields through the copy. -/
theorem at_wrAll_sep : ∀ {m : Mem} {a b : Path} {fs gs : List (Ident × ScalarTy)} {ys zs : List Nat},
    Sep a b → (∀ f ∈ fs.map Prod.fst, f ∉ gs.map Prod.fst) → At m b gs zs → At (wrAll m a fs ys) b gs zs
  | _, _, _, [], _, _, _, _, _, h => h
  | _, _, _, (_, _) :: _, _, [], _, _, _, h => h
  | m, a, b, (f, t) :: fs, gs, y :: ys, zs, hs, hd, h => by
    simp only [wrAll]
    refine at_wrAll_sep hs (fun g hg => hd g (by simp [hg])) (At.congr (fun g hg => ?_) h)
    rw [rdP_wrP hs]
    have : g ≠ f := fun e => hd f (by simp) (e ▸ hg)
    simp [this]

/-! ## The bodies -/

section run
variable {p : Program} {c : Cl} {m : Mem} {loc : Env} {a b : Path}

/-- **The copy**: `lhs`'s fields made `rhs`'s. -/
theorem ex_copy (hl : loc.get? "lhs" = some (.ptr a)) (hr : loc.get? "rhs" = some (.ptr b)) (hs : Sep a b) :
    ∀ {fs : List (Ident × ScalarTy)} {xs ys : List Nat} {M : Mem} {ks : List Stmt} {Q : CSubset.Store → Outcome → Prop},
      (fs.map Prod.fst).Nodup → At M a fs xs → At M b fs ys →
      Ex p c ks ((wrAll M a fs ys).toStore loc) Q → Ex p c (copySS fs ++ ks) (M.toStore loc) Q
  | [], [], [], _, _, _, _, _, _, h => h
  | (f, t) :: fs, x :: xs, y :: ys, M, ks, Q, hn, ⟨hx, _, hxs⟩, ⟨hy, _, hys⟩, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    have hne : ∀ g ∈ fs.map Prod.fst, g ≠ f := fun g hg e => hn.1 (e ▸ hg)
    refine ex_cons (x_set_pq hl hx (ev_pq hr hy)) ?_
    refine ex_copy hl hr hs hn.2 (At.congr (fun g hg => rdP_wrP_fld _ _ (hne g hg) _) hxs)
      (At.congr (fun g hg => ?_) hys) h
    rw [rdP_wrP hs]; simp [hne g hg]
  | [], _ :: _, _, _, _, _, _, h, _, _ | [], _, _ :: _, _, _, _, _, _, h, _
  | (_, _) :: _, [], _, _, _, _, _, h, _, _ | (_, _) :: _, _, [], _, _, _, _, _, h, _ => by simp [At] at h

theorem ev_mixE {h : UInt32} {e : Expr} {y : Nat} (hh : loc.get? "_h" = some (.u32 h))
    (he : evalExpr (m.toStore loc) e = .ok (.u64 y.toUInt64)) :
    evalExpr (m.toStore loc) (mixE (rv "_h") e) = .ok (.u32 (mixN h y)) := by
  have h1 : evalExpr (m.toStore loc) (.cast .u64 (rv "_h")) = .ok (.u64 h.toUInt64) := ev_castB (ev_var hh)
  have h2 := ev_bin_ok (o := .bxor) (by decide) (by decide) h1 he rfl
  have h3 := ev_bin_ok (o := .mul) (by decide) (by decide) h2 (b := u64l 0x9E3779B97F4A7C15) rfl rfl
  have h4 := ev_bin_ok (o := .shr) (by decide) (by decide) h3 (b := u64l 32) rfl (by simp only [evalBin, evalShr]; rfl)
  exact (ev_castB h4).trans rfl

/-- **The hash loop**: `_h` ends holding `hashL h ys`. -/
theorem ex_hash (hr : loc.get? "rhs" = some (.ptr b)) :
    ∀ {fs : List (Ident × ScalarTy)} {ys : List Nat} {loc' : Env} {h : UInt32} {ks : List Stmt}
      {Q : CSubset.Store → Outcome → Prop}, At m b fs ys → loc'.get? "_h" = some (.u32 h) →
      (∀ x, x ≠ "_h" → loc'.get? x = loc.get? x) →
      Ex p c ks (m.toStore (loc'.set "_h" (.u32 (hashL h ys)))) Q → Ex p c (hashSS fs ++ ks) (m.toStore loc') Q
  | [], [], loc', h, ks, Q, _, hh, _, k => by
    simp only [hashL, env_set_self _ _ _ hh] at k; exact k
  | (f, t) :: fs, y :: ys, loc', h, ks, Q, ⟨hy, hyl, hys⟩, hh, ho, k => by
    have hr' : loc'.get? "rhs" = some (.ptr b) := by rw [ho _ (by decide)]; exact hr
    refine s_var (by rw [hh]; rfl) (ev_mixE hh (ev_fv hr' hy hyl)) ?_
    refine ex_hash hr hys (by rw [Env.get?_set_self, hh]; rfl)
      (fun x hx => by rw [Env.get?_set_ne _ hx]; exact ho x hx) ?_
    rw [Env.set_set]; exact k
  | [], _ :: _, _, _, _, _, h, _, _, _ | (_, _) :: _, [], _, _, _, _, h, _, _, _ => by simp [At] at h

end run

/-! ## The call specifications -/

variable (cc : Cc) {p : Program}

theorem frame2 {m : Mem} {a b : Path} (op : String) (r : Option ValTy) (body : List Stmt) :
    buildFrame m (cc.fn2 op r [] body) [.ptr a, .ptr b] = .ok [("lhs", .ptr a), ("rhs", .ptr b)] := rfl

theorem frame2r {m : Mem} {a b : Path} (op : String) (r : Option ValTy) (body : List Stmt) :
    buildFrame m (cc.fn2 op r [boolL "_r"] body) [.ptr a, .ptr b] =
      .ok [("lhs", .ptr a), ("rhs", .ptr b), ("_r", .bool false)] := rfl

/-- **`Cmp(lhs, rhs)`**: `cmpL xs ys` — `0` below, `1` equal, `2` above. -/
theorem cmp_spec (hlk : lookupFun p (cc.fn "Cmp") = .ok (cmpDef cc))
    {m : Mem} {a b : Path} {xs ys : List Nat}
    (ha : At m a cc.fs xs) (hb : At m b cc.fs ys) (d : Nat) :
    callAt p d m (cc.fn "Cmp") [.ptr a, .ptr b] = .ok (m, some (.u8 (cmpL xs ys).toUInt8)) :=
  callAt_ret_read hlk (frame2 cc _ _ _) rfl (ev_cmpE rfl rfl ha hb) d

/-- **`Eq(lhs, rhs)`**: whether every field is equal. -/
theorem eq_spec (hlk : lookupFun p (cc.fn "Eq") = .ok (eqDef cc))
    {m : Mem} {a b : Path} {xs ys : List Nat}
    (ha : At m a cc.fs xs) (hb : At m b cc.fs ys) (d : Nat) :
    callAt p d m (cc.fn "Eq") [.ptr a, .ptr b] = .ok (m, some (.bool (decide (xs = ys)))) :=
  callAt_ret_read hlk (frame2 cc _ _ _) rfl (ev_eqE rfl rfl ha hb) d

/-- **`Lt(lhs, rhs)`**: the strict lexicographic order. -/
theorem lt_spec (hlk : lookupFun p (cc.fn "Lt") = .ok (ltDef cc))
    {m : Mem} {a b : Path} {xs ys : List Nat}
    (ha : At m a cc.fs xs) (hb : At m b cc.fs ys) (d : Nat) :
    callAt p d m (cc.fn "Lt") [.ptr a, .ptr b] = .ok (m, some (.bool (ltL xs ys))) :=
  callAt_ret_read hlk (frame2 cc _ _ _) rfl (ev_ltE rfl rfl ha hb) d

/-- **`Min(lhs, rhs)`**: `lhs` when it is below `rhs`, else `rhs`. -/
theorem min_spec (hlk : lookupFun p (cc.fn "Min") = .ok (minDef cc))
    {m : Mem} {a b : Path} {xs ys : List Nat}
    (ha : At m a cc.fs xs) (hb : At m b cc.fs ys) (d : Nat) :
    callAt p d m (cc.fn "Min") [.ptr a, .ptr b] = .ok (m, some (.ptr (if ltL xs ys then a else b))) := by
  refine callAt_ret_read hlk (frame2 cc _ _ _) rfl ((ev_condE (ev_ltE rfl rfl ha hb) (ev_var rfl) (ev_var rfl)).trans ?_) d
  split <;> rfl

/-- **`Max(lhs, rhs)`**: `lhs` when `rhs` is below it, else `rhs`. -/
theorem max_spec (hlk : lookupFun p (cc.fn "Max") = .ok (maxDef cc))
    {m : Mem} {a b : Path} {xs ys : List Nat}
    (ha : At m a cc.fs xs) (hb : At m b cc.fs ys) (d : Nat) :
    callAt p d m (cc.fn "Max") [.ptr a, .ptr b] = .ok (m, some (.ptr (if ltL ys xs then a else b))) := by
  refine callAt_ret_read hlk (frame2 cc _ _ _) rfl ((ev_condE (ev_ltE rfl rfl hb ha) (ev_var rfl) (ev_var rfl)).trans ?_) d
  split <;> rfl

/-- A writer: copy when the condition evaluates to `β`. -/
theorem upd_run (hv : cc.Valid) {op : String} {e : Expr} {β : Bool}
    (hlk : lookupFun p (cc.fn op) = .ok (cc.fn2 op (some (.scalar .bool)) [boolL "_r"] (updBody cc e)))
    {m : Mem} {a b : Path} {xs ys : List Nat} (hs : Sep a b)
    (ha : At m a cc.fs xs) (hb : At m b cc.fs ys)
    (he : evalExpr (m.toStore [("lhs", .ptr a), ("rhs", .ptr b), ("_r", .bool false)]) e = .ok (.bool β)) (d : Nat) :
    callAt p d m (cc.fn op) [.ptr a, .ptr b] = .ok (if β then wrAll m a cc.fs ys else m, some (.bool β)) := by
  obtain ⟨m', r, h1, h2⟩ := callAt_ex (d := d) (R := fun m' r => m' = (if β then wrAll m a cc.fs ys else m) ∧ r = some (.bool β))
    hlk (frame2r cc _ _ _) rfl (by
      refine s_var rfl he ?_
      refine ex_whenB (b := β) (ev_var rfl) (fun hβ => ?_) (fun hβ => ?_)
      · subst hβ
        refine ex_copy rfl rfl hs hv ha hb ?_
        exact ex_ret (x_ret_some (ev_var rfl)) ⟨by simp, rfl⟩
      · subst hβ
        exact ex_ret (x_ret_some (ev_var rfl)) ⟨by simp, rfl⟩)
  obtain ⟨rfl, rfl⟩ := h2
  exact h1

/-- **`Update(lhs, rhs)`**: when the rows differ, `rhs`'s fields copied
into `lhs` (`wrAll`); whether they differed. -/
theorem update_spec (hv : cc.Valid) (hlk : lookupFun p (cc.fn "Update") = .ok (updateDef cc))
    {m : Mem} {a b : Path} {xs ys : List Nat} (hs : Sep a b)
    (ha : At m a cc.fs xs) (hb : At m b cc.fs ys) (d : Nat) :
    callAt p d m (cc.fn "Update") [.ptr a, .ptr b] =
      .ok (if xs ≠ ys then wrAll m a cc.fs ys else m, some (.bool (decide (xs ≠ ys)))) := by
  have := upd_run cc hv hlk hs ha hb (ev_lnot (ev_eqE rfl rfl ha hb)) d
  simp only [decide_not] at this ⊢
  by_cases h : xs = ys <;> simp_all

/-- **`UpdateMin(lhs, rhs)`**: when `rhs` is below `lhs`, its fields copied in. -/
theorem updateMin_spec (hv : cc.Valid) (hlk : lookupFun p (cc.fn "UpdateMin") = .ok (updateMinDef cc))
    {m : Mem} {a b : Path} {xs ys : List Nat} (hs : Sep a b)
    (ha : At m a cc.fs xs) (hb : At m b cc.fs ys) (d : Nat) :
    callAt p d m (cc.fn "UpdateMin") [.ptr a, .ptr b] =
      .ok (if ltL ys xs then wrAll m a cc.fs ys else m, some (.bool (ltL ys xs))) :=
  upd_run cc hv hlk hs ha hb (ev_ltE rfl rfl hb ha) d

/-- **`UpdateMax(lhs, rhs)`**: when `lhs` is below `rhs`, `rhs`'s fields copied in. -/
theorem updateMax_spec (hv : cc.Valid) (hlk : lookupFun p (cc.fn "UpdateMax") = .ok (updateMaxDef cc))
    {m : Mem} {a b : Path} {xs ys : List Nat} (hs : Sep a b)
    (ha : At m a cc.fs xs) (hb : At m b cc.fs ys) (d : Nat) :
    callAt p d m (cc.fn "UpdateMax") [.ptr a, .ptr b] =
      .ok (if ltL xs ys then wrAll m a cc.fs ys else m, some (.bool (ltL xs ys))) :=
  upd_run cc hv hlk hs ha hb (ev_ltE rfl rfl ha hb) d

/-- **`Hash(prev, rhs)`**: `rhs`'s fields mixed into `prev`, in order. -/
theorem hash_spec (hlk : lookupFun p (cc.fn "Hash") = .ok (hashDef cc)) {m : Mem} {b : Path} {ys : List Nat} (h : UInt32)
    (hb : At m b cc.fs ys) (d : Nat) :
    callAt p d m (cc.fn "Hash") [.u32 h, .ptr b] = .ok (m, some (.u32 (hashL h ys))) := by
  obtain ⟨m', r, h1, h2⟩ := callAt_ex (d := d) (R := fun m' r => m' = m ∧ r = some (.u32 (hashL h ys)))
    hlk (rfl : buildFrame m (hashDef cc) [.u32 h, .ptr b] = .ok [("prev", .u32 h), ("rhs", .ptr b), ("_h", .u32 0)])
    rfl (by
      refine s_var rfl (ev_var rfl) ?_
      refine ex_hash (b := b) (loc := [("prev", .u32 h), ("rhs", .ptr b), ("_h", .u32 0)]) rfl hb rfl (fun x hx => ?_) ?_
      · rw [Env.get?_set_ne _ hx]; rfl
      · exact ex_ret (x_ret_some (ev_var (by rw [Env.get?_set_self]; rfl))) ⟨rfl, rfl⟩)
  obtain ⟨rfl, rfl⟩ := h2
  exact h1

end Amcc.Gen.Ccmp
