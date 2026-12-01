import Amcc.Gen.OhashIns1

/-!
# The open `Thash`: `InsertMaybe`, up to its `Reserve`

`InsertMaybe(row)` on a row not yet in: store its hash, `Reserve(1)`, probe
(`OhashProbe.probe_loop`) from its home slot. A row of the key: `false`, the
set unchanged. An empty slot: the row goes there with its hash, flagged,
counted (`OhashIns1.ins_final`): `true`, the memory holds `q :: rs`.

`Reserve` is proved in `Amcc/Gen/OhashGrow.lean`; here what it does is a
hypothesis, `reserveOut` (its call specification's conclusion, verbatim), so
`insertMaybe_core` is the whole function with `Reserve` cited by its
statement. `insertMaybe_spec` and `insertMaybe_reserved`
(`Amcc/Gen/OhashInsertSpec.lean`) apply it to `reserve_spec`.

That a row is outside the slot array follows from its stored-hash field
being no slot record's field (`hv_not_slot`, `out_slots`, by
`Amcc.Logic.fld_not_elemarr`), so the hypotheses are the chained table's.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.OhashC

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.RbtreeC (encPtr decKey key_eq)
open Amcc.Gen.Rbtree (SepOn)
open Amcc.Gen.ThashC (hashV band_mask hash_call overlaps_root_ne)
open Amcc.Gen.Ohash (wrap dist slot HashOK)

theorem Ins.wrP_al_ah (m : Mem) (q : Path) (f : Ident) (w : Value) :
    (wrP m q f w).al = m.al ∧ (wrP m q f w).ah = m.ah := by
  unfold wrP
  split
  · rename_i σ h
    simp only [Store.writePath] at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h
        cases (fldPath q f).root <;> simp [Store.setRoot, Store.toMem, Mem.toStore]
  · exact ⟨rfl, rfl⟩

namespace Oh

variable (t : Oh)

/-- A generated field's stored hash (`<xf>_hashval`) is not a slot record's
field (`_row`, `_hash`). -/
theorem hv_not_slot : t.hv ∉ slotNames := by
  intro h
  simp only [slotNames, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h <;>
  · have := congrArg String.length h
    simp [Ohash.hashF, FieldCtx.xfN, Ohash.rowF, Ohash.hcF] at this
    have h1 : (toString "_").length = 1 := rfl
    have h2 : (toString "hashval").length = 7 := rfl
    have h3 : "_row".length = 4 := rfl
    have h4 : "_hash".length = 5 := rfl
    omega

/-- **What `Reserve(o, k)` does**: its call specification's conclusion
(`OhashGrow`'s `reserve_spec`), on memory `m` holding `rs`. -/
def reserveOut (p : Program) (d : Nat) (m : Mem) (o : Path) (rs : List Path) (k : UInt32) : Prop :=
  (∃ kt nb', callAt p (d + 1) m (t.c.fn "Reserve") (argsV t.c o ++ [.u32 k]) = .error (.trap kt) ∧
      m.al.grant m.ah ⟨.strct (Ohash.slotS t.c), some nb'⟩ = false ∧
      ∀ S0 : UInt32, rdP m o t.sN = some (.u32 S0) → S0.toNat < 2 * (rs.length + k.toNat)) ∨
    ∃ m', callAt p (d + 1) m (t.c.fn "Reserve") (argsV t.c o ++ [.u32 k]) = .ok (m', none) ∧ t.Rep m' o rs ∧
      (∃ S, rdP m' o t.sN = some (.u32 (UInt32.ofNat S)) ∧ 2 * (rs.length + k.toNat) ≤ S ∧ S ≤ 2 ^ 30) ∧
      PWrites (t.opW m o (· ∈ rs)) m m' ∧ m'.Fresh ∧
      (∀ b', rdP m' o t.sE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
      ∀ S0 : UInt32, rdP m o t.sN = some (.u32 S0) → 2 * (rs.length + k.toNat) ≤ S0.toNat → m' = m

/-- The block the owner points at is a slot array, outside every row. -/
theorem rep_slots {m : Mem} {o : Path} {rs : List Path} (hr : t.Rep m o rs) {b : Nat}
    (hb : rdP m o t.sE = some (.ptr ⟨.blk b, []⟩)) : ∃ S, Slots m b S := by
  obtain ⟨S, T, -, -, hcase, -⟩ := hr
  rcases hcase with ⟨-, h, -⟩ | ⟨-, b', h, -, -, hsl, -⟩
  · rw [h] at hb; cases hb
  · rw [h] at hb; cases hb; exact ⟨S, hsl⟩

theorem rep_rows_blk {m : Mem} {o : Path} {rs : List Path} (hr : t.Rep m o rs) {b : Nat}
    (hb : rdP m o t.sE = some (.ptr ⟨.blk b, []⟩)) : ∀ x ∈ rs, x.root ≠ .blk b := by
  obtain ⟨S, T, -, -, hcase, -⟩ := hr
  rcases hcase with ⟨-, h, -⟩ | ⟨-, b', h, -, -, -, -, hrb, -⟩
  · rw [h] at hb; cases hb
  · rw [h] at hb; cases hb; exact hrb

/-- An object whose stored-hash field can be read is outside the slot array. -/
theorem out_slots {m : Mem} {o : Path} {rs : List Path} (hr : t.Rep m o rs) (hsn : t.hv ∉ slotNames) {b : Nat}
    (hb : rdP m o t.sE = some (.ptr ⟨.blk b, []⟩)) {x : Path} (hx : (rdP m x t.hv).isSome) : x.root ≠ .blk b := by
  obtain ⟨S, vs, hvs, -, hel⟩ := t.rep_slots hr hb
  exact fld_not_elemarr hvs hel hx hsn

/-- **A field outside an operation's footprint keeps its value.** -/
theorem opW_keep {m m' : Mem} {o : Path} {S : Path → Prop} (hpw : PWrites (t.opW m o S) m m') {x : Path} {f : Ident}
    (hs : (rdP m x f).isSome) (hrow : ∀ a, S a → Sep a x ∧ (a = x → f ∉ t.wFields))
    (hown : Sep o x ∧ (o = x → f ∉ t.parFields))
    (hblk : ∀ b, rdP m o t.sE = some (.ptr ⟨.blk b, []⟩) → x.root ≠ .blk b) : rdP m' x f = rdP m x f :=
  ThashC.keep_fld hpw hs (fun w hw => by
    rcases hw with ⟨g, hg, rfl⟩ | ⟨a, g, ha, hg, rfl⟩ | ⟨b, hb, rfl⟩
    · exact ThashC.fld_nov hown.1 (fun e h' => hown.2 e (h' ▸ hg))
    · exact ThashC.fld_nov (hrow a ha).1 (fun e h' => (hrow a ha).2 e (h' ▸ hg))
    · exact ThashC.root_nov (hblk b hb))

/-- `InsertMaybe`'s statements under its test. -/
def insSS : List Stmt :=
  [ callTo "_h" (t.c.fn "Hash") [rf "row" t.key]
  , set (fx "row" (Ohash.hashF t.c)) (rv "_h")
  , when (le (t.c.rpf "slots_n") (add (t.c.rpf "n") (t.c.rpf "n"))) [call (t.c.fn "Reserve") (t.c.args ++ [u32l 1])]
  , set (lv "_m") (sub (t.c.rpf "slots_n") (u32l 1))
  , set (lv "_s") (t.c.rpf "slots")
  , set (lv "_i") (.bin .band (rv "_h") (rv "_m"))
  , set (lv "_e") (.rd (Ohash.rowAt "_s" "_i"))
  , set (lv "_bd") (add (t.c.rpf "n") (u32l 1))
  , loopW "_it" (.var "_bd") (Ohash.probeG t.c t.key "_h" (rf "row" t.key)) Ohash.stepSS
  , when (notNull "_e" t.c.elem) [set (lv "_ret") (bl false)]
  , when (rv "_ret")
    [ set (Ohash.rowAt "_s" "_i") (rv "row")
    , set (Ohash.hcAt "_s" "_i") (rv "_h")
    , set (fx "row" (Ohash.inF t.c)) (bl true)
    , set (t.c.pf "n") (add (t.c.rpf "n") (u32l 1)) ] ]

def insertSS : List Stmt :=
  [ set (lv "_ret") (bl true), when (lnot (rf "row" (Ohash.inF t.c))) t.insSS, ret (rv "_ret") ]

theorem insertMaybe_body : (Ohash.insertMaybeDef t.c t.key).body = Stmt.block t.insertSS := rfl

def insLs : List LocalDef :=
  [boolL "_ret", u32L "_h", u32L "_m", u32L "_i", u32L "_it", u32L "_bd", Ohash.slotsL t.c "_s", ptrL "_e" t.c.elem]

theorem ex_when_res {p : Program} {d : Nat} {m m' : Mem} {loc : Env} {cond : Expr} {b : Bool}
    {f : Ident} {args : List Expr} {vs : List Value} {ks : List Stmt} {Q : CSubset.Store → Outcome → Prop}
    (hc : evalExpr (m.toStore loc) cond = .ok (.bool b))
    (ha : args.mapM (evalExpr (m.toStore loc)) = .ok vs)
    (hf : callAt p d m f vs = .ok (m', none))
    (hskip : b = false → m' = m)
    (k : Ex p (cl p (d + 1)) ks (m'.toStore loc) Q) :
    Ex p (cl p (d + 1)) (when cond [call f args] :: ks) (m.toStore loc) Q := by
  refine ex_when hc ?_
  cases b
  · simp only [Bool.false_eq_true, if_false, List.nil_append]; rw [← hskip rfl]; exact k
  · simp only [if_true, List.cons_append]; exact ex_call (d := d) ha hf k

end Oh

end Amcc.Gen.OhashC
