import Amcc.Gen.Schema
import Amcc.Gen.Calls
import Amcc.Logic.Ex
import Amcc.Gen.RbtreeC

/-!
# `xref`: inserting a row into every index, all or nothing

`<E>_XrefMaybe(row)` (`Amcc/Gen/Schema.lean`) puts a row into every index
over its element ctype whose `inscond` holds, reaching a non-root index's
owner through its `via` up-pointer; it first checks everything that could
make an insert fail — a `via` that is `NULL`, a unique key another row
already has — and returns `false` having changed nothing; otherwise it
inserts everywhere and returns `true`. `<E>_Unxref(row)` takes the row out
of every index it is in and clears the `via`s.

An element's indexes are of several reftypes, so the theorems here are
generic: each index comes with an `IxSpec` — its view, its representation,
what its insert and remove do, and which field names it reads and writes —
and the theorems compose them. A reftype provides its `IxSpec` from its own
call specifications (`Llist`, `Rbtree`, `Thash`); an element is covered when
every one of its indexes has one.

* `xrefMaybe_spec`, `unxref_spec`: the two functions, over a list of
  `Ix` (an index's spec with the call's owner, view, condition or flag, and
  `via`). What does not depend on the call is one Boolean, `staticOkB`, so a
  schema's file proves it by `rfl`; the rest are the call's hypotheses.
* An index behind a `NULL` `via` has no owner (`Ix.Live` is false): the row
  may be offered to it only while its condition is false, else `XrefMaybe`
  returns `false` having written nothing (`Blocked`).
* `condV m q e`: the value of an `inscond` on row `q` (the conditions
  `condExpr` builds read only the row's fields), and `ev_condV`.
* `NameFp S ns`: the fields named `ns` of the objects `S`; two such
  footprints do not overlap when their objects are separated and their names
  differ (`nameFp_disj`) — the **frame law across indexes**: an index's
  operation writes only its own names, so it keeps every other index's
  representation, which reads only that index's names.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.Xref

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen

/-! ## Generated local names

`XrefMaybe`'s locals are `_c<k>`, `_p<k>`, `_f<k>` for the `k`-th index;
they are distinct because `Nat.repr` is injective (`toString_inj`). -/

def digitVal (c : Char) : Nat := c.toNat - '0'.toNat
def dstep (a : Nat) (c : Char) : Nat := a * 10 + digitVal c

theorem digitVal_digitChar {d : Nat} (h : d < 10) : digitVal (Nat.digitChar d) = d := by
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem decode_core : ∀ fuel n (ds : List Char), n < fuel →
    (Nat.toDigitsCore 10 fuel n ds).foldl dstep 0 = ds.foldl dstep n
  | 0, n, ds, h => by omega
  | fuel + 1, n, ds, h => by
    simp only [Nat.toDigitsCore]
    split
    · rename_i h0
      simp only [List.foldl_cons, dstep, Nat.zero_mul, Nat.zero_add]
      rw [digitVal_digitChar (Nat.mod_lt _ (by decide))]
      have : n < 10 := by omega
      rw [Nat.mod_eq_of_lt this]
    · rename_i h0
      rw [decode_core fuel (n / 10) _ (by omega)]
      simp only [List.foldl_cons, dstep]
      rw [digitVal_digitChar (Nat.mod_lt _ (by decide))]
      congr 1
      omega

theorem decode_toDigits (n : Nat) : (Nat.toDigits 10 n).foldl dstep 0 = n := by
  simpa using decode_core (n + 1) n [] (by omega)

theorem repr_eq (n : Nat) : Nat.repr n = String.ofList (Nat.toDigits 10 n) := rfl

theorem toString_inj {a b : Nat} (h : toString a = toString b) : a = b := by
  have h' : (Nat.repr a).toList = (Nat.repr b).toList := congrArg String.toList h
  simp only [repr_eq, String.toList_ofList] at h'
  rw [← decode_toDigits a, ← decode_toDigits b, h']

theorem xk_toList (k : Nat) (s : String) : (xk k s).toList = '_' :: s.toList ++ Nat.toDigits 10 k := by
  simp only [xk, String.toList_append, toString, repr_eq, String.toList_ofList]
  rw [show "_".toList = ['_'] from rfl]
  simp

theorem toDigits_ne_nil (k : Nat) : Nat.toDigits 10 k ≠ [] := by
  intro h
  have := decode_toDigits k
  rw [h] at this
  simp at this
  subst this
  simp [Nat.toDigits, Nat.toDigitsCore] at h

/-- **Generated local names are distinct**: `_<s><k>` for one-letter `s`. -/
theorem xk_inj {k j : Nat} {s t : String} (hs : s.toList.length = 1) (ht : t.toList.length = 1)
    (h : xk k s = xk j t) : k = j ∧ s = t := by
  have h' := congrArg String.toList h
  rw [xk_toList, xk_toList] at h'
  match hs' : s.toList, ht' : t.toList with
  | [a], [b] =>
    rw [hs', ht'] at h'
    simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at h'
    obtain ⟨rfl, hd⟩ := h'
    refine ⟨?_, ?_⟩
    · rw [← decode_toDigits k, ← decode_toDigits j, hd]
    · exact String.ext (by rw [hs', ht'])
  | [], _ | _ :: _ :: _, _ | _, [] | _, _ :: _ :: _ => simp_all

/-- A generated local is not a name whose first two characters differ from
its own. -/
theorem xk_ne {k : Nat} {s : String} {y : String} (h2 : ('_' :: s.toList).take 2 ≠ y.toList.take 2)
    (hs : s.toList.length = 1) : xk k s ≠ y := by
  intro h
  apply h2
  rw [← h, xk_toList]
  match hs' : s.toList with
  | [a] => simp
  | [] | _ :: _ :: _ => simp_all

/-! ## Conditions -/

/-- The value of a literal. -/
def litValue : Lit → Value
  | .u8 a => .u8 a
  | .u32 a => .u32 a
  | .u64 a => .u64 a
  | .bool b => .bool b

theorem ev_lit {σ : Store} (l : Lit) : evalExpr σ (.lit l) = .ok (litValue l) := by cases l <;> rfl

/-- **The value of an `inscond` on row `q`**, for the grammar `condExpr`
builds: constants, a `bool` field of the row, a field compared with a
literal, `!`, `&&`, `||`. `none` outside it, or on a field of the wrong
shape. -/
def condV (m : Mem) (q : Path) : Expr → Option Bool
  | .lit (.bool b) => some b
  | .rd (.fld (.deref x) f) =>
    if x = "row" then match rdP m q f with | some (.bool b) => some b | _ => none else none
  | .bin .eq (.rd (.fld (.deref x) f)) (.lit l) =>
    if x = "row" then
      match rdP m q f with
      | some v => match evalBin .eq v (litValue l) with | .ok (.bool b) => some b | _ => none
      | none => none
    else none
  | .bin .ne (.rd (.fld (.deref x) f)) (.lit l) =>
    if x = "row" then
      match rdP m q f with
      | some v => match evalBin .ne v (litValue l) with | .ok (.bool b) => some b | _ => none
      | none => none
    else none
  | .un .lnot e => (condV m q e).map (!·)
  | .bin .land a b =>
    match condV m q a with
    | some false => some false
    | some true => condV m q b
    | none => none
  | .bin .lor a b =>
    match condV m q a with
    | some true => some true
    | some false => condV m q b
    | none => none
  | _ => none

/-- An `inscond` evaluates, in any frame where `row` is `q`, to `condV`. -/
theorem ev_condV {m : Mem} {loc : Env} {q : Path} (hrow : loc.get? "row" = some (.ptr q)) :
    ∀ (e : Expr) {b : Bool}, condV m q e = some b → evalExpr (m.toStore loc) e = .ok (.bool b) := by
  intro e
  induction e with
  | lit l =>
    intro b h
    cases l with
    | bool b' => simp [condV] at h; subst h; rfl
    | _ => simp [condV] at h
  | rd l =>
    intro b h
    match l, h with
    | .fld (.deref x) f, h =>
      simp only [condV] at h
      split at h
      · rename_i hx; subst hx
        split at h
        · rename_i b' hb; cases h; exact ev_pq hrow hb
        · cases h
      · cases h
  | un o e ih =>
    intro b h
    cases o with
    | lnot =>
      simp only [condV, Option.map_eq_some_iff] at h
      obtain ⟨b', hb', rfl⟩ := h
      exact ev_lnot (ih hb')
    | _ => simp [condV] at h
  | bin o a c iha ihc =>
    intro b h
    cases o with
    | land =>
      simp only [condV] at h
      cases ha : condV m q a with
      | none => simp [ha] at h
      | some ba =>
        cases ba with
        | false =>
          simp [ha] at h; subst h
          simp only [evalExpr, iha ha, bind, Except.bind]
        | true =>
          simp [ha] at h
          simp only [evalExpr, iha ha, ihc h, bind, Except.bind]
    | lor =>
      simp only [condV] at h
      cases ha : condV m q a with
      | none => simp [ha] at h
      | some ba =>
        cases ba with
        | true =>
          simp [ha] at h; subst h
          simp only [evalExpr, iha ha, bind, Except.bind]
        | false =>
          simp [ha] at h
          simp only [evalExpr, iha ha, ihc h, bind, Except.bind]
    | eq =>
      match a, c, h with
      | .rd (.fld (.deref x) f), .lit l, h =>
        simp only [condV] at h
        split at h
        · rename_i hx; subst hx
          split at h
          · rename_i v hv
            split at h
            · rename_i b' he; cases h
              rw [ev_bin (by decide) (by decide) (ev_pq hrow hv) (ev_lit l), he]
            · cases h
          · cases h
        · cases h
    | ne =>
      match a, c, h with
      | .rd (.fld (.deref x) f), .lit l, h =>
        simp only [condV] at h
        split at h
        · rename_i hx; subst hx
          split at h
          · rename_i v hv
            split at h
            · rename_i b' he; cases h
              rw [ev_bin (by decide) (by decide) (ev_pq hrow hv) (ev_lit l), he]
            · cases h
          · cases h
        · cases h
    | _ => simp [condV] at h
  | _ => intro b h; simp [condV] at h

/-! ## Footprints by field name -/

/-- The fields named `ns` of the objects `S`. -/
def NameFp (S : Path → Prop) (ns : List Ident) : Path → Prop := fun w =>
  ∃ x f, S x ∧ f ∈ ns ∧ w = fldPath x f

theorem NameFp.mono {S S' : Path → Prop} {ns ns' : List Ident} (hS : ∀ x, S x → S' x) (hn : ∀ f ∈ ns, f ∈ ns') :
    ∀ w, NameFp S ns w → NameFp S' ns' w := fun _ ⟨x, f, hx, hf, e⟩ => ⟨x, f, hS x hx, hn f hf, e⟩

/-- **Two footprints by name do not overlap** when every two of their objects
are separated and no name is in both. -/
theorem nameFp_disj {S T : Path → Prop} {ns ts : List Ident}
    (hsep : ∀ x y, S x → T y → Sep x y) (hn : ∀ f ∈ ns, f ∉ ts) :
    ∀ w r, NameFp S ns w → NameFp T ts r → w.overlaps r = false := by
  rintro w r ⟨x, f, hx, hf, rfl⟩ ⟨y, g, hy, hg, rfl⟩
  have hfg : f ≠ g := fun e => hn f hf (e ▸ hg)
  rcases hsep x y hx hy with rfl | h
  · exact fldPath_ne_disjoint hfg
  · exact fldPath_disjoint h

/-- A frame across indexes: a write inside one footprint keeps every
property that reads only a footprint it does not overlap, and whose paths
can be read. -/
theorem keep_across {W R : Path → Prop} {P : Mem → Prop} {m m' : Mem} (hw : PWrites W m m')
    (hr : PReads R P) (hd : ∀ w r, W w → R r → w.overlaps r = false)
    (hs : ∀ r, R r → (readMem m r).isSome) (hP : P m) : P m' :=
  pframe hw hr (fun r w hr' hw' => hd w r hw' hr') hs hP

/-! ## One index, as the xref theorems see it -/

/-- **What an index offers the xref theorems**: its view and
representation, what its insert and remove do to them, and the field names
it touches — `on` on its owner, `wn` written on rows, `rn` read on rows (the
names `Rep` and `Ready` depend on). -/
structure IxSpec (p : Program) (c : FieldCtx) where
  /-- The view: the rows in order, a map, … -/
  V : Type
  Rep : Mem → Path → V → Prop
  mem : V → Path → Prop
  ins : V → Path → V
  del : V → Path → V
  /-- The rows the view holds. -/
  rows : V → Path → Prop
  on : List Ident
  wn : List Ident
  rn : List Ident
  /-- Row `q`, not in the index, ready to go in. -/
  Ready : Mem → Path → Prop
  /-- The separation and size an insert needs. -/
  Ok : Path → V → Path → Prop
  /-- The insert's name, and what it returns when it succeeds. -/
  insOp : String
  insRet : Option Value
  /-- The call depth the insert and remove need. -/
  kIns : Nat
  kRem : Nat
  insert : ∀ {m o v q} (d : Nat), OwnerAt c o → Rep m o v → Ready m q → Ok o v q →
    ∃ m', callAt p (d + kIns) m (c.fn insOp) (argsV c o ++ [.ptr q]) = .ok (m', insRet) ∧
      Rep m' o (ins v q) ∧ mem (ins v q) q ∧
      PWrites (fun w => NameFp (· = o) on w ∨ NameFp (fun x => x = q ∨ rows v x) wn w) m m'
  remove : ∀ {m o v q} (d : Nat), OwnerAt c o → Rep m o v → mem v q →
    ∃ m', callAt p (d + kRem) m (c.fn "Remove") (argsV c o ++ [.ptr q]) = .ok (m', none) ∧
      Rep m' o (del v q) ∧ rdP m' q (c.xfN "in") = some (.bool false) ∧
      PWrites (fun w => NameFp (· = o) on w ∨ NameFp (rows v) wn w) m m'
  repReads : ∀ o v, PReads (fun w => NameFp (· = o) on w ∨ NameFp (rows v) rn w) (fun m => Rep m o v)
  readyReads : ∀ q, PReads (NameFp (· = q) rn) (fun m => Ready m q)
  /-- What `Rep` reads can be read. -/
  repReadable : ∀ {m o v}, Rep m o v → ∀ r, (NameFp (· = o) on r ∨ NameFp (rows v) rn r) → (readMem m r).isSome
  readyReadable : ∀ {m q}, Ready m q → ∀ r, NameFp (· = q) rn r → (readMem m r).isSome
  /-- A member's flag is set; a ready row's is clear. -/
  memFlag : ∀ {m o v q}, Rep m o v → mem v q → rdP m q (c.xfN "in") = some (.bool true)
  readyFlag : ∀ {m q}, Ready m q → rdP m q (c.xfN "in") = some (.bool false)
  memRows : ∀ {v q}, mem v q → rows v q
  insRows : ∀ {v q x}, rows (ins v q) x → x = q ∨ rows v x
  delRows : ∀ {v q x}, rows (del v q) x → rows v x
  /-- The flag is one of the names it writes and reads. -/
  inW : c.xfN "in" ∈ wn
  wnR : ∀ f ∈ wn, f ∈ rn

/-! ## One index's state in an xref call -/

/-- An index taking part in an xref call: its resolved xref, its spec, its
owner, view, the condition's value on the row, and (non-root) the `via`'s
value. -/
structure Ix (p : Program) where
  x : XrefIx
  S : IxSpec p x.ix.ctx
  o : Path
  v : S.V
  b : Bool
  pv : Option Path

/-- The view after the call: the row is in it when the condition held. -/
def Ix.upd {p : Program} (i : Ix p) (q : Path) : i.S.V := if i.b then i.S.ins i.v q else i.v

/-- The footprint an index's insert writes. -/
def Ix.wfp {p : Program} (i : Ix p) (q : Path) : Path → Prop := fun w =>
  NameFp (· = i.o) i.S.on w ∨ NameFp (fun x => x = q ∨ i.S.rows i.v x) i.S.wn w

/-- The footprint an index's representation and readiness read. -/
def Ix.rfp {p : Program} (i : Ix p) (v : i.S.V) (q : Path) : Path → Prop := fun r =>
  NameFp (· = i.o) i.S.on r ∨ NameFp (fun x => x = q ∨ i.S.rows v x) i.S.rn r

/-- Two indexes touch different names: each writes none that the other reads. -/
def NamesApart {p : Program} (i j : Ix p) : Prop :=
  (∀ f ∈ i.S.on ++ i.S.wn, f ∉ j.S.on ++ j.S.rn) ∧ (∀ f ∈ j.S.on ++ j.S.wn, f ∉ i.S.on ++ i.S.rn)

/-- An index the row can reach: under the root, or through a `via` that is
set. An index behind a `NULL` `via` has no owner; the row may still be
offered to it, but only while its condition is false. -/
def Ix.Live {p : Program} (i : Ix p) : Prop := i.x.ix.ctx.glob.isSome = true ∨ i.pv.isSome = true

/-- The objects an xref call touches: the row, and every reachable index's owner and rows. -/
def Objs {p : Program} (is : List (Ix p)) (q : Path) : Path → Prop := fun x =>
  x = q ∨ ∃ i ∈ is, i.Live ∧ (x = i.o ∨ i.S.rows i.v x)

/-! ## The inserts -/

/-- `XrefMaybe`'s insert into the `k`-th index. -/
def insStmt (x : XrefIx) (k : Nat) : List Stmt :=
  match insertOp x.ix.field.reftype with
  | some (op, true) => [when (rv (xk k "c"))
      [callTo "_t" (x.ix.ctx.fn op) (parArgs x k ++ [rv "row"]), set (lv "_ok") (land (rv "_ok") (rv "_t"))]]
  | some (op, false) => [when (rv (xk k "c")) [call (x.ix.ctx.fn op) (parArgs x k ++ [rv "row"])]]
  | none => []

/-- The owner and row as the call's arguments. -/
theorem parArgs_eval {m : Mem} {loc : Env} {x : XrefIx} {k : Nat} {o q : Path}
    (hown : OwnerAt x.ix.ctx o) (hp : x.ix.ctx.glob = none → loc.get? (xk k "p") = some (.ptr o))
    (hrow : loc.get? "row" = some (.ptr q)) :
    (parArgs x k ++ [rv "row"]).mapM (evalExpr (m.toStore loc)) = .ok (argsV x.ix.ctx o ++ [.ptr q]) := by
  unfold parArgs argsV
  cases hc : x.ix.ctx.glob with
  | none => exact mapM_evalExpr_cons (ev_var (hp hc)) (mapM_evalExpr_cons (ev_var hrow) rfl)
  | some _ => exact mapM_evalExpr_cons (ev_var hrow) rfl

/-- What every index of the call needs, fixed for the whole call: the objects
it touches are separated, names apart between different indexes, its
insert's name is the generator's. -/
structure CallOk {p : Program} (all : List (Ix p)) (q : Path) (D : Nat) : Prop where
  sep : ∀ a b, Objs all q a → Objs all q b → Sep a b
  apart : ∀ i ∈ all, ∀ j ∈ all, i.x.ix.ctx ≠ j.x.ix.ctx → NamesApart i j
  ctx : (all.map (·.x.ix.ctx)).Nodup
  op : ∀ i ∈ all, insertOp i.x.ix.field.reftype = some (i.S.insOp, i.S.insRet.isSome)
  ret : ∀ i ∈ all, i.S.insRet = none ∨ i.S.insRet = some (.bool true)
  own : ∀ i ∈ all, i.Live → OwnerAt i.x.ix.ctx i.o
  depth : ∀ i ∈ all, i.S.kIns ≤ D

/-- An insert's result the composition accepts: none, or `true`. -/
def retOk : Option Value → Bool
  | none => true
  | some (.bool true) => true
  | _ => false

theorem retOk_eq {r : Option Value} (h : retOk r = true) : r = none ∨ r = some (.bool true) := by
  match r, h with
  | none, _ => exact Or.inl rfl
  | some (.bool true), _ => exact Or.inr rfl

/-- **What an xref call needs of its indexes that does not depend on the
call**: the fields are distinct and touch names apart, each insert is the
one the generator calls, the call depths fit, no unique hash, a non-root
index has a `via`, and no index reads or writes a `via`'s name. A Boolean,
so a schema's file proves it by `rfl`. -/
def staticOkB {p : Program} (is : List (Ix p)) (D : Nat) : Bool :=
  decide ((is.map (·.x.ix.ctx)).Nodup) &&
  is.all (fun i => is.all (fun j => decide (i.x.ix.ctx = j.x.ix.ctx) ||
    ((i.S.on ++ i.S.wn).all (fun f => !(j.S.on ++ j.S.rn).contains f) &&
     (j.S.on ++ j.S.wn).all (fun f => !(i.S.on ++ i.S.rn).contains f)))) &&
  is.all (fun i => decide (insertOp i.x.ix.field.reftype = some (i.S.insOp, i.S.insRet.isSome)) &&
    retOk i.S.insRet && decide (i.S.kIns ≤ D) && decide (i.S.kRem ≤ D) && i.x.uniq.isNone &&
    (i.x.ix.ctx.glob.isSome || i.x.via.isSome) &&
    (match i.x.via with
     | none => true
     | some v => is.all (fun j => !(j.S.on ++ j.S.rn).contains v)))

theorem staticOk_facts {p : Program} {is : List (Ix p)} {D : Nat} (h : staticOkB is D = true) :
    (is.map (·.x.ix.ctx)).Nodup ∧ (∀ i ∈ is, ∀ j ∈ is, i.x.ix.ctx ≠ j.x.ix.ctx → NamesApart i j) ∧
    ∀ i ∈ is, insertOp i.x.ix.field.reftype = some (i.S.insOp, i.S.insRet.isSome) ∧
      (i.S.insRet = none ∨ i.S.insRet = some (.bool true)) ∧ i.S.kIns ≤ D ∧ i.S.kRem ≤ D ∧
      i.x.uniq = none ∧ (i.x.ix.ctx.glob = none → ∃ v, i.x.via = some v) ∧
      ∀ v, i.x.via = some v → ∀ j ∈ is, v ∉ j.S.on ++ j.S.rn := by
  simp only [staticOkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hnd, hap⟩, hi⟩ := h
  refine ⟨hnd, fun i hi' j hj hne => ?_, fun i hi' => ?_⟩
  · have := hap i hi' j hj
    simp only [Bool.or_eq_true, decide_eq_true_eq, hne, false_or, Bool.and_eq_true, List.all_eq_true,
      Bool.not_eq_true'] at this
    exact ⟨fun f hf hf' => by have := this.1 f hf; simp_all, fun f hf hf' => by have := this.2 f hf; simp_all⟩
  · obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hi i hi'
    refine ⟨h1, retOk_eq h2, h3, h4, by simpa using h5, fun hg => ?_, fun v hv j hj => ?_⟩
    · rw [hg] at h6; simp at h6
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h6; exact ⟨v, hv⟩
    · rw [hv] at h7
      simp only [List.all_eq_true] at h7
      have := h7 j hj
      simp_all

/-- The call's names, from the static check, with the call's separation and owners. -/
theorem staticOk_callOk {p : Program} {is : List (Ix p)} {q : Path} {D : Nat} (h : staticOkB is D = true)
    (hsep : ∀ a b, Objs is q a → Objs is q b → Sep a b) (hown : ∀ i ∈ is, i.Live → OwnerAt i.x.ix.ctx i.o) :
    CallOk is q D :=
  have ⟨hnd, hap, hi⟩ := staticOk_facts h
  ⟨hsep, hap, hnd, fun i h' => (hi i h').1, fun i h' => (hi i h').2.1, hown, fun i h' => (hi i h').2.2.1⟩

/-- An index's state with its view updated. -/
def Ix.after {p : Program} (i : Ix p) (q : Path) : Ix p := { i with v := i.upd q }

theorem Ix.after_rows {p : Program} {i : Ix p} {q x : Path} (h : (i.after q).S.rows (i.after q).v x) :
    x = q ∨ i.S.rows i.v x := by
  simp only [Ix.after, Ix.upd] at h
  split at h
  · exact i.S.insRows h
  · exact Or.inr h

/-- **The frame law across indexes**, for one insert: what index `r`'s insert
writes overlaps nothing index `i`'s representation or readiness reads, for
any view of `i` within the call's objects. -/
theorem wfp_disj {p : Program} {all : List (Ix p)} {q : Path} {D : Nat} (hco : CallOk all q D)
    {r i : Ix p} (hr : r ∈ all) (hi : i ∈ all) (hrL : r.Live) (hiL : i.Live) (hne : r.x.ix.ctx ≠ i.x.ix.ctx)
    (v' : i.S.V) (hv' : ∀ x, i.S.rows v' x → x = q ∨ i.S.rows i.v x) :
    ∀ w rr, r.wfp q w → i.rfp v' q rr → w.overlaps rr = false := by
  have hap := hco.apart r hr i hi hne
  have hO : ∀ x, (x = q ∨ r.S.rows r.v x) → Objs all q x := fun x hx => by
    rcases hx with rfl | hx
    · exact Or.inl rfl
    · exact Or.inr ⟨r, hr, hrL, Or.inr hx⟩
  have hOo : Objs all q r.o := Or.inr ⟨r, hr, hrL, Or.inl rfl⟩
  have hIo : Objs all q i.o := Or.inr ⟨i, hi, hiL, Or.inl rfl⟩
  have hI : ∀ x, (x = q ∨ i.S.rows v' x) → Objs all q x := fun x hx => by
    rcases hx with rfl | hx
    · exact Or.inl rfl
    · rcases hv' x hx with rfl | hx
      · exact Or.inl rfl
      · exact Or.inr ⟨i, hi, hiL, Or.inr hx⟩
  have hnames : ∀ f, f ∈ r.S.on ++ r.S.wn → f ∉ i.S.on ++ i.S.rn := hap.1
  rintro w rr hw hrr
  rcases hw with hw | hw <;> rcases hrr with hrr | hrr
  · exact nameFp_disj (S := (· = r.o)) (T := (· = i.o))
      (fun x y (hx : x = r.o) (hy : y = i.o) => hco.sep x y (hx ▸ hOo) (hy ▸ hIo))
      (fun f hf hf' => hnames f (List.mem_append_left _ hf) (List.mem_append_left _ hf')) w rr hw hrr
  · exact nameFp_disj (S := (· = r.o)) (T := fun x => x = q ∨ i.S.rows v' x)
      (fun x y (hx : x = r.o) hy => hco.sep x y (hx ▸ hOo) (hI y hy))
      (fun f hf hf' => hnames f (List.mem_append_left _ hf) (List.mem_append_right _ hf')) w rr hw hrr
  · exact nameFp_disj (S := fun x => x = q ∨ r.S.rows r.v x) (T := (· = i.o))
      (fun x y hx (hy : y = i.o) => hco.sep x y (hO x hx) (hy ▸ hIo))
      (fun f hf hf' => hnames f (List.mem_append_right _ hf) (List.mem_append_left _ hf')) w rr hw hrr
  · exact nameFp_disj (S := fun x => x = q ∨ r.S.rows r.v x) (T := fun x => x = q ∨ i.S.rows v' x)
      (fun x y hx hy => hco.sep x y (hO x hx) (hI y hy))
      (fun f hf hf' => hnames f (List.mem_append_right _ hf) (List.mem_append_right _ hf')) w rr hw hrr

/-- An index's representation, kept by a write that overlaps nothing of
what it reads. -/
theorem Ix.rep_keep {p : Program} {i : Ix p} {v' : i.S.V} {q : Path} {W : Path → Prop} {m m' : Mem}
    (hw : PWrites W m m') (hd : ∀ w rr, W w → i.rfp v' q rr → w.overlaps rr = false)
    (hr : i.S.Rep m i.o v') : i.S.Rep m' i.o v' :=
  keep_across hw (i.S.repReads i.o v') (fun w rr hw' hrr => hd w rr hw' (by
      rcases hrr with h | h
      · exact Or.inl h
      · exact Or.inr (NameFp.mono (fun x hx => Or.inr hx) (fun f hf => hf) rr h)))
    (i.S.repReadable hr) hr

theorem Ix.ready_keep {p : Program} {i : Ix p} {q : Path} {W : Path → Prop} {m m' : Mem}
    (hw : PWrites W m m') (hd : ∀ w rr, W w → i.rfp i.v q rr → w.overlaps rr = false)
    (hr : i.S.Ready m q) : i.S.Ready m' q :=
  keep_across hw (i.S.readyReads q) (fun w rr hw' hrr => hd w rr hw'
      (Or.inr (NameFp.mono (fun x hx => Or.inl hx) (fun f hf => hf) rr hrr)))
    (i.S.readyReadable hr) hr

/-- The locals the inserts read. -/
structure InsLocs {p : Program} (loc : Env) (q : Path) (rs : List (Ix p × Nat)) : Prop where
  row : loc.get? "row" = some (.ptr q)
  c : ∀ r ∈ rs, loc.get? (xk r.2 "c") = some (.bool r.1.b)
  pp : ∀ r ∈ rs, r.1.b = true → r.1.x.ix.ctx.glob = none → loc.get? (xk r.2 "p") = some (.ptr r.1.o)
  ok : loc.get? "_ok" = some (.bool true)
  t : ∀ r ∈ rs, r.1.S.insRet.isSome → (loc.get? "_t").isSome

theorem InsLocs.tail {p : Program} {loc : Env} {q : Path} {r : Ix p × Nat} {rs : List (Ix p × Nat)}
    (h : InsLocs loc q (r :: rs)) : InsLocs loc q rs :=
  ⟨h.row, fun r' h' => h.c r' (by simp [h']), fun r' h' => h.pp r' (by simp [h']), h.ok,
    fun r' h' => h.t r' (by simp [h'])⟩

theorem xc_ne_t (k : Nat) : xk k "c" ≠ "_t" := xk_ne (by decide) (by decide)
theorem xc_ne_ok (k : Nat) : xk k "c" ≠ "_ok" := xk_ne (by decide) (by decide)
theorem xp_ne_t (k : Nat) : xk k "p" ≠ "_t" := xk_ne (by decide) (by decide)
theorem xp_ne_ok (k : Nat) : xk k "p" ≠ "_ok" := xk_ne (by decide) (by decide)
theorem xc_ne_row (k : Nat) : xk k "c" ≠ "row" := xk_ne (by decide) (by decide)
theorem xp_ne_row (k : Nat) : xk k "p" ≠ "row" := xk_ne (by decide) (by decide)
theorem xc_ne_xp (k j : Nat) : xk k "c" ≠ xk j "p" := fun h => by
  have := (xk_inj (by decide) (by decide) h).2; simp at this

/-- Setting `_t` keeps the locals the inserts read. -/
theorem InsLocs.setT {p : Program} {loc : Env} {q : Path} {rs : List (Ix p × Nat)} (h : InsLocs loc q rs)
    (w : Value) : InsLocs (loc.set "_t" w) q rs :=
  ⟨by rw [Env.get?_set_ne _ (by decide)]; exact h.row,
    fun r hr => by rw [Env.get?_set_ne _ (xc_ne_t r.2)]; exact h.c r hr,
    fun r hr hb hg => by rw [Env.get?_set_ne _ (xp_ne_t r.2)]; exact h.pp r hr hb hg,
    by rw [Env.get?_set_ne _ (by decide)]; exact h.ok,
    fun r hr hi => by rw [Env.isSome_get?_set]; exact h.t r hr hi⟩

/-- Setting `_ok` to `true` keeps the locals the inserts read. -/
theorem InsLocs.setOk {p : Program} {loc : Env} {q : Path} {rs : List (Ix p × Nat)} (h : InsLocs loc q rs) :
    InsLocs (loc.set "_ok" (.bool true)) q rs :=
  ⟨by rw [Env.get?_set_ne _ (by decide)]; exact h.row,
    fun r hr => by rw [Env.get?_set_ne _ (xc_ne_ok r.2)]; exact h.c r hr,
    fun r hr hb hg => by rw [Env.get?_set_ne _ (xp_ne_ok r.2)]; exact h.pp r hr hb hg,
    by rw [Env.get?_set_self, h.ok]; rfl,
    fun r hr hi => by rw [Env.get?_set_ne _ (by decide)]; exact h.t r hr hi⟩

/-- The total footprint of the inserts. -/
def insW {p : Program} (all : List (Ix p)) (q : Path) : Path → Prop := fun w => ∃ i ∈ all, i.b = true ∧ i.wfp q w

theorem Ix.upd_rows {p : Program} {i : Ix p} {q x : Path} (h : i.S.rows (i.upd q) x) : x = q ∨ i.S.rows i.v x := by
  simp only [Ix.upd] at h
  split at h
  · exact i.S.insRows h
  · exact Or.inr h

theorem insStmt_eq {x : XrefIx} {k : Nat} {op : String} {b : Bool} (h : insertOp x.ix.field.reftype = some (op, b)) :
    insStmt x k = if b then [when (rv (xk k "c"))
        [callTo "_t" (x.ix.ctx.fn op) (parArgs x k ++ [rv "row"]), set (lv "_ok") (land (rv "_ok") (rv "_t"))]]
      else [when (rv (xk k "c")) [call (x.ix.ctx.fn op) (parArgs x k ++ [rv "row"])]] := by
  unfold insStmt; rw [h]; cases b <;> rfl

theorem ctx_ne_of {p : Program} {all done : List (Ix p)} {r : Ix p} {rs : List (Ix p × Nat)}
    (hn : (all.map (·.x.ix.ctx)).Nodup) (hall : all = done ++ r :: rs.map (·.1)) :
    ∀ i ∈ done ++ rs.map (·.1), r.x.ix.ctx ≠ i.x.ix.ctx := by
  intro i hi e
  rw [hall] at hn
  have hn' : ((r :: (done ++ rs.map (·.1))).map (·.x.ix.ctx)).Nodup :=
    (List.perm_middle.map _).nodup_iff.mp (by simpa using hn)
  rw [List.map_cons, List.nodup_cons] at hn'
  exact hn'.1 (e ▸ List.mem_map_of_mem hi)

/-- **The inserts**: each index whose condition holds gets the row; every
other index keeps its representation; only the inserts' footprints are
written. -/
theorem ex_inserts {prog : Program} {Q : CSubset.Store → Outcome → Prop} {as : List Stmt} {q : Path} {D : Nat}
    (all : List (Ix prog)) (hco : CallOk all q D) (m0 : Mem) :
    ∀ (done : List (Ix prog)) (rs : List (Ix prog × Nat)) (m : Mem) (loc : Env),
      all = done ++ rs.map (·.1) →
      (∀ i ∈ done, i.Live → i.S.Rep m i.o (i.upd q)) →
      (∀ r ∈ rs, r.1.Live → r.1.S.Rep m r.1.o r.1.v) →
      (∀ r ∈ rs, r.1.b = true → r.1.Live ∧ r.1.S.Ready m q ∧ r.1.S.Ok r.1.o r.1.v q) →
      InsLocs loc q rs →
      PWrites (insW all q) m0 m →
      (∀ m' loc', (∀ i ∈ all, i.Live → i.S.Rep m' i.o (i.upd q)) → PWrites (insW all q) m0 m' →
        loc'.get? "_ok" = some (.bool true) → Ex prog (cl prog (D + 1)) as (m'.toStore loc') Q) →
      Ex prog (cl prog (D + 1)) (rs.flatMap (fun r => insStmt r.1.x r.2) ++ as) (m.toStore loc) Q
  | done, [], m, loc, hall, hd, _, _, hl, hw, k => by
    simp only [List.flatMap_nil, List.nil_append]
    exact k m loc (fun i hi => by rw [hall] at hi; simp at hi; exact hd i hi) hw hl.ok
  | done, r :: rs, m, loc, hall, hd, hr, hrdy, hl, hw, k => by
    have hall1 : all = done ++ r.1 :: rs.map (·.1) := by rw [hall]; simp
    have hrA : r.1 ∈ all := by rw [hall1]; simp
    have hctx := ctx_ne_of hco.ctx hall1
    have hall' : all = (done ++ [r.1]) ++ rs.map (·.1) := by rw [hall1]; simp
    have hcr := hl.c r (by simp)
    have hop := hco.op r.1 hrA
    simp only [List.flatMap_cons, List.append_assoc]
    rw [insStmt_eq hop]
    cases hb : r.1.b with
    | false =>
      rw [hb] at hcr
      have hskip : ∀ (ss : List Stmt) (tail : List Stmt),
          Ex prog (cl prog (D + 1)) tail (m.toStore loc) Q →
          Ex prog (cl prog (D + 1)) (when (rv (xk r.2 "c")) ss :: tail) (m.toStore loc) Q :=
        fun ss tail kk => ex_when (ev_var hcr) (by simpa using kk)
      have hrest := ex_inserts all hco m0 (done ++ [r.1]) rs m loc hall'
        (fun i hi => by
          rcases List.mem_append.mp hi with hi | hi
          · exact hd i hi
          · simp at hi; subst hi; simpa [Ix.upd, hb] using hr r (by simp))
        (fun r' hr' => hr r' (by simp [hr'])) (fun r' hr' => hrdy r' (by simp [hr'])) hl.tail hw k
      split <;> exact hskip _ _ hrest
    | true =>
      obtain ⟨hrL, hready, hok⟩ := hrdy r (by simp) hb
      have hown := hco.own r.1 hrA hrL
      obtain ⟨m1, hcall, hrep1, -, hpw1⟩ := r.1.S.insert (D - r.1.S.kIns) hown (hr r (by simp) hrL) hready hok
      rw [Nat.sub_add_cancel (hco.depth r.1 hrA)] at hcall
      have hargs := parArgs_eval (m := m) hown (fun hg => hl.pp r (by simp) hb hg) hl.row
      have hpw1' : PWrites (r.1.wfp q) m m1 := hpw1
      have hd1 : ∀ i ∈ done ++ [r.1], i.Live → i.S.Rep m1 i.o (i.upd q) := fun i hi hiL => by
        rcases List.mem_append.mp hi with hi | hi
        · have hiA : i ∈ all := by rw [hall1]; simp [hi]
          exact Ix.rep_keep hpw1'
            (wfp_disj hco hrA hiA hrL hiL (hctx i (by simp [hi])) _ (fun x hx => Ix.upd_rows hx)) (hd i hi hiL)
        · simp at hi; subst hi; simpa [Ix.upd, hb] using hrep1
      have hr1 : ∀ r' ∈ rs, r'.1.Live → r'.1.S.Rep m1 r'.1.o r'.1.v := fun r' hr' hiL => by
        have hiA : r'.1 ∈ all := by rw [hall1]; simp; exact Or.inr (Or.inr ⟨_, hr'⟩)
        exact Ix.rep_keep hpw1' (wfp_disj hco hrA hiA hrL hiL (hctx r'.1 (by simp; exact Or.inr ⟨_, hr'⟩)) _
          (fun x hx => Or.inr hx)) (hr r' (by simp [hr']) hiL)
      have hrdy1 : ∀ r' ∈ rs, r'.1.b = true → r'.1.Live ∧ r'.1.S.Ready m1 q ∧ r'.1.S.Ok r'.1.o r'.1.v q :=
          fun r' hr' hb' => by
        have hiA : r'.1 ∈ all := by rw [hall1]; simp; exact Or.inr (Or.inr ⟨_, hr'⟩)
        obtain ⟨hiL, h1, h2⟩ := hrdy r' (by simp [hr']) hb'
        exact ⟨hiL, Ix.ready_keep hpw1' (wfp_disj hco hrA hiA hrL hiL (hctx r'.1 (by simp; exact Or.inr ⟨_, hr'⟩)) _
          (fun x hx => Or.inr hx)) h1, h2⟩
      have hw1 : PWrites (insW all q) m0 m1 := hw.trans (hpw1'.mono (fun w h => ⟨r.1, hrA, hb, h⟩))
      rcases hco.ret r.1 hrA with hret | hret
      · rw [hret] at hcall
        simp only [hret, Option.isSome_none, Bool.false_eq_true, if_false]
        refine ex_when (ev_var hcr) ?_
        simp only [hb, if_true, List.cons_append, List.nil_append, List.append_eq]
        refine ex_call (d := D) hargs hcall ?_
        exact ex_inserts all hco m0 (done ++ [r.1]) rs m1 loc hall' hd1 hr1 hrdy1 hl.tail hw1 k
      · rw [hret] at hcall
        simp only [hret, Option.isSome_some, if_true]
        refine ex_when (ev_var hcr) ?_
        simp only [hb, if_true, List.cons_append, List.nil_append, List.append_eq]
        refine ex_call_to (d := D) (hl.t r (by simp) (by simp [hret])) hargs hcall ?_
        have hl1 := hl.tail.setT (.bool true)
        have hok1 : (loc.set "_t" (.bool true)).get? "_ok" = some (.bool true) := hl1.ok
        have ht1 : (loc.set "_t" (.bool true)).get? "_t" = some (.bool true) := by
          rw [Env.get?_set_self]
          obtain ⟨w, hw'⟩ := Option.isSome_iff_exists.mp (hl.t r (by simp) (by simp [hret]))
          rw [hw']; rfl
        refine s_var (w := .bool true) (by simp [hok1]) (show evalExpr _ (.bin .land (.rd (.var "_ok")) (.rd (.var "_t"))) = _ from by
          simp only [evalExpr, readLoc, resolve, Store.getLocal, Mem.toStore, hok1, ht1, bind, Except.bind]) ?_
        exact ex_inserts all hco m0 (done ++ [r.1]) rs m1 _ hall' hd1 hr1 hrdy1 hl1.setOk hw1 k

/-! ## The conditions and the `via`s -/

theorem xk_ne_of {a b : Nat} {s t : String} (h : a ≠ b) (hs : s.length = 1 := by decide) (ht : t.length = 1 := by decide) :
    xk a s ≠ xk b t := fun e => by
  have := (xk_inj hs ht e).1; exact h this

theorem xk_ne_cp (a b : Nat) : xk a "c" ≠ xk b "p" := xc_ne_xp a b

theorem nodup_tail_ne {p : Program} {r : Ix p × Nat} {rs : List (Ix p × Nat)} (h : ((r :: rs).map (·.2)).Nodup) :
    ∀ r' ∈ rs, r.2 ≠ r'.2 := by
  intro r' hr' e
  rw [List.map_cons, List.nodup_cons] at h
  exact h.1 (e ▸ List.mem_map_of_mem hr')

/-- `_c<k> = <inscond>` for every index: the conditions are evaluated on the
row and nothing else changes. -/
theorem ex_conds {prog : Program} {cc : Cl} {Q : CSubset.Store → Outcome → Prop} {as : List Stmt}
    {m : Mem} {q : Path} :
    ∀ (rs : List (Ix prog × Nat)) (loc : Env), (rs.map (·.2)).Nodup →
      loc.get? "row" = some (.ptr q) →
      (∀ r ∈ rs, condV m q r.1.x.cond = some r.1.b) →
      (∀ r ∈ rs, (loc.get? (xk r.2 "c")).isSome) →
      (∀ loc', (∀ y, (∀ r ∈ rs, y ≠ xk r.2 "c") → loc'.get? y = loc.get? y) →
        (∀ r ∈ rs, loc'.get? (xk r.2 "c") = some (.bool r.1.b)) → Ex prog cc as (m.toStore loc') Q) →
      Ex prog cc (rs.map (fun r => set (lv (xk r.2 "c")) r.1.x.cond) ++ as) (m.toStore loc) Q
  | [], loc, _, _, _, _, k => k loc (fun _ _ => rfl) (fun _ h => by simp at h)
  | r :: rs, loc, hnd, hrow, hc, hs, k => by
    simp only [List.map_cons, List.cons_append]
    refine s_var (hs r (by simp)) (ev_condV hrow _ (hc r (by simp))) ?_
    have hnd' : (rs.map (·.2)).Nodup := (List.nodup_cons.mp (by simpa using hnd)).2
    refine ex_conds rs _ hnd' (by rw [Env.get?_set_ne _ (xc_ne_row r.2).symm]; exact hrow)
      (fun r' h => hc r' (by simp [h])) (fun r' h => by rw [Env.isSome_get?_set]; exact hs r' (by simp [h])) ?_
    intro loc' hfr hv
    refine k loc' (fun y hy => ?_) (fun r' hr' => ?_)
    · rw [hfr y (fun r' h => hy r' (by simp [h])), Env.get?_set_ne _ (hy r (by simp))]
    · rcases List.mem_cons.mp hr' with rfl | hr'
      · rw [hfr _ (fun r'' h => xk_ne_of (nodup_tail_ne hnd r'' h)), Env.get?_set_self]
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hs r' (by simp))
        rw [hw]; rfl
      · exact hv r' hr'

/-- The `via` section's statements for one index. -/
def viaStmt (x : XrefIx) (k : Nat) : List Stmt :=
  match x.ix.ctx.glob, x.via with
  | none, some v =>
    [ set (lv (xk k "p")) (rf "row" v)
    , when (land (rv (xk k "c")) (isNull (xk k "p") x.ix.ctx.owner)) [ret (bl false)] ]
  | _, _ => []

/-- A reachable index's condition holds but its `via` is `NULL`: the insert
cannot happen. -/
def Blocked {p : Program} (rs : List (Ix p)) : Prop :=
  ∃ i ∈ rs, i.b = true ∧ i.x.ix.ctx.glob = none ∧ i.pv = none

/-- **The `via`s**: `_p<k> = row->via`; if some index's condition holds and
its `via` is `NULL`, return `false` with nothing written; otherwise continue
with every `_p<k>` holding its `via`. -/
theorem ex_vias {prog : Program} {cc : Cl} {Q : CSubset.Store → Outcome → Prop} {as : List Stmt}
    {m : Mem} {q : Path} :
    ∀ (rs : List (Ix prog × Nat)) (loc : Env), (rs.map (·.2)).Nodup →
      (Blocked (rs.map (·.1)) → ∀ loc', Q (m.toStore loc') (.ret (some (.bool false)))) →
      loc.get? "row" = some (.ptr q) →
      (∀ r ∈ rs, loc.get? (xk r.2 "c") = some (.bool r.1.b)) →
      (∀ r ∈ rs, r.1.x.ix.ctx.glob = none →
        ∃ v, r.1.x.via = some v ∧ rdP m q v = some (RbtreeC.encPtr r.1.pv)) →
      (∀ r ∈ rs, r.1.x.ix.ctx.glob = none → (loc.get? (xk r.2 "p")).isSome) →
      (¬ Blocked (rs.map (·.1)) → ∀ loc', (∀ y, (∀ r ∈ rs, y ≠ xk r.2 "p") → loc'.get? y = loc.get? y) →
        (∀ r ∈ rs, r.1.x.ix.ctx.glob = none → loc'.get? (xk r.2 "p") = some (RbtreeC.encPtr r.1.pv)) →
        Ex prog cc as (m.toStore loc') Q) →
      Ex prog cc (rs.flatMap (fun r => viaStmt r.1.x r.2) ++ as) (m.toStore loc) Q
  | [], loc, _, _, _, _, _, _, k =>
    k (fun ⟨_, h, _⟩ => by simp at h) loc (fun _ _ => rfl) (fun _ h => by simp at h)
  | r :: rs, loc, hnd, hQ, hrow, hc, hv, hs, k => by
    have hnd' : (rs.map (·.2)).Nodup := (List.nodup_cons.mp (by simpa using hnd)).2
    -- the rest, from any frame that changed only `_p<r.2>`
    have rest : ∀ loc1, (∀ y, y ≠ xk r.2 "p" → loc1.get? y = loc.get? y) →
        (r.1.x.ix.ctx.glob = none → loc1.get? (xk r.2 "p") = some (RbtreeC.encPtr r.1.pv)) →
        (r.1.b = true → r.1.x.ix.ctx.glob = none → r.1.pv ≠ none) →
        Ex prog cc (rs.flatMap (fun r => viaStmt r.1.x r.2) ++ as) (m.toStore loc1) Q := by
      intro loc1 hfr1 hp1 hnb
      refine ex_vias rs loc1 hnd'
        (fun ⟨i, hi, hb⟩ => hQ ⟨i, List.mem_cons_of_mem _ hi, hb⟩) (by rw [hfr1 _ (xp_ne_row r.2).symm]; exact hrow)
        (fun r' h => by rw [hfr1 _ (xk_ne_cp r'.2 r.2)]; exact hc r' (by simp [h]))
        (fun r' h => hv r' (by simp [h]))
        (fun r' h hg => by
          rw [hfr1 _ (xk_ne_of (nodup_tail_ne hnd r' h)).symm]; exact hs r' (by simp [h]) hg) ?_
      intro hnbl loc' hfr hp
      refine k ?_ loc' (fun y hy => ?_) (fun r' hr' hg => ?_)
      · rintro ⟨i, hi, hb, hg, hpv⟩
        obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hi
        rcases List.mem_cons.mp hr0 with rfl | hr0
        · exact hnb hb hg hpv
        · exact hnbl ⟨r0.1, List.mem_map_of_mem hr0, hb, hg, hpv⟩
      · rw [hfr y (fun r' h => hy r' (by simp [h])), hfr1 y (hy r (by simp))]
      · rcases List.mem_cons.mp hr' with rfl | hr'
        · rw [hfr _ (fun r'' h => xk_ne_of (nodup_tail_ne hnd r'' h))]; exact hp1 hg
        · exact hp r' hr' hg
    simp only [List.flatMap_cons, List.append_assoc]
    unfold viaStmt
    split
    · rename_i v hg hvia
      obtain ⟨v', hv', hrd⟩ := hv r (by simp) hg
      rw [hvia] at hv'; cases hv'
      simp only [List.cons_append, List.nil_append]
      refine s_var (hs r (by simp) hg) (ev_pq hrow hrd) ?_
      have hc1 : (loc.set (xk r.2 "p") (RbtreeC.encPtr r.1.pv)).get? (xk r.2 "c") = some (.bool r.1.b) := by
        rw [Env.get?_set_ne _ (xk_ne_cp r.2 r.2)]; exact hc r (by simp)
      have hp1 : (loc.set (xk r.2 "p") (RbtreeC.encPtr r.1.pv)).get? (xk r.2 "p") = some (RbtreeC.encPtr r.1.pv) := by
        rw [Env.get?_set_self]
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hs r (by simp) hg); rw [hw]; rfl
      have hg' : evalExpr (m.toStore (loc.set (xk r.2 "p") (RbtreeC.encPtr r.1.pv)))
          (land (rv (xk r.2 "c")) (isNull (xk r.2 "p") r.1.x.ix.ctx.owner)) = .ok (.bool (r.1.b && r.1.pv.isNone)) := by
        cases hb : r.1.b
        · exact ev_land_false (ev_var (hb ▸ hc1))
        · exact ev_land_true (ev_var (hb ▸ hc1)) (RbtreeC.ev_eq_null_ptr hp1 _)
      refine ex_when hg' ?_
      cases hbl : (r.1.b && r.1.pv.isNone)
      · simp only [Bool.false_eq_true, if_false, List.nil_append]
        refine rest _ (fun y hy => Env.get?_set_ne _ hy _) (fun _ => hp1) (fun hb _ hpv => ?_)
        simp [hb, hpv] at hbl
      · simp only [if_true, List.cons_append]
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hbl
        exact ex_ret (x_ret_some rfl) (hQ ⟨r.1, by simp, hbl.1, hg, hbl.2⟩ _)
    · rename_i hn
      refine rest loc (fun _ _ => rfl) (fun hg => ?_) (fun _ hg hpv => ?_)
      · obtain ⟨v, hv', -⟩ := hv r (by simp) hg
        exact absurd (hn v hg hv') (by simp)
      · obtain ⟨v, hv', -⟩ := hv r (by simp) hg
        exact absurd (hn v hg hv') (by simp)

/-! ## The function -/

/-- The uniqueness checks, absent when no index is a unique hash. -/
def uniqStmt (elem : Ident) (x : XrefIx) (k : Nat) : List Stmt :=
  match x.uniq with
  | some key =>
    [ when (rv (xk k "c"))
      [ callTo (xk k "f") (x.ix.ctx.fn "Find") (parArgs x k ++ [rf "row" key])
      , when (land (notNull (xk k "f") elem) (ne (rv (xk k "f")) (rv "row"))) [ret (bl false)] ] ]
  | none => []

/-- `XrefMaybe`'s body, over the indexes in order. -/
theorem xrefMaybe_body {p : Program} (elem : Ident) (is : List (Ix p)) :
    (xrefMaybeDef elem (is.map (·.x))).body = blk ([set (lv "_ok") (bl true)] ++
      is.zipIdx.map (fun r => set (lv (xk r.2 "c")) r.1.x.cond) ++
      is.zipIdx.flatMap (fun r => viaStmt r.1.x r.2) ++
      is.zipIdx.flatMap (fun r => uniqStmt elem r.1.x r.2) ++
      is.zipIdx.flatMap (fun r => insStmt r.1.x r.2) ++ [ret (rv "_ok")]) := by
  simp only [xrefMaybeDef, List.zipIdx_map, List.map_map, List.flatMap_map]
  rfl

theorem uniq_nil {p : Program} (elem : Ident) {rs : List (Ix p × Nat)} (h : ∀ r ∈ rs, r.1.x.uniq = none) :
    rs.flatMap (fun r => uniqStmt elem r.1.x r.2) = [] :=
  List.flatMap_eq_nil_iff.mpr (fun r hr => by simp [uniqStmt, h r hr])

theorem xrefMaybe_locals_const (elem : Ident) (xs : List XrefIx) :
    ∀ ld ∈ (xrefMaybeDef elem xs).locals, ConstInit ld.init := by
  intro ld hld
  simp only [xrefMaybeDef, List.mem_append, List.mem_flatMap] at hld
  rcases hld with ((⟨a, -, (h | h) | h⟩ | h) | h)
  · simp at h; subst h; exact Or.inl ⟨_, rfl⟩
  · split at h <;> simp at h; subst h; exact Or.inr ⟨_, rfl⟩
  · split at h <;> simp at h; subst h; exact Or.inr ⟨_, rfl⟩
  · simp at h; subst h; exact Or.inl ⟨_, rfl⟩
  · split at h <;> simp at h; subst h; exact Or.inl ⟨_, rfl⟩

theorem xrefMaybe_frame {m : Mem} {q : Path} (elem : Ident) (xs : List XrefIx) :
    buildFrame m (xrefMaybeDef elem xs) [.ptr q] =
      .ok ([("row", .ptr q)] ++ nlv (xrefMaybeDef elem xs).locals) := by
  simp only [buildFrame]
  rw [show bindParams (xrefMaybeDef elem xs).params [.ptr q] = .ok [("row", .ptr q)] from rfl]
  simp only [bind, Except.bind]
  exact foldlM_consts (fun acc ld h => by simp [ev_initV h]) _ _ (xrefMaybe_locals_const elem xs)

theorem get?_append_isSome {x : Ident} : ∀ (e f : Env), (f.get? x).isSome → ((e ++ f).get? x).isSome
  | [], f, h => h
  | (k, v) :: e, f, h => by
    simp only [List.cons_append, Env.get?]
    split
    · rfl
    · exact get?_append_isSome e f h

theorem nlv_isSome {x : Ident} : ∀ (ls : List LocalDef), x ∈ ls.map (·.name) → ((nlv ls).get? x).isSome
  | [], h => by simp at h
  | ld :: ls, h => by
    simp only [nlv, List.map_cons, Env.get?]
    split
    · rfl
    · rename_i hne
      simp only [List.map_cons, List.mem_cons] at h
      rcases h with h | h
      · exact absurd h.symm hne
      · exact nlv_isSome ls h

theorem xrefMaybe_names (elem : Ident) (xs : List XrefIx) :
    "_ok" ∈ (xrefMaybeDef elem xs).locals.map (·.name) ∧
    (∀ x k, (x, k) ∈ xs.zipIdx → xk k "c" ∈ (xrefMaybeDef elem xs).locals.map (·.name)) ∧
    (∀ x k, (x, k) ∈ xs.zipIdx → x.ix.ctx.glob = none → xk k "p" ∈ (xrefMaybeDef elem xs).locals.map (·.name)) ∧
    (∀ x ∈ xs, x.ix.field.reftype = .Thash → "_t" ∈ (xrefMaybeDef elem xs).locals.map (·.name)) := by
  refine ⟨by simp [xrefMaybeDef, boolL, LocalDef.zeroed], fun x k h => ?_, fun x k h hg => ?_, fun x hx ht => ?_⟩
  · simp only [xrefMaybeDef, List.map_append, List.mem_append, List.map_flatMap, List.mem_flatMap]
    exact Or.inl (Or.inl ⟨(x, k), h, by simp [boolL, LocalDef.zeroed]⟩)
  · simp only [xrefMaybeDef, List.map_append, List.mem_append, List.map_flatMap, List.mem_flatMap]
    exact Or.inl (Or.inl ⟨(x, k), h, by simp [hg, ptrL]⟩)
  · have : (xs.any fun x => x.ix.field.reftype == Dmmeta.Reftype.Thash) = true :=
      List.any_eq_true.mpr ⟨x, hx, by simp [ht]⟩
    simp [xrefMaybeDef, this, boolL, LocalDef.zeroed]

theorem thash_of_ret {p : Program} {all : List (Ix p)} {q : Path} {D : Nat} (hco : CallOk all q D) {i : Ix p}
    (hi : i ∈ all) (h : i.S.insRet.isSome) : i.x.ix.field.reftype = .Thash := by
  have := hco.op i hi
  rw [h] at this
  revert this; cases i.x.ix.field.reftype <;> simp [insertOp]

/-- **`XrefMaybe(row)`**, no index a unique hash. If an index's condition
holds and its `via` is `NULL`, it returns `false` and memory is unchanged.
Otherwise it returns `true`; every index whose condition holds now has the
row, every other keeps its view, and only the inserts' footprints were
written. -/
theorem xrefMaybe_spec {p : Program} {elem : Ident} {is : List (Ix p)} {q : Path} {D : Nat} {m : Mem}
    (hlk : lookupFun p s!"{elem}_XrefMaybe" = .ok (xrefMaybeDef elem (is.map (·.x))))
    (hst : staticOkB is D = true) (hsep : ∀ a b, Objs is q a → Objs is q b → Sep a b)
    (hown : ∀ i ∈ is, i.Live → OwnerAt i.x.ix.ctx i.o)
    (hcond : ∀ i ∈ is, condV m q i.x.cond = some i.b)
    (hvr : ∀ i ∈ is, ∀ v, i.x.via = some v → rdP m q v = some (RbtreeC.encPtr i.pv))
    (hpv : ∀ i ∈ is, ∀ o, i.pv = some o → o = i.o)
    (hrep : ∀ i ∈ is, i.Live → i.S.Rep m i.o i.v)
    (hrdy : ∀ i ∈ is, i.b = true → i.Live → i.S.Ready m q ∧ i.S.Ok i.o i.v q) :
    ∃ m' w, callAt p (D + 1) m s!"{elem}_XrefMaybe" [.ptr q] = .ok (m', some w) ∧
      (Blocked is → m' = m ∧ w = .bool false) ∧
      (¬ Blocked is → w = .bool true ∧ (∀ i ∈ is, i.Live → i.S.Rep m' i.o (i.upd q)) ∧
        PWrites (insW is q) m m') := by
  have hco := staticOk_callOk hst hsep hown
  have hfa := (staticOk_facts hst).2.2
  have huniq : ∀ i ∈ is, i.x.uniq = none := fun i hi => (hfa i hi).2.2.2.2.1
  have hvia : ∀ i ∈ is, i.x.ix.ctx.glob = none → ∃ v, i.x.via = some v ∧ rdP m q v = some (RbtreeC.encPtr i.pv) :=
    fun i hi hg => by
      obtain ⟨v, hv⟩ := (hfa i hi).2.2.2.2.2.1 hg
      exact ⟨v, hv, hvr i hi v hv⟩
  have hfst : is.zipIdx.map (·.1) = is := List.zipIdx_map_fst 0 is
  have hmem : ∀ r ∈ is.zipIdx, r.1 ∈ is := fun r hr => hfst ▸ List.mem_map_of_mem hr
  have hnd : (is.zipIdx.map (·.2)).Nodup := by simp [List.nodup_range']
  have hzx : ∀ r ∈ is.zipIdx, (r.1.x, r.2) ∈ (is.map (·.x)).zipIdx := fun r hr => by
    rw [List.zipIdx_map]; exact List.mem_map_of_mem (f := Prod.map (·.x) id) hr
  obtain ⟨nok, nc, np, nt⟩ := xrefMaybe_names elem (is.map (·.x))
  generalize hL : (xrefMaybeDef elem (is.map (·.x))).locals = ls at nok nc np nt
  have hget : ∀ y, y ∈ ls.map (·.name) → (Env.get? ([("row", Value.ptr q)] ++ nlv ls) y).isSome :=
    fun y hy => get?_append_isSome _ _ (nlv_isSome ls hy)
  have hfr := xrefMaybe_frame (m := m) (q := q) elem (is.map (·.x))
  rw [hL] at hfr
  let P : Mem → Value → Prop := fun m' w => (Blocked is → m' = m ∧ w = .bool false) ∧
      (¬ Blocked is → w = .bool true ∧ (∀ i ∈ is, i.Live → i.S.Rep m' i.o (i.upd q)) ∧ PWrites (insW is q) m m')
  obtain ⟨m', w, hcall, hP⟩ := callAt_some (d := D + 1) (P := P) hlk hfr (xrefMaybe_body elem is) (by
    rw [uniq_nil elem (fun r hr => huniq r.1 (hmem r hr)), List.append_nil]
    simp only [List.append_assoc, List.singleton_append]
    refine s_var (hget _ nok) (ev_lit _) ?_
    generalize hl1 : Env.set (("row", Value.ptr q) :: nlv ls) "_ok" (litValue (.bool true)) = loc1
    have h1 : ∀ y, y ≠ "_ok" → loc1.get? y = Env.get? ([("row", Value.ptr q)] ++ nlv ls) y := fun y hy => by
      rw [← hl1, Env.get?_set_ne _ hy]; rfl
    have hrow1 : loc1.get? "row" = some (.ptr q) := by rw [h1 _ (by decide)]; rfl
    have hok1 : loc1.get? "_ok" = some (.bool true) := by
      rw [← hl1, Env.get?_set_self]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hget _ nok)
      rw [show Env.get? (("row", Value.ptr q) :: nlv ls) "_ok" = some w from hw]; rfl
    refine ex_conds is.zipIdx loc1 hnd hrow1 (fun r hr => hcond r.1 (hmem r hr))
      (fun r hr => by rw [h1 _ (xc_ne_ok r.2)]; exact hget _ (nc _ _ (hzx r hr))) ?_
    intro loc2 hfr2 hc2
    refine ex_vias is.zipIdx loc2 hnd ?_ (by rw [hfr2 _ (fun r _ => (xc_ne_row r.2).symm)]; exact hrow1) hc2
      (fun r hr => hvia r.1 (hmem r hr))
      (fun r hr hg => by
        rw [hfr2 _ (fun r' _ => (xc_ne_xp r'.2 r.2).symm), h1 _ (xp_ne_ok r.2)]
        exact hget _ (np _ _ (hzx r hr) hg)) ?_
    · intro hbl loc'
      rw [hfst] at hbl
      exact ⟨_, rfl, fun _ => ⟨rfl, rfl⟩, fun h => absurd hbl h⟩
    · intro hnb loc3 hfr3 hp3
      rw [hfst] at hnb
      have hkeep : ∀ y, y ≠ "_ok" → (∀ k, y ≠ xk k "c") → (∀ k, y ≠ xk k "p") →
          loc3.get? y = Env.get? ([("row", Value.ptr q)] ++ nlv ls) y := fun y h0 hc hp => by
        rw [hfr3 y (fun r _ => hp r.2), hfr2 y (fun r _ => hc r.2), h1 y h0]
      have hloc : InsLocs loc3 q is.zipIdx :=
        { row := by
            rw [hfr3 _ (fun r _ => (xp_ne_row r.2).symm), hfr2 _ (fun r _ => (xc_ne_row r.2).symm)]; exact hrow1
          c := fun r hr => by rw [hfr3 _ (fun r' _ => xc_ne_xp r.2 r'.2)]; exact hc2 r hr
          pp := fun r hr hb hg => by
            rw [hp3 r hr hg]
            cases hpv' : r.1.pv with
            | none => exact absurd ⟨r.1, hmem r hr, hb, hg, hpv'⟩ hnb
            | some o => rw [hpv r.1 (hmem r hr) o hpv']; rfl
          ok := by
            rw [hfr3 _ (fun r _ => (xp_ne_ok r.2).symm), hfr2 _ (fun r _ => (xc_ne_ok r.2).symm)]; exact hok1
          t := fun r hr ht => by
            rw [hkeep _ (by decide) (fun k => (xc_ne_t k).symm) (fun k => (xp_ne_t k).symm)]
            exact hget _ (nt r.1.x (List.mem_map_of_mem (hmem r hr)) (thash_of_ret hco (hmem r hr) ht)) }
      have hLive : ∀ i ∈ is, i.b = true → i.Live := fun i hi hb => by
        cases hg : i.x.ix.ctx.glob with
        | some _ => exact Or.inl (by simp [hg])
        | none =>
          cases hpv' : i.pv with
          | none => exact absurd ⟨i, hi, hb, hg, hpv'⟩ hnb
          | some _ => exact Or.inr (by rw [hpv']; rfl)
      refine ex_inserts is hco m [] is.zipIdx m loc3 (by simp [hfst]) (fun _ h => by simp at h)
        (fun r hr hl => hrep r.1 (hmem r hr) hl)
        (fun r hr hb => ⟨hLive r.1 (hmem r hr) hb, hrdy r.1 (hmem r hr) hb (hLive r.1 (hmem r hr) hb)⟩)
        hloc (PWrites.refl _ _) ?_
      intro m' loc' hrep' hw' hok'
      exact ex_ret (x_ret_some (ev_var hok')) ⟨_, rfl, fun h => absurd h hnb, fun _ => ⟨rfl, hrep', hw'⟩⟩)
  exact ⟨m', w, hcall, hP⟩

/-! ## `Unxref` -/

/-- The view after `Unxref`: the row is gone if it was in. For `Unxref`,
`Ix.b` is the row's membership flag. -/
def Ix.dl {p : Program} (i : Ix p) (q : Path) : i.S.V := if i.b then i.S.del i.v q else i.v

theorem Ix.dl_rows {p : Program} {i : Ix p} {q x : Path} (h : i.S.rows (i.dl q) x) : x = q ∨ i.S.rows i.v x := by
  simp only [Ix.dl] at h
  split at h
  · exact Or.inr (i.S.delRows h)
  · exact Or.inr h

/-- What an index's remove writes, when the row is in it. -/
def Ix.rmW {p : Program} (i : Ix p) (q : Path) : Path → Prop := fun w => i.b = true ∧ i.wfp q w

/-- A field of the row whose name an index neither owns nor writes is not
in its insert's or remove's footprint. -/
theorem wfp_fld_disj {p : Program} {all : List (Ix p)} {q : Path} {D : Nat} (hco : CallOk all q D)
    {r : Ix p} (hr : r ∈ all) (hrL : r.Live) {f : Ident} (hf : f ∉ r.S.on ++ r.S.wn) :
    ∀ w, r.wfp q w → w.overlaps (fldPath q f) = false := by
  have hq : Objs all q q := Or.inl rfl
  have hfp : NameFp (· = q) [f] (fldPath q f) := ⟨q, f, rfl, by simp, rfl⟩
  intro w hw
  rcases hw with hw | hw
  · exact nameFp_disj (S := (· = r.o)) (T := (· = q))
      (fun x y (hx : x = r.o) (hy : y = q) => hco.sep x y (hx ▸ Or.inr ⟨r, hr, hrL, Or.inl rfl⟩) (hy ▸ hq))
      (fun g hg hg' => by simp at hg'; subst hg'; exact hf (List.mem_append_left _ hg)) w _ hw hfp
  · exact nameFp_disj (S := fun x => x = q ∨ r.S.rows r.v x) (T := (· = q))
      (fun x y hx (hy : y = q) => hco.sep x y (by
        rcases hx with rfl | hx
        · exact hq
        · exact Or.inr ⟨r, hr, hrL, Or.inr hx⟩) (hy ▸ hq))
      (fun g hg hg' => by simp at hg'; subst hg'; exact hf (List.mem_append_right _ hg)) w _ hw hfp

theorem rd_keep {W : Path → Prop} {m m' : Mem} (hw : PWrites W m m') {q : Path} {f : Ident}
    (hd : ∀ w, W w → w.overlaps (fldPath q f) = false) (hs : (rdP m q f).isSome) : rdP m' q f = rdP m q f :=
  hw.2 _ hd hs

/-- Another index's flag is kept by an index's insert or remove. -/
theorem flag_keep {p : Program} {all : List (Ix p)} {q : Path} {D : Nat} (hco : CallOk all q D)
    {r i : Ix p} (hr : r ∈ all) (hi : i ∈ all) (hrL : r.Live) (hne : r.x.ix.ctx ≠ i.x.ix.ctx) :
    ∀ w, r.wfp q w → w.overlaps (fldPath q (i.x.ix.ctx.xfN "in")) = false :=
  wfp_fld_disj hco hr hrL (fun h => (hco.apart r hr i hi hne).1 _ h
    (List.mem_append_right _ (i.S.wnR _ i.S.inW)))

/-- The row's `via`s are kept by the indexes' writes. -/
theorem insW_fld_keep {p : Program} {all : List (Ix p)} {q : Path} {D : Nat} (hco : CallOk all q D)
    (hL : ∀ j ∈ all, j.b = true → j.Live) {f : Ident} (hf : ∀ j ∈ all, f ∉ j.S.on ++ j.S.rn)
    {m0 m : Mem} (hw : PWrites (insW all q) m0 m) (hs : (rdP m0 q f).isSome) : rdP m q f = rdP m0 q f :=
  rd_keep hw (fun w ⟨j, hj, hb, hwj⟩ => wfp_fld_disj hco hj (hL j hj hb) (fun h => hf j hj (by
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (j.S.wnR _ h))) w hwj) hs

/-- `Unxref`'s removal from the `k`-th index. -/
def remStmt (x : XrefIx) (k : Nat) : List Stmt :=
  let rm := call (x.ix.ctx.fn "Remove") (parArgs x k ++ [rv "row"])
  match x.ix.ctx.glob, x.via with
  | some _, _ => [when (rf "row" (memberFlag x.ix)) [rm]]
  | none, some v =>
    [ set (lv (xk k "p")) (rf "row" v)
    , when (land (rf "row" (memberFlag x.ix)) (notNull (xk k "p") x.ix.ctx.owner)) [rm] ]
  | none, none => []

/-- **One removal**: if the row is in the index, it is taken out and its
flag cleared; otherwise nothing is written. -/
theorem rem_one {prog : Program} {Q : CSubset.Store → Outcome → Prop} {tail : List Stmt} {q : Path} {D : Nat}
    {all : List (Ix prog)} (hco : CallOk all q D) {r : Ix prog × Nat} (hrA : r.1 ∈ all) (hdep : r.1.S.kRem ≤ D)
    (hL : r.1.b = true → r.1.Live) {m : Mem} {loc : Env}
    (hvia : r.1.x.ix.ctx.glob = none → ∃ v, r.1.x.via = some v ∧ rdP m q v = some (RbtreeC.encPtr r.1.pv))
    (hpv : ∀ o, r.1.pv = some o → o = r.1.o)
    (hrow : loc.get? "row" = some (.ptr q)) (hs : r.1.x.ix.ctx.glob = none → (loc.get? (xk r.2 "p")).isSome)
    (hrep : r.1.Live → r.1.S.Rep m r.1.o r.1.v)
    (hflag : rdP m q (r.1.x.ix.ctx.xfN "in") = some (.bool r.1.b)) (hmem : r.1.b = true → r.1.S.mem r.1.v q)
    (k : ∀ m1 loc1, (r.1.Live → r.1.S.Rep m1 r.1.o (r.1.dl q)) →
      rdP m1 q (r.1.x.ix.ctx.xfN "in") = some (.bool false) → PWrites (r.1.rmW q) m m1 →
      (∀ y, y ≠ xk r.2 "p" → loc1.get? y = loc.get? y) → Ex prog (cl prog (D + 1)) tail (m1.toStore loc1) Q) :
    Ex prog (cl prog (D + 1)) (remStmt r.1.x r.2 ++ tail) (m.toStore loc) Q := by
  -- the row was in: remove it, given the owner argument
  have hdo : ∀ loc1, loc1.get? "row" = some (.ptr q) →
      (r.1.x.ix.ctx.glob = none → loc1.get? (xk r.2 "p") = some (.ptr r.1.o)) →
      (∀ y, y ≠ xk r.2 "p" → loc1.get? y = loc.get? y) → r.1.b = true →
      Ex prog (cl prog (D + 1)) (call (r.1.x.ix.ctx.fn "Remove") (parArgs r.1.x r.2 ++ [rv "row"]) :: tail)
        (m.toStore loc1) Q := by
    intro loc1 hrow1 hp1 hfr1 hb
    have hrL := hL hb
    have hown := hco.own r.1 hrA hrL
    obtain ⟨m1, hcall, hrep1, hfl1, hpw1⟩ := r.1.S.remove (D - r.1.S.kRem) hown (hrep hrL) (hmem hb)
    rw [Nat.sub_add_cancel hdep] at hcall
    refine ex_call (d := D) (parArgs_eval hown hp1 hrow1) hcall ?_
    refine k m1 loc1 (fun _ => by simpa [Ix.dl, hb] using hrep1) hfl1
      (hpw1.mono (fun w h => ⟨hb, by
        rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (NameFp.mono (fun x hx => Or.inr hx) (fun f hf => hf) w h)⟩)) hfr1
  -- the row was not in: nothing happens
  have hskip : ∀ loc1, (∀ y, y ≠ xk r.2 "p" → loc1.get? y = loc.get? y) → r.1.b = false →
      Ex prog (cl prog (D + 1)) tail (m.toStore loc1) Q := fun loc1 hfr1 hb =>
    k m loc1 (fun hl => by simpa [Ix.dl, hb] using hrep hl) (by rw [hflag, hb])
      (PWrites.refl _ _) hfr1
  unfold remStmt
  split
  · rename_i g hg
    refine ex_when (ev_pq hrow hflag) ?_
    cases hb : r.1.b
    · simpa using hskip loc (fun _ _ => rfl) hb
    · simpa using hdo loc hrow (fun h => by rw [hg] at h; cases h) (fun _ _ => rfl) hb
  · rename_i v hg hv
    obtain ⟨v', hv', hrd⟩ := hvia hg
    rw [hv] at hv'; cases hv'
    simp only [List.cons_append, List.nil_append]
    refine s_var (hs hg) (ev_pq hrow hrd) ?_
    have hfr1 : ∀ y, y ≠ xk r.2 "p" → (loc.set (xk r.2 "p") (RbtreeC.encPtr r.1.pv)).get? y = loc.get? y :=
      fun y hy => Env.get?_set_ne _ hy _
    have hrow1 := (hfr1 _ (xp_ne_row r.2).symm).trans hrow
    have hp1 : (loc.set (xk r.2 "p") (RbtreeC.encPtr r.1.pv)).get? (xk r.2 "p") = some (RbtreeC.encPtr r.1.pv) := by
      rw [Env.get?_set_self]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hs hg); rw [hw]; rfl
    cases hb : r.1.b
    · refine ex_when (ev_land_false (ev_pq hrow1 (hb ▸ hflag))) ?_
      simpa using hskip _ hfr1 hb
    · have hrL := hL hb
      have hsome : r.1.pv = some r.1.o := by
        rcases hrL with h | h
        · rw [hg] at h; cases h
        · obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp h
          rw [ho, hpv o ho]
      refine ex_when (ev_land_true (ev_pq hrow1 (hb ▸ hflag)) (RbtreeC.ev_ne_null_ptr hp1 _)) ?_
      rw [show r.1.pv.isSome = true by rw [hsome]; rfl]
      simpa using hdo _ hrow1 (fun _ => by rw [hp1, hsome]; rfl) hfr1 hb
  · rename_i hg hn
    obtain ⟨v, hv, -⟩ := hvia hg
    rw [hn] at hv; cases hv

/-- **The removals**: each index the row is in loses it and clears its flag;
every other index keeps its representation; only the removals' footprints
are written. -/
theorem ex_removes {prog : Program} {Q : CSubset.Store → Outcome → Prop} {as : List Stmt} {q : Path} {D : Nat}
    (all : List (Ix prog)) (hco : CallOk all q D) (hdep : ∀ i ∈ all, i.S.kRem ≤ D)
    (hL : ∀ i ∈ all, i.b = true → i.Live) (m0 : Mem)
    (hvia : ∀ i ∈ all, i.x.ix.ctx.glob = none →
      ∃ v, i.x.via = some v ∧ rdP m0 q v = some (RbtreeC.encPtr i.pv) ∧ ∀ j ∈ all, v ∉ j.S.on ++ j.S.rn)
    (hpv : ∀ i ∈ all, ∀ o, i.pv = some o → o = i.o) :
    ∀ (done : List (Ix prog)) (rs : List (Ix prog × Nat)) (m : Mem) (loc : Env),
      (∀ i ∈ done ++ rs.map (·.1), i ∈ all) →
      ((done ++ rs.map (·.1)).map (·.x.ix.ctx)).Nodup → (rs.map (·.2)).Nodup →
      loc.get? "row" = some (.ptr q) →
      (∀ r ∈ rs, r.1.x.ix.ctx.glob = none → (loc.get? (xk r.2 "p")).isSome) →
      (∀ i ∈ done, i.Live → i.S.Rep m i.o (i.dl q)) →
      (∀ i ∈ done, rdP m q (i.x.ix.ctx.xfN "in") = some (.bool false)) →
      (∀ r ∈ rs, r.1.Live → r.1.S.Rep m r.1.o r.1.v) →
      (∀ r ∈ rs, rdP m q (r.1.x.ix.ctx.xfN "in") = some (.bool r.1.b)) →
      (∀ r ∈ rs, r.1.b = true → r.1.S.mem r.1.v q) →
      PWrites (insW all q) m0 m →
      (∀ m' loc', (∀ i ∈ done ++ rs.map (·.1), i.Live → i.S.Rep m' i.o (i.dl q)) →
        (∀ i ∈ done ++ rs.map (·.1), rdP m' q (i.x.ix.ctx.xfN "in") = some (.bool false)) →
        PWrites (insW all q) m0 m' → loc'.get? "row" = some (.ptr q) →
        Ex prog (cl prog (D + 1)) as (m'.toStore loc') Q) →
      Ex prog (cl prog (D + 1)) (rs.flatMap (fun r => remStmt r.1.x r.2) ++ as) (m.toStore loc) Q
  | done, [], m, loc, _, _, _, hrow, _, hd, hdf, _, _, _, hw, k => by
    simpa using k m loc (by simpa using hd) (by simpa using hdf) hw hrow
  | done, r :: rs, m, loc, hsub, hnd, hnk, hrow, hs, hd, hdf, hr, hrf, hrm, hw, k => by
    have hrA : r.1 ∈ all := hsub r.1 (by simp)
    have hctx := ctx_ne_of hnd rfl
    have hin : ∀ i ∈ done ++ rs.map (·.1), i ∈ all := fun i hi => hsub i (by
      rcases List.mem_append.mp hi with hi | hi
      · exact List.mem_append_left _ hi
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hi))
    simp only [List.flatMap_cons, List.append_assoc]
    refine rem_one hco hrA (hdep r.1 hrA) (hL r.1 hrA)
      (fun hg => by
        obtain ⟨v, hv, hrd, hvn⟩ := hvia r.1 hrA hg
        exact ⟨v, hv, by rw [insW_fld_keep hco hL hvn hw (by rw [hrd]; rfl), hrd]⟩)
      (hpv r.1 hrA) hrow (hs r (by simp)) (hr r (by simp)) (hrf r (by simp)) (hrm r (by simp)) ?_
    intro m1 loc1 hrep1 hfl1 hpw1 hfr1
    -- what `r`'s removal writes misses everything another index reads
    have hdisj : ∀ i ∈ done ++ rs.map (·.1), ∀ v' : i.S.V, (∀ x, i.S.rows v' x → x = q ∨ i.S.rows i.v x) →
        i.Live → ∀ w rr, r.1.rmW q w → i.rfp v' q rr → w.overlaps rr = false := by
      intro i hi v' hv' hiL w rr ⟨hb, hw'⟩ hrr
      exact wfp_disj hco hrA (hin i hi) (hL r.1 hrA hb) hiL (hctx i hi) v' hv' w rr hw' hrr
    have hfk : ∀ i ∈ done ++ rs.map (·.1), ∀ w, r.1.rmW q w → w.overlaps (fldPath q (i.x.ix.ctx.xfN "in")) = false :=
      fun i hi w ⟨hb, hw'⟩ => flag_keep hco hrA (hin i hi) (hL r.1 hrA hb) (hctx i hi) w hw'
    have hmemD : ∀ i ∈ done, i ∈ done ++ rs.map (·.1) := fun i hi => List.mem_append_left _ hi
    have hmemR : ∀ r' ∈ rs, r'.1 ∈ done ++ rs.map (·.1) := fun r' hr' =>
      List.mem_append_right _ (List.mem_map_of_mem hr')
    have hnd' : (((done ++ [r.1]) ++ rs.map (·.1)).map (·.x.ix.ctx)).Nodup := by simpa using hnd
    have hnk' : (rs.map (·.2)).Nodup := (List.nodup_cons.mp (by simpa using hnk)).2
    have hset : ∀ i, i ∈ (done ++ [r.1]) ++ rs.map (·.1) ↔ i ∈ done ++ (r :: rs).map (·.1) := fun i => by simp
    refine ex_removes all hco hdep hL m0 hvia hpv (done ++ [r.1]) rs m1 loc1
      (fun i hi => hsub i ((hset i).mp hi)) hnd' hnk'
      ((hfr1 _ (xp_ne_row r.2).symm).trans hrow)
      (fun r' hr' hg => by
        rw [hfr1 _ (xk_ne_of (nodup_tail_ne hnk r' hr')).symm]
        exact hs r' (by simp [hr']) hg)
      (fun i hi hiL => by
        rcases List.mem_append.mp hi with hi | hi
        · exact Ix.rep_keep hpw1 (hdisj i (hmemD i hi) (i.dl q) (fun x hx => Ix.dl_rows hx) hiL) (hd i hi hiL)
        · simp at hi; subst hi; exact hrep1 hiL)
      (fun i hi => by
        rcases List.mem_append.mp hi with hi | hi
        · rw [rd_keep hpw1 (hfk i (hmemD i hi)) (by rw [hdf i hi]; rfl)]; exact hdf i hi
        · simp at hi; subst hi; exact hfl1)
      (fun r' hr' hiL => Ix.rep_keep hpw1 (hdisj r'.1 (hmemR r' hr') r'.1.v (fun x hx => Or.inr hx) hiL)
        (hr r' (by simp [hr']) hiL))
      (fun r' hr' => by
        rw [rd_keep hpw1 (hfk r'.1 (hmemR r' hr')) (by rw [hrf r' (by simp [hr'])]; rfl)]
        exact hrf r' (by simp [hr']))
      (fun r' hr' => hrm r' (by simp [hr']))
      (hw.trans (hpw1.mono (fun w ⟨hb, h⟩ => ⟨r.1, hrA, hb, h⟩)))
      (fun m' loc' h1 h2 h3 h4 => k m' loc' (fun i hi => h1 i ((hset i).mpr hi))
        (fun i hi => h2 i ((hset i).mpr hi)) h3 h4)

theorem mem_eraseDups_loop {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (as bs : List α) (a : α), a ∈ as ∨ a ∈ bs → a ∈ List.eraseDupsBy.loop (· == ·) as bs
  | [], bs, a, h => by
    simp only [List.eraseDupsBy.loop, List.mem_reverse]
    simpa using h
  | x :: as, bs, a, h => by
    simp only [List.eraseDupsBy.loop]
    split
    · rename_i hany
      refine mem_eraseDups_loop as bs a ?_
      rcases h with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hany
          rw [beq_iff_eq.mp e]; exact Or.inr hy
        · exact Or.inl h
      · exact Or.inr h
    · refine mem_eraseDups_loop as (x :: bs) a ?_
      rcases h with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)

theorem mem_eraseDups' {α : Type} [BEq α] [LawfulBEq α] {l : List α} {a : α} (h : a ∈ l) : a ∈ l.eraseDups :=
  mem_eraseDups_loop l [] a (Or.inl h)

/-- The `via`s `Unxref` clears, each once. -/
def viasOf (xs : List XrefIx) : List (Ident × Ident) :=
  (xs.filterMap (fun x => x.via.map (fun v => (v, x.viaTo)))).eraseDups

theorem mem_viasOf {xs : List XrefIx} {x : XrefIx} (hx : x ∈ xs) {v : Ident} (hv : x.via = some v) :
    (v, x.viaTo) ∈ viasOf xs :=
  mem_eraseDups' (List.mem_filterMap.mpr ⟨x, hx, by simp [hv]⟩)

theorem of_mem_eraseDups_loop {α : Type} [BEq α] :
    ∀ (as bs : List α) (a : α), a ∈ List.eraseDupsBy.loop (· == ·) as bs → a ∈ as ∨ a ∈ bs
  | [], bs, a, h => by
    simp only [List.eraseDupsBy.loop, List.mem_reverse] at h; exact Or.inr h
  | x :: as, bs, a, h => by
    simp only [List.eraseDupsBy.loop] at h
    split at h
    · rcases of_mem_eraseDups_loop as bs a h with h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact Or.inr h
    · rcases of_mem_eraseDups_loop as (x :: bs) a h with h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inl (List.mem_cons_self ..)
        · exact Or.inr h

theorem of_mem_viasOf {xs : List XrefIx} {w : Ident × Ident} (h : w ∈ viasOf xs) :
    ∃ x ∈ xs, x.via = some w.1 := by
  rcases of_mem_eraseDups_loop _ [] w h with h | h
  · obtain ⟨x, hx, e⟩ := List.mem_filterMap.mp h
    refine ⟨x, hx, ?_⟩
    cases hv : x.via with
    | none => simp [hv] at e
    | some v => simp [hv] at e; rw [← e]
  · simp at h

/-- `Unxref`'s body, over the indexes in order. -/
theorem unxref_body {p : Program} (elem : Ident) (is : List (Ix p)) :
    (unxrefDef elem (is.map (·.x))).body = blk (is.zipIdx.reverse.flatMap (fun r => remStmt r.1.x r.2) ++
      (viasOf (is.map (·.x))).map (fun w => set (fx "row" w.1) (nul w.2))) := by
  simp only [unxrefDef]
  rw [List.zipIdx_map, ← List.map_reverse, List.flatMap_map]
  rfl

theorem unxref_frame {m : Mem} {q : Path} (elem : Ident) (xs : List XrefIx) :
    buildFrame m (unxrefDef elem xs) [.ptr q] = .ok ([("row", .ptr q)] ++ nlv (unxrefDef elem xs).locals) := by
  simp only [buildFrame]
  rw [show bindParams (unxrefDef elem xs).params [.ptr q] = .ok [("row", .ptr q)] from rfl]
  simp only [bind, Except.bind]
  refine foldlM_consts (fun acc ld h => by simp [ev_initV h]) _ _ ?_
  intro ld hld
  simp only [unxrefDef, List.mem_flatMap] at hld
  obtain ⟨a, -, h⟩ := hld
  split at h <;> simp at h; subst h; exact Or.inr ⟨_, rfl⟩

theorem unxref_names (elem : Ident) (xs : List XrefIx) :
    ∀ x k, (x, k) ∈ xs.zipIdx → x.ix.ctx.glob = none → xk k "p" ∈ (unxrefDef elem xs).locals.map (·.name) := by
  intro x k h hg
  simp only [unxrefDef, List.map_flatMap, List.mem_flatMap]
  exact ⟨(x, k), List.mem_reverse.mpr h, by simp [hg, ptrL]⟩

/-- **Clearing the `via`s**: each is written `NULL`, nothing else. -/
theorem ex_clr {prog : Program} {cc : Cl} {Q : CSubset.Store → Outcome → Prop} {as : List Stmt} {q : Path}
    {loc : Env} (hrow : loc.get? "row" = some (.ptr q)) :
    ∀ (vs : List (Ident × Ident)) (m : Mem), (∀ w ∈ vs, (rdP m q w.1).isSome) →
      (∀ m', (∀ w ∈ vs, rdP m' q w.1 = some .null) → PWrites (fun r => ∃ w ∈ vs, r = fldPath q w.1) m m' →
        Ex prog cc as (m'.toStore loc) Q) →
      Ex prog cc (vs.map (fun w => set (fx "row" w.1) (nul w.2)) ++ as) (m.toStore loc) Q
  | [], m, _, k => k m (fun _ h => by simp at h) (PWrites.refl _ _)
  | w :: vs, m, hs, k => by
    simp only [List.map_cons, List.cons_append]
    obtain ⟨w0, hw0⟩ := Option.isSome_iff_exists.mp (hs w (by simp))
    refine ex_cons (x_set_pq hrow hw0 (rfl : evalExpr _ (nul w.2) = .ok .null)) ?_
    have hs1 : ∀ w' ∈ vs, (rdP (wrP m q w.1 .null) q w'.1).isSome := fun w' hw' => by
      by_cases e : w'.1 = w.1
      · rw [e, rdP_wrP_self (hs w (by simp))]; rfl
      · rw [rdP_wrP_fld _ _ e]; exact hs w' (by simp [hw'])
    refine ex_clr hrow vs _ hs1 (fun m' hv hpw => k m' (fun w' hw' => ?_) ?_)
    · rcases List.mem_cons.mp hw' with rfl | hw'
      · by_cases hin : ∃ w'' ∈ vs, w''.1 = w'.1
        · obtain ⟨w'', h1, h2⟩ := hin; rw [← h2]; exact hv w'' h1
        · have hn : ∀ w'' ∈ vs, w''.1 ≠ w'.1 := fun w'' h1 h2 => hin ⟨w'', h1, h2⟩
          rw [rd_keep hpw (fun r ⟨w'', h1, e⟩ => e ▸ fldPath_ne_disjoint (hn w'' h1))
            (by rw [rdP_wrP_self (hs w' (by simp))]; rfl), rdP_wrP_self (hs w' (by simp))]
      · exact hv w' hw'
    · refine ((PWrites.refl _ m).wrP (q := q) (f := w.1) ⟨w, by simp, rfl⟩ .null).trans
        (hpw.mono (fun r ⟨w'', h1, e⟩ => ⟨w'', by simp [h1], e⟩))

/-- **`Unxref(row)`**: the row leaves every index it is in, every flag is
clear, every `via` is `NULL`; every index's view loses the row if it had it
and is otherwise unchanged; only the removals' footprints and the `via`s
were written. -/
theorem unxref_spec {p : Program} {elem : Ident} {is : List (Ix p)} {q : Path} {D : Nat} {m : Mem}
    (hlk : lookupFun p s!"{elem}_Unxref" = .ok (unxrefDef elem (is.map (·.x))))
    (hst : staticOkB is D = true) (hsep : ∀ a b, Objs is q a → Objs is q b → Sep a b)
    (hown : ∀ i ∈ is, i.Live → OwnerAt i.x.ix.ctx i.o) (hL : ∀ i ∈ is, i.b = true → i.Live)
    (hflag : ∀ i ∈ is, rdP m q (i.x.ix.ctx.xfN "in") = some (.bool i.b))
    (hmem : ∀ i ∈ is, i.b = true → i.S.mem i.v q)
    (hvr0 : ∀ i ∈ is, ∀ v, i.x.via = some v → rdP m q v = some (RbtreeC.encPtr i.pv))
    (hpv : ∀ i ∈ is, ∀ o, i.pv = some o → o = i.o)
    (hrep : ∀ i ∈ is, i.Live → i.S.Rep m i.o i.v) :
    ∃ m', callAt p (D + 1) m s!"{elem}_Unxref" [.ptr q] = .ok (m', none) ∧
      (∀ i ∈ is, i.Live → i.S.Rep m' i.o (i.dl q)) ∧
      (∀ i ∈ is, rdP m' q (i.x.ix.ctx.xfN "in") = some (.bool false)) ∧
      (∀ i ∈ is, ∀ v, i.x.via = some v → rdP m' q v = some .null) ∧
      PWrites (fun w => insW is q w ∨ ∃ i ∈ is, ∃ v, i.x.via = some v ∧ w = fldPath q v) m m' := by
  have hco := staticOk_callOk hst hsep hown
  have hfa := (staticOk_facts hst).2.2
  have hdep : ∀ i ∈ is, i.S.kRem ≤ D := fun i hi => (hfa i hi).2.2.2.1
  have hvia : ∀ i ∈ is, i.x.ix.ctx.glob = none → ∃ v, i.x.via = some v := fun i hi => (hfa i hi).2.2.2.2.2.1
  have hvr : ∀ i ∈ is, ∀ v, i.x.via = some v →
      rdP m q v = some (RbtreeC.encPtr i.pv) ∧ ∀ j ∈ is, v ∉ j.S.on ++ j.S.rn :=
    fun i hi v hv => ⟨hvr0 i hi v hv, (hfa i hi).2.2.2.2.2.2 v hv⟩
  have hfst : is.zipIdx.reverse.map (·.1) = is.reverse := by rw [List.map_reverse, List.zipIdx_map_fst]
  have hmem' : ∀ r ∈ is.zipIdx.reverse, r.1 ∈ is := fun r hr =>
    List.mem_reverse.mp (hfst ▸ List.mem_map_of_mem hr)
  have hnk : (is.zipIdx.reverse.map (·.2)).Nodup := by
    rw [List.map_reverse]; exact (List.reverse_perm _).nodup_iff.mpr (by simp [List.nodup_range'])
  have hzx : ∀ r ∈ is.zipIdx.reverse, (r.1.x, r.2) ∈ (is.map (·.x)).zipIdx := fun r hr => by
    rw [List.zipIdx_map]; exact List.mem_map_of_mem (f := Prod.map (·.x) id) (List.mem_reverse.mp hr)
  have np := unxref_names elem (is.map (·.x))
  generalize hL' : (unxrefDef elem (is.map (·.x))).locals = ls at np
  have hfr := unxref_frame (m := m) (q := q) elem (is.map (·.x))
  rw [hL'] at hfr
  have hvia' : ∀ i ∈ is, i.x.ix.ctx.glob = none →
      ∃ v, i.x.via = some v ∧ rdP m q v = some (RbtreeC.encPtr i.pv) ∧ ∀ j ∈ is, v ∉ j.S.on ++ j.S.rn :=
    fun i hi hg => by
      obtain ⟨v, hv⟩ := hvia i hi hg
      exact ⟨v, hv, (hvr i hi v hv).1, (hvr i hi v hv).2⟩
  let P : Mem → Prop := fun m' => (∀ i ∈ is, i.Live → i.S.Rep m' i.o (i.dl q)) ∧
      (∀ i ∈ is, rdP m' q (i.x.ix.ctx.xfN "in") = some (.bool false)) ∧
      (∀ i ∈ is, ∀ v, i.x.via = some v → rdP m' q v = some .null) ∧
      PWrites (fun w => insW is q w ∨ ∃ i ∈ is, ∃ v, i.x.via = some v ∧ w = fldPath q v) m m'
  obtain ⟨m', hcall, hP⟩ := callAt_none (d := D + 1) (P := P) hlk hfr (unxref_body elem is) (by
    have hrow0 : Env.get? ([("row", Value.ptr q)] ++ nlv ls) "row" = some (.ptr q) := rfl
    rw [← List.append_nil (List.map (fun w => set (fx "row" w.1) (nul w.2)) (viasOf (is.map (·.x))))]
    refine ex_removes is hco hdep hL m hvia' hpv [] is.zipIdx.reverse m _
      (fun i hi => by rw [List.nil_append, hfst, List.mem_reverse] at hi; exact hi)
      (by rw [List.nil_append, hfst, List.map_reverse]; exact (List.reverse_perm _).nodup_iff.mpr hco.ctx) hnk hrow0
      (fun r hr hg => get?_append_isSome _ _ (nlv_isSome ls (np _ _ (hzx r hr) hg)))
      (fun _ h => by simp at h) (fun _ h => by simp at h)
      (fun r hr hl => hrep r.1 (hmem' r hr) hl) (fun r hr => hflag r.1 (hmem' r hr))
      (fun r hr hb => hmem r.1 (hmem' r hr) hb) (PWrites.refl _ _) ?_
    intro m1 loc1 hrep1 hfl1 hw1 hrow1
    have hin : ∀ i, i ∈ [] ++ is.zipIdx.reverse.map (·.1) ↔ i ∈ is := fun i => by
      rw [List.nil_append, hfst, List.mem_reverse]
    -- the `via`s read as before
    have hv1 : ∀ i ∈ is, ∀ v, i.x.via = some v → rdP m1 q v = rdP m q v := fun i hi v hv =>
      insW_fld_keep hco hL (hvr i hi v hv).2 hw1 (by rw [(hvr i hi v hv).1]; rfl)
    have hvn : ∀ w ∈ viasOf (is.map (·.x)), ∃ i ∈ is, i.x.via = some w.1 := fun w hw => by
      obtain ⟨x, hx, hv⟩ := of_mem_viasOf hw
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact ⟨i, hi, hv⟩
    refine ex_clr hrow1 _ m1 (fun w hw => by
        obtain ⟨i, hi, hv⟩ := hvn w hw
        rw [hv1 i hi _ hv, (hvr i hi _ hv).1]; rfl) ?_
    intro m' hnull hw2
    -- what clearing writes misses every index's reads and flags
    have hd2 : ∀ i ∈ is, i.Live → ∀ w rr, (∃ w' ∈ viasOf (is.map (·.x)), w = fldPath q w'.1) →
        i.rfp (i.dl q) q rr → w.overlaps rr = false := by
      intro i hi hiL w rr ⟨w', hw', e⟩ hrr
      obtain ⟨j, hj, hv⟩ := hvn w' hw'
      have hnot := (hvr j hj _ hv).2 i hi
      have hfp : NameFp (· = q) [w'.1] w := ⟨q, w'.1, rfl, by simp, e⟩
      have hq : Objs is q q := Or.inl rfl
      rcases hrr with hrr | hrr
      · exact nameFp_disj (S := (· = q)) (T := (· = i.o))
          (fun x y (hx : x = q) (hy : y = i.o) => hco.sep x y (hx ▸ hq) (hy ▸ Or.inr ⟨i, hi, hiL, Or.inl rfl⟩))
          (fun f hf hf' => by simp at hf; subst hf; exact hnot (List.mem_append_left _ hf')) w rr hfp hrr
      · exact nameFp_disj (S := (· = q)) (T := fun x => x = q ∨ i.S.rows (i.dl q) x)
          (fun x y (hx : x = q) hy => hco.sep x y (hx ▸ hq) (by
            rcases hy with rfl | hy
            · exact hq
            · rcases Ix.dl_rows hy with rfl | hy
              · exact hq
              · exact Or.inr ⟨i, hi, hiL, Or.inr hy⟩))
          (fun f hf hf' => by simp at hf; subst hf; exact hnot (List.mem_append_right _ hf')) w rr hfp hrr
    refine ex_nil ⟨rfl, fun i hi hiL => ?_, fun i hi => ?_, fun i hi v hv => ?_, ?_⟩
    · exact Ix.rep_keep hw2 (hd2 i hi hiL) (hrep1 i ((hin i).mpr hi) hiL)
    · have hf1 := hfl1 i ((hin i).mpr hi)
      show rdP m' q (i.x.ix.ctx.xfN "in") = some (.bool false)
      rw [rd_keep hw2 (fun w ⟨w', hw', e⟩ => by
          obtain ⟨j, hj, hv⟩ := hvn w' hw'
          have hne : w'.1 ≠ i.x.ix.ctx.xfN "in" := fun h =>
            (hvr j hj _ hv).2 i hi (List.mem_append_right _ (h ▸ i.S.wnR _ i.S.inW))
          exact e ▸ fldPath_ne_disjoint hne) (by rw [hf1]; rfl), hf1]
    · exact hnull _ (mem_viasOf (List.mem_map_of_mem hi) hv)
    · exact (hw1.mono (fun w h => Or.inl h)).trans (hw2.mono (fun w ⟨w', hw', e⟩ => by
        obtain ⟨j, hj, hv⟩ := hvn w' hw'
        exact Or.inr ⟨j, hj, w'.1, hv, e⟩)))
  exact ⟨m', hcall, hP⟩

end Amcc.Gen.Xref
