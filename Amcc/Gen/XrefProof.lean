import Amcc.Gen.Schema
import Amcc.Gen.Calls
import Amcc.Logic.Ex
import Amcc.Gen.RbtreeC
import Amcc.Logic.Fresh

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
representation, what its insert and remove do to them, and what it touches —
the names `on` on its owner, `wn` written on rows, `rn` read on rows, and
`aux`, the blocks it owns besides (a hash's buckets: the block its owner
points at, read in the memory at hand). A unique index also offers its
`Find`, by which `XrefMaybe` checks that no other row has the key (`Fit`). -/
structure IxSpec (p : Program) (c : FieldCtx) where
  /-- The view: the rows in order, a set, … -/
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
  /-- The block roots the index owns at owner `o` in memory `m`. -/
  aux : Mem → Path → Path → Prop
  /-- Row `q`, not in the index, ready to go in. -/
  Ready : Mem → Path → V → Path → Prop
  /-- No row of the index stops `q` going in (for a unique index: none has its key). -/
  Fit : Mem → Path → V → Path → Prop
  /-- The separation and size an insert needs. -/
  Ok : Path → V → Path → Prop
  /-- The insert's name, and what it returns when it succeeds. -/
  insOp : String
  insRet : Option Value
  /-- The call depth the insert, the remove and the find need. -/
  kIns : Nat
  kRem : Nat
  kFind : Nat
  insert : ∀ {m o v q} (d : Nat), m.Fresh → OwnerAt c o → Rep m o v → Ready m o v q → Fit m o v q → Ok o v q →
    (∃ m', callAt p (d + kIns) m (c.fn insOp) (argsV c o ++ [.ptr q]) = .ok (m', insRet) ∧
      Rep m' o (ins v q) ∧ mem (ins v q) q ∧
      PWrites (fun w => NameFp (· = o) on w ∨ NameFp (fun x => x = q ∨ rows v x) wn w ∨ aux m o w) m m' ∧
      ∀ w, aux m' o w → aux m o w ∨ ∃ b, m.next ≤ b ∧ w = ⟨.blk b, []⟩) ∨
    ∃ k, callAt p (d + kIns) m (c.fn insOp) (argsV c o ++ [.ptr q]) = .error (.trap k)
  remove : ∀ {m o v q} (d : Nat), OwnerAt c o → Rep m o v → mem v q →
    ∃ m', callAt p (d + kRem) m (c.fn "Remove") (argsV c o ++ [.ptr q]) = .ok (m', none) ∧
      Rep m' o (del v q) ∧ Ready m' o (del v q) q ∧ rdP m' q (c.xfN "in") = some (.bool false) ∧
      PWrites (fun w => NameFp (· = o) on w ∨ NameFp (rows v) wn w ∨ aux m o w) m m' ∧
      ∀ w, aux m' o w → aux m o w
  repReads : ∀ {m m' o v}, Rep m o v →
    (∀ r, NameFp (· = o) on r ∨ NameFp (rows v) rn r ∨ aux m o r → readMem m' r = readMem m r) → Rep m' o v
  readyReads : ∀ {m m' o v q}, Rep m o v → Ready m o v q →
    (∀ r, NameFp (· = q) rn r ∨ NameFp (· = o) on r ∨ NameFp (rows v) rn r ∨ aux m o r →
      readMem m' r = readMem m r) → Ready m' o v q
  fitReads : ∀ {m m' o v q}, Rep m o v → Ready m o v q → Fit m o v q →
    (∀ r, NameFp (· = q) rn r ∨ NameFp (· = o) on r ∨ NameFp (rows v) rn r ∨ aux m o r →
      readMem m' r = readMem m r) → Fit m' o v q
  /-- The blocks are found through the owner's names. -/
  auxReads : ∀ {m m' o}, (∀ r, NameFp (· = o) on r → readMem m' r = readMem m r) → ∀ w, aux m' o w ↔ aux m o w
  /-- The field names of the records in its blocks (`[]`: blocks of pointers). -/
  auxF : List Ident := []
  /-- Each block holds an array of pointers or of `auxF`-records, so no field
  of another name is in it. -/
  auxPtr : ∀ {m o v}, Rep m o v → ∀ w, aux m o w →
    ∃ b vs, w = ⟨.blk b, []⟩ ∧ readMem m w = some (.arr vs) ∧ ∀ x ∈ vs, ElemV auxF x
  /-- None of its own names is a record field of its blocks. -/
  auxOwn : ∀ f, (f ∈ on ∨ f ∈ rn ∨ f ∈ wn) → f ∉ auxF := by intro _ _ h; simp at h
  /-- What `Rep` and `Ready` read by name can be read. -/
  repReadable : ∀ {m o v}, Rep m o v → ∀ r, (NameFp (· = o) on r ∨ NameFp (rows v) rn r) → (readMem m r).isSome
  readyReadable : ∀ {m o v q}, Ready m o v q → ∀ r, NameFp (· = q) rn r → (readMem m r).isSome
  /-- A member's flag is set; a ready row's is clear. -/
  memFlag : ∀ {m o v q}, Rep m o v → mem v q → rdP m q (c.xfN "in") = some (.bool true)
  readyFlag : ∀ {m o v q}, Ready m o v q → rdP m q (c.xfN "in") = some (.bool false)
  memRows : ∀ {v q}, mem v q → rows v q
  insRows : ∀ {v q x}, rows (ins v q) x → x = q ∨ rows v x
  delRows : ∀ {v q x}, rows (del v q) x → rows v x
  /-- The flag is one of the names it writes and reads. -/
  inW : c.xfN "in" ∈ wn
  wnR : ∀ f ∈ wn, f ∈ rn
  /-- For a unique index, the key's field on the row. -/
  uniqKey : Option Ident
  /-- The key is a string: `Find` is given its span (`keyArg`). -/
  uniqStr : Bool := false
  /-- `Find(key)` says whether `q` fits: `NULL` or `q` itself exactly when it does. -/
  find : ∀ {m o v q key} (d : Nat), uniqKey = some key → OwnerAt c o → Rep m o v → Ready m o v q →
    ∃ kv w, (∀ loc : Env, loc.get? "row" = some (.ptr q) → evalExpr (m.toStore loc) (keyArg uniqStr key) = .ok kv) ∧
      callAt p (d + kFind) m (c.fn "Find") (argsV c o ++ [kv]) = .ok (m, some w) ∧
      ((w = .null ∨ w = .ptr q) ↔ Fit m o v q) ∧ (w = .null ∨ ∃ r, w = .ptr r)
  /-- card `t5a`: the index is checked by `Get()` (a `Ptr`). -/
  getChk : Bool := false
  /-- `Get()` says whether `q` fits, as `Find` does for a unique hash. -/
  get : ∀ {m o v q} (d : Nat), getChk = true → OwnerAt c o → Rep m o v → Ready m o v q →
    ∃ w, callAt p (d + kFind) m (c.fn "Get") (argsV c o) = .ok (m, some w) ∧
      ((w = .null ∨ w = .ptr q) ↔ Fit m o v q) ∧ (w = .null ∨ ∃ r, w = .ptr r) := by
    intros; contradiction
  /-- An index with no check stops no row. -/
  fitTriv : uniqKey = none → getChk = false → ∀ {m o v q}, Fit m o v q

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

/-- What an index's insert or remove writes, its blocks read in `m`. -/
def Ix.wfp {p : Program} (i : Ix p) (q : Path) (m : Mem) : Path → Prop := fun w =>
  NameFp (· = i.o) i.S.on w ∨ NameFp (fun x => x = q ∨ i.S.rows i.v x) i.S.wn w ∨ i.S.aux m i.o w

/-- What index `i` writes, by name, misses what `j` reads, wherever the two
fields can be on one object: two owners only when their ctypes are one, an
owner and a row only when the owner is of the element's ctype; rows always. -/
def NamesHalf {p : Program} (i j : Ix p) : Prop :=
  (∀ f ∈ i.S.on, i.x.ix.ctx.owner = j.x.ix.ctx.owner → f ∉ j.S.on) ∧
  (∀ f ∈ i.S.on, i.x.ix.ctx.owner = i.x.ix.ctx.elem → f ∉ j.S.rn) ∧
  (∀ f ∈ i.S.wn, j.x.ix.ctx.owner = j.x.ix.ctx.elem → f ∉ j.S.on) ∧
  (∀ f ∈ i.S.wn, f ∉ j.S.rn)

/-- Two indexes touch different names, each way. -/
def NamesApart {p : Program} (i j : Ix p) : Prop := NamesHalf i j ∧ NamesHalf j i

/-- An index the row can reach: under the root, or through a `via` that is
set. An index behind a `NULL` `via` has no owner; the row may still be
offered to it, but only while its condition is false. -/
def Ix.Live {p : Program} (i : Ix p) : Prop := i.x.ix.ctx.glob.isSome = true ∨ i.pv.isSome = true

/-- The objects an xref call touches: the row, and every reachable index's owner and rows. -/
def Objs {p : Program} (is : List (Ix p)) (q : Path) : Path → Prop := fun x =>
  x = q ∨ ∃ i ∈ is, i.Live ∧ (x = i.o ∨ i.S.rows i.v x)

/-- The indexes' blocks at `m` are pairwise distinct. -/
def AuxApart {p : Program} (is : List (Ix p)) (m : Mem) : Prop :=
  ∀ i ∈ is, ∀ j ∈ is, i.x.ix.ctx ≠ j.x.ix.ctx → i.Live → j.Live → ∀ w, i.S.aux m i.o w → j.S.aux m j.o w → False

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
  /-- Objects of different ctypes are different objects. -/
  typed : ∀ i ∈ all, i.Live → (∀ j ∈ all, j.Live → i.o = j.o → i.x.ix.ctx.owner = j.x.ix.ctx.owner) ∧
    ∀ x, (x = q ∨ ∃ j ∈ all, j.Live ∧ j.S.rows j.v x) → i.o = x → i.x.ix.ctx.owner = i.x.ix.ctx.elem
  /-- No index's or `via`'s name is a field of another index's block records. -/
  auxNames : ∀ i ∈ all, ∀ j ∈ all, ∀ f, (f ∈ j.S.on ∨ f ∈ j.S.rn ∨ f ∈ j.S.wn) → f ∉ i.S.auxF
  auxVia : ∀ i ∈ all, ∀ j ∈ all, ∀ v, j.x.via = some v → v ∉ i.S.auxF

/-- An insert's result the composition accepts: none, or `true`. -/
def retOk : Option Value → Bool
  | none => true
  | some (.bool true) => true
  | _ => false

theorem retOk_eq {r : Option Value} (h : retOk r = true) : r = none ∨ r = some (.bool true) := by
  match r, h with
  | none, _ => exact Or.inl rfl
  | some (.bool true), _ => exact Or.inr rfl

/-- `NamesHalf`, decided. -/
def halfB {p : Program} (i j : Ix p) : Bool :=
  i.S.on.all (fun f => !decide (i.x.ix.ctx.owner = j.x.ix.ctx.owner) || !j.S.on.contains f) &&
  i.S.on.all (fun f => !decide (i.x.ix.ctx.owner = i.x.ix.ctx.elem) || !j.S.rn.contains f) &&
  i.S.wn.all (fun f => !decide (j.x.ix.ctx.owner = j.x.ix.ctx.elem) || !j.S.on.contains f) &&
  i.S.wn.all (fun f => !j.S.rn.contains f)

theorem halfB_sound {p : Program} {i j : Ix p} (h : halfB i j = true) : NamesHalf i j := by
  simp only [halfB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨fun f hf he hf' => ?_, fun f hf he hf' => ?_, fun f hf he hf' => ?_, fun f hf hf' => ?_⟩
  · rcases h1 f hf with h | h
    · exact h he
    · simp_all
  · rcases h2 f hf with h | h
    · exact h he
    · simp_all
  · rcases h3 f hf with h | h
    · exact h he
    · simp_all
  · have := h4 f hf; simp_all

/-- **What an xref call needs of its indexes that does not depend on the
call**: the fields are distinct and touch names apart, each insert is the
one the generator calls, the call depths fit, the unique key is the spec's,
a non-root index has a `via`, and no index reads or writes a `via`'s name.
A Boolean, so a schema's file proves it by `rfl`. -/
def staticOkB {p : Program} (is : List (Ix p)) (D : Nat) : Bool :=
  decide ((is.map (·.x.ix.ctx)).Nodup) &&
  is.all (fun i => is.all (fun j => decide (i.x.ix.ctx = j.x.ix.ctx) || (halfB i j && halfB j i))) &&
  is.all (fun i => decide (insertOp i.x.ix.field.reftype = some (i.S.insOp, i.S.insRet.isSome)) &&
    retOk i.S.insRet && decide (i.S.kIns ≤ D) && decide (i.S.kRem ≤ D) && decide (i.S.kFind ≤ D) &&
    decide (i.x.uniq = i.S.uniqKey) && decide (i.x.uniqStr = i.S.uniqStr) &&
    decide ((i.x.ix.field.reftype == .Ptr) = i.S.getChk) &&
    (i.x.ix.ctx.glob.isSome || i.x.via.isSome) &&
    (match i.x.via with
     | none => true
     | some v => is.all (fun j => !(j.S.on ++ j.S.rn).contains v && !j.S.auxF.contains v)) &&
    is.all (fun j => (j.S.on ++ j.S.rn ++ j.S.wn).all (fun f => !i.S.auxF.contains f)))

theorem staticOk_facts {p : Program} {is : List (Ix p)} {D : Nat} (h : staticOkB is D = true) :
    (is.map (·.x.ix.ctx)).Nodup ∧ (∀ i ∈ is, ∀ j ∈ is, i.x.ix.ctx ≠ j.x.ix.ctx → NamesApart i j) ∧
    ∀ i ∈ is, insertOp i.x.ix.field.reftype = some (i.S.insOp, i.S.insRet.isSome) ∧
      (i.S.insRet = none ∨ i.S.insRet = some (.bool true)) ∧ i.S.kIns ≤ D ∧ i.S.kRem ≤ D ∧ i.S.kFind ≤ D ∧
      (i.x.uniq = i.S.uniqKey ∧ i.x.uniqStr = i.S.uniqStr ∧ (i.x.ix.field.reftype == .Ptr) = i.S.getChk) ∧
      (i.x.ix.ctx.glob = none → ∃ v, i.x.via = some v) ∧
      (∀ v, i.x.via = some v → ∀ j ∈ is, v ∉ j.S.on ++ j.S.rn ∧ v ∉ j.S.auxF) ∧
      ∀ j ∈ is, ∀ f, (f ∈ j.S.on ∨ f ∈ j.S.rn ∨ f ∈ j.S.wn) → f ∉ i.S.auxF := by
  simp only [staticOkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hnd, hap⟩, hi⟩ := h
  refine ⟨hnd, fun i hi' j hj hne => ?_, fun i hi' => ?_⟩
  · have := hap i hi' j hj
    simp only [Bool.or_eq_true, decide_eq_true_eq, hne, false_or, Bool.and_eq_true] at this
    exact ⟨halfB_sound this.1, halfB_sound this.2⟩
  · obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h6s⟩, h6p⟩, h7⟩, h8⟩, h9⟩ := hi i hi'
    refine ⟨h1, retOk_eq h2, h3, h4, h5, ⟨h6, h6s, h6p⟩, fun hg => ?_, fun v hv j hj => ?_, fun j hj f hf hfa => ?_⟩
    · rw [hg] at h7; simp at h7
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h7; exact ⟨v, hv⟩
    · rw [hv] at h8
      simp only [List.all_eq_true] at h8
      have := h8 j hj
      simp_all
    · have := h9 j hj f (by simp only [List.mem_append]; rcases hf with h | h | h <;> simp [h])
      simp_all

/-- Objects of different ctypes are different objects: an owner is one of
its ctype only, a row one of the element's. -/
def Typed {p : Program} (is : List (Ix p)) (q : Path) : Prop :=
  ∀ i ∈ is, i.Live → (∀ j ∈ is, j.Live → i.o = j.o → i.x.ix.ctx.owner = j.x.ix.ctx.owner) ∧
    ∀ x, (x = q ∨ ∃ j ∈ is, j.Live ∧ j.S.rows j.v x) → i.o = x → i.x.ix.ctx.owner = i.x.ix.ctx.elem

/-- The call's names, from the static check, with the call's separation, owners and types. -/
theorem staticOk_callOk {p : Program} {is : List (Ix p)} {q : Path} {D : Nat} (h : staticOkB is D = true)
    (hsep : ∀ a b, Objs is q a → Objs is q b → Sep a b) (hown : ∀ i ∈ is, i.Live → OwnerAt i.x.ix.ctx i.o)
    (htyp : Typed is q) : CallOk is q D :=
  have ⟨hnd, hap, hi⟩ := staticOk_facts h
  ⟨hsep, hap, hnd, fun i h' => (hi i h').1, fun i h' => (hi i h').2.1, hown, fun i h' => (hi i h').2.2.1, htyp,
    fun i h' j hj f hf => (hi i h').2.2.2.2.2.2.2.2 j hj f hf,
    fun i h' j hj v hv => ((hi j hj).2.2.2.2.2.2.2.1 v hv i h').2⟩

/-! ## The frame law across indexes -/

/-- **What one index writes misses what another reads**, at memory `M`:
two fields of the call's objects whose names are apart; a readable field and
a block of pointers; two different blocks. `Sr`, `Si`: the rows (and maybe
the row `q`) whose fields each touches. -/
theorem cross_disj {p : Program} {all : List (Ix p)} {q : Path} {D : Nat} (hco : CallOk all q D)
    {M : Mem} {r i : Ix p} (hr : r ∈ all) (hi : i ∈ all) (hrL : r.Live) (hiL : i.Live)
    (hne : r.x.ix.ctx ≠ i.x.ix.ctx)
    {Sr Si : Path → Prop} (hSr : ∀ x, Sr x → x = q ∨ r.S.rows r.v x) (hSi : ∀ x, Si x → x = q ∨ i.S.rows i.v x)
    (hwR : ∀ w, (NameFp (· = r.o) r.S.on w ∨ NameFp Sr r.S.wn w) → (readMem M w).isSome)
    (hrR : ∀ rr, (NameFp (· = i.o) i.S.on rr ∨ NameFp Si i.S.rn rr) → (readMem M rr).isSome)
    (hAr : ∀ w, r.S.aux M r.o w → ∃ b vs, w = ⟨.blk b, []⟩ ∧ readMem M w = some (.arr vs) ∧ ∀ x ∈ vs, ElemV r.S.auxF x)
    (hAi : ∀ w, i.S.aux M i.o w → ∃ b vs, w = ⟨.blk b, []⟩ ∧ readMem M w = some (.arr vs) ∧ ∀ x ∈ vs, ElemV i.S.auxF x)
    (haux : ∀ w, r.S.aux M r.o w → i.S.aux M i.o w → False) :
    ∀ w rr, (NameFp (· = r.o) r.S.on w ∨ NameFp Sr r.S.wn w ∨ r.S.aux M r.o w) →
      (NameFp (· = i.o) i.S.on rr ∨ NameFp Si i.S.rn rr ∨ i.S.aux M i.o rr) → w.overlaps rr = false := by
  have hap := (hco.apart r hr i hi hne).1
  have hOr : ∀ x, (x = r.o ∨ Sr x) → Objs all q x := fun x hx => by
    rcases hx with rfl | hx
    · exact Or.inr ⟨r, hr, hrL, Or.inl rfl⟩
    · rcases hSr x hx with rfl | hx
      · exact Or.inl rfl
      · exact Or.inr ⟨r, hr, hrL, Or.inr hx⟩
  have hOi : ∀ x, (x = i.o ∨ Si x) → Objs all q x := fun x hx => by
    rcases hx with rfl | hx
    · exact Or.inr ⟨i, hi, hiL, Or.inl rfl⟩
    · rcases hSi x hx with rfl | hx
      · exact Or.inl rfl
      · exact Or.inr ⟨i, hi, hiL, Or.inr hx⟩
  have hrowR : ∀ x, Sr x → x = q ∨ ∃ j ∈ all, j.Live ∧ j.S.rows j.v x := fun x hx => by
    rcases hSr x hx with h | h
    · exact Or.inl h
    · exact Or.inr ⟨r, hr, hrL, h⟩
  have hrowI : ∀ x, Si x → x = q ∨ ∃ j ∈ all, j.Live ∧ j.S.rows j.v x := fun x hx => by
    rcases hSi x hx with h | h
    · exact Or.inl h
    · exact Or.inr ⟨i, hi, hiL, h⟩
  -- two fields of the call's objects: on one object, their names differ
  have hnn : ∀ (S T : Path → Prop) (ns ts : List Ident) (w rr : Path), NameFp S ns w → NameFp T ts rr →
      (∀ x, S x → x = r.o ∨ Sr x) → (∀ y, T y → y = i.o ∨ Si y) →
      (∀ x y f g, S x → T y → f ∈ ns → g ∈ ts → x = y → f ≠ g) → w.overlaps rr = false := by
    rintro S T ns ts w rr ⟨x, f, hx, hf, rfl⟩ ⟨y, g, hy, hg, rfl⟩ hS hT hne'
    rcases hco.sep x y (hOr x (hS x hx)) (hOi y (hT y hy)) with e | h
    · subst e; exact fldPath_ne_disjoint (hne' x x f g hx hy hf hg rfl)
    · exact fldPath_disjoint h
  -- a readable field is not in a block of pointers or of records of other names
  have hfb : ∀ (S : Path → Prop) (ns F : List Ident) (w ww : Path), NameFp S ns w → (∀ f ∈ ns, f ∉ F) →
      (readMem M w).isSome →
      (∃ b vs, ww = ⟨.blk b, []⟩ ∧ readMem M ww = some (.arr vs) ∧ ∀ y ∈ vs, ElemV F y) →
      w.overlaps ww = false := by
    rintro S ns F w ww ⟨x, f, -, hf, rfl⟩ hnf hs ⟨b, vs, rfl, hb, hp⟩
    exact overlaps_of_root_ne (by simpa [fldPath] using fld_not_elemarr hb hp hs (hnf f hf))
  rintro w rr hw hrr
  rcases hw with hw | hw | hw <;> rcases hrr with hrr | hrr | hrr
  · exact hnn _ _ _ _ w rr hw hrr (fun x hx => Or.inl hx) (fun y hy => Or.inl hy)
      (fun x y f g (hx : x = r.o) (hy : y = i.o) hf hg e hfg => by
        subst hx hy hfg
        exact hap.1 f hf ((hco.typed r hr hrL).1 i hi hiL e) hg)
  · exact hnn _ _ _ _ w rr hw hrr (fun x hx => Or.inl hx) (fun y hy => Or.inr hy)
      (fun x y f g (hx : x = r.o) hy hf hg e hfg => by
        subst hx hfg
        exact hap.2.1 f hf ((hco.typed r hr hrL).2 y (hrowI y hy) e) hg)
  · exact hfb _ _ _ w rr hw (fun f hf => hco.auxNames i hi r hr f (Or.inl hf)) (hwR _ (Or.inl hw)) (hAi rr hrr)
  · exact hnn _ _ _ _ w rr hw hrr (fun x hx => Or.inr hx) (fun y hy => Or.inl hy)
      (fun x y f g hx (hy : y = i.o) hf hg e hfg => by
        subst hy hfg
        exact hap.2.2.1 f hf ((hco.typed i hi hiL).2 x (hrowR x hx) e.symm) hg)
  · exact hnn _ _ _ _ w rr hw hrr (fun x hx => Or.inr hx) (fun y hy => Or.inr hy)
      (fun x y f g hx hy hf hg e hfg => by
        subst hfg
        exact hap.2.2.2 f hf hg)
  · exact hfb _ _ _ w rr hw (fun f hf => hco.auxNames i hi r hr f (Or.inr (Or.inr hf))) (hwR _ (Or.inr hw))
      (hAi rr hrr)
  · rw [overlaps_symm]
    exact hfb _ _ _ rr w hrr (fun f hf => hco.auxNames r hr i hi f (Or.inl hf)) (hrR _ (Or.inl hrr)) (hAr w hw)
  · rw [overlaps_symm]
    exact hfb _ _ _ rr w hrr (fun f hf => hco.auxNames r hr i hi f (Or.inr (Or.inl hf))) (hrR _ (Or.inr hrr))
      (hAr w hw)
  · obtain ⟨b, -, rfl, -⟩ := hAr w hw
    obtain ⟨b', -, rfl, -⟩ := hAi rr hrr
    by_cases e : b = b'
    · subst e; exact absurd (haux _ hw hrr) id
    · exact overlaps_of_root_ne (by simp [e])

/-! ## Keeping one index across another's call -/

theorem Ix.rep_keep {p : Program} {i : Ix p} {v' : i.S.V} {W : Path → Prop} {M M' : Mem} (hw : PWrites W M M')
    (hrep : i.S.Rep M i.o v')
    (hd : ∀ w rr, W w → (NameFp (· = i.o) i.S.on rr ∨ NameFp (i.S.rows v') i.S.rn rr ∨ i.S.aux M i.o rr) →
      w.overlaps rr = false) : i.S.Rep M' i.o v' :=
  i.S.repReads hrep (fun r hr => hw.2 r (fun w hw' => hd w r hw' hr) (by
    rcases hr with hr | hr | hr
    · exact i.S.repReadable hrep r (Or.inl hr)
    · exact i.S.repReadable hrep r (Or.inr hr)
    · obtain ⟨b, vs, -, hb, -⟩ := i.S.auxPtr hrep r hr; rw [hb]; rfl))

/-- What an index's readiness and fit read, at owner `o`, view `v`, row `q`. -/
def Ix.qfp {p : Program} (i : Ix p) (M : Mem) (q : Path) : Path → Prop := fun r =>
  NameFp (· = q) i.S.rn r ∨ NameFp (· = i.o) i.S.on r ∨ NameFp (i.S.rows i.v) i.S.rn r ∨ i.S.aux M i.o r

theorem Ix.qfp_readable {p : Program} {i : Ix p} {M : Mem} {q : Path} (hrep : i.S.Rep M i.o i.v)
    (hrdy : i.S.Ready M i.o i.v q) : ∀ r, i.qfp M q r → (readMem M r).isSome := by
  rintro r (hr | hr | hr | hr)
  · exact i.S.readyReadable hrdy r hr
  · exact i.S.repReadable hrep r (Or.inl hr)
  · exact i.S.repReadable hrep r (Or.inr hr)
  · obtain ⟨b, vs, -, hb, -⟩ := i.S.auxPtr hrep r hr; rw [hb]; rfl

theorem Ix.ready_keep {p : Program} {i : Ix p} {q : Path} {W : Path → Prop} {M M' : Mem} (hw : PWrites W M M')
    (hrep : i.S.Rep M i.o i.v) (hrdy : i.S.Ready M i.o i.v q)
    (hd : ∀ w rr, W w → i.qfp M q rr → w.overlaps rr = false) : i.S.Ready M' i.o i.v q :=
  i.S.readyReads hrep hrdy (fun r hr => hw.2 r (fun w hw' => hd w r hw' hr) (i.qfp_readable hrep hrdy r hr))

theorem Ix.fit_keep {p : Program} {i : Ix p} {q : Path} {W : Path → Prop} {M M' : Mem} (hw : PWrites W M M')
    (hrep : i.S.Rep M i.o i.v) (hrdy : i.S.Ready M i.o i.v q) (hfit : i.S.Fit M i.o i.v q)
    (hd : ∀ w rr, W w → i.qfp M q rr → w.overlaps rr = false) : i.S.Fit M' i.o i.v q :=
  i.S.fitReads hrep hrdy hfit (fun r hr => hw.2 r (fun w hw' => hd w r hw' hr) (i.qfp_readable hrep hrdy r hr))

/-- An index's blocks are kept by a write that misses its owner's names. -/
theorem Ix.aux_keep {p : Program} {i : Ix p} {W : Path → Prop} {M M' : Mem} (hw : PWrites W M M')
    (hrep : i.S.Rep M i.o i.v ∨ ∃ v', i.S.Rep M i.o v')
    (hd : ∀ w rr, W w → NameFp (· = i.o) i.S.on rr → w.overlaps rr = false) :
    ∀ w, i.S.aux M' i.o w ↔ i.S.aux M i.o w :=
  i.S.auxReads (fun r hr => hw.2 r (fun w hw' => hd w r hw' hr) (by
    rcases hrep with h | ⟨v', h⟩
    · exact i.S.repReadable h r (Or.inl hr)
    · exact i.S.repReadable h r (Or.inl hr)))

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
def insW {p : Program} (all : List (Ix p)) (q : Path) (m0 : Mem) : Path → Prop := fun w =>
  ∃ i ∈ all, i.b = true ∧ i.wfp q m0 w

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

/-! ## The inserts, in order -/

/-- Two indexes of a call with one field are one index. -/
theorem eq_of_ctx {p : Program} : ∀ {all : List (Ix p)}, (all.map (·.x.ix.ctx)).Nodup →
    ∀ {i j : Ix p}, i ∈ all → j ∈ all → i.x.ix.ctx = j.x.ix.ctx → i = j
  | [], _, _, _, hi, _, _ => by cases hi
  | a :: all, hn, i, j, hi, hj, e => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp hi with h1 | h1 <;> rcases List.mem_cons.mp hj with h2 | h2
    · rw [h1, h2]
    · subst h1; exact absurd (by rw [e]; exact List.mem_map_of_mem h2) hn.1
    · subst h2; exact absurd (by rw [← e]; exact List.mem_map_of_mem h1) hn.1
    · exact eq_of_ctx hn.2 h1 h2 e

theorem nameFp_or {S T : Path → Prop} {ns : List Ident} {r : Path} (h : NameFp S ns r ∨ NameFp T ns r) :
    NameFp (fun x => S x ∨ T x) ns r := by
  rcases h with ⟨x, f, hx, hf, e⟩ | ⟨x, f, hx, hf, e⟩
  · exact ⟨x, f, Or.inl hx, hf, e⟩
  · exact ⟨x, f, Or.inr hx, hf, e⟩

/-- What index `r`'s insert of `q` writes at `M`, against what index `i`
reads: its representation (view `v'`) and, if it inserts too, its readiness. -/
theorem ins_disj {p : Program} {all : List (Ix p)} {q : Path} {D : Nat} (hco : CallOk all q D) {M : Mem}
    {r i : Ix p} (hr : r ∈ all) (hi : i ∈ all) (hrL : r.Live) (hiL : i.Live) (hne : r.x.ix.ctx ≠ i.x.ix.ctx)
    (hRr : r.S.Rep M r.o r.v) (hQr : r.S.Ready M r.o r.v q) (haux : AuxApart all M) :
    (∀ v' : i.S.V, (∀ x, i.S.rows v' x → x = q ∨ i.S.rows i.v x) → i.S.Rep M i.o v' →
      ∀ w rr, r.wfp q M w → (NameFp (· = i.o) i.S.on rr ∨ NameFp (i.S.rows v') i.S.rn rr ∨ i.S.aux M i.o rr) →
        w.overlaps rr = false) ∧
    (i.S.Rep M i.o i.v → i.S.Ready M i.o i.v q → ∀ w rr, r.wfp q M w → i.qfp M q rr → w.overlaps rr = false) := by
  have hwR : ∀ w, (NameFp (· = r.o) r.S.on w ∨ NameFp (fun x => x = q ∨ r.S.rows r.v x) r.S.wn w) →
      (readMem M w).isSome := by
    rintro w (hw | ⟨x, f, hx, hf, rfl⟩)
    · exact r.S.repReadable hRr w (Or.inl hw)
    · rcases hx with rfl | hx
      · exact r.S.readyReadable hQr _ ⟨x, f, rfl, r.S.wnR f hf, rfl⟩
      · exact r.S.repReadable hRr _ (Or.inr ⟨x, f, hx, r.S.wnR f hf, rfl⟩)
  have hAr := r.S.auxPtr hRr
  have hax : ∀ w, r.S.aux M r.o w → i.S.aux M i.o w → False := haux r hr i hi hne hrL hiL
  refine ⟨fun v' hv' hRi w rr hw hrr => ?_, fun hRi hQi w rr hw hrr => ?_⟩
  · exact cross_disj hco hr hi hrL hiL hne (Sr := fun x => x = q ∨ r.S.rows r.v x) (Si := i.S.rows v')
      (fun x hx => hx) (fun x hx => hv' x hx) hwR
      (fun rr hrr => i.S.repReadable hRi rr hrr) hAr (i.S.auxPtr hRi) hax w rr hw hrr
  · refine cross_disj hco hr hi hrL hiL hne (Sr := fun x => x = q ∨ r.S.rows r.v x)
      (Si := fun x => x = q ∨ i.S.rows i.v x) (fun x hx => hx) (fun x hx => hx) hwR
      (fun rr hrr => ?_) hAr (i.S.auxPtr hRi) hax w rr hw ?_
    · rcases hrr with hrr | ⟨x, f, hx, hf, rfl⟩
      · exact i.S.repReadable hRi rr (Or.inl hrr)
      · rcases hx with rfl | hx
        · exact i.S.readyReadable hQi _ ⟨x, f, rfl, hf, rfl⟩
        · exact i.S.repReadable hRi _ (Or.inr ⟨x, f, hx, hf, rfl⟩)
    · rcases hrr with hrr | hrr | hrr | hrr
      · exact Or.inr (Or.inl (nameFp_or (Or.inl hrr)))
      · exact Or.inl hrr
      · exact Or.inr (Or.inl (nameFp_or (Or.inr hrr)))
      · exact Or.inr (Or.inr hrr)

/-- **The inserts**: each index whose condition holds gets the row (or the
call stops at a trap, when an index must allocate and is refused); every
other index keeps its representation; only the inserts' footprints are
written; the blocks stay distinct. -/
theorem ex_inserts {prog : Program} {Q : CSubset.Store → Outcome → Prop} {as : List Stmt} {q : Path} {D : Nat}
    (all : List (Ix prog)) (hco : CallOk all q D) (m0 : Mem) :
    ∀ (done : List (Ix prog)) (rs : List (Ix prog × Nat)) (m : Mem) (loc : Env),
      all = done ++ rs.map (·.1) → m.Fresh → AuxApart all m →
      (∀ i ∈ done, i.Live → i.S.Rep m i.o (i.upd q)) →
      (∀ r ∈ rs, r.1.Live → r.1.S.Rep m r.1.o r.1.v) →
      (∀ r ∈ rs, r.1.b = true →
        r.1.Live ∧ r.1.S.Ready m r.1.o r.1.v q ∧ r.1.S.Fit m r.1.o r.1.v q ∧ r.1.S.Ok r.1.o r.1.v q) →
      (∀ r ∈ rs, r.1.Live → ∀ w, r.1.S.aux m r.1.o w ↔ r.1.S.aux m0 r.1.o w) →
      InsLocs loc q rs →
      PWrites (insW all q m0) m0 m →
      (∀ m' loc', m'.Fresh → (∀ i ∈ all, i.Live → i.S.Rep m' i.o (i.upd q)) → PWrites (insW all q m0) m0 m' →
        loc'.get? "_ok" = some (.bool true) → ExT prog (cl prog (D + 1)) as (m'.toStore loc') Q) →
      ExT prog (cl prog (D + 1)) (rs.flatMap (fun r => insStmt r.1.x r.2) ++ as) (m.toStore loc) Q
  | done, [], m, loc, hall, hf, _, hd, _, _, _, hl, hw, k => by
    simp only [List.flatMap_nil, List.nil_append]
    exact k m loc hf (fun i hi => by rw [hall] at hi; simp at hi; exact hd i hi) hw hl.ok
  | done, r :: rs, m, loc, hall, hf, haux, hd, hr, hrdy, hax0, hl, hw, k => by
    have hall1 : all = done ++ r.1 :: rs.map (·.1) := by rw [hall]; simp
    have hrA : r.1 ∈ all := by rw [hall1]; simp
    have hctx := ctx_ne_of hco.ctx hall1
    have hall' : all = (done ++ [r.1]) ++ rs.map (·.1) := by rw [hall1]; simp
    have hcr := hl.c r (by simp)
    have hop := hco.op r.1 hrA
    have hmemD : ∀ i ∈ done, i ∈ all := fun i hi => by rw [hall1]; simp [hi]
    have hmemR : ∀ r' ∈ rs, r'.1 ∈ all := fun r' hr' => by rw [hall1]; simp; exact Or.inr (Or.inr ⟨_, hr'⟩)
    simp only [List.flatMap_cons, List.append_assoc]
    rw [insStmt_eq hop]
    cases hb : r.1.b with
    | false =>
      rw [hb] at hcr
      have hrest := ex_inserts all hco m0 (done ++ [r.1]) rs m loc hall' hf haux
        (fun i hi hiL => by
          rcases List.mem_append.mp hi with hi | hi
          · exact hd i hi hiL
          · simp at hi; subst hi; simpa [Ix.upd, hb] using hr r (by simp) hiL)
        (fun r' hr' => hr r' (by simp [hr'])) (fun r' hr' => hrdy r' (by simp [hr']))
        (fun r' hr' => hax0 r' (by simp [hr'])) hl.tail hw k
      split <;> exact ext_when (ev_var hcr) (by simpa using hrest)
    | true =>
      obtain ⟨hrL, hready, hfit, hok⟩ := hrdy r (by simp) hb
      have hown := hco.own r.1 hrA hrL
      have hRr := hr r (by simp) hrL
      have hargs := parArgs_eval (m := m) hown (fun hg => hl.pp r (by simp) hb hg) hl.row
      rcases r.1.S.insert (D - r.1.S.kIns) hf hown hRr hready hfit hok with hsucc | ⟨kt, hcall⟩
      rotate_left
      · -- the insert stops at a trap: so does the call
        rw [Nat.sub_add_cancel (hco.depth r.1 hrA)] at hcall
        right
        rcases hco.ret r.1 hrA with hret | hret <;>
          simp only [hret, Option.isSome_none, Option.isSome_some, if_true, if_false, Bool.false_eq_true] <;>
          refine tp_when (ev_var hcr) ?_ <;>
          simp only [hb, if_true, List.cons_append, List.nil_append] <;>
          exact tp_call hargs hcall
      obtain ⟨m1, hcall, hrep1, -, hpw1, haux1⟩ := hsucc
      rw [Nat.sub_add_cancel (hco.depth r.1 hrA)] at hcall
      have hdj := fun (i : Ix prog) (hi : i ∈ all) (hiL : i.Live) (hne : r.1.x.ix.ctx ≠ i.x.ix.ctx) =>
        ins_disj hco hrA hi hrL hiL hne hRr hready haux
      have hpw1' : PWrites (r.1.wfp q m) m m1 := hpw1
      have hf1 : m1.Fresh := (callAt_fresh hcall).2 hf
      -- the others keep their representations, readiness, fit and blocks
      have hd1 : ∀ i ∈ done ++ [r.1], i.Live → i.S.Rep m1 i.o (i.upd q) := fun i hi hiL => by
        rcases List.mem_append.mp hi with hi | hi
        · exact Ix.rep_keep hpw1' (hd i hi hiL) ((hdj i (hmemD i hi) hiL (hctx i (by simp [hi]))).1 (i.upd q)
            (fun x hx => Ix.upd_rows hx) (hd i hi hiL))
        · simp at hi; subst hi; simpa [Ix.upd, hb] using hrep1
      have hr1 : ∀ r' ∈ rs, r'.1.Live → r'.1.S.Rep m1 r'.1.o r'.1.v := fun r' hr' hiL =>
        Ix.rep_keep hpw1' (hr r' (by simp [hr']) hiL)
          ((hdj r'.1 (hmemR r' hr') hiL (hctx r'.1 (by simp; exact Or.inr ⟨_, hr'⟩))).1 r'.1.v (fun x hx => Or.inr hx)
            (hr r' (by simp [hr']) hiL))
      have hrdy1 : ∀ r' ∈ rs, r'.1.b = true →
          r'.1.Live ∧ r'.1.S.Ready m1 r'.1.o r'.1.v q ∧ r'.1.S.Fit m1 r'.1.o r'.1.v q ∧ r'.1.S.Ok r'.1.o r'.1.v q :=
          fun r' hr' hb' => by
        obtain ⟨hiL, h1, h2, h3⟩ := hrdy r' (by simp [hr']) hb'
        have hR := hr r' (by simp [hr']) hiL
        have hq := (hdj r'.1 (hmemR r' hr') hiL (hctx r'.1 (by simp; exact Or.inr ⟨_, hr'⟩))).2 hR h1
        exact ⟨hiL, Ix.ready_keep hpw1' hR h1 hq, Ix.fit_keep hpw1' hR h1 h2 hq, h3⟩
      -- an index other than `r` keeps its blocks
      have hkeepA : ∀ i ∈ all, i.Live → r.1.x.ix.ctx ≠ i.x.ix.ctx → ∀ w, i.S.aux m1 i.o w ↔ i.S.aux m i.o w := by
        intro i hi hiL hne
        rw [hall1] at hi
        rcases List.mem_append.mp hi with hi | hi
        · exact Ix.aux_keep hpw1' (Or.inr ⟨_, hd i hi hiL⟩) (fun w rr hw' hrr =>
            (hdj i (hmemD i hi) hiL hne).1 (i.upd q) (fun x hx => Ix.upd_rows hx) (hd i hi hiL) w rr hw' (Or.inl hrr))
        · rcases List.mem_cons.mp hi with rfl | hi
          · exact absurd rfl hne
          · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hi
            exact Ix.aux_keep hpw1' (Or.inl (hr r' (by simp [hr']) hiL)) (fun w rr hw' hrr =>
              (hdj r'.1 (hmemR r' hr') hiL hne).1 r'.1.v (fun x hx => Or.inr hx) (hr r' (by simp [hr']) hiL) w rr hw'
                (Or.inl hrr))
      have hax1 : ∀ r' ∈ rs, r'.1.Live → ∀ w, r'.1.S.aux m1 r'.1.o w ↔ r'.1.S.aux m0 r'.1.o w := fun r' hr' hiL w =>
        (hkeepA r'.1 (hmemR r' hr') hiL (hctx r'.1 (by simp; exact Or.inr ⟨_, hr'⟩)) w).trans (hax0 r' (by simp [hr']) hiL w)
      -- a fresh block is no index's yet
      have hold : ∀ i ∈ all, i.Live → r.1.x.ix.ctx ≠ i.x.ix.ctx → ∀ w, i.S.aux m i.o w →
          ∀ b, w = ⟨.blk b, []⟩ → b < m.next := by
        intro i hi hiL hne w hw b hb
        have hR : ∃ v', i.S.Rep m i.o v' := by
          rw [hall1] at hi
          rcases List.mem_append.mp hi with hi | hi
          · exact ⟨_, hd i hi hiL⟩
          · rcases List.mem_cons.mp hi with rfl | hi
            · exact absurd rfl hne
            · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hi
              exact ⟨_, hr r' (by simp [hr']) hiL⟩
        obtain ⟨v', hR⟩ := hR
        obtain ⟨b', vs, e, hb', -⟩ := i.S.auxPtr hR w hw
        subst hb; cases e
        exact hf.lt (by rw [← readMem_blk_root, hb']; rfl)
      have haux1' : AuxApart all m1 := by
        intro i hi j hj hne hiL hjL w hwi hwj
        by_cases hir : r.1.x.ix.ctx = i.x.ix.ctx
        · have hjr : r.1.x.ix.ctx ≠ j.x.ix.ctx := fun e => hne (hir ▸ e)
          have hi' : i = r.1 := (eq_of_ctx hco.ctx hi hrA hir.symm)
          subst hi'
          have hwj' := (hkeepA j hj hjL hjr w).mp hwj
          rcases haux1 w hwi with hwo | ⟨b, hb, rfl⟩
          · exact haux _ hrA j hj hne hrL hjL w hwo hwj'
          · have := hold j hj hjL hjr _ hwj' b rfl; omega
        · by_cases hjr : r.1.x.ix.ctx = j.x.ix.ctx
          · have hj' : j = r.1 := (eq_of_ctx hco.ctx hj hrA hjr.symm)
            subst hj'
            have hwi' := (hkeepA i hi hiL hir w).mp hwi
            rcases haux1 w hwj with hwo | ⟨b, hb, rfl⟩
            · exact haux i hi _ hrA hne hiL hrL w hwi' hwo
            · have := hold i hi hiL hir _ hwi' b rfl; omega
          · exact haux i hi j hj hne hiL hjL w ((hkeepA i hi hiL hir w).mp hwi) ((hkeepA j hj hjL hjr w).mp hwj)
      have hw1 : PWrites (insW all q m0) m0 m1 := hw.trans (hpw1'.mono (fun w h => ⟨r.1, hrA, hb, by
        rcases h with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ((hax0 r (by simp) hrL w).mp h))⟩))
      rcases hco.ret r.1 hrA with hret | hret
      · rw [hret] at hcall
        simp only [hret, Option.isSome_none, Bool.false_eq_true, if_false]
        refine ext_when (ev_var hcr) ?_
        simp only [hb, if_true, List.cons_append, List.nil_append, List.append_eq]
        refine ext_cons (x_call_none hargs hcall) ?_
        exact ex_inserts all hco m0 (done ++ [r.1]) rs m1 loc hall' hf1 haux1' hd1 hr1 hrdy1 hax1 hl.tail hw1 k
      · rw [hret] at hcall
        simp only [hret, Option.isSome_some, if_true]
        refine ext_when (ev_var hcr) ?_
        simp only [hb, if_true, List.cons_append, List.nil_append, List.append_eq]
        obtain ⟨t0, ht0⟩ := Option.isSome_iff_exists.mp (hl.t r (by simp) (by simp [hret]))
        refine ext_cons (x_call_some ht0 hargs hcall) ?_
        have hl1 := hl.tail.setT (.bool true)
        have hok1 : (loc.set "_t" (.bool true)).get? "_ok" = some (.bool true) := hl1.ok
        have ht1 : (loc.set "_t" (.bool true)).get? "_t" = some (.bool true) := by
          rw [Env.get?_set_self, ht0]; rfl
        refine ext_svar (w := .bool true) (by simp [hok1]) (show evalExpr _ (.bin .land (.rd (.var "_ok")) (.rd (.var "_t"))) = _ from by
          simp only [evalExpr, readLoc, resolve, Store.getLocal, Mem.toStore, hok1, ht1, bind, Except.bind]) ?_
        exact ex_inserts all hco m0 (done ++ [r.1]) rs m1 _ hall' hf1 haux1' hd1 hr1 hrdy1 hax1 hl1.setOk hw1 k

/-! ## Running a block: to a value, or to a value or a trap

The conditions, `via`s and unique keys are run by rules that hold for both
`Ex` and `ExT`; they are stated once over `Runner`. -/

/-- A predicate on blocks closed under a normal step, a `when`, and a return
satisfying `Qr`. -/
structure Runner (prog : Program) (c : Cl) (R : List Stmt → CSubset.Store → Prop)
    (Qr : CSubset.Store → Option Value → Prop) : Prop where
  cons : ∀ {a : Stmt} {as : List Stmt} {σ σ₁ : CSubset.Store}, execAt prog c a σ = .ok (σ₁, .normal) → R as σ₁ →
    R (a :: as) σ
  when : ∀ {e : Expr} {ss as : List Stmt} {σ : CSubset.Store} {β : Bool}, evalExpr σ e = .ok (.bool β) →
    R ((if β then ss else []) ++ as) σ → R (Stmt.when e (Stmt.block ss) :: as) σ
  ret : ∀ {a : Stmt} {as : List Stmt} {σ σ₁ : CSubset.Store} {v : Option Value},
    execAt prog c a σ = .ok (σ₁, .ret v) → Qr σ₁ v → R (a :: as) σ

theorem runner_ex (prog : Program) (c : Cl) (Q : CSubset.Store → Outcome → Prop) :
    Runner prog c (fun ss σ => Ex prog c ss σ Q) (fun σ v => Q σ (.ret v)) :=
  ⟨fun h k => ex_cons h k, fun he k => ex_when he k, fun h q => ex_ret h q⟩

theorem runner_ext (prog : Program) (c : Cl) (Q : CSubset.Store → Outcome → Prop) :
    Runner prog c (fun ss σ => ExT prog c ss σ Q) (fun σ v => Q σ (.ret v)) :=
  ⟨fun h k => ext_cons h k, fun he k => ext_when he k, fun h q => ext_ret h q⟩

theorem Runner.svar {prog : Program} {c : Cl} {R : List Stmt → CSubset.Store → Prop}
    {Qr : CSubset.Store → Option Value → Prop} (hR : Runner prog c R Qr) {m : Mem} {loc : Env} {x : Ident}
    {e : Expr} {w : Value} {as : List Stmt} (hx : (loc.get? x).isSome)
    (he : evalExpr (m.toStore loc) e = .ok w) (k : R as (m.toStore (loc.set x w))) :
    R (.assign (.var x) e :: as) (m.toStore loc) := by
  obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hx
  exact hR.cons (x_set_var hv0 he) k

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
theorem ex_conds {prog : Program} {cc : Cl} {R : List Stmt → CSubset.Store → Prop}
    {Qr : CSubset.Store → Option Value → Prop} (hR : Runner prog cc R Qr) {as : List Stmt}
    {m : Mem} {q : Path} :
    ∀ (rs : List (Ix prog × Nat)) (loc : Env), (rs.map (·.2)).Nodup →
      loc.get? "row" = some (.ptr q) →
      (∀ r ∈ rs, condV m q r.1.x.cond = some r.1.b) →
      (∀ r ∈ rs, (loc.get? (xk r.2 "c")).isSome) →
      (∀ loc', (∀ y, (∀ r ∈ rs, y ≠ xk r.2 "c") → loc'.get? y = loc.get? y) →
        (∀ r ∈ rs, loc'.get? (xk r.2 "c") = some (.bool r.1.b)) → R as (m.toStore loc')) →
      R (rs.map (fun r => set (lv (xk r.2 "c")) r.1.x.cond) ++ as) (m.toStore loc)
  | [], loc, _, _, _, _, k => k loc (fun _ _ => rfl) (fun _ h => by simp at h)
  | r :: rs, loc, hnd, hrow, hc, hs, k => by
    simp only [List.map_cons, List.cons_append]
    refine hR.svar (hs r (by simp)) (ev_condV hrow _ (hc r (by simp))) ?_
    have hnd' : (rs.map (·.2)).Nodup := (List.nodup_cons.mp (by simpa using hnd)).2
    refine ex_conds hR rs _ hnd' (by rw [Env.get?_set_ne _ (xc_ne_row r.2).symm]; exact hrow)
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
theorem ex_vias {prog : Program} {cc : Cl} {R : List Stmt → CSubset.Store → Prop}
    {Qr : CSubset.Store → Option Value → Prop} (hR : Runner prog cc R Qr) {as : List Stmt}
    {m : Mem} {q : Path} :
    ∀ (rs : List (Ix prog × Nat)) (loc : Env), (rs.map (·.2)).Nodup →
      (Blocked (rs.map (·.1)) → ∀ loc', Qr (m.toStore loc') (some (.bool false))) →
      loc.get? "row" = some (.ptr q) →
      (∀ r ∈ rs, loc.get? (xk r.2 "c") = some (.bool r.1.b)) →
      (∀ r ∈ rs, r.1.x.ix.ctx.glob = none →
        ∃ v, r.1.x.via = some v ∧ rdP m q v = some (RbtreeC.encPtr r.1.pv)) →
      (∀ r ∈ rs, r.1.x.ix.ctx.glob = none → (loc.get? (xk r.2 "p")).isSome) →
      (¬ Blocked (rs.map (·.1)) → ∀ loc', (∀ y, (∀ r ∈ rs, y ≠ xk r.2 "p") → loc'.get? y = loc.get? y) →
        (∀ r ∈ rs, r.1.x.ix.ctx.glob = none → loc'.get? (xk r.2 "p") = some (RbtreeC.encPtr r.1.pv)) →
        R as (m.toStore loc')) →
      R (rs.flatMap (fun r => viaStmt r.1.x r.2) ++ as) (m.toStore loc)
  | [], loc, _, _, _, _, _, _, k =>
    k (fun ⟨_, h, _⟩ => by simp at h) loc (fun _ _ => rfl) (fun _ h => by simp at h)
  | r :: rs, loc, hnd, hQ, hrow, hc, hv, hs, k => by
    have hnd' : (rs.map (·.2)).Nodup := (List.nodup_cons.mp (by simpa using hnd)).2
    -- the rest, from any frame that changed only `_p<r.2>`
    have rest : ∀ loc1, (∀ y, y ≠ xk r.2 "p" → loc1.get? y = loc.get? y) →
        (r.1.x.ix.ctx.glob = none → loc1.get? (xk r.2 "p") = some (RbtreeC.encPtr r.1.pv)) →
        (r.1.b = true → r.1.x.ix.ctx.glob = none → r.1.pv ≠ none) →
        R (rs.flatMap (fun r => viaStmt r.1.x r.2) ++ as) (m.toStore loc1) := by
      intro loc1 hfr1 hp1 hnb
      refine ex_vias hR rs loc1 hnd'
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
      refine hR.svar (hs r (by simp) hg) (ev_pq hrow hrd) ?_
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
      refine hR.when hg' ?_
      cases hbl : (r.1.b && r.1.pv.isNone)
      · simp only [Bool.false_eq_true, if_false, List.nil_append]
        refine rest _ (fun y hy => Env.get?_set_ne _ hy _) (fun _ => hp1) (fun hb _ hpv => ?_)
        simp [hb, hpv] at hbl
      · simp only [if_true, List.cons_append]
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hbl
        exact hR.ret (x_ret_some rfl) (hQ ⟨r.1, by simp, hbl.1, hg, hbl.2⟩ _)
    · rename_i hn
      refine rest loc (fun _ _ => rfl) (fun hg => ?_) (fun _ hg hpv => ?_)
      · obtain ⟨v, hv', -⟩ := hv r (by simp) hg
        exact absurd (hn v hg hv') (by simp)
      · obtain ⟨v, hv', -⟩ := hv r (by simp) hg
        exact absurd (hn v hg hv') (by simp)

/-! ## The function -/

/-- The checks before any insert (`XrefIx.fitCall?`: a unique hash's
`Find`, a `Ptr`'s `Get`), absent for the other indexes. -/
def uniqStmt (elem : Ident) (x : XrefIx) (k : Nat) : List Stmt :=
  match x.fitCall? with
  | some (op, args) =>
    [ when (rv (xk k "c"))
      [ callTo (xk k "f") (x.ix.ctx.fn op) (parArgs x k ++ args)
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

theorem uniq_nil {p : Program} (elem : Ident) {rs : List (Ix p × Nat)} (h : ∀ r ∈ rs, r.1.x.fitCall? = none) :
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
    (∀ x ∈ xs, (x.ix.field.reftype = .Thash ∨ x.ix.field.reftype = .Ptr) →
      "_t" ∈ (xrefMaybeDef elem xs).locals.map (·.name)) ∧
    (∀ x k, (x, k) ∈ xs.zipIdx → x.fitCall?.isSome → xk k "f" ∈ (xrefMaybeDef elem xs).locals.map (·.name)) := by
  refine ⟨by simp [xrefMaybeDef, boolL, LocalDef.zeroed], fun x k h => ?_, fun x k h hg => ?_, fun x hx ht => ?_,
    fun x k h hu => ?_⟩
  · simp only [xrefMaybeDef, List.map_append, List.mem_append, List.map_flatMap, List.mem_flatMap]
    exact Or.inl (Or.inl ⟨(x, k), h, by simp [boolL, LocalDef.zeroed]⟩)
  · simp only [xrefMaybeDef, List.map_append, List.mem_append, List.map_flatMap, List.mem_flatMap]
    exact Or.inl (Or.inl ⟨(x, k), h, by simp [hg, ptrL]⟩)
  · have : (xs.any fun x => x.ix.field.reftype == Dmmeta.Reftype.Thash ||
        x.ix.field.reftype == Dmmeta.Reftype.Ptr) = true :=
      List.any_eq_true.mpr ⟨x, hx, by rcases ht with ht | ht <;> simp [ht]⟩
    simp [xrefMaybeDef, this, boolL, LocalDef.zeroed]
  · simp only [xrefMaybeDef, List.map_append, List.mem_append, List.map_flatMap, List.mem_flatMap]
    exact Or.inl (Or.inl ⟨(x, k), h, by simp [hu, ptrL]⟩)

theorem thash_of_ret {p : Program} {all : List (Ix p)} {q : Path} {D : Nat} (hco : CallOk all q D) {i : Ix p}
    (hi : i ∈ all) (h : i.S.insRet.isSome) : i.x.ix.field.reftype = .Thash ∨ i.x.ix.field.reftype = .Ptr := by
  have := hco.op i hi
  rw [h] at this
  revert this; cases i.x.ix.field.reftype <;> simp [insertOp]

/-! ## The unique keys -/

/-- Some reachable index whose condition holds has another row with `q`'s key. -/
def Dup {p : Program} (rs : List (Ix p)) (m : Mem) (q : Path) : Prop :=
  ∃ i ∈ rs, i.b = true ∧ i.Live ∧ ¬ i.S.Fit m i.o i.v q

/-- The owner and a key as `Find`'s arguments. -/
theorem parArgs_eval_e {m : Mem} {loc : Env} {x : XrefIx} {k : Nat} {o : Path}
    (hown : OwnerAt x.ix.ctx o) (hp : x.ix.ctx.glob = none → loc.get? (xk k "p") = some (.ptr o))
    {e : Expr} {v : Value} (he : evalExpr (m.toStore loc) e = .ok v) :
    (parArgs x k ++ [e]).mapM (evalExpr (m.toStore loc)) = .ok (argsV x.ix.ctx o ++ [v]) := by
  unfold parArgs argsV
  cases hc : x.ix.ctx.glob with
  | none => exact mapM_evalExpr_cons (ev_var (hp hc)) (mapM_evalExpr_cons he rfl)
  | some _ => exact mapM_evalExpr_cons he rfl

/-- card `t5a`: the owner alone as `Get`'s arguments. -/
theorem parArgs_eval_nil {m : Mem} {loc : Env} {x : XrefIx} {k : Nat} {o : Path}
    (hp : x.ix.ctx.glob = none → loc.get? (xk k "p") = some (.ptr o)) :
    (parArgs x k ++ []).mapM (evalExpr (m.toStore loc)) = .ok (argsV x.ix.ctx o ++ []) := by
  unfold parArgs argsV
  cases hc : x.ix.ctx.glob with
  | none => exact mapM_evalExpr_cons (ev_var (hp hc)) rfl
  | some _ => rfl

theorem xf_ne_row (k : Nat) : xk k "f" ≠ "row" := xk_ne (by decide) (by decide)
theorem xf_ne_c (k j : Nat) : xk k "f" ≠ xk j "c" := fun h => by
  have := (xk_inj (by decide) (by decide) h).2; simp at this
theorem xf_ne_p (k j : Nat) : xk k "f" ≠ xk j "p" := fun h => by
  have := (xk_inj (by decide) (by decide) h).2; simp at this

/-- **The unique keys**: for each unique index whose condition holds, `Find`
the row's key; another row with it returns `false`, nothing written;
otherwise continue. -/
theorem ex_uniqs {prog : Program} {R : List Stmt → CSubset.Store → Prop}
    {Qr : CSubset.Store → Option Value → Prop} {D : Nat} (hR : Runner prog (cl prog (D + 1)) R Qr)
    {as : List Stmt} {q : Path} (elem : Ident) {m : Mem} :
    ∀ (rs : List (Ix prog × Nat)) (loc : Env), (rs.map (·.2)).Nodup →
      (Dup (rs.map (·.1)) m q → ∀ loc', Qr (m.toStore loc') (some (.bool false))) →
      loc.get? "row" = some (.ptr q) →
      (∀ r ∈ rs, loc.get? (xk r.2 "c") = some (.bool r.1.b)) →
      (∀ r ∈ rs, r.1.b = true → r.1.x.ix.ctx.glob = none → loc.get? (xk r.2 "p") = some (.ptr r.1.o)) →
      (∀ r ∈ rs, r.1.x.fitCall?.isSome → (loc.get? (xk r.2 "f")).isSome) →
      (∀ r ∈ rs, (r.1.x.uniq = r.1.S.uniqKey ∧ r.1.x.uniqStr = r.1.S.uniqStr ∧
        (r.1.x.ix.field.reftype == .Ptr) = r.1.S.getChk) ∧ r.1.S.kFind ≤ D) →
      (∀ r ∈ rs, r.1.b = true →
        r.1.Live ∧ OwnerAt r.1.x.ix.ctx r.1.o ∧ r.1.S.Rep m r.1.o r.1.v ∧ r.1.S.Ready m r.1.o r.1.v q) →
      (¬ Dup (rs.map (·.1)) m q → ∀ loc', (∀ y, (∀ r ∈ rs, y ≠ xk r.2 "f") → loc'.get? y = loc.get? y) →
        R as (m.toStore loc')) →
      R (rs.flatMap (fun r => uniqStmt elem r.1.x r.2) ++ as) (m.toStore loc)
  | [], loc, _, _, _, _, _, _, _, _, k => k (fun ⟨_, h, _⟩ => by simp at h) loc (fun _ _ => rfl)
  | r :: rs, loc, hnd, hQ, hrow, hc, hp, hf, hu, hrdy, k => by
    have hnd' : (rs.map (·.2)).Nodup := (List.nodup_cons.mp (by simpa using hnd)).2
    have hQ' : Dup (rs.map (·.1)) m q → ∀ loc', Qr (m.toStore loc') (some (.bool false)) :=
      fun ⟨i, hi, h⟩ => hQ ⟨i, List.mem_cons_of_mem _ hi, h⟩
    -- the rest, from a frame that changed only `_f<r.2>`, knowing `r` fits
    have rest : ∀ loc1, (∀ y, y ≠ xk r.2 "f" → loc1.get? y = loc.get? y) →
        (r.1.b = true → r.1.Live → r.1.S.Fit m r.1.o r.1.v q) →
        R (rs.flatMap (fun r => uniqStmt elem r.1.x r.2) ++ as) (m.toStore loc1) := by
      intro loc1 hfr1 hfit
      have hg : ∀ y, y ≠ xk r.2 "f" → loc1.get? y = loc.get? y := hfr1
      refine ex_uniqs hR elem rs loc1 hnd' hQ' (by rw [hg _ (xf_ne_row r.2).symm]; exact hrow)
        (fun r' h => by rw [hg _ (xf_ne_c r.2 r'.2).symm]; exact hc r' (by simp [h]))
        (fun r' h hb hgl => by rw [hg _ (xf_ne_p r.2 r'.2).symm]; exact hp r' (by simp [h]) hb hgl)
        (fun r' h hu' => by
          by_cases e : xk r'.2 "f" = xk r.2 "f"
          · exact absurd e.symm (xk_ne_of (nodup_tail_ne hnd r' h))
          · rw [hg _ e]; exact hf r' (by simp [h]) hu')
        (fun r' h => hu r' (by simp [h])) (fun r' h => hrdy r' (by simp [h])) ?_
      intro hnot loc' hfr'
      refine k (fun ⟨i, hi, hb, hiL, hnf⟩ => ?_) loc' (fun y hy => ?_)
      · obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hi
        rcases List.mem_cons.mp hr0 with rfl | hr0
        · exact hnf (hfit hb hiL)
        · exact hnot ⟨r0.1, List.mem_map_of_mem hr0, hb, hiL, hnf⟩
      · rw [hfr' y (fun r' h => hy r' (by simp [h])), hg y (hy r (by simp))]
    simp only [List.flatMap_cons, List.append_assoc]
    have hcr := hc r (by simp)
    -- the check, from the answer of the function it calls
    have chk : ∀ (op : String) (args : List Expr), r.1.x.fitCall? = some (op, args) → r.1.b = true →
        (∃ vs w, (parArgs r.1.x r.2 ++ args).mapM (evalExpr (m.toStore loc)) =
            .ok (argsV r.1.x.ix.ctx r.1.o ++ vs) ∧
          callAt prog D m (r.1.x.ix.ctx.fn op) (argsV r.1.x.ix.ctx r.1.o ++ vs) = .ok (m, some w) ∧
          ((w = .null ∨ w = .ptr q) ↔ r.1.S.Fit m r.1.o r.1.v q) ∧ (w = .null ∨ ∃ r', w = .ptr r')) →
        R (uniqStmt elem r.1.x r.2 ++ (rs.flatMap (fun r => uniqStmt elem r.1.x r.2) ++ as)) (m.toStore loc) := by
      intro op args hfc hb ⟨vs, w, hargs, hcall, hiff, hw⟩
      have hrL := (hrdy r (by simp) hb).1
      obtain ⟨f0, hf0⟩ := Option.isSome_iff_exists.mp (hf r (by simp) (by rw [hfc]; rfl))
      rw [hb] at hcr
      simp only [uniqStmt, hfc]
      refine hR.when (ev_var hcr) ?_
      simp only [if_true, List.cons_append, List.nil_append]
      refine hR.cons (x_call_some hf0 hargs hcall) ?_
      have hf1 : (loc.set (xk r.2 "f") w).get? (xk r.2 "f") = some w := by rw [Env.get?_set_self, hf0]; rfl
      have hrow1 : (loc.set (xk r.2 "f") w).get? "row" = some (.ptr q) := by
        rw [Env.get?_set_ne _ (xf_ne_row r.2).symm]; exact hrow
      have hfr1 : ∀ y, y ≠ xk r.2 "f" → (loc.set (xk r.2 "f") w).get? y = loc.get? y :=
        fun y hy => Env.get?_set_ne _ hy _
      rcases hw with rfl | ⟨r', rfl⟩
      · refine hR.when (ev_land_false ((ev_ne_null hf1 _).trans rfl)) ?_
        simp only [Bool.false_eq_true, if_false, List.nil_append]
        exact rest _ hfr1 (fun _ _ => hiff.mp (Or.inl rfl))
      · have hg : evalExpr (m.toStore (loc.set (xk r.2 "f") (.ptr r'))) (land (notNull (xk r.2 "f") elem)
            (ne (rv (xk r.2 "f")) (rv "row"))) = .ok (.bool (decide (r' ≠ q))) := by
          refine ev_land_true ((ev_ne_null hf1 _).trans rfl) ?_
          refine (ev_bin_ok (by decide) (by decide) (ev_var hf1) (ev_var hrow1) rfl).trans ?_
          by_cases e : r' = q <;> simp [evalBin, e]
        by_cases e : r' = q
        · subst e
          refine hR.when hg ?_
          simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false, List.nil_append]
          exact rest _ hfr1 (fun _ _ => hiff.mp (Or.inr rfl))
        · refine hR.when hg ?_
          simp only [ne_eq, e, not_false_eq_true, decide_true, if_true, List.cons_append, List.nil_append]
          refine hR.ret (x_ret_some rfl) (hQ ⟨r.1, by simp, hb, hrL, fun hfit => ?_⟩ _)
          rcases hiff.mpr hfit with h | h
          · cases h
          · cases h; exact e rfl
    obtain ⟨⟨huk, hus, hug⟩, hkd⟩ := hu r (by simp)
    cases hfc : r.1.x.fitCall? with
    | none =>
      have hun : r.1.x.uniq = none := by
        cases h : r.1.x.uniq with
        | none => rfl
        | some _ => simp [XrefIx.fitCall?, h] at hfc
      have hnp : (r.1.x.ix.field.reftype == .Ptr) = false := by
        cases h : (r.1.x.ix.field.reftype == .Ptr) with
        | false => rfl
        | true => simp [XrefIx.fitCall?, hun, h] at hfc
      simp only [uniqStmt, hfc, List.nil_append]
      exact rest loc (fun _ _ => rfl) (fun _ _ => r.1.S.fitTriv (by rw [← huk]; exact hun) (by rw [← hug]; exact hnp))
    | some oa =>
      obtain ⟨op, args⟩ := oa
      cases hb : r.1.b with
      | false =>
        rw [hb] at hcr
        simp only [uniqStmt, hfc]
        refine hR.when (ev_var hcr) ?_
        simp only [Bool.false_eq_true, if_false, List.nil_append]
        exact rest loc (fun _ _ => rfl) (fun h => by simp [hb] at h)
      | true =>
        refine chk op args hfc hb ?_
        obtain ⟨-, hown, hRep, hRdy⟩ := hrdy r (by simp) hb
        unfold XrefIx.fitCall? at hfc
        cases hkey : r.1.x.uniq with
        | some key =>
          rw [hkey] at hfc huk
          simp only [Option.some.injEq, Prod.mk.injEq] at hfc
          obtain ⟨rfl, rfl⟩ := hfc
          obtain ⟨kv, w, hkv, hcall, hiff, hw⟩ := r.1.S.find (D - r.1.S.kFind) huk.symm hown hRep hRdy
          rw [Nat.sub_add_cancel hkd] at hcall
          exact ⟨[kv], w, parArgs_eval_e (m := m) hown (hp r (by simp) hb) (hus ▸ hkv loc hrow), hcall, hiff, hw⟩
        | none =>
          rw [hkey] at hfc
          simp only at hfc
          split at hfc
          · rename_i hpt
            simp only [Option.some.injEq, Prod.mk.injEq] at hfc
            obtain ⟨rfl, rfl⟩ := hfc
            have hg : r.1.S.getChk = true := by rw [← hug]; exact hpt
            obtain ⟨w, hcall, hiff, hw⟩ := r.1.S.get (D - r.1.S.kFind) hg hown hRep hRdy
            rw [Nat.sub_add_cancel hkd] at hcall
            exact ⟨[], w, parArgs_eval_nil (hp r (by simp) hb), by rw [List.append_nil]; exact hcall, hiff, hw⟩
          · cases hfc

theorem xf_ne_ok (k : Nat) : xk k "f" ≠ "_ok" := xk_ne (by decide) (by decide)
theorem xf_ne_t (k : Nat) : xk k "f" ≠ "_t" := xk_ne (by decide) (by decide)

/-- **`XrefMaybe`'s run up to the inserts**, by any runner: `_ok = true`, the
conditions, the `via`s (a needed one `NULL`: return `false`), the unique keys
(another row with the key: return `false`); then, if neither, the inserts
from the frame they leave. -/
theorem xm_prefix {p : Program} {elem : Ident} {is : List (Ix p)} {q : Path} {D : Nat} {m : Mem}
    {R : List Stmt → CSubset.Store → Prop} {Qr : CSubset.Store → Option Value → Prop}
    (hR : Runner p (cl p (D + 1)) R Qr) (hst : staticOkB is D = true) (hco : CallOk is q D)
    (hcond : ∀ i ∈ is, condV m q i.x.cond = some i.b)
    (hvr : ∀ i ∈ is, ∀ v, i.x.via = some v → rdP m q v = some (RbtreeC.encPtr i.pv))
    (hpv : ∀ i ∈ is, ∀ o, i.pv = some o → o = i.o)
    (hrep : ∀ i ∈ is, i.Live → i.S.Rep m i.o i.v)
    (hrdy : ∀ i ∈ is, i.b = true → i.Live → i.S.Ready m i.o i.v q ∧ i.S.Ok i.o i.v q)
    (hB : Blocked is → ∀ loc, Qr (m.toStore loc) (some (.bool false)))
    (hD : ¬ Blocked is → Dup is m q → ∀ loc, Qr (m.toStore loc) (some (.bool false)))
    (k : ¬ Blocked is → ¬ Dup is m q → ∀ loc, InsLocs loc q is.zipIdx →
      R (is.zipIdx.flatMap (fun r => insStmt r.1.x r.2) ++ [ret (rv "_ok")]) (m.toStore loc)) :
    R ([set (lv "_ok") (bl true)] ++ is.zipIdx.map (fun r => set (lv (xk r.2 "c")) r.1.x.cond) ++
        is.zipIdx.flatMap (fun r => viaStmt r.1.x r.2) ++ is.zipIdx.flatMap (fun r => uniqStmt elem r.1.x r.2) ++
        is.zipIdx.flatMap (fun r => insStmt r.1.x r.2) ++ [ret (rv "_ok")])
      (m.toStore ([("row", Value.ptr q)] ++ nlv (xrefMaybeDef elem (is.map (·.x))).locals)) := by
  have hfa := (staticOk_facts hst).2.2
  have hvia : ∀ i ∈ is, i.x.ix.ctx.glob = none → ∃ v, i.x.via = some v ∧ rdP m q v = some (RbtreeC.encPtr i.pv) :=
    fun i hi hg => by
      obtain ⟨v, hv⟩ := (hfa i hi).2.2.2.2.2.2.1 hg
      exact ⟨v, hv, hvr i hi v hv⟩
  have hfst : is.zipIdx.map (·.1) = is := List.zipIdx_map_fst 0 is
  have hmem : ∀ r ∈ is.zipIdx, r.1 ∈ is := fun r hr => hfst ▸ List.mem_map_of_mem hr
  have hnd : (is.zipIdx.map (·.2)).Nodup := by simp [List.nodup_range']
  have hzx : ∀ r ∈ is.zipIdx, (r.1.x, r.2) ∈ (is.map (·.x)).zipIdx := fun r hr => by
    rw [List.zipIdx_map]; exact List.mem_map_of_mem (f := Prod.map (·.x) id) hr
  obtain ⟨nok, nc, np, nt, nf⟩ := xrefMaybe_names elem (is.map (·.x))
  generalize hL : (xrefMaybeDef elem (is.map (·.x))).locals = ls at nok nc np nt nf
  have hget : ∀ y, y ∈ ls.map (·.name) → (Env.get? ([("row", Value.ptr q)] ++ nlv ls) y).isSome :=
    fun y hy => get?_append_isSome _ _ (nlv_isSome ls hy)
  simp only [List.append_assoc, List.singleton_append]
  refine hR.svar (hget _ nok) (ev_lit _) ?_
  generalize hl1 : Env.set (("row", Value.ptr q) :: nlv ls) "_ok" (litValue (.bool true)) = loc1
  have h1 : ∀ y, y ≠ "_ok" → loc1.get? y = Env.get? ([("row", Value.ptr q)] ++ nlv ls) y := fun y hy => by
    rw [← hl1, Env.get?_set_ne _ hy]; rfl
  have hrow1 : loc1.get? "row" = some (.ptr q) := by rw [h1 _ (by decide)]; rfl
  have hok1 : loc1.get? "_ok" = some (.bool true) := by
    rw [← hl1, Env.get?_set_self]
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hget _ nok)
    rw [show Env.get? (("row", Value.ptr q) :: nlv ls) "_ok" = some w from hw]; rfl
  refine ex_conds hR is.zipIdx loc1 hnd hrow1 (fun r hr => hcond r.1 (hmem r hr))
    (fun r hr => by rw [h1 _ (xc_ne_ok r.2)]; exact hget _ (nc _ _ (hzx r hr))) ?_
  intro loc2 hfr2 hc2
  refine ex_vias hR is.zipIdx loc2 hnd (fun hbl => hB (by rw [hfst] at hbl; exact hbl))
    (by rw [hfr2 _ (fun r _ => (xc_ne_row r.2).symm)]; exact hrow1) hc2
    (fun r hr => hvia r.1 (hmem r hr))
    (fun r hr hg => by
      rw [hfr2 _ (fun r' _ => (xc_ne_xp r'.2 r.2).symm), h1 _ (xp_ne_ok r.2)]
      exact hget _ (np _ _ (hzx r hr) hg)) ?_
  intro hnb loc3 hfr3 hp3
  rw [hfst] at hnb
  have hLive : ∀ i ∈ is, i.b = true → i.Live := fun i hi hb => by
    cases hg : i.x.ix.ctx.glob with
    | some _ => exact Or.inl (by simp [hg])
    | none =>
      cases hpv' : i.pv with
      | none => exact absurd ⟨i, hi, hb, hg, hpv'⟩ hnb
      | some _ => exact Or.inr (by rw [hpv']; rfl)
  have hpp3 : ∀ r ∈ is.zipIdx, r.1.b = true → r.1.x.ix.ctx.glob = none → loc3.get? (xk r.2 "p") = some (.ptr r.1.o) :=
    fun r hr hb hg => by
      rw [hp3 r hr hg]
      cases hpv' : r.1.pv with
      | none => exact absurd ⟨r.1, hmem r hr, hb, hg, hpv'⟩ hnb
      | some o => rw [hpv r.1 (hmem r hr) o hpv']; rfl
  have hrow3 : loc3.get? "row" = some (.ptr q) := by
    rw [hfr3 _ (fun r _ => (xp_ne_row r.2).symm), hfr2 _ (fun r _ => (xc_ne_row r.2).symm)]; exact hrow1
  have hc3 : ∀ r ∈ is.zipIdx, loc3.get? (xk r.2 "c") = some (.bool r.1.b) := fun r hr => by
    rw [hfr3 _ (fun r' _ => xc_ne_xp r.2 r'.2)]; exact hc2 r hr
  have hkeep3 : ∀ y, y ≠ "_ok" → (∀ k, y ≠ xk k "c") → (∀ k, y ≠ xk k "p") →
      loc3.get? y = Env.get? ([("row", Value.ptr q)] ++ nlv ls) y := fun y h0 hc hp => by
    rw [hfr3 y (fun r _ => hp r.2), hfr2 y (fun r _ => hc r.2), h1 y h0]
  refine ex_uniqs hR elem is.zipIdx loc3 hnd (fun hdup => hD hnb (by rw [hfst] at hdup; exact hdup)) hrow3 hc3 hpp3
    (fun r hr hu => by
      rw [hkeep3 _ (xf_ne_ok r.2) (fun k => xf_ne_c r.2 k) (fun k => xf_ne_p r.2 k)]
      exact hget _ (nf _ _ (hzx r hr) hu))
    (fun r hr => ⟨(hfa r.1 (hmem r hr)).2.2.2.2.2.1, (hfa r.1 (hmem r hr)).2.2.2.2.1⟩)
    (fun r hr hb => ⟨hLive r.1 (hmem r hr) hb, hco.own r.1 (hmem r hr) (hLive r.1 (hmem r hr) hb),
      hrep r.1 (hmem r hr) (hLive r.1 (hmem r hr) hb), (hrdy r.1 (hmem r hr) hb (hLive r.1 (hmem r hr) hb)).1⟩) ?_
  intro hnd' loc4 hfr4
  rw [hfst] at hnd'
  have hkeep4 : ∀ y, (∀ k, y ≠ xk k "f") → loc4.get? y = loc3.get? y := fun y hy => hfr4 y (fun r _ => hy r.2)
  refine k hnb hnd' loc4
    { row := by rw [hkeep4 _ (fun k => (xf_ne_row k).symm)]; exact hrow3
      c := fun r hr => by rw [hkeep4 _ (fun k => (xf_ne_c k r.2).symm)]; exact hc3 r hr
      pp := fun r hr hb hg => by rw [hkeep4 _ (fun k => (xf_ne_p k r.2).symm)]; exact hpp3 r hr hb hg
      ok := by
        rw [hkeep4 _ (fun k => (xf_ne_ok k).symm), hfr3 _ (fun r _ => (xp_ne_ok r.2).symm),
          hfr2 _ (fun r _ => (xc_ne_ok r.2).symm)]; exact hok1
      t := fun r hr ht => by
        rw [hkeep4 _ (fun k => (xf_ne_t k).symm), hkeep3 _ (by decide) (fun k => (xc_ne_t k).symm)
          (fun k => (xp_ne_t k).symm)]
        exact hget _ (nt r.1.x (List.mem_map_of_mem (hmem r hr)) (thash_of_ret hco (hmem r hr) ht)) }

/-- **`XrefMaybe(row)`.** If an index's condition holds and its `via` is
`NULL`, or a unique index holds another row with the row's key, or a `Ptr`
holds another row (card `t5a`), it returns `false` and memory is unchanged. Otherwise it returns `true` — every index
whose condition holds now has the row, every other keeps its view, only the
inserts' footprints were written — or stops at a trap, when an index had to
allocate and the allocator refused. -/
theorem xrefMaybe_spec {p : Program} {elem : Ident} {is : List (Ix p)} {q : Path} {D : Nat} {m : Mem}
    (hlk : lookupFun p s!"{elem}_XrefMaybe" = .ok (xrefMaybeDef elem (is.map (·.x))))
    (hst : staticOkB is D = true) (hsep : ∀ a b, Objs is q a → Objs is q b → Sep a b)
    (hown : ∀ i ∈ is, i.Live → OwnerAt i.x.ix.ctx i.o)
    (hcond : ∀ i ∈ is, condV m q i.x.cond = some i.b)
    (hvr : ∀ i ∈ is, ∀ v, i.x.via = some v → rdP m q v = some (RbtreeC.encPtr i.pv))
    (hpv : ∀ i ∈ is, ∀ o, i.pv = some o → o = i.o)
    (hrep : ∀ i ∈ is, i.Live → i.S.Rep m i.o i.v)
    (hrdy : ∀ i ∈ is, i.b = true → i.Live → i.S.Ready m i.o i.v q ∧ i.S.Ok i.o i.v q)
    (hfresh : m.Fresh) (haux : AuxApart is m) (htyp : Typed is q) :
    ((Blocked is ∨ Dup is m q) → callAt p (D + 1) m s!"{elem}_XrefMaybe" [.ptr q] = .ok (m, some (.bool false))) ∧
    (¬ (Blocked is ∨ Dup is m q) →
      (∃ m', callAt p (D + 1) m s!"{elem}_XrefMaybe" [.ptr q] = .ok (m', some (.bool true)) ∧
        (∀ i ∈ is, i.Live → i.S.Rep m' i.o (i.upd q)) ∧ PWrites (insW is q m) m m') ∨
      ∃ kt, callAt p (D + 1) m s!"{elem}_XrefMaybe" [.ptr q] = .error (.trap kt)) := by
  have hco := staticOk_callOk hst hsep hown htyp
  have hfr := xrefMaybe_frame (m := m) (q := q) elem (is.map (·.x))
  refine ⟨fun hBD => ?_, fun hnBD => ?_⟩
  · -- returns `false`, writing nothing
    obtain ⟨m', w, hc, rfl, rfl⟩ := callAt_some (d := D + 1) (P := fun m' w => m' = m ∧ w = .bool false) hlk hfr
      (xrefMaybe_body elem is)
      (xm_prefix (runner_ex p _ _) hst hco hcond hvr hpv hrep hrdy (fun _ loc => ⟨_, rfl, rfl, rfl⟩)
        (fun _ _ loc => ⟨_, rfl, rfl, rfl⟩)
        (fun hb hd => absurd (hBD.resolve_left hb) hd))
    exact hc
  · have hnb : ¬ Blocked is := fun h => hnBD (Or.inl h)
    have hnd : ¬ Dup is m q := fun h => hnBD (Or.inr h)
    have hfst : is.zipIdx.map (·.1) = is := List.zipIdx_map_fst 0 is
    have hmem : ∀ r ∈ is.zipIdx, r.1 ∈ is := fun r hr => hfst ▸ List.mem_map_of_mem hr
    have hLive : ∀ i ∈ is, i.b = true → i.Live := fun i hi hb => by
      cases hg : i.x.ix.ctx.glob with
      | some _ => exact Or.inl (by simp [hg])
      | none =>
        cases hpv' : i.pv with
        | none => exact absurd ⟨i, hi, hb, hg, hpv'⟩ hnb
        | some _ => exact Or.inr (by rw [hpv']; rfl)
    have hfit : ∀ i ∈ is, i.b = true → i.S.Fit m i.o i.v q := fun i hi hb =>
      Classical.byContradiction (fun h => hnd ⟨i, hi, hb, hLive i hi hb, h⟩)
    rcases callAt_ext (d := D + 1) (P := fun m' w => w = .bool true ∧ (∀ i ∈ is, i.Live → i.S.Rep m' i.o (i.upd q)) ∧
        PWrites (insW is q m) m m') hlk hfr (xrefMaybe_body elem is)
      (xm_prefix (runner_ext p _ _) hst hco hcond hvr hpv hrep hrdy (fun h => absurd h hnb) (fun _ h => absurd h hnd)
        (fun _ _ loc hloc => ex_inserts is hco m [] is.zipIdx m loc (by simp [hfst]) hfresh haux
          (fun _ h => by simp at h) (fun r hr hl => hrep r.1 (hmem r hr) hl)
          (fun r hr hb => ⟨hLive r.1 (hmem r hr) hb, (hrdy r.1 (hmem r hr) hb (hLive r.1 (hmem r hr) hb)).1,
            hfit r.1 (hmem r hr) hb, (hrdy r.1 (hmem r hr) hb (hLive r.1 (hmem r hr) hb)).2⟩)
          (fun _ _ _ _ => Iff.rfl) hloc (PWrites.refl _ _)
          (fun m' loc' _ hrep' hw' hok' => ext_ret (x_ret_some (ev_var hok')) ⟨_, rfl, rfl, hrep', hw'⟩))) with
      ⟨m', w, hc, rfl, hrep', hw'⟩ | ⟨kt, hc⟩
    · exact Or.inl ⟨m', hc, hrep', hw'⟩
    · exact Or.inr ⟨kt, hc⟩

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
def Ix.rmW {p : Program} (i : Ix p) (q : Path) (m : Mem) : Path → Prop := fun w => i.b = true ∧ i.wfp q m w

/-- A readable field of one of the call's objects, whose name an index
neither owns nor writes, is not in what its remove writes. -/
theorem wfp_fld_disj {p : Program} {all : List (Ix p)} {q : Path} {D : Nat} (hco : CallOk all q D)
    {M : Mem} {r : Ix p} (hr : r ∈ all) (hrL : r.Live) (hRr : r.S.Rep M r.o r.v) {f : Ident}
    (hfo : r.x.ix.ctx.owner = r.x.ix.ctx.elem → f ∉ r.S.on) (hfw : f ∉ r.S.wn) (hfa : f ∉ r.S.auxF)
    (hyR : (readMem M (fldPath q f)).isSome) :
    ∀ w, (NameFp (· = r.o) r.S.on w ∨ NameFp (r.S.rows r.v) r.S.wn w ∨ r.S.aux M r.o w) →
      w.overlaps (fldPath q f) = false := by
  have hy : Objs all q q := Or.inl rfl
  intro w hw
  rcases hw with ⟨x, g, hx, hg, rfl⟩ | ⟨x, g, hx, hg, rfl⟩ | hw
  · subst hx
    rcases hco.sep _ _ (Or.inr ⟨r, hr, hrL, Or.inl rfl⟩) hy with e | h
    · rw [e]; exact fldPath_ne_disjoint (fun hfg => by
        subst hfg; exact hfo ((hco.typed r hr hrL).2 q (Or.inl rfl) e) hg)
    · exact fldPath_disjoint h
  · rcases hco.sep _ _ (Or.inr ⟨r, hr, hrL, Or.inr hx⟩) hy with e | h
    · rw [e]; exact fldPath_ne_disjoint (fun hfg => by subst hfg; exact hfw hg)
    · exact fldPath_disjoint h
  · obtain ⟨b, vs, rfl, hb, hp⟩ := r.S.auxPtr hRr w hw
    rw [overlaps_symm]
    exact overlaps_of_root_ne (by simpa [fldPath] using fld_not_elemarr hb hp hyR hfa)

theorem rd_keep {W : Path → Prop} {m m' : Mem} (hw : PWrites W m m') {q : Path} {f : Ident}
    (hd : ∀ w, W w → w.overlaps (fldPath q f) = false) (hs : (rdP m q f).isSome) : rdP m' q f = rdP m q f :=
  hw.2 _ hd hs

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
      (r.1.b = true → r.1.S.Ready m1 r.1.o (r.1.dl q) q) →
      rdP m1 q (r.1.x.ix.ctx.xfN "in") = some (.bool false) → PWrites (r.1.rmW q m) m m1 →
      (r.1.Live → ∀ w, r.1.S.aux m1 r.1.o w → r.1.S.aux m r.1.o w) →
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
    obtain ⟨m1, hcall, hrep1, hrdy1, hfl1, hpw1, haux1⟩ := r.1.S.remove (D - r.1.S.kRem) hown (hrep hrL) (hmem hb)
    rw [Nat.sub_add_cancel hdep] at hcall
    refine ex_call (d := D) (parArgs_eval hown hp1 hrow1) hcall ?_
    refine k m1 loc1 (fun _ => by simpa [Ix.dl, hb] using hrep1) (fun _ => by simpa [Ix.dl, hb] using hrdy1) hfl1
      (hpw1.mono (fun w h => ⟨hb, by
        rcases h with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (NameFp.mono (fun x hx => Or.inr hx) (fun f hf => hf) w h))
        · exact Or.inr (Or.inr h)⟩)) (fun _ => haux1) hfr1
  -- the row was not in: nothing happens
  have hskip : ∀ loc1, (∀ y, y ≠ xk r.2 "p" → loc1.get? y = loc.get? y) → r.1.b = false →
      Ex prog (cl prog (D + 1)) tail (m.toStore loc1) Q := fun loc1 hfr1 hb =>
    k m loc1 (fun hl => by simpa [Ix.dl, hb] using hrep hl) (fun h => by rw [hb] at h; cases h) (by rw [hflag, hb])
      (PWrites.refl _ _) (fun _ _ h => h) hfr1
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

/-- What index `r`'s remove of `q` (in it) writes at `M` misses what index `i`
reads, its representation at view `v'`. -/
theorem rem_disj {p : Program} {all : List (Ix p)} {q : Path} {D : Nat} (hco : CallOk all q D) {M : Mem}
    {r i : Ix p} (hr : r ∈ all) (hi : i ∈ all) (hrL : r.Live) (hiL : i.Live) (hne : r.x.ix.ctx ≠ i.x.ix.ctx)
    (hRr : r.S.Rep M r.o r.v) (hmq : r.S.mem r.v q) (haux : AuxApart all M) (v' : i.S.V)
    (hv' : ∀ x, i.S.rows v' x → x = q ∨ i.S.rows i.v x) (hRi : i.S.Rep M i.o v') :
    ∀ w rr, r.wfp q M w → (NameFp (· = i.o) i.S.on rr ∨ NameFp (i.S.rows v') i.S.rn rr ∨ i.S.aux M i.o rr) →
      w.overlaps rr = false :=
  cross_disj hco hr hi hrL hiL hne (Sr := fun x => x = q ∨ r.S.rows r.v x) (Si := i.S.rows v') (fun x hx => hx)
    (fun x hx => hv' x hx)
    (by
      rintro w (hw | ⟨x, f, hx, hf, rfl⟩)
      · exact r.S.repReadable hRr w (Or.inl hw)
      · rcases hx with rfl | hx
        · exact r.S.repReadable hRr _ (Or.inr ⟨x, f, r.S.memRows hmq, r.S.wnR f hf, rfl⟩)
        · exact r.S.repReadable hRr _ (Or.inr ⟨x, f, hx, r.S.wnR f hf, rfl⟩))
    (fun rr hrr => i.S.repReadable hRi rr hrr) (r.S.auxPtr hRr) (i.S.auxPtr hRi) (haux r hr i hi hne hrL hiL)

/-- A readable field of the row whose name index `r` neither owns nor writes
is not in what its remove writes. -/
theorem rem_fld {p : Program} {all : List (Ix p)} {q : Path} {D : Nat} (hco : CallOk all q D) {M : Mem}
    {r : Ix p} (hr : r ∈ all) (hrL : r.Live) (hRr : r.S.Rep M r.o r.v) (hmq : r.S.mem r.v q) {f : Ident}
    (hfo : r.x.ix.ctx.owner = r.x.ix.ctx.elem → f ∉ r.S.on) (hfw : f ∉ r.S.wn) (hfa : f ∉ r.S.auxF)
    (hfR : (readMem M (fldPath q f)).isSome) :
    ∀ w, r.wfp q M w → w.overlaps (fldPath q f) = false := by
  intro w hw
  refine wfp_fld_disj hco hr hrL hRr hfo hfw hfa hfR w ?_
  rcases hw with hw | ⟨x, g, hx, hg, e⟩ | hw
  · exact Or.inl hw
  · refine Or.inr (Or.inl ⟨x, g, ?_, hg, e⟩)
    rcases hx with rfl | hx
    · exact r.S.memRows hmq
    · exact hx
  · exact Or.inr (Or.inr hw)

/-- **The removals**: each index the row is in loses it and clears its flag;
every other index keeps its representation and its blocks; the `via`s read
as before; only the removals' footprints are written. -/
theorem ex_removes {prog : Program} {Q : CSubset.Store → Outcome → Prop} {as : List Stmt} {q : Path} {D : Nat}
    (all : List (Ix prog)) (hco : CallOk all q D) (hdep : ∀ i ∈ all, i.S.kRem ≤ D)
    (hL : ∀ i ∈ all, i.b = true → i.Live) (m0 : Mem)
    (hvia : ∀ i ∈ all, i.x.ix.ctx.glob = none → ∃ v, i.x.via = some v)
    (hvr : ∀ i ∈ all, ∀ v, i.x.via = some v →
      rdP m0 q v = some (RbtreeC.encPtr i.pv) ∧ ∀ j ∈ all, v ∉ j.S.on ++ j.S.rn)
    (hpv : ∀ i ∈ all, ∀ o, i.pv = some o → o = i.o) :
    ∀ (done : List (Ix prog)) (rs : List (Ix prog × Nat)) (m : Mem) (loc : Env),
      (∀ i, i ∈ all ↔ i ∈ done ++ rs.map (·.1)) →
      ((done ++ rs.map (·.1)).map (·.x.ix.ctx)).Nodup → (rs.map (·.2)).Nodup →
      loc.get? "row" = some (.ptr q) →
      (∀ r ∈ rs, r.1.x.ix.ctx.glob = none → (loc.get? (xk r.2 "p")).isSome) →
      AuxApart all m →
      (∀ i ∈ done, i.Live → i.S.Rep m i.o (i.dl q)) →
      (∀ i ∈ done, i.b = true → i.S.Ready m i.o (i.dl q) q) →
      (∀ i ∈ done, rdP m q (i.x.ix.ctx.xfN "in") = some (.bool false)) →
      (∀ r ∈ rs, r.1.Live → r.1.S.Rep m r.1.o r.1.v) →
      (∀ r ∈ rs, rdP m q (r.1.x.ix.ctx.xfN "in") = some (.bool r.1.b)) →
      (∀ r ∈ rs, r.1.b = true → r.1.S.mem r.1.v q) →
      (∀ r ∈ rs, r.1.Live → ∀ w, r.1.S.aux m r.1.o w ↔ r.1.S.aux m0 r.1.o w) →
      (∀ i ∈ all, ∀ v, i.x.via = some v → rdP m q v = rdP m0 q v) →
      PWrites (insW all q m0) m0 m →
      (∀ m' loc', (∀ i ∈ done ++ rs.map (·.1), i.Live → i.S.Rep m' i.o (i.dl q)) →
        (∀ i ∈ done ++ rs.map (·.1), i.b = true → i.S.Ready m' i.o (i.dl q) q) →
        (∀ i ∈ done ++ rs.map (·.1), rdP m' q (i.x.ix.ctx.xfN "in") = some (.bool false)) →
        (∀ i ∈ all, ∀ v, i.x.via = some v → rdP m' q v = rdP m0 q v) →
        PWrites (insW all q m0) m0 m' → loc'.get? "row" = some (.ptr q) →
        Ex prog (cl prog (D + 1)) as (m'.toStore loc') Q) →
      Ex prog (cl prog (D + 1)) (rs.flatMap (fun r => remStmt r.1.x r.2) ++ as) (m.toStore loc) Q
  | done, [], m, loc, _, _, _, hrow, _, _, hd, hdy, hdf, _, _, _, _, hvk, hw, k => by
    simpa using k m loc (by simpa using hd) (by simpa using hdy) (by simpa using hdf) hvk hw hrow
  | done, r :: rs, m, loc, hsub, hnd, hnk, hrow, hs, haux, hd, hdy, hdf, hr, hrf, hrm, hax0, hvk, hw, k => by
    have hrA : r.1 ∈ all := (hsub r.1).mpr (by simp)
    have hctx := ctx_ne_of hnd rfl
    have hin : ∀ i ∈ done ++ rs.map (·.1), i ∈ all := fun i hi => (hsub i).mpr (by
      rcases List.mem_append.mp hi with hi | hi
      · exact List.mem_append_left _ hi
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hi))
    have hcase : ∀ l ∈ all, l = r.1 ∨ l ∈ done ++ rs.map (·.1) := fun l hl => by
      have := (hsub l).mp hl
      simp only [List.map_cons, List.mem_append, List.mem_cons] at this
      rcases this with h | h | h
      · exact Or.inr (List.mem_append_left _ h)
      · exact Or.inl h
      · exact Or.inr (List.mem_append_right _ h)
    simp only [List.flatMap_cons, List.append_assoc]
    refine rem_one hco hrA (hdep r.1 hrA) (hL r.1 hrA)
      (fun hg => by
        obtain ⟨v, hv⟩ := hvia r.1 hrA hg
        exact ⟨v, hv, by rw [hvk r.1 hrA v hv]; exact (hvr r.1 hrA v hv).1⟩)
      (hpv r.1 hrA) hrow (hs r (by simp)) (hr r (by simp)) (hrf r (by simp)) (hrm r (by simp)) ?_
    intro m1 loc1 hrep1 hrdy1 hfl1 hpw1 haux1 hfr1
    have hmemD : ∀ i ∈ done, i ∈ done ++ rs.map (·.1) := fun i hi => List.mem_append_left _ hi
    have hmemR : ∀ r' ∈ rs, r'.1 ∈ done ++ rs.map (·.1) := fun r' hr' =>
      List.mem_append_right _ (List.mem_map_of_mem hr')
    -- a remove that ran: the row was in
    have hran : ∀ w, r.1.rmW q m w → r.1.Live ∧ r.1.S.Rep m r.1.o r.1.v ∧ r.1.S.mem r.1.v q := fun w ⟨hb, _⟩ =>
      ⟨hL r.1 hrA hb, hr r (by simp) (hL r.1 hrA hb), hrm r (by simp) hb⟩
    have hdisj : ∀ i ∈ done ++ rs.map (·.1), i.Live → ∀ v' : i.S.V, (∀ x, i.S.rows v' x → x = q ∨ i.S.rows i.v x) →
        i.S.Rep m i.o v' → ∀ w rr, r.1.rmW q m w →
          (NameFp (· = i.o) i.S.on rr ∨ NameFp (i.S.rows v') i.S.rn rr ∨ i.S.aux m i.o rr) → w.overlaps rr = false := by
      intro i hi hiL v' hv' hRi w rr hw' hrr
      obtain ⟨hrL, hRr, hmq⟩ := hran w hw'
      exact rem_disj hco hrA (hin i hi) hrL hiL (hctx i hi) hRr hmq haux v' hv' hRi w rr hw'.2 hrr
    have hfld : ∀ f, ((r.1.x.ix.ctx.owner = r.1.x.ix.ctx.elem → f ∉ r.1.S.on) ∧ f ∉ r.1.S.wn) → f ∉ r.1.S.auxF →
        (readMem m (fldPath q f)).isSome → ∀ w, r.1.rmW q m w → w.overlaps (fldPath q f) = false := by
      intro f hf hfa hfR w hw'
      obtain ⟨hrL, hRr, hmq⟩ := hran w hw'
      exact rem_fld hco hrA hrL hRr hmq hf.1 hf.2 hfa hfR w hw'.2
    have hvia_out : ∀ v, (∀ j ∈ all, v ∉ j.S.on ++ j.S.rn) →
        (r.1.x.ix.ctx.owner = r.1.x.ix.ctx.elem → v ∉ r.1.S.on) ∧ v ∉ r.1.S.wn := fun v hv =>
      ⟨fun _ h => hv r.1 hrA (List.mem_append_left _ h),
        fun h => hv r.1 hrA (List.mem_append_right _ (r.1.S.wnR _ h))⟩
    have hflag_out : ∀ i ∈ done ++ rs.map (·.1),
        (r.1.x.ix.ctx.owner = r.1.x.ix.ctx.elem → i.x.ix.ctx.xfN "in" ∉ r.1.S.on) ∧ i.x.ix.ctx.xfN "in" ∉ r.1.S.wn :=
      fun i hi => ⟨fun he h => (hco.apart r.1 hrA i (hin i hi) (hctx i hi)).1.2.1 _ h he (i.S.wnR _ i.S.inW),
        fun h => (hco.apart r.1 hrA i (hin i hi) (hctx i hi)).1.2.2.2 _ h (i.S.wnR _ i.S.inW)⟩
    -- the others keep their blocks
    have hkeepA : ∀ i ∈ done ++ rs.map (·.1), i.Live → ∀ v' : i.S.V, (∀ x, i.S.rows v' x → x = q ∨ i.S.rows i.v x) →
        i.S.Rep m i.o v' → ∀ w, i.S.aux m1 i.o w ↔ i.S.aux m i.o w := fun i hi hiL v' hv' hRi =>
      Ix.aux_keep hpw1 (Or.inr ⟨v', hRi⟩) (fun w rr hw' hrr => hdisj i hi hiL v' hv' hRi w rr hw' (Or.inl hrr))
    have hnd' : (((done ++ [r.1]) ++ rs.map (·.1)).map (·.x.ix.ctx)).Nodup := by simpa using hnd
    have hnk' : (rs.map (·.2)).Nodup := (List.nodup_cons.mp (by simpa using hnk)).2
    have hset : ∀ i, i ∈ (done ++ [r.1]) ++ rs.map (·.1) ↔ i ∈ done ++ (r :: rs).map (·.1) := fun i => by simp
    -- the representations at `m` of the others
    have hRm : ∀ l ∈ done ++ rs.map (·.1), l.Live → ∃ v' : l.S.V, (∀ x, l.S.rows v' x → x = q ∨ l.S.rows l.v x) ∧
        l.S.Rep m l.o v' := fun l hl hlL => by
      rcases List.mem_append.mp hl with hl | hl
      · exact ⟨_, fun x hx => Ix.dl_rows hx, hd l hl hlL⟩
      · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hl
        exact ⟨_, fun x hx => Or.inr hx, hr r' (by simp [hr']) hlL⟩
    have hkeep : ∀ l ∈ done ++ rs.map (·.1), l.Live → ∀ w, l.S.aux m1 l.o w ↔ l.S.aux m l.o w := fun l hl hlL => by
      obtain ⟨v', hv', hRl⟩ := hRm l hl hlL
      exact hkeepA l hl hlL v' hv' hRl
    -- the blocks stay apart: `r`'s only shrink, the others' do not move
    have haux' : AuxApart all m1 := by
      intro i hi j hj hne hiL hjL w hwi hwj
      rcases hcase i hi with rfl | hi' <;> rcases hcase j hj with rfl | hj'
      · exact hne rfl
      · exact haux _ hrA j hj hne hiL hjL w (haux1 hiL w hwi) ((hkeep j hj' hjL w).mp hwj)
      · exact haux i hi _ hrA hne hiL hjL w ((hkeep i hi' hiL w).mp hwi) (haux1 hjL w hwj)
      · exact haux i hi j hj hne hiL hjL w ((hkeep i hi' hiL w).mp hwi) ((hkeep j hj' hjL w).mp hwj)
    refine ex_removes all hco hdep hL m0 hvia hvr hpv (done ++ [r.1]) rs m1 loc1
      (fun i => (hsub i).trans (hset i).symm) hnd' hnk'
      ((hfr1 _ (xp_ne_row r.2).symm).trans hrow)
      (fun r' hr' hg => by
        rw [hfr1 _ (xk_ne_of (nodup_tail_ne hnk r' hr')).symm]
        exact hs r' (by simp [hr']) hg)
      haux'
      (fun i hi hiL => by
        rcases List.mem_append.mp hi with hi | hi
        · exact Ix.rep_keep hpw1 (hd i hi hiL) (fun w rr hw' hrr =>
            hdisj i (hmemD i hi) hiL (i.dl q) (fun x hx => Ix.dl_rows hx) (hd i hi hiL) w rr hw' hrr)
        · simp at hi; subst hi; exact hrep1 hiL)
      (fun i hi hb => by
        rcases List.mem_append.mp hi with hi | hi
        · -- a done index's readiness: what `r`'s remove writes misses what it reads
          have hiL := hL i (hin i (hmemD i hi)) hb
          have hap := hco.apart r.1 hrA i (hin i (hmemD i hi)) (hctx i (hmemD i hi))
          have hRi := hd i hi hiL
          have hRdy := hdy i hi hb
          refine i.S.readyReads hRi hRdy (fun rr hrr => hpw1.2 rr (fun w hw' => ?_) ?_)
          · rcases hrr with ⟨x, f, hx, hf, rfl⟩ | hrr | hrr | hrr
            · rw [show x = q from hx]
              exact hfld f ⟨fun he h => hap.1.2.1 f h he hf, fun h => hap.1.2.2.2 f h hf⟩
                (hco.auxNames r.1 hrA i (hin i (hmemD i hi)) f (Or.inr (Or.inl hf)))
                (i.S.readyReadable hRdy _ ⟨q, f, rfl, hf, rfl⟩) w hw'
            · exact hdisj i (hmemD i hi) hiL (i.dl q) (fun x hx => Ix.dl_rows hx) hRi w _ hw' (Or.inl hrr)
            · exact hdisj i (hmemD i hi) hiL (i.dl q) (fun x hx => Ix.dl_rows hx) hRi w _ hw' (Or.inr (Or.inl hrr))
            · exact hdisj i (hmemD i hi) hiL (i.dl q) (fun x hx => Ix.dl_rows hx) hRi w _ hw' (Or.inr (Or.inr hrr))
          · rcases hrr with hrr | hrr | hrr | hrr
            · exact i.S.readyReadable hRdy _ hrr
            · exact i.S.repReadable hRi _ (Or.inl hrr)
            · exact i.S.repReadable hRi _ (Or.inr hrr)
            · obtain ⟨b, vs, -, hb', -⟩ := i.S.auxPtr hRi _ hrr; rw [hb']; rfl
        · simp at hi; subst hi; exact hrdy1 hb)
      (fun i hi => by
        rcases List.mem_append.mp hi with hi | hi
        · rw [rd_keep hpw1 (hfld _ (hflag_out i (hmemD i hi))
              (hco.auxNames r.1 hrA i (hin i (hmemD i hi)) _ (Or.inr (Or.inr i.S.inW))) (by
              rw [show readMem m (fldPath q (i.x.ix.ctx.xfN "in")) = rdP m q _ from rfl, hdf i hi]; rfl))
            (by rw [hdf i hi]; rfl)]
          exact hdf i hi
        · simp at hi; subst hi; exact hfl1)
      (fun r' hr' hiL => Ix.rep_keep hpw1 (hr r' (by simp [hr']) hiL) (fun w rr hw' hrr =>
        hdisj r'.1 (hmemR r' hr') hiL r'.1.v (fun x hx => Or.inr hx) (hr r' (by simp [hr']) hiL) w rr hw' hrr))
      (fun r' hr' => by
        rw [rd_keep hpw1 (hfld _ (hflag_out r'.1 (hmemR r' hr'))
            (hco.auxNames r.1 hrA r'.1 (hin r'.1 (hmemR r' hr')) _ (Or.inr (Or.inr r'.1.S.inW))) (by
            rw [show readMem m (fldPath q (r'.1.x.ix.ctx.xfN "in")) = rdP m q _ from rfl, hrf r' (by simp [hr'])]; rfl))
          (by rw [hrf r' (by simp [hr'])]; rfl)]
        exact hrf r' (by simp [hr']))
      (fun r' hr' => hrm r' (by simp [hr']))
      (fun r' hr' hiL w => ((hkeep r'.1 (hmemR r' hr') hiL w)).trans (hax0 r' (by simp [hr']) hiL w))
      (fun i hi v hv => by
        have hs0 : (readMem m (fldPath q v)).isSome := by
          rw [show readMem m (fldPath q v) = rdP m q v from rfl, hvk i hi v hv, (hvr i hi v hv).1]; rfl
        rw [rd_keep hpw1 (hfld v (hvia_out v (hvr i hi v hv).2) (hco.auxVia r.1 hrA i hi v hv) hs0) hs0]
        exact hvk i hi v hv)
      (hw.trans (hpw1.mono (fun w ⟨hb, h⟩ => ⟨r.1, hrA, hb, by
        rcases h with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ((hax0 r (by simp) (hL r.1 hrA hb) w).mp h))⟩)))
      (fun m' loc' h1 h1' h2 h3 h4 h5 => k m' loc' (fun i hi => h1 i ((hset i).mpr hi))
        (fun i hi => h1' i ((hset i).mpr hi)) (fun i hi => h2 i ((hset i).mpr hi)) h3 h4 h5)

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
    (hrep : ∀ i ∈ is, i.Live → i.S.Rep m i.o i.v) (haux : AuxApart is m) (htyp : Typed is q) :
    ∃ m', callAt p (D + 1) m s!"{elem}_Unxref" [.ptr q] = .ok (m', none) ∧
      (∀ i ∈ is, i.Live → i.S.Rep m' i.o (i.dl q)) ∧
      (∀ i ∈ is, rdP m' q (i.x.ix.ctx.xfN "in") = some (.bool false)) ∧
      (∀ i ∈ is, ∀ v, i.x.via = some v → rdP m' q v = some .null) ∧
      PWrites (fun w => insW is q m w ∨ ∃ i ∈ is, ∃ v, i.x.via = some v ∧ w = fldPath q v) m m' ∧
      (∀ i ∈ is, i.b = true → i.S.Ready m' i.o (i.dl q) q) := by
  have hco := staticOk_callOk hst hsep hown htyp
  have hfa := (staticOk_facts hst).2.2
  have hdep : ∀ i ∈ is, i.S.kRem ≤ D := fun i hi => (hfa i hi).2.2.2.1
  have hvia : ∀ i ∈ is, i.x.ix.ctx.glob = none → ∃ v, i.x.via = some v := fun i hi => (hfa i hi).2.2.2.2.2.2.1
  have hvr : ∀ i ∈ is, ∀ v, i.x.via = some v →
      rdP m q v = some (RbtreeC.encPtr i.pv) ∧ ∀ j ∈ is, v ∉ j.S.on ++ j.S.rn :=
    fun i hi v hv => ⟨hvr0 i hi v hv, fun j hj => ((hfa i hi).2.2.2.2.2.2.2.1 v hv j hj).1⟩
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
      PWrites (fun w => insW is q m w ∨ ∃ i ∈ is, ∃ v, i.x.via = some v ∧ w = fldPath q v) m m' ∧
      (∀ i ∈ is, i.b = true → i.S.Ready m' i.o (i.dl q) q)
  obtain ⟨m', hcall, hP⟩ := callAt_none (d := D + 1) (P := P) hlk hfr (unxref_body elem is) (by
    have hrow0 : Env.get? ([("row", Value.ptr q)] ++ nlv ls) "row" = some (.ptr q) := rfl
    rw [← List.append_nil (List.map (fun w => set (fx "row" w.1) (nul w.2)) (viasOf (is.map (·.x))))]
    refine ex_removes is hco hdep hL m hvia hvr hpv [] is.zipIdx.reverse m _
      (fun i => by rw [List.nil_append, hfst, List.mem_reverse])
      (by rw [List.nil_append, hfst, List.map_reverse]; exact (List.reverse_perm _).nodup_iff.mpr hco.ctx) hnk hrow0
      (fun r hr hg => get?_append_isSome _ _ (nlv_isSome ls (np _ _ (hzx r hr) hg))) haux
      (fun _ h => by simp at h) (fun _ h => by simp at h) (fun _ h => by simp at h)
      (fun r hr hl => hrep r.1 (hmem' r hr) hl) (fun r hr => hflag r.1 (hmem' r hr))
      (fun r hr hb => hmem r.1 (hmem' r hr) hb) (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => rfl) (PWrites.refl _ _) ?_
    intro m1 loc1 hrep1 hrdy1 hfl1 hv1 hw1 hrow1
    have hin : ∀ i, i ∈ [] ++ is.zipIdx.reverse.map (·.1) ↔ i ∈ is := fun i => by
      rw [List.nil_append, hfst, List.mem_reverse]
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
        (NameFp (· = i.o) i.S.on rr ∨ NameFp (fun x => x = q ∨ i.S.rows (i.dl q) x) i.S.rn rr ∨
          i.S.aux m1 i.o rr) → w.overlaps rr = false := by
      intro i hi hiL w rr ⟨w', hw', e⟩ hrr
      obtain ⟨j, hj, hv⟩ := hvn w' hw'
      have hnot := (hvr j hj _ hv).2 i hi
      have hfp : NameFp (· = q) [w'.1] w := ⟨q, w'.1, rfl, by simp, e⟩
      have hq : Objs is q q := Or.inl rfl
      rcases hrr with hrr | hrr | hrr
      rotate_right
      · -- a block of pointers holds no field of the row
        obtain ⟨b, vs, rfl, hb, hp⟩ := i.S.auxPtr (hrep1 i ((hin i).mpr hi) hiL) rr hrr
        subst e
        exact overlaps_of_root_ne (by
          simpa [fldPath] using fld_not_elemarr hb hp (show (readMem m1 (fldPath q w'.1)).isSome by
            rw [show readMem m1 (fldPath q w'.1) = rdP m1 q w'.1 from rfl, hv1 j hj _ hv, (hvr j hj _ hv).1]; rfl)
            (((staticOk_facts hst).2.2 j hj).2.2.2.2.2.2.2.1 _ hv i hi).2)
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
    refine ex_nil ⟨rfl, fun i hi hiL => ?_, fun i hi => ?_, fun i hi v hv => ?_, ?_, fun i hi hb => ?_⟩
    · exact Ix.rep_keep hw2 (hrep1 i ((hin i).mpr hi) hiL) (fun w rr hw' hrr => hd2 i hi hiL w rr hw' (by
        rcases hrr with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (NameFp.mono (fun x hx => Or.inr hx) (fun f hf => hf) rr h))
        · exact Or.inr (Or.inr h)))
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
        exact Or.inr ⟨j, hj, w'.1, hv, e⟩))
    · -- still ready: clearing the `via`s writes none of what readiness reads
      have hiL := hL i hi hb
      have hRi := hrep1 i ((hin i).mpr hi) hiL
      have hRdy := hrdy1 i ((hin i).mpr hi) hb
      refine i.S.readyReads hRi hRdy (fun rr hrr => hw2.2 rr (fun w hw' => hd2 i hi hiL w rr hw' ?_) ?_)
      · rcases hrr with ⟨x, f, hx, hf, rfl⟩ | hrr | hrr | hrr
        · exact Or.inr (Or.inl ⟨x, f, Or.inl hx, hf, rfl⟩)
        · exact Or.inl hrr
        · exact Or.inr (Or.inl (NameFp.mono (fun x hx => Or.inr hx) (fun f hf => hf) rr hrr))
        · exact Or.inr (Or.inr hrr)
      · rcases hrr with hrr | hrr | hrr | hrr
        · exact i.S.readyReadable hRdy _ hrr
        · exact i.S.repReadable hRi _ (Or.inl hrr)
        · exact i.S.repReadable hRi _ (Or.inr hrr)
        · obtain ⟨b, vs, -, hb', -⟩ := i.S.auxPtr hRi _ hrr; rw [hb']; rfl)
  exact ⟨m', hcall, hP⟩

end Amcc.Gen.Xref
