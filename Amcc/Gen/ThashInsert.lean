import Amcc.Gen.ThashGrow

/-!
# `Thash`: `Reserve`, `InsertMaybe`, and the small functions

* `reserve_spec`: `Reserve(n)` is `AbsReserve(n_ + n)`.
* `insertMaybe_spec`: on a row not in the index, ready (flag clear, link and
  stored hash readable, key decodable): its hash is stored, `Reserve(1)`
  runs (it may trap, as `AbsReserve` does); then the chain of its bucket is
  searched for its key. Found: `false`, and the set is unchanged. Not found:
  the row is pushed on the chain, flagged, counted: `true`, and the memory
  holds `q :: rs`. `true` exactly when no row of `rs` has its key. It
  traps only when the buckets were fewer than `rs.length + 1`.
* `insertMaybe_reserved`: with that many buckets already, it cannot trap
  and the bucket count stays.
* `n_spec`, `inHashQ_spec`.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.ThashC

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.RbtreeC (encPtr decKey key_eq)
open Amcc.Gen.Rbtree (SepOn)

namespace G

variable (t : G)

/-- The owner and an argument, evaluated in a frame where `parent` is the owner. -/
theorem args_eval_e {m : Mem} {loc : Env} {o : Path} (hown : OwnerAt t.c o) (hpar : loc.get? "parent" = some (.ptr o))
    {e : Expr} {v : Value} (he : evalExpr (m.toStore loc) e = .ok v) :
    (t.c.args ++ [e]).mapM (evalExpr (m.toStore loc)) = .ok (argsV t.c o ++ [v]) := by
  unfold FieldCtx.args argsV
  cases t.c.glob with
  | none => exact mapM_evalExpr_cons (ev_var hpar) (mapM_evalExpr_cons he rfl)
  | some _ => exact mapM_evalExpr_cons he rfl

private theorem ex_when_res {p : Program} {d : Nat} {m m' : Mem} {loc : Env} {cond : Expr} {b : Bool}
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

/-- **`Reserve(o, k)`**: `AbsReserve(o, n + k)`. -/
theorem reserve_spec (hv : t.Valid) {p : Program}
    (hlk : lookupFun p (t.c.fn "Reserve") = .ok (Thash.reserveDef t.c))
    (hlkA : lookupFun p (t.c.fn "AbsReserve") = .ok (Thash.absReserveDef t.c))
    {m : Mem} {o : Path} {rs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (hfresh : m.Fresh) (k : UInt32)
    (hk : rs.length + k.toNat ≤ 2 ^ 30) (d : Nat) :
    (∃ kt nb', callAt p (d + 1) m (t.c.fn "Reserve") (argsV t.c o ++ [.u32 k]) = .error (.trap kt) ∧
      m.al.grant m.ah ⟨.ptr (.strct t.c.elem), some nb'⟩ = false ∧
      ∀ nb0 : UInt32, rdP m o t.bN = some (.u32 nb0) → nb0.toNat < rs.length + k.toNat) ∨
    ∃ m', callAt p (d + 1) m (t.c.fn "Reserve") (argsV t.c o ++ [.u32 k]) = .ok (m', none) ∧ t.Rep m' o rs ∧
      (∃ nb, rdP m' o t.bN = some (.u32 (UInt32.ofNat nb)) ∧ rs.length + k.toNat ≤ nb ∧ nb ≤ 2 ^ 30) ∧
      PWrites (t.opW m o (· ∈ rs)) m m' ∧
      (∀ b', rdP m' o t.bE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
      ∀ nb0 : UInt32, rdP m o t.bN = some (.u32 nb0) → rs.length + k.toNat ≤ nb0.toNat → m' = m := by
  have hg := t.rep_glob hr hown
  obtain ⟨nb0, _, hbN0, hcnt, hcase0, -⟩ := id hr
  have hnb030 : nb0 ≤ 2 ^ 30 := by
    rcases hcase0 with ⟨rfl, -⟩ | ⟨⟨j, -, hj, rfl⟩, -⟩
    · omega
    · exact Nat.pow_le_pow_right (by decide) hj
  have hfr := frame_fnP (c := t.c) (m := m) hown hg (op := "Reserve") (ps := [("n", .scalar .u32)]) (r := none)
    (ls := [])
    (body := [when (lt (t.c.rpf "buckets_n") (add (t.c.rpf "n") (rv "n")))
      [call (t.c.fn "AbsReserve") (t.c.args ++ [add (t.c.rpf "n") (rv "n")])]])
    (by unfold FieldCtx.args; cases t.c.glob <;> rfl) (by simp)
    (vs := [.u32 k]) rfl
  generalize hloc : frameOf t.c o [("n", .scalar .u32)] [.u32 k] [] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have hn : loc.get? "n" = some (.u32 k) := by rw [← hloc]; frame_get hown
  have hlen32 : rs.length < 2 ^ 32 := by omega
  have hsum : (UInt32.ofNat rs.length + k).toNat = rs.length + k.toNat := by
    rw [UInt32.toNat_add, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlen32]
    exact Nat.mod_eq_of_lt (by omega)
  have hnb0N : (UInt32.ofNat nb0).toNat = nb0 := by rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hsumE : evalExpr (m.toStore loc) (add (t.c.rpf "n") (rv "n")) = .ok (.u32 (UInt32.ofNat rs.length + k)) :=
    ev_bin_ok (by decide) (by decide) (ev_pq hpar hcnt) (ev_var hn) rfl
  have hcond : evalExpr (m.toStore loc) (lt (t.c.rpf "buckets_n") (add (t.c.rpf "n") (rv "n"))) =
      .ok (.bool (decide (UInt32.ofNat nb0 < UInt32.ofNat rs.length + k))) :=
    ev_bin_ok (by decide) (by decide) (ev_pq hpar hbN0) hsumE rfl
  have hargs := t.args_eval_e (m := m) hown hpar (e := add (t.c.rpf "n") (rv "n")) (v := .u32 (UInt32.ofNat rs.length + k)) hsumE
  rcases t.absReserve_spec hv hlkA hown hr hfresh (UInt32.ofNat rs.length + k) (by rw [hsum]; exact hk) d with
    ⟨kt, nb', hc, hgr, hfew⟩ | ⟨m', hc, hr', ⟨nb, hbN, hnb, hnb30⟩, hpw, hblk', hsame⟩
  · left
    have hlt : decide (UInt32.ofNat nb0 < UInt32.ofNat rs.length + k) = true := by
      have := hfew (UInt32.ofNat nb0) hbN0
      rw [decide_eq_true_eq, UInt32.lt_iff_toNat_lt]; omega
    rw [hlt] at hcond
    obtain ⟨kt', hc'⟩ := callAt_tp hlk hfr rfl (tp_when hcond (by simp only [if_true]; exact tp_call (as := []) hargs hc))
    exact ⟨kt', nb', hc', hgr, fun nb1 h1 => by have := hfew nb1 h1; rwa [hsum] at this⟩
  · right
    obtain ⟨m'', hc', rfl⟩ := callAt_none (P := fun m'' => m'' = m') hlk hfr rfl (by
      refine ex_when hcond ?_
      by_cases hlt : UInt32.ofNat nb0 < UInt32.ofNat rs.length + k
      · simp only [hlt, decide_true, if_true]
        exact ex_call (d := d) hargs hc (ex_nil ⟨rfl, rfl⟩)
      · simp only [hlt, decide_false, Bool.false_eq_true, if_false]
        have hle : (UInt32.ofNat rs.length + k).toNat ≤ (UInt32.ofNat nb0).toNat := by
          rw [UInt32.lt_iff_toNat_lt] at hlt; omega
        exact ex_nil ⟨rfl, (hsame (UInt32.ofNat nb0) hbN0 hle).symm⟩)
    exact ⟨_, hc', hr', ⟨nb, hbN, by rw [hsum] at hnb; exact hnb, hnb30⟩, hpw, hblk',
      fun nb1 h1 hle => hsame nb1 h1 (by rw [hsum]; exact hle)⟩

/-- **What `InsertMaybe`'s key-dependent parts do** in program `p`: the
argument `harg` it hashes (the row's key) and the duplicate search `dup`
over a chain, with the locals `xs` they add. -/
structure InsertCode (p : Program) (harg : Expr) (dup : Stmt) (xs : List LocalDef) : Prop where
  consts : ∀ ld ∈ xs, ConstInit ld.init
  fresh : ∀ y ∈ xs.map (·.name), y ≠ "row" ∧ y ≠ "parent" ∧ y ≠ "_b" ∧ y ≠ "_idx"
  hash : ∀ {m : Mem} {loc : Env} {q : Path} {k : t.kr.K} (d : Nat), loc.get? "row" = some (.ptr q) →
    t.kr.get m q = some k → ∃ kv, evalExpr (m.toStore loc) harg = .ok kv ∧
      callAt p d m (t.c.fn "Hash") [kv] = .ok (m, some (.u32 (t.kr.hash k)))
  dup : ∀ (d : Nat) {Q : CSubset.Store → Outcome → Prop} {as : List Stmt} {M : Mem} {ch : List Path},
    Chain M t.nx ch.head? ch → (∀ r ∈ ch, (t.kr.get M r).isSome) →
    ∀ {q : Path} {kq : t.kr.K}, t.kr.get M q = some kq → ∀ {len : Nat}, ch.length ≤ len → len + 1 < 2 ^ 32 →
    ∀ {loc : Env}, loc.get? "_e" = some (encPtr ch.head?) → loc.get? "_ret" = some (.bool true) →
      loc.get? "row" = some (.ptr q) → loc.get? "_bd" = some (.u32 (UInt32.ofNat len + 1)) →
      (loc.get? "_it").isSome → (∀ y ∈ xs.map (·.name), (loc.get? y).isSome) →
      (∀ loc' (w : Bool), (w = true ↔ ∀ r ∈ ch, t.kr.get M r ≠ some kq) → loc'.get? "_ret" = some (.bool w) →
        (∀ y, y ≠ "_e" → y ≠ "_ret" → y ≠ "_it" → y ∉ xs.map (·.name) → loc'.get? y = loc.get? y) →
        Ex p (cl p (d + 1)) as (M.toStore loc') Q) →
      Ex p (cl p (d + 1)) (dup :: as) (M.toStore loc) Q

/-- `InsertMaybe`'s statements after the flag test. -/
def insSS (harg : Expr) (dup : Stmt) : List Stmt :=
  [ callTo "_idx" (t.c.fn "Hash") [harg]
  , set (fx "row" (Thash.hashF t.c)) (rv "_idx")
  , when (le (t.c.rpf "buckets_n") (t.c.rpf "n")) [call (t.c.fn "Reserve") (t.c.args ++ [u32l 1])]
  , set (lv "_idx") (.bin .band (rf "row" (Thash.hashF t.c)) (sub (t.c.rpf "buckets_n") (u32l 1)))
  , set (lv "_b") (t.c.rpf "buckets_elems")
  , set (lv "_e") (.rd (Thash.slot "_b" "_idx"))
  , set (lv "_bd") (add (t.c.rpf "n") (u32l 1))
  , dup
  , when (rv "_ret")
    [ set (fx "row" (Thash.nextF t.c)) (.rd (Thash.slot "_b" "_idx"))
    , set (Thash.slot "_b" "_idx") (rv "row")
    , set (fx "row" (Thash.inF t.c)) (bl true)
    , set (t.c.pf "n") (add (t.c.rpf "n") (u32l 1)) ] ]

/-- `InsertMaybe`'s statements. -/
def insertSS (harg : Expr) (dup : Stmt) : List Stmt :=
  [ set (lv "_ret") (bl true), when (lnot (rf "row" (Thash.inF t.c))) (t.insSS harg dup), ret (rv "_ret") ]

theorem insertMaybe_body (harg : Expr) (dup : Stmt) (xs : List LocalDef) :
    (Thash.insertMaybeG t.c harg dup xs).body = Stmt.block (t.insertSS harg dup) := rfl

/-- The locals of `InsertMaybe`. -/
def insLs : List LocalDef :=
  [boolL "_ret", u32L "_idx", u32L "_it", u32L "_bd", Thash.bucketsL t.c "_b", ptrL "_e" t.c.elem]

/-! ### `unique:N` (card `thash-nonunique`) -/

/-- What `InsertMaybe` of a `unique:N` hash needs of its key: the argument it
hashes (`harg`) stands for the row's key. -/
structure HashCode (p : Program) (harg : Expr) : Prop where
  hash : ∀ {m : Mem} {loc : Env} {q : Path} {k : t.kr.K} (d : Nat), loc.get? "row" = some (.ptr q) →
    t.kr.get m q = some k → ∃ kv, evalExpr (m.toStore loc) harg = .ok kv ∧
      callAt p d m (t.c.fn "Hash") [kv] = .ok (m, some (.u32 (t.kr.hash k)))

theorem InsertCode.toHashCode {p : Program} {harg : Expr} {dup : Stmt} {xs : List LocalDef}
    (h : t.InsertCode p harg dup xs) : t.HashCode p harg := ⟨h.hash⟩

/-- `InsertMaybe`'s statements after the flag test, `unique:N`. -/
def insNuSS (harg : Expr) : List Stmt :=
  [ callTo "_idx" (t.c.fn "Hash") [harg]
  , set (fx "row" (Thash.hashF t.c)) (rv "_idx")
  , when (le (t.c.rpf "buckets_n") (t.c.rpf "n")) [call (t.c.fn "Reserve") (t.c.args ++ [u32l 1])]
  , set (lv "_idx") (.bin .band (rf "row" (Thash.hashF t.c)) (sub (t.c.rpf "buckets_n") (u32l 1)))
  , set (lv "_b") (t.c.rpf "buckets_elems")
  , set (fx "row" (Thash.nextF t.c)) (.rd (Thash.slot "_b" "_idx"))
  , set (Thash.slot "_b" "_idx") (rv "row")
  , set (fx "row" (Thash.inF t.c)) (bl true)
  , set (t.c.pf "n") (add (t.c.rpf "n") (u32l 1)) ]

def insertNuSS (harg : Expr) : List Stmt :=
  [ set (lv "_ret") (bl true), when (lnot (rf "row" (Thash.inF t.c))) (t.insNuSS harg), ret (rv "_ret") ]

theorem insertMaybeNu_body (harg : Expr) :
    (Thash.insertMaybeNuG t.c harg).body = Stmt.block (t.insertNuSS harg) := rfl

def insLsNu : List LocalDef := [boolL "_ret", u32L "_idx", Thash.bucketsL t.c "_b"]

/-- A write inside a fresh block keeps everything readable before. -/
theorem PWrites.wrA_fresh' {W : Path → Prop} {m M : Mem} (h : PWrites W m M) (hf : m.Fresh) {b : Nat}
    (hb : m.next ≤ b) (vs : List Value) (n : Nat) (w : Value) : PWrites W m (wrA M b vs n w) := by
  refine ⟨by simpa using h.1, fun r hr hs => ?_⟩
  have : r.root ≠ .blk b := by
    intro e
    have h1 := Tpool.root_ne_next hf hs
    simp only [readMem, Store.readPath, Mem.toStore, e, Store.rootVal] at hs
    rw [hf b hb] at hs; simp at hs
  rw [readMem_wrA_ne this]; exact h.2 r hr hs

theorem wrP_al_ah (m : Mem) (q : Path) (f : Ident) (w : Value) : (wrP m q f w).al = m.al ∧ (wrP m q f w).ah = m.ah := by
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

/-- A field read over a write to another field of a separated object. -/
theorem rdP_wrP_sep' {m : Mem} {o x : Path} {f g : Ident} {w : Value} (hs : Sep o x) (h : o = x → g ≠ f) :
    rdP (wrP m o f w) x g = rdP m x g :=
  readMem_wrP_of (fld_nov hs (fun e h' => h e h'.symm))

/-- The block a representation points at holds pointers. -/
theorem rep_blk {m : Mem} {o : Path} {rs : List Path} (hr : t.Rep m o rs) {b : Nat}
    (hb : rdP m o t.bE = some (.ptr ⟨.blk b, []⟩)) :
    ∃ vs, readMem m ⟨.blk b, []⟩ = some (.arr vs) ∧ ∀ v ∈ vs, IsPtrV v := by
  obtain ⟨nb, chs, -, -, hcase, -⟩ := hr
  rcases hcase with ⟨-, h, -⟩ | ⟨-, b', h, ⟨hblk, -⟩, -⟩
  · rw [h] at hb; cases hb
  · rw [h] at hb; cases hb
    exact ⟨_, hblk, fun v hv => by
      obtain ⟨ch, -, rfl⟩ := List.mem_map.mp hv
      exact isPtrV_encPtr _⟩

/-- Every row's key is readable and decodes. -/
theorem rep_key {m : Mem} {o : Path} {rs : List Path} (hr : t.Rep m o rs) :
    ∀ x ∈ rs, (t.kr.get m x).isSome := by
  intro x hx
  obtain ⟨nb, chs, -, -, hcase, hperm, -⟩ := hr
  obtain ⟨i, hi, hxi⟩ := Th.mem_chain hperm hx
  rcases hcase with ⟨-, -, rfl⟩ | ⟨-, b, -, ⟨-, -, hchs⟩, -⟩
  · simp at hi
  · obtain ⟨kv, h1, -⟩ := (hchs i hi).2 x hxi
    rw [h1]; rfl

/-- A row's stored hash can be read. -/
theorem rep_hv {m : Mem} {o : Path} {rs : List Path} (hr : t.Rep m o rs) :
    ∀ x ∈ rs, (rdP m x t.hv).isSome := by
  intro x hx
  obtain ⟨nb, chs, -, -, hcase, hperm, -⟩ := hr
  obtain ⟨i, hi, hxi⟩ := Th.mem_chain hperm hx
  rcases hcase with ⟨-, -, rfl⟩ | ⟨-, b, -, ⟨-, -, hchs⟩, -⟩
  · simp at hi
  · obtain ⟨kv, -, h3, -⟩ := (hchs i hi).2 x hxi
    rw [h3]; rfl

/-- The rows are outside the bucket block. -/
theorem rep_rows_blk {m : Mem} {o : Path} {rs : List Path} (hr : t.Rep m o rs) {b : Nat}
    (hb : rdP m o t.bE = some (.ptr ⟨.blk b, []⟩)) : ∀ x ∈ rs, x.root ≠ .blk b := by
  obtain ⟨nb, chs, -, -, hcase, -⟩ := hr
  rcases hcase with ⟨-, h, -⟩ | ⟨-, b', h, -, -, hrb⟩
  · rw [h] at hb; cases hb
  · rw [h] at hb; cases hb; exact hrb

/-- **A field outside an operation's footprint keeps its value.** -/
theorem opW_keep {m m' : Mem} {o : Path} {S : Path → Prop} (hpw : PWrites (t.opW m o S) m m') {x : Path} {f : Ident}
    (hs : (rdP m x f).isSome) (hrow : ∀ a, S a → Sep a x ∧ (a = x → f ∉ t.wFields))
    (hown : Sep o x ∧ (o = x → f ∉ t.parFields))
    (hblk : ∀ b, rdP m o t.bE = some (.ptr ⟨.blk b, []⟩) → x.root ≠ .blk b) : rdP m' x f = rdP m x f :=
  keep_fld hpw hs (fun w hw => by
    rcases hw with ⟨g, hg, rfl⟩ | ⟨a, g, ha, hg, rfl⟩ | ⟨b, hb, rfl⟩
    · exact fld_nov hown.1 (fun e h' => hown.2 e (h' ▸ hg))
    · exact fld_nov (hrow a ha).1 (fun e h' => (hrow a ha).2 e (h' ▸ hg))
    · exact root_nov (hblk b hb))

/-- **After a successful insert.** The row pushed on its chain, flagged, and
counted: the memory holds `q :: rs`. -/
theorem insert_final (hd : t.Distinct) {m : Mem} {o : Path} {rs : List Path} {j b : Nat} {chs : List (List Path)}
    (hj : j ≤ 30) (hj2 : 2 ≤ j) (hbN : rdP m o t.bN = some (.u32 (UInt32.ofNat (2 ^ j))))
    (hcnt : rdP m o t.cnt = some (.u32 (UInt32.ofNat rs.length)))
    (hbE : rdP m o t.bE = some (.ptr ⟨.blk b, []⟩)) (hbk : t.Bk m b (2 ^ j) chs) (hob : o.root ≠ .blk b)
    (hrb : ∀ x ∈ rs, x.root ≠ .blk b) (hperm : chs.flatten.Perm rs) (hnd : rs.Nodup)
    (hfl : ∀ r ∈ rs, rdP m r t.inl = some (.bool true))
    (hkeys : t.uniq = true → rs.Pairwise (fun a b => t.keyN m a ≠ t.keyN m b))
    {q : Path} (hq : q ∉ rs) (hsq : SepOn o (q :: rs)) (hqb : q.root ≠ .blk b) {kq : t.kr.K}
    (hkq : t.kr.get m q = some kq)
    (hqhv : rdP m q t.hv = some (.u32 (t.kr.hash kq))) (hqin : rdP m q t.inl = some (.bool false))
    (hqnx : (rdP m q t.nx).isSome) (hnodup : t.uniq = true → ∀ r ∈ rs, t.keyN m r ≠ some kq)
    (hlen : rs.length + 3 < 2 ^ 29) :
    t.Rep (wrP (wrP (pushM m t.nx b chs ((t.kr.hash kq).toNat % 2 ^ j) q) q t.inl (.bool true)) o t.cnt
      (.u32 (UInt32.ofNat rs.length + 1))) o (q :: rs) := by
  obtain ⟨hblk, hchl, hchs⟩ := hbk
  let kk := (t.kr.hash kq).toNat % 2 ^ j
  have hkk : kk < chs.length := by rw [hchl]; exact Nat.mod_lt _ (Nat.two_pow_pos j)
  have hqf : q ∉ chs.flatten := fun h => hq (hperm.mem_iff.mp h)
  have hrsf : ∀ x ∈ chs.flatten, x ∈ rs := fun x hx => hperm.mem_iff.mp hx
  have hSq : ∀ x ∈ rs, Sep q x := fun x hx => hsq q x (Or.inr (by simp)) (Or.inr (by simp [hx]))
  have hSo : ∀ x, x = q ∨ x ∈ rs → Sep o x := fun x hx => hsq o x (Or.inl rfl) (Or.inr (by
    rcases hx with rfl | hx <;> simp [*]))
  obtain ⟨hca, hframe⟩ := push (m := m) ⟨hblk, fun i h => (hchs i h).1⟩ hkk hqf hqnx hqb
    (fun x hx => hSq x (hrsf x hx)) (fun x hx => hrb x (hrsf x hx))
  -- reads of the final memory
  generalize hM : wrP (wrP (pushM m t.nx b chs kk q) q t.inl (.bool true)) o t.cnt
    (.u32 (UInt32.ofNat rs.length + 1)) = M
  have hrd : ∀ x f, (x = q ∨ x ∈ rs) → x.root ≠ .blk b → (x = q → f ≠ t.nx ∧ f ≠ t.inl) →
      (o = x → f ≠ t.cnt) → rdP M x f = rdP m x f := by
    intro x f hx hxb hxq hox
    rw [← hM]; simp only [rdP]
    rw [readMem_wrP_of (fld_nov (hSo x hx) (fun e h' => hox e h'.symm))]
    have hqx : Sep q x := by
      rcases hx with rfl | hx
      · exact Sep.refl _
      · exact hSq x hx
    rw [readMem_wrP_of (fld_nov hqx (fun e h' => (hxq e.symm).2 h'.symm))]
    exact hframe _ (by simpa [fldPath] using hxb) (fld_nov hqx (fun e h' => (hxq e.symm).1 h'.symm))
  have hrowsrd : ∀ x ∈ rs, ∀ f, f ≠ t.cnt → rdP M x f = rdP m x f := fun x hx f hf =>
    hrd x f (Or.inr hx) (hrb x hx) (fun e => absurd e (fun e' => hq (e' ▸ hx))) (fun _ => hf)
  have hrdo : ∀ f, f ≠ t.cnt → f ≠ t.nx → f ≠ t.inl → rdP M o f = rdP m o f := by
    intro f hc hn hi
    rw [← hM]; simp only [rdP]
    rw [readMem_wrP_of (fldPath_ne_disjoint (Ne.symm hc)),
      readMem_wrP_of (fld_nov (hSo q (Or.inl rfl)).symm (fun _ h' => hi h'.symm))]
    exact hframe _ (by simpa [fldPath] using hob) (fld_nov (hSo q (Or.inl rfl)).symm (fun _ h' => hn h'.symm))
  have hqkey : t.kr.get M q = some kq := by
    rw [t.kr.frame (fun f hf => hrd q f (Or.inl rfl) hqb (fun _ => ⟨fun e => hd.key_nx (e ▸ hf),
      fun e => hd.key_in (e ▸ hf)⟩) (fun _ e => hd.cnt_key (e ▸ hf)))]; exact hkq
  have hkeyM : ∀ x ∈ rs, t.keyN M x = t.keyN m x := fun x hx => by
    unfold keyN; exact t.kr.frame (fun f hf => hrowsrd x hx f (fun e => hd.cnt_key (e ▸ hf)))
  -- the push leaves `q`'s flag readable
  have hqinP : rdP (pushM m t.nx b chs kk q) q t.inl = some (.bool false) := by
    rw [show rdP (pushM m t.nx b chs kk q) q t.inl = readMem (pushM m t.nx b chs kk q) (fldPath q t.inl) from rfl,
      hframe _ (by simpa [fldPath] using hqb) (fldPath_ne_disjoint hd.nx_in)]
    exact hqin
  have hlen32 : rs.length + 1 < 2 ^ 32 := by omega
  refine ⟨2 ^ j, chs.set kk (q :: chs[kk]), ?_, ?_, Or.inr ⟨⟨j, hj2, hj, rfl⟩, b, ?_, ⟨?_, by rw [List.length_set, hchl], ?_⟩,
    hob, ?_⟩, ?_, List.nodup_cons.mpr ⟨hq, hnd⟩, ?_, ?_, hsq, by simp; omega⟩
  · rw [hrdo t.bN hd.cnt_bN.symm hd.bN_nx hd.bN_in]; exact hbN
  · rw [← hM]
    have h3 : rdP (wrP (pushM m t.nx b chs kk q) q t.inl (.bool true)) o t.cnt = rdP m o t.cnt := by
      simp only [rdP]
      rw [readMem_wrP_of (fld_nov (hSo q (Or.inl rfl)).symm (fun _ h' => hd.cnt_in h'.symm))]
      exact hframe _ (by simpa [fldPath] using hob) (fld_nov (hSo q (Or.inl rfl)).symm (fun _ h' => hd.cnt_nx h'.symm))
    rw [rdP_wrP_self (by rw [h3, hcnt]; rfl)]
    congr 2
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_ofNat', List.length_cons,
      show (1 : UInt32).toNat = 1 from rfl]
    omega
  · rw [hrdo t.bE hd.cnt_bE.symm hd.bE_nx hd.bE_in]; exact hbE
  · rw [← hM, readMem_wrP_of (overlaps_root_ne (by simpa [fldPath] using hob)),
      readMem_wrP_of (overlaps_root_ne (by simpa [fldPath] using hqb))]
    exact hca.1
  · intro i h
    rw [List.length_set] at h
    have hmem : ∀ x ∈ (chs.set kk (q :: chs[kk]))[i], x = q ∨ x ∈ rs := by
      intro x hx
      rw [List.getElem_set] at hx
      split at hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (hrsf x (List.mem_flatten.mpr ⟨_, List.getElem_mem hkk, hx⟩))
      · exact Or.inr (hrsf x (List.mem_flatten.mpr ⟨_, List.getElem_mem h, hx⟩))
    refine ⟨(hca.2 i (by rw [List.length_set]; exact h)).keep (fun x hx => ?_), fun r hr => ?_⟩
    · rw [← hM]; simp only [rdP]
      have hx' := hmem x hx
      have hqx : Sep q x := by
        rcases hx' with rfl | hx'
        · exact Sep.refl _
        · exact hSq x hx'
      rw [readMem_wrP_of (fld_nov (hSo x hx') (fun _ => hd.cnt_nx)),
        readMem_wrP_of (fld_nov hqx (fun _ => hd.nx_in.symm))]
    · rw [List.getElem_set] at hr
      split at hr
      · rename_i e
        rcases List.mem_cons.mp hr with rfl | hr
        · refine ⟨kq, hqkey, ?_, by rw [← e]⟩
          rw [hrd r t.hv (Or.inl rfl) hqb (fun _ => ⟨hd.nx_hv.symm, hd.hv_in⟩) (fun _ => hd.cnt_hv.symm)]; exact hqhv
        · subst e
          have hrr := hrsf r (List.mem_flatten.mpr ⟨_, List.getElem_mem hkk, hr⟩)
          obtain ⟨kv, h1, h3, h4⟩ := (hchs kk hkk).2 r hr
          exact ⟨kv, by rw [t.kr.frame (fun f hf => hrowsrd r hrr f (fun e => hd.cnt_key (e ▸ hf)))]; exact h1,
            by rw [hrowsrd r hrr t.hv hd.cnt_hv.symm]; exact h3, h4⟩
      · have hrr := hrsf r (List.mem_flatten.mpr ⟨_, List.getElem_mem h, hr⟩)
        obtain ⟨kv, h1, h3, h4⟩ := (hchs i h).2 r hr
        exact ⟨kv, by rw [t.kr.frame (fun f hf => hrowsrd r hrr f (fun e => hd.cnt_key (e ▸ hf)))]; exact h1,
          by rw [hrowsrd r hrr t.hv hd.cnt_hv.symm]; exact h3, h4⟩
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hqb
    · exact hrb r hr
  · have := perm_flatten_set_cons (a := q) hkk
    rw [getElem!_pos chs kk hkk] at this
    exact this.trans (hperm.cons q)
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · rw [← hM]
      rw [rdP_wrP_sep' (hSo r (Or.inl rfl)) (fun _ => hd.cnt_in.symm)]
      exact rdP_wrP_self (by rw [hqinP]; rfl) _
    · rw [hrowsrd r hr t.inl hd.cnt_in.symm]; exact hfl r hr
  · intro hu
    rw [List.pairwise_cons]
    refine ⟨fun r hr => ?_, (hkeys hu).imp_of_mem (fun {a b'} ha hb' hne => by rw [hkeyM a ha, hkeyM b' hb']; exact hne)⟩
    have : t.keyN M q = some kq := hqkey
    rw [this, hkeyM r hr]
    exact fun e => hnodup hu r hr e.symm

/-- **`InsertMaybe(o, q)`**, `q` not in the set and ready: it traps when the
growth it needs is refused; otherwise it returns `true` exactly when no row
of the set has `q`'s key, and then the memory holds `q :: rs`, else still
`rs`; only the owner's fields, the rows' and `q`'s links, flags and stored
hashes, and the old block are written. -/
theorem insertMaybe_spec (hv : t.Valid) {p : Program}
    {harg : Expr} {dup : Stmt} {xs : List LocalDef}
    (hlkI : lookupFun p (t.c.fn "InsertMaybe") = .ok (Thash.insertMaybeG t.c harg dup xs))
    (hcode : t.InsertCode p harg dup xs)
    (hlkR : lookupFun p (t.c.fn "Reserve") = .ok (Thash.reserveDef t.c))
    (hlkA : lookupFun p (t.c.fn "AbsReserve") = .ok (Thash.absReserveDef t.c))
    {m : Mem} {o : Path} {rs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (hfresh : m.Fresh)
    {q : Path} (hq : q ∉ rs) (hrdy : t.Ready m q) (hsq : SepOn o (q :: rs)) (hcap : rs.length + 3 < 2 ^ 29) (d : Nat) :
    (∃ kt nb', callAt p (d + 2) m (t.c.fn "InsertMaybe") (argsV t.c o ++ [.ptr q]) = .error (.trap kt) ∧
      m.al.grant m.ah ⟨.ptr (.strct t.c.elem), some nb'⟩ = false ∧
      ∀ nb0 : UInt32, rdP m o t.bN = some (.u32 nb0) → nb0.toNat < rs.length + 1) ∨
    ∃ m' w, callAt p (d + 2) m (t.c.fn "InsertMaybe") (argsV t.c o ++ [.ptr q]) = .ok (m', some (.bool w)) ∧
      (w = true ↔ ∀ r ∈ rs, t.keyN m r ≠ t.keyN m q) ∧
      (w = true → t.Rep m' o (q :: rs)) ∧ (w = false → t.Rep m' o rs) ∧
      PWrites (t.opW m o (fun x => x = q ∨ x ∈ rs)) m m' ∧
      (∀ b', rdP m' o t.bE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
      ∀ nb0 : UInt32, rdP m o t.bN = some (.u32 nb0) → rs.length + 1 ≤ nb0.toNat → rdP m' o t.bN = rdP m o t.bN := by
  have hd := hv.distinct
  have hg := t.rep_glob hr hown
  obtain ⟨hinl, hnxS, hhvS, hdq⟩ := hrdy
  obtain ⟨kq, hkq⟩ := Option.isSome_iff_exists.mp hdq
  have hkeyq : t.keyN m q = some kq := hkq
  have hxs : ∀ y, y = "row" ∨ y = "parent" ∨ y = "_b" ∨ y = "_idx" → y ∉ xs.map (·.name) := by
    intro y hy h'
    obtain ⟨h1, h2, h3, h4⟩ := hcode.fresh y h'
    rcases hy with rfl | rfl | rfl | rfl <;> simp_all
  have hSq : ∀ x, x ∈ rs → Sep q x := fun x hx => hsq q x (Or.inr (by simp)) (Or.inr (by simp [hx]))
  have hSoq : Sep o q := hsq o q (Or.inl rfl) (Or.inr (by simp))
  have hqne : ∀ x ∈ rs, x ≠ q := fun x hx e => hq (e ▸ hx)
  -- the frame
  have hfr := frame_fnPV (c := t.c) (m := m) hown hg (op := "InsertMaybe") (ps := [("row", t.c.eT)])
    (r := some (.scalar .bool)) (ls := t.insLs ++ xs) (body := t.insertSS harg dup)
    (by unfold insertSS insSS FieldCtx.args; cases t.c.glob <;>
      simp [blk, when, Stmt.when, Stmt.block, call, callTo, rv, fx, rf, set, lv, sub, add, stmtMentions, exprMentions, lvalMentions, FieldCtx.rpf, FieldCtx.pf])
    (by
      intro ld hld
      rcases List.mem_append.mp hld with hld | hld
      · simp only [insLs, List.mem_cons, List.not_mem_nil, or_false] at hld
        rcases hld with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩
      · exact hcode.consts ld hld)
    (vs := [.ptr q]) rfl
  generalize hloc : frameOfV t.c o [("row", t.c.eT)] [.ptr q] (t.insLs ++ xs) = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by rw [← hloc]; simp only [insLs]; th_get hown
  have hrow : loc0.get? "row" = some (.ptr q) := by rw [← hloc]; simp only [insLs]; th_get hown
  have hsomeA : ∀ y ∈ ["_ret", "_idx", "_it", "_bd", "_b", "_e"] ++ xs.map (·.name), (loc0.get? y).isSome := by
    intro y hy
    rw [← hloc]; apply frameOfV_isSome
    simpa [insLs, u32L, ptrL, boolL, Thash.bucketsL, LocalDef.zeroed] using hy
  have hsome : ∀ y ∈ ["_ret", "_idx", "_it", "_bd", "_b", "_e"], (loc0.get? y).isSome :=
    fun y hy => hsomeA y (List.mem_append_left _ hy)
  -- `_ret = true`; the flag is clear
  have hx1 := x_set_var (p := p) (c := cl p (d + 2)) (m := m) (loc := loc0)
    (Option.isSome_iff_exists.mp (hsome "_ret" (by simp))).choose_spec (rfl : evalExpr _ (bl true) = .ok (.bool true))
  generalize hl1 : loc0.set "_ret" (.bool true) = loc1 at hx1
  have h1 : ∀ y, y ≠ "_ret" → loc1.get? y = loc0.get? y := fun y hy => by rw [← hl1, Env.get?_set_ne _ hy]
  have h1ret : loc1.get? "_ret" = some (.bool true) := by
    rw [← hl1, Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_ret" (by simp)); rw [hw]; rfl
  have h1row : loc1.get? "row" = some (.ptr q) := by rw [h1 _ (by decide)]; exact hrow
  have hflag : evalExpr (m.toStore loc1) (lnot (rf "row" (Thash.inF t.c))) = .ok (.bool true) :=
    ev_lnot (ev_pq h1row hinl)
  -- the hash, stored
  obtain ⟨hkv, hhev, hhcall⟩ := hcode.hash (m := m) (d + 1) h1row hkq
  have hx2 := x_call_some (p := p) (d := d + 1) (m := m) (loc := loc1) (x := "_idx")
    (Option.isSome_iff_exists.mp (show (loc1.get? "_idx").isSome by rw [h1 _ (by decide)]; exact hsome "_idx" (by simp))).choose_spec
    (args1 hhev) hhcall
  generalize hl2 : loc1.set "_idx" (.u32 (t.kr.hash kq)) = loc2 at hx2
  have h2 : ∀ y, y ≠ "_idx" → loc2.get? y = loc1.get? y := fun y hy => by rw [← hl2, Env.get?_set_ne _ hy]
  have h2idx : loc2.get? "_idx" = some (.u32 (t.kr.hash kq)) := by
    rw [← hl2, Env.get?_set_self, h1 _ (by decide)]
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_idx" (by simp)); rw [hw]; rfl
  have h2row : loc2.get? "row" = some (.ptr q) := by rw [h2 _ (by decide)]; exact h1row
  have h2par : loc2.get? "parent" = some (.ptr o) := by rw [h2 _ (by decide), h1 _ (by decide)]; exact hpar
  obtain ⟨hv0, hhv0⟩ := Option.isSome_iff_exists.mp hhvS
  have hx3 := x_set_pq (p := p) (c := cl p (d + 2)) h2row hhv0 (ev_var h2idx)
  generalize hm1 : wrP m q t.hv (.u32 (t.kr.hash kq)) = m1 at hx3
  -- the representation is kept by the hash write
  have hqbk : ∀ b, rdP m o t.bE = some (.ptr ⟨.blk b, []⟩) → q.root ≠ .blk b := fun b hb => by
    obtain ⟨vs, hvs, hpv⟩ := t.rep_blk hr hb
    exact fld_not_ptrarr hvs hpv (show (readMem m (fldPath q t.hv)).isSome by
      rw [show readMem m (fldPath q t.hv) = rdP m q t.hv from rfl, hhv0]; rfl)
  have hr1 : t.Rep m1 o rs := t.rep_frame hr (fun r hfp => by
    rw [← hm1]
    refine readMem_wrP_of ?_
    rcases hfp with ⟨f, hf, rfl⟩ | ⟨x, f, hx, hf, rfl⟩ | ⟨b, hb, rfl⟩
    · refine fld_nov hSoq.symm (fun _ e => ?_)
      subst e; simp [parFields] at hf
      rcases hf with h | h | h
      · exact hd.bE_hv h.symm
      · exact hd.bN_hv h.symm
      · exact hd.cnt_hv h.symm
    · exact fld_nov (hSq x hx) (fun e => absurd e.symm (hqne x hx))
    · rw [overlaps_symm]; exact root_nov (hqbk b hb))
  have hfresh1 : m1.Fresh := by rw [← hm1]; exact wrP_fresh hfresh _ _ _
  have hagm1 := wrP_al_ah m q t.hv (.u32 (t.kr.hash kq))
  rw [hm1] at hagm1
  -- `Reserve(1)`
  have hargsR := t.args_eval_e (m := m1) hown h2par (e := u32l 1) (v := .u32 (Nat.toUInt32 1)) rfl
  have hbN1 : rdP m1 o t.bN = rdP m o t.bN := by
    rw [← hm1]; exact rdP_wrP_sep' hSoq.symm (fun _ => hd.bN_hv)
  obtain ⟨nb1, _, hbN1v, hcnt1, hcase1, -⟩ := id hr1
  have hnb130 : nb1 ≤ 2 ^ 30 := by
    rcases hcase1 with ⟨rfl, -⟩ | ⟨⟨j, -, hj, rfl⟩, -⟩
    · omega
    · exact Nat.pow_le_pow_right (by decide) hj
  have hnb1N : (UInt32.ofNat nb1).toNat = nb1 := by rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hlen1N : (UInt32.ofNat rs.length).toNat = rs.length := by rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hcondR : evalExpr (m1.toStore loc2) (le (t.c.rpf "buckets_n") (t.c.rpf "n")) =
      .ok (.bool (decide (UInt32.ofNat nb1 ≤ UInt32.ofNat rs.length))) :=
    ev_bin_ok (by decide) (by decide) (ev_pq h2par hbN1v) (ev_pq h2par hcnt1) rfl
  rcases t.reserve_spec hv hlkR hlkA hown hr1 hfresh1 1 (by simp; omega) d with
    ⟨kt, nb', hc, hgr, hfew⟩ | ⟨m2, hcR, hr2, ⟨nb2, hbN2, hnb2, hnb230⟩, hpw2, hblk2, hsame⟩
  · -- refused: the trap
    left
    have hleT : decide (UInt32.ofNat nb1 ≤ UInt32.ofNat rs.length) = true := by
      have hlt := hfew (UInt32.ofNat nb1) hbN1v
      simp only [UInt32.toNat_one] at hlt
      rw [decide_eq_true_eq, UInt32.le_iff_toNat_le]; omega
    rw [hleT] at hcondR
    obtain ⟨kt', hc'⟩ := callAt_tp hlkI hfr (t.insertMaybe_body harg dup xs) (by
      simp only [insertSS]
      refine tp_cons hx1 (tp_when hflag ?_)
      simp only [if_true, insSS, List.cons_append]
      exact tp_cons hx2 (tp_cons hx3 (tp_when hcondR (by simp only [if_true, List.cons_append]; exact tp_call hargsR hc))))
    refine ⟨kt', nb', hc', ?_, fun nb0 h0 => by
      have := hfew nb0 (by rw [hbN1]; exact h0); simpa using this⟩
    rw [hagm1.1, hagm1.2] at hgr; exact hgr
  right
  -- what `q` reads, through the hash write and `Reserve`
  have hbE1 : rdP m1 o t.bE = rdP m o t.bE := by
    rw [← hm1]; exact rdP_wrP_sep' hSoq.symm (fun _ => hd.bE_hv)
  have hq1 : ∀ f, f ≠ t.hv → rdP m1 q f = rdP m q f := fun f hf => by rw [← hm1]; exact rdP_wrP_fld _ _ hf _
  have hq1hv : rdP m1 q t.hv = some (.u32 (t.kr.hash kq)) := by rw [← hm1]; exact rdP_wrP_self (by rw [hhv0]; rfl) _
  have hnotpar : ∀ f, f ∈ t.kr.flds ∨ f = t.nx ∨ f = t.hv ∨ f = t.inl → f ∉ t.parFields := by
    intro f hf h'
    simp only [parFields, List.mem_cons, List.not_mem_nil, or_false] at h'
    have hall := And.intro hd.bE_key (And.intro hd.bE_nx (And.intro hd.bE_hv (And.intro hd.bE_in
      (And.intro hd.bN_key (And.intro hd.bN_nx (And.intro hd.bN_hv (And.intro hd.bN_in
      (And.intro hd.cnt_key (And.intro hd.cnt_nx (And.intro hd.cnt_hv hd.cnt_in))))))))))
    rcases hf with hf | rfl | rfl | rfl <;> rcases h' with h | h | h <;> simp_all
  have hq2 : ∀ f, (f ∈ t.kr.flds ∨ f = t.nx ∨ f = t.hv ∨ f = t.inl) → (rdP m1 q f).isSome → rdP m2 q f = rdP m1 q f :=
    fun f hf hs => t.opW_keep hpw2 hs (fun a ha => ⟨(hSq a ha).symm, fun e => absurd e (hqne a ha)⟩)
      ⟨hSoq, fun _ => hnotpar f hf⟩ (fun b hb => by rw [hbE1] at hb; exact hqbk b hb)
  have hq2key : t.kr.get m2 q = some kq := by
    have hk : ∀ f ∈ t.kr.flds, rdP m2 q f = rdP m q f := fun f hf => by
      have hne : f ≠ t.hv := fun e => hd.key_hv (e ▸ hf)
      rw [hq2 f (Or.inl hf) (by rw [hq1 f hne]; exact t.kr.readable hkq f hf), hq1 f hne]
    rw [t.kr.frame hk]; exact hkq
  have hq2hv : rdP m2 q t.hv = some (.u32 (t.kr.hash kq)) := by
    rw [hq2 _ (Or.inr (Or.inr (Or.inl rfl))) (by rw [hq1hv]; rfl)]; exact hq1hv
  have hq2in : rdP m2 q t.inl = some (.bool false) := by
    rw [hq2 _ (Or.inr (Or.inr (Or.inr rfl))) (by rw [hq1 _ hd.hv_in.symm, hinl]; rfl), hq1 _ hd.hv_in.symm]; exact hinl
  have hq2nx : (rdP m2 q t.nx).isSome := by
    rw [hq2 _ (Or.inr (Or.inl rfl)) (by rw [hq1 _ hd.nx_hv]; exact hnxS), hq1 _ hd.nx_hv]; exact hnxS
  have hSr : ∀ a x, a ∈ rs → x ∈ rs → Sep a x := fun a x ha hx =>
    hsq a x (Or.inr (by simp [ha])) (Or.inr (by simp [hx]))
  have hSo : ∀ x ∈ rs, Sep o x := fun x hx => hsq o x (Or.inl rfl) (Or.inr (by simp [hx]))
  -- the rows' keys did not move
  have hkey2 : ∀ x ∈ rs, t.keyN m2 x = t.keyN m x := fun x hx => by
    obtain ⟨kv, hk⟩ := Option.isSome_iff_exists.mp (t.rep_key hr x hx)
    unfold keyN
    refine t.kr.frame (fun f hf => ?_)
    have h01 : rdP m1 x f = rdP m x f := by
      rw [← hm1]; exact rdP_wrP_sep' (hSq x hx) (fun e => absurd e.symm (hqne x hx))
    rw [t.opW_keep hpw2 (by rw [h01]; exact t.kr.readable hk f hf)
      (fun a ha => ⟨hSr a x ha hx, fun _ h' => by
        simp only [wFields, List.mem_cons, List.not_mem_nil, or_false] at h'
        rcases h' with rfl | rfl | rfl
        · exact hd.key_nx hf
        · exact hd.key_hv hf
        · exact hd.key_in hf⟩)
      ⟨hSo x hx, fun _ => hnotpar _ (Or.inl hf)⟩ (fun b hb => t.rep_rows_blk hr1 hb x hx), h01]
  -- the buckets after `Reserve`
  have hcnt2 : rdP m2 o t.cnt = some (.u32 (UInt32.ofNat rs.length)) := by
    obtain ⟨_, _, _, h, -⟩ := hr2; exact h
  obtain ⟨nb, chs, hbN', -, hcase, hperm, hnd, hfl, hkeys, hsep', hlen'⟩ := hr2
  have hnb30 : nb ≤ 2 ^ 30 := by
    rcases hcase with ⟨rfl, -⟩ | ⟨⟨j, -, hj, rfl⟩, -⟩
    · omega
    · exact Nat.pow_le_pow_right (by decide) hj
  have hnbeq : nb = nb2 := by
    rw [hbN2] at hbN'
    have := congrArg (fun v => match v with | some (.u32 a) => a.toNat | _ => 0) hbN'
    simp only [UInt32.toNat_ofNat'] at this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact this.symm
  subst hnbeq
  rcases hcase with ⟨rfl, -⟩ | ⟨⟨j, hj2, hj30, rfl⟩, b2, hbE2, hbk2, hob2, hrb2⟩
  · simp at hnb2
  -- the footprint so far
  have hpw01 : PWrites (t.opW m o (fun x => x = q ∨ x ∈ rs)) m m1 := by
    rw [← hm1]
    exact (PWrites.refl _ m).wrP (Or.inr (Or.inl ⟨q, t.hv, Or.inl rfl, by simp [wFields], rfl⟩)) _
  have hpw02 : PWrites (t.opW m o (fun x => x = q ∨ x ∈ rs)) m m2 := hpw01.trans (hpw2.mono (fun w hw => by
    rcases hw with h | ⟨a, f, ha, hf, e⟩ | ⟨b, hb, e⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨a, f, Or.inr ha, hf, e⟩)
    · exact Or.inr (Or.inr ⟨b, by rw [← hbE1]; exact hb, e⟩)))
  obtain ⟨hblk, hchl, hchs⟩ := hbk2
  let kk := (t.kr.hash kq).toNat % 2 ^ j
  have hkk : kk < chs.length := by rw [hchl]; exact Nat.mod_lt _ (Nat.two_pow_pos j)
  let idx : UInt32 := t.kr.hash kq &&& (UInt32.ofNat (2 ^ j) - 1)
  have hidxN : idx.toNat = kk := band_mask _ hj30
  have hpar2 : loc2.get? "parent" = some (.ptr o) := h2par
  have hblk' : m2.hp.get? b2 = some (.arr (chs.map (fun ch => encPtr ch.head?))) := by rw [← readMem_root]; exact hblk
  have hslot : (chs.map (fun ch => encPtr ch.head?))[idx.toNat]? = some (encPtr chs[kk].head?) := by
    rw [hidxN, List.getElem?_map, List.getElem?_eq_getElem hkk]; rfl
  have hchlen : chs[kk].length ≤ rs.length := Th.chain_length hperm hkk
  have hqb2 : q.root ≠ .blk b2 := by
    obtain ⟨vs, hvs, hpv⟩ := (show ∃ vs, readMem m2 ⟨.blk b2, []⟩ = some (.arr vs) ∧ ∀ v ∈ vs, IsPtrV v from
      ⟨_, hblk, fun v hv => by obtain ⟨ch, -, rfl⟩ := List.mem_map.mp hv; exact isPtrV_encPtr _⟩)
    exact fld_not_ptrarr hvs hpv (show (readMem m2 (fldPath q t.hv)).isSome by
      rw [show readMem m2 (fldPath q t.hv) = rdP m2 q t.hv from rfl, hq2hv]; rfl)
  -- no row of the set has `q`'s key unless one on its chain does
  have hiffc : (∀ r ∈ chs[kk], t.keyN m2 r ≠ some kq) ↔ (∀ r ∈ rs, t.keyN m r ≠ t.keyN m q) := by
    constructor
    · intro h r hr e
      rw [hkeyq, ← hkey2 r hr] at e
      exact h r (t.key_chain hperm (fun i hi => (hchs i hi).2) hr e hkk) e
    · intro h r hr e
      have hrr := Th.chain_mem hperm hkk hr
      rw [hkey2 r hrr] at e
      exact h r hrr (e.trans hkeyq.symm)
  -- the block, after `Reserve`, is the old one or a fresh one
  have hblkM : ∀ b', rdP m2 o t.bE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b' :=
    fun b' hb' => by
      rcases hblk2 b' hb' with ⟨b'', hb'', e⟩ | h
      · exact Or.inl ⟨b'', by rw [← hbE1]; exact hb'', e⟩
      · have : m1.next = m.next := by rw [← hm1]; exact wrP_next _ _ _ _
        exact Or.inr (by omega)
  obtain ⟨m', v, hc, w, rfl, hP⟩ := callAt_some (P := fun m' v => ∃ w, v = .bool w ∧
      (w = true ↔ ∀ r ∈ rs, t.keyN m r ≠ t.keyN m q) ∧ (w = true → t.Rep m' o (q :: rs)) ∧ (w = false → t.Rep m' o rs) ∧
      PWrites (t.opW m o (fun x => x = q ∨ x ∈ rs)) m m' ∧
      (∀ b', rdP m' o t.bE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
      rdP m' o t.bN = rdP m2 o t.bN) hlkI hfr (t.insertMaybe_body harg dup xs) (by
    simp only [insertSS]
    refine ex_cons hx1 (ex_when hflag ?_)
    simp only [if_true, insSS, List.cons_append]
    refine ex_cons hx2 (ex_cons hx3 (ex_when_res hcondR hargsR hcR (fun hf =>
      hsame (UInt32.ofNat nb1) hbN1v (by
        rw [decide_eq_false_iff_not, UInt32.le_iff_toNat_le] at hf
        simp only [UInt32.toNat_one]; omega)) ?_))
    refine s_var (w := .u32 idx) (by rw [h2idx]; rfl)
      (ev_bin_ok (by decide) (by decide) (ev_pq h2row hq2hv)
        (ev_bin_ok (by decide) (by decide) (ev_pq hpar2 hbN2) rfl rfl) rfl) ?_
    generalize hl4 : loc2.set "_idx" (.u32 idx) = loc4
    have h4 : ∀ y, y ≠ "_idx" → loc4.get? y = loc2.get? y := fun y hy => by rw [← hl4, Env.get?_set_ne _ hy]
    have h4idx : loc4.get? "_idx" = some (.u32 idx) := by rw [← hl4, Env.get?_set_self, h2idx]; rfl
    refine s_var (w := .ptr ⟨.blk b2, []⟩)
      (by rw [h4 _ (by decide), h2 _ (by decide), h1 _ (by decide)]; exact hsome "_b" (by simp))
      (ev_pq (by rw [h4 _ (by decide)]; exact hpar2) hbE2) ?_
    generalize hl5 : loc4.set "_b" (.ptr ⟨.blk b2, []⟩) = loc5
    have h5 : ∀ y, y ≠ "_b" → loc5.get? y = loc4.get? y := fun y hy => by rw [← hl5, Env.get?_set_ne _ hy]
    have h5b : loc5.get? "_b" = some (.ptr ⟨.blk b2, []⟩) := by
      rw [← hl5, Env.get?_set_self, h4 _ (by decide), h2 _ (by decide), h1 _ (by decide)]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_b" (by simp)); rw [hw]; rfl
    have h5idx : loc5.get? "_idx" = some (.u32 idx) := by rw [h5 _ (by decide)]; exact h4idx
    refine s_var (w := encPtr chs[kk].head?)
      (by rw [h5 _ (by decide), h4 _ (by decide), h2 _ (by decide), h1 _ (by decide)]; exact hsome "_e" (by simp))
      (ev_idx h5b h5idx hblk' hslot) ?_
    generalize hl6 : loc5.set "_e" (encPtr chs[kk].head?) = loc6
    have h6 : ∀ y, y ≠ "_e" → loc6.get? y = loc5.get? y := fun y hy => by rw [← hl6, Env.get?_set_ne _ hy]
    have h6e : loc6.get? "_e" = some (encPtr chs[kk].head?) := by
      rw [← hl6, Env.get?_set_self, h5 _ (by decide), h4 _ (by decide), h2 _ (by decide), h1 _ (by decide)]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_e" (by simp)); rw [hw]; rfl
    refine s_var (w := .u32 (UInt32.ofNat rs.length + 1))
      (by rw [h6 _ (by decide), h5 _ (by decide), h4 _ (by decide), h2 _ (by decide), h1 _ (by decide)]
          exact hsome "_bd" (by simp))
      (ev_bin_ok (by decide) (by decide)
        (ev_pq (by rw [h6 _ (by decide), h5 _ (by decide), h4 _ (by decide)]; exact hpar2) hcnt2) rfl rfl) ?_
    generalize hl7 : loc6.set "_bd" (.u32 (UInt32.ofNat rs.length + 1)) = loc7
    have h7 : ∀ y, y ≠ "_bd" → loc7.get? y = loc6.get? y := fun y hy => by rw [← hl7, Env.get?_set_ne _ hy]
    have h7bd : loc7.get? "_bd" = some (.u32 (UInt32.ofNat rs.length + 1)) := by
      rw [← hl7, Env.get?_set_self, h6 _ (by decide), h5 _ (by decide), h4 _ (by decide), h2 _ (by decide),
        h1 _ (by decide)]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_bd" (by simp)); rw [hw]; rfl
    have h7get : ∀ y, y ≠ "_bd" → y ≠ "_e" → y ≠ "_b" → y ≠ "_idx" → loc7.get? y = loc1.get? y :=
      fun y a b' c' e => by rw [h7 y a, h6 y b', h5 y c', h4 y e, h2 y e]
    have h7xs : ∀ y ∈ xs.map (·.name), (loc7.get? y).isSome := fun y hy => by
      rw [← hl7, ← hl6, ← hl5, ← hl4, ← hl2, ← hl1]; simp only [Env.isSome_get?_set]
      exact hsomeA y (List.mem_append_right _ hy)
    refine hcode.dup (d + 1) (hchs kk hkk).1 (fun r hr => by
        obtain ⟨kv, h1', -⟩ := (hchs kk hkk).2 r hr; rw [h1']; rfl)
      hq2key hchlen (by omega) (by rw [h7 _ (by decide)]; exact h6e)
      (by rw [h7get _ (by decide) (by decide) (by decide) (by decide)]; exact h1ret)
      (by rw [h7get _ (by decide) (by decide) (by decide) (by decide)]; exact h1row) h7bd
      (by rw [h7get _ (by decide) (by decide) (by decide) (by decide), h1 _ (by decide)]; exact hsome "_it" (by simp))
      h7xs (fun loc' w hiff hret' hfr' => ?_)
    have hl'row : loc'.get? "row" = some (.ptr q) := by
      rw [hfr' _ (by decide) (by decide) (by decide) (hxs _ (Or.inl rfl)),
        h7get _ (by decide) (by decide) (by decide) (by decide)]; exact h1row
    have hl'par : loc'.get? "parent" = some (.ptr o) := by
      rw [hfr' _ (by decide) (by decide) (by decide) (hxs _ (Or.inr (Or.inl rfl))), h7 _ (by decide),
        h6 _ (by decide), h5 _ (by decide), h4 _ (by decide)]; exact hpar2
    have hl'b : loc'.get? "_b" = some (.ptr ⟨.blk b2, []⟩) := by
      rw [hfr' _ (by decide) (by decide) (by decide) (hxs _ (Or.inr (Or.inr (Or.inl rfl)))), h7 _ (by decide),
        h6 _ (by decide)]; exact h5b
    have hl'idx : loc'.get? "_idx" = some (.u32 idx) := by
      rw [hfr' _ (by decide) (by decide) (by decide) (hxs _ (Or.inr (Or.inr (Or.inr rfl)))), h7 _ (by decide),
        h6 _ (by decide)]; exact h5idx
    have hiffw : w = true ↔ ∀ r ∈ rs, t.keyN m r ≠ t.keyN m q := hiff.trans hiffc
    refine ex_when (ev_var hret') ?_
    cases w with
    | false =>
      simp only [Bool.false_eq_true, if_false, List.nil_append]
      refine ex_ret (x_ret_some (ev_var hret')) ⟨_, rfl, false, rfl, hiffw, (fun h => nomatch h), ?_, ?_, ?_⟩
      · intro _
        exact ⟨_, chs, hbN2, hcnt2, Or.inr ⟨⟨j, hj2, hj30, rfl⟩, b2, hbE2,
          ⟨hblk, hchl, hchs⟩, hob2, hrb2⟩, hperm, hnd, hfl, hkeys, hsep', hlen'⟩
      · exact hpw02
      · exact ⟨hblkM, rfl⟩
    | true =>
      simp only [if_true, List.cons_append, List.nil_append]
      obtain ⟨wnx, hwnx⟩ := Option.isSome_iff_exists.mp hq2nx
      refine ex_cons (x_set_pq hl'row hwnx (ev_idx hl'b hl'idx hblk' hslot)) ?_
      have hblkP : (wrP m2 q t.nx (encPtr chs[kk].head?)).hp.get? b2 =
          some (.arr (chs.map (fun ch => encPtr ch.head?))) := by
        rw [← readMem_root, readMem_wrP_of (overlaps_root_ne (by simpa [fldPath] using hqb2))]; exact hblk
      refine ex_cons (x_set_idx hl'b hl'idx hblkP (by rw [hidxN]; simpa using hkk) (ev_var hl'row)) ?_
      have hget : (chs[kk]?.getD []) = chs[kk] := by rw [List.getElem?_eq_getElem hkk]; rfl
      have hpush : wrA (wrP m2 q t.nx (encPtr chs[kk].head?)) b2 (chs.map (fun ch => encPtr ch.head?)) idx.toNat
          (.ptr q) = pushM m2 t.nx b2 chs kk q := by
        rw [hidxN]; unfold pushM; rw [hget]
      rw [hpush]
      have hqinP : rdP (pushM m2 t.nx b2 chs kk q) q t.inl = some (.bool false) := by
        unfold pushM
        rw [show rdP (wrA _ b2 _ kk (.ptr q)) q t.inl = readMem (wrA (wrP m2 q t.nx (encPtr (chs[kk]?.getD []).head?))
          b2 (chs.map (fun ch => encPtr ch.head?)) kk (.ptr q)) (fldPath q t.inl) from rfl,
          readMem_wrA_ne (by simpa [fldPath] using hqb2)]
        rw [show readMem (wrP m2 q t.nx _) (fldPath q t.inl) = rdP (wrP m2 q t.nx (encPtr (chs[kk]?.getD []).head?)) q t.inl
          from rfl, rdP_wrP_fld _ _ hd.nx_in.symm]
        exact hq2in
      refine ex_cons (x_set_pq hl'row hqinP rfl) ?_
      have hcntP : rdP (wrP (pushM m2 t.nx b2 chs kk q) q t.inl (.bool true)) o t.cnt =
          some (.u32 (UInt32.ofNat rs.length)) := by
        rw [rdP_wrP_sep' hSoq.symm (fun _ => hd.cnt_in)]
        unfold pushM
        rw [show rdP (wrA _ b2 _ kk (.ptr q)) o t.cnt = readMem (wrA (wrP m2 q t.nx (encPtr (chs[kk]?.getD []).head?))
          b2 (chs.map (fun ch => encPtr ch.head?)) kk (.ptr q)) (fldPath o t.cnt) from rfl,
          readMem_wrA_ne (by simpa [fldPath] using hob2)]
        rw [show readMem (wrP m2 q t.nx _) (fldPath o t.cnt) = rdP (wrP m2 q t.nx (encPtr (chs[kk]?.getD []).head?)) o t.cnt
          from rfl, rdP_wrP_sep' hSoq.symm (fun _ => hd.cnt_nx)]
        exact hcnt2
      refine ex_cons (x_set_pq hl'par hcntP (ev_bin_ok (by decide) (by decide) (ev_pq hl'par hcntP) rfl rfl)) ?_
      have hnodup : ∀ r ∈ rs, t.keyN m2 r ≠ some kq := fun r hr e => by
        rw [hkey2 r hr] at e
        exact hiffw.mp rfl r hr (e.trans hkeyq.symm)
      refine ex_ret (x_ret_some (ev_var hret')) ⟨_, rfl, true, rfl, hiffw, fun _ => ?_, (fun h => nomatch h), ?_, ?_⟩
      · exact t.insert_final hd hj30 hj2 hbN2 hcnt2 hbE2 ⟨hblk, hchl, hchs⟩ hob2 hrb2 hperm hnd hfl hkeys hq hsq hqb2
          hq2key hq2hv hq2in hq2nx (fun _ => hnodup) hcap
      · have hpwP : PWrites (t.opW m o (fun x => x = q ∨ x ∈ rs)) m (pushM m2 t.nx b2 chs kk q) := by
          unfold pushM
          have h1' := hpw02.wrP (Or.inr (Or.inl ⟨q, t.nx, Or.inl rfl, by simp [wFields], rfl⟩))
            (encPtr (chs[kk]?.getD []).head?)
          rcases hblk2 b2 hbE2 with hb | hb
          · obtain ⟨b', hb', e⟩ := hb
            cases e
            exact ThashC.PWrites.wrA h1' (Or.inr (Or.inr ⟨_, by rw [← hbE1]; exact hb', rfl⟩)) _ _ _
          · have : m1.next = m.next := by rw [← hm1]; exact wrP_next _ _ _ _
            exact PWrites.wrA_fresh' h1' hfresh (by omega) _ _ _
        exact (hpwP.wrP (Or.inr (Or.inl ⟨q, t.inl, Or.inl rfl, by simp [wFields], rfl⟩)) _).wrP
          (Or.inl ⟨t.cnt, by simp [parFields], rfl⟩) _
      · refine ⟨fun b' hb' => ?_, ?_⟩
        · refine hblkM b' ?_
          simp only [Store.toMem, Mem.toStore] at hb'
          rw [rdP_wrP_fld _ _ hd.cnt_bE.symm, rdP_wrP_sep' hSoq.symm (fun _ => hd.bE_in)] at hb'
          unfold pushM at hb'
          rw [show rdP (wrA _ b2 _ kk (.ptr q)) o t.bE = readMem (wrA (wrP m2 q t.nx (encPtr (chs[kk]?.getD []).head?))
            b2 (chs.map (fun ch => encPtr ch.head?)) kk (.ptr q)) (fldPath o t.bE) from rfl,
            readMem_wrA_ne (by simpa [fldPath] using hob2)] at hb'
          rw [show readMem (wrP m2 q t.nx _) (fldPath o t.bE) = rdP (wrP m2 q t.nx (encPtr (chs[kk]?.getD []).head?)) o t.bE
            from rfl, rdP_wrP_sep' hSoq.symm (fun _ => hd.bE_nx)] at hb'
          exact hb'
        · simp only [Store.toMem, Mem.toStore]
          rw [rdP_wrP_fld _ _ hd.cnt_bN.symm, rdP_wrP_sep' hSoq.symm (fun _ => hd.bN_in)]
          unfold pushM
          rw [show rdP (wrA _ b2 _ kk (.ptr q)) o t.bN = readMem (wrA (wrP m2 q t.nx (encPtr (chs[kk]?.getD []).head?))
            b2 (chs.map (fun ch => encPtr ch.head?)) kk (.ptr q)) (fldPath o t.bN) from rfl,
            readMem_wrA_ne (by simpa [fldPath] using hob2)]
          rw [show readMem (wrP m2 q t.nx _) (fldPath o t.bN) = rdP (wrP m2 q t.nx (encPtr (chs[kk]?.getD []).head?)) o t.bN
            from rfl, rdP_wrP_sep' hSoq.symm (fun _ => hd.bN_nx)])
  obtain ⟨hP1, hP2, hP3, hP4, hP5, hP6⟩ := hP
  refine ⟨m', w, hc, hP1, hP2, hP3, hP4, hP5, fun nb0 h0 hle => ?_⟩
  rw [hP6, hsame nb0 (by rw [hbN1]; exact h0) (by simpa using hle), hbN1]

/-- **`InsertMaybe(o, q)`, `unique:N`** (card `thash-nonunique`), `q` not in
the set and ready: it traps when the growth it needs is refused; otherwise it
returns `true` and the memory holds `q :: rs` — keys may repeat; only the
owner's fields, the rows' and `q`'s links, flags and stored hashes, and the
old block are written. -/
theorem insertMaybeNu_spec (hv : t.Valid) {p : Program}
    {harg : Expr} (hnu : t.uniq = false)
    (hlkI : lookupFun p (t.c.fn "InsertMaybe") = .ok (Thash.insertMaybeNuG t.c harg))
    (hcode : t.HashCode p harg)
    (hlkR : lookupFun p (t.c.fn "Reserve") = .ok (Thash.reserveDef t.c))
    (hlkA : lookupFun p (t.c.fn "AbsReserve") = .ok (Thash.absReserveDef t.c))
    {m : Mem} {o : Path} {rs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (hfresh : m.Fresh)
    {q : Path} (hq : q ∉ rs) (hrdy : t.Ready m q) (hsq : SepOn o (q :: rs)) (hcap : rs.length + 3 < 2 ^ 29) (d : Nat) :
    (∃ kt nb', callAt p (d + 2) m (t.c.fn "InsertMaybe") (argsV t.c o ++ [.ptr q]) = .error (.trap kt) ∧
      m.al.grant m.ah ⟨.ptr (.strct t.c.elem), some nb'⟩ = false ∧
      ∀ nb0 : UInt32, rdP m o t.bN = some (.u32 nb0) → nb0.toNat < rs.length + 1) ∨
    ∃ m', callAt p (d + 2) m (t.c.fn "InsertMaybe") (argsV t.c o ++ [.ptr q]) = .ok (m', some (.bool true)) ∧
      t.Rep m' o (q :: rs) ∧ PWrites (t.opW m o (fun x => x = q ∨ x ∈ rs)) m m' ∧
      (∀ b', rdP m' o t.bE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
      ∀ nb0 : UInt32, rdP m o t.bN = some (.u32 nb0) → rs.length + 1 ≤ nb0.toNat → rdP m' o t.bN = rdP m o t.bN := by
  have hd := hv.distinct
  have hg := t.rep_glob hr hown
  obtain ⟨hinl, hnxS, hhvS, hdq⟩ := hrdy
  obtain ⟨kq, hkq⟩ := Option.isSome_iff_exists.mp hdq
  have hkeyq : t.keyN m q = some kq := hkq
  have hSq : ∀ x, x ∈ rs → Sep q x := fun x hx => hsq q x (Or.inr (by simp)) (Or.inr (by simp [hx]))
  have hSoq : Sep o q := hsq o q (Or.inl rfl) (Or.inr (by simp))
  have hqne : ∀ x ∈ rs, x ≠ q := fun x hx e => hq (e ▸ hx)
  -- the frame
  have hfr := frame_fnPV (c := t.c) (m := m) hown hg (op := "InsertMaybe") (ps := [("row", t.c.eT)])
    (r := some (.scalar .bool)) (ls := t.insLsNu) (body := t.insertNuSS harg)
    (by unfold insertNuSS insNuSS FieldCtx.args; cases t.c.glob <;>
      simp [blk, when, Stmt.when, Stmt.block, call, callTo, rv, fx, rf, set, lv, sub, add, stmtMentions, exprMentions, lvalMentions, FieldCtx.rpf, FieldCtx.pf])
    (by
      intro ld hld
      simp only [insLsNu, List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := [.ptr q]) rfl
  generalize hloc : frameOfV t.c o [("row", t.c.eT)] [.ptr q] t.insLsNu = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by rw [← hloc]; simp only [insLsNu]; th_get hown
  have hrow : loc0.get? "row" = some (.ptr q) := by rw [← hloc]; simp only [insLsNu]; th_get hown
  have hsome : ∀ y ∈ ["_ret", "_idx", "_b"], (loc0.get? y).isSome := by
    intro y hy
    rw [← hloc]; apply frameOfV_isSome
    simpa [insLsNu, u32L, ptrL, boolL, Thash.bucketsL, LocalDef.zeroed] using hy
  -- `_ret = true`; the flag is clear
  have hx1 := x_set_var (p := p) (c := cl p (d + 2)) (m := m) (loc := loc0)
    (Option.isSome_iff_exists.mp (hsome "_ret" (by simp))).choose_spec (rfl : evalExpr _ (bl true) = .ok (.bool true))
  generalize hl1 : loc0.set "_ret" (.bool true) = loc1 at hx1
  have h1 : ∀ y, y ≠ "_ret" → loc1.get? y = loc0.get? y := fun y hy => by rw [← hl1, Env.get?_set_ne _ hy]
  have h1ret : loc1.get? "_ret" = some (.bool true) := by
    rw [← hl1, Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_ret" (by simp)); rw [hw]; rfl
  have h1row : loc1.get? "row" = some (.ptr q) := by rw [h1 _ (by decide)]; exact hrow
  have hflag : evalExpr (m.toStore loc1) (lnot (rf "row" (Thash.inF t.c))) = .ok (.bool true) :=
    ev_lnot (ev_pq h1row hinl)
  -- the hash, stored
  obtain ⟨hkv, hhev, hhcall⟩ := hcode.hash (m := m) (d + 1) h1row hkq
  have hx2 := x_call_some (p := p) (d := d + 1) (m := m) (loc := loc1) (x := "_idx")
    (Option.isSome_iff_exists.mp (show (loc1.get? "_idx").isSome by rw [h1 _ (by decide)]; exact hsome "_idx" (by simp))).choose_spec
    (args1 hhev) hhcall
  generalize hl2 : loc1.set "_idx" (.u32 (t.kr.hash kq)) = loc2 at hx2
  have h2 : ∀ y, y ≠ "_idx" → loc2.get? y = loc1.get? y := fun y hy => by rw [← hl2, Env.get?_set_ne _ hy]
  have h2idx : loc2.get? "_idx" = some (.u32 (t.kr.hash kq)) := by
    rw [← hl2, Env.get?_set_self, h1 _ (by decide)]
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_idx" (by simp)); rw [hw]; rfl
  have h2row : loc2.get? "row" = some (.ptr q) := by rw [h2 _ (by decide)]; exact h1row
  have h2par : loc2.get? "parent" = some (.ptr o) := by rw [h2 _ (by decide), h1 _ (by decide)]; exact hpar
  obtain ⟨hv0, hhv0⟩ := Option.isSome_iff_exists.mp hhvS
  have hx3 := x_set_pq (p := p) (c := cl p (d + 2)) h2row hhv0 (ev_var h2idx)
  generalize hm1 : wrP m q t.hv (.u32 (t.kr.hash kq)) = m1 at hx3
  -- the representation is kept by the hash write
  have hqbk : ∀ b, rdP m o t.bE = some (.ptr ⟨.blk b, []⟩) → q.root ≠ .blk b := fun b hb => by
    obtain ⟨vs, hvs, hpv⟩ := t.rep_blk hr hb
    exact fld_not_ptrarr hvs hpv (show (readMem m (fldPath q t.hv)).isSome by
      rw [show readMem m (fldPath q t.hv) = rdP m q t.hv from rfl, hhv0]; rfl)
  have hr1 : t.Rep m1 o rs := t.rep_frame hr (fun r hfp => by
    rw [← hm1]
    refine readMem_wrP_of ?_
    rcases hfp with ⟨f, hf, rfl⟩ | ⟨x, f, hx, hf, rfl⟩ | ⟨b, hb, rfl⟩
    · refine fld_nov hSoq.symm (fun _ e => ?_)
      subst e; simp [parFields] at hf
      rcases hf with h | h | h
      · exact hd.bE_hv h.symm
      · exact hd.bN_hv h.symm
      · exact hd.cnt_hv h.symm
    · exact fld_nov (hSq x hx) (fun e => absurd e.symm (hqne x hx))
    · rw [overlaps_symm]; exact root_nov (hqbk b hb))
  have hfresh1 : m1.Fresh := by rw [← hm1]; exact wrP_fresh hfresh _ _ _
  have hagm1 := wrP_al_ah m q t.hv (.u32 (t.kr.hash kq))
  rw [hm1] at hagm1
  -- `Reserve(1)`
  have hargsR := t.args_eval_e (m := m1) hown h2par (e := u32l 1) (v := .u32 (Nat.toUInt32 1)) rfl
  have hbN1 : rdP m1 o t.bN = rdP m o t.bN := by
    rw [← hm1]; exact rdP_wrP_sep' hSoq.symm (fun _ => hd.bN_hv)
  obtain ⟨nb1, _, hbN1v, hcnt1, hcase1, -⟩ := id hr1
  have hnb130 : nb1 ≤ 2 ^ 30 := by
    rcases hcase1 with ⟨rfl, -⟩ | ⟨⟨j, -, hj, rfl⟩, -⟩
    · omega
    · exact Nat.pow_le_pow_right (by decide) hj
  have hnb1N : (UInt32.ofNat nb1).toNat = nb1 := by rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hlen1N : (UInt32.ofNat rs.length).toNat = rs.length := by rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hcondR : evalExpr (m1.toStore loc2) (le (t.c.rpf "buckets_n") (t.c.rpf "n")) =
      .ok (.bool (decide (UInt32.ofNat nb1 ≤ UInt32.ofNat rs.length))) :=
    ev_bin_ok (by decide) (by decide) (ev_pq h2par hbN1v) (ev_pq h2par hcnt1) rfl
  rcases t.reserve_spec hv hlkR hlkA hown hr1 hfresh1 1 (by simp; omega) d with
    ⟨kt, nb', hc, hgr, hfew⟩ | ⟨m2, hcR, hr2, ⟨nb2, hbN2, hnb2, hnb230⟩, hpw2, hblk2, hsame⟩
  · -- refused: the trap
    left
    have hleT : decide (UInt32.ofNat nb1 ≤ UInt32.ofNat rs.length) = true := by
      have hlt := hfew (UInt32.ofNat nb1) hbN1v
      simp only [UInt32.toNat_one] at hlt
      rw [decide_eq_true_eq, UInt32.le_iff_toNat_le]; omega
    rw [hleT] at hcondR
    obtain ⟨kt', hc'⟩ := callAt_tp hlkI hfr (t.insertMaybeNu_body harg) (by
      simp only [insertNuSS]
      refine tp_cons hx1 (tp_when hflag ?_)
      simp only [if_true, insNuSS, List.cons_append]
      exact tp_cons hx2 (tp_cons hx3 (tp_when hcondR (by simp only [if_true, List.cons_append]; exact tp_call hargsR hc))))
    refine ⟨kt', nb', hc', ?_, fun nb0 h0 => by
      have := hfew nb0 (by rw [hbN1]; exact h0); simpa using this⟩
    rw [hagm1.1, hagm1.2] at hgr; exact hgr
  right
  -- what `q` reads, through the hash write and `Reserve`
  have hbE1 : rdP m1 o t.bE = rdP m o t.bE := by
    rw [← hm1]; exact rdP_wrP_sep' hSoq.symm (fun _ => hd.bE_hv)
  have hq1 : ∀ f, f ≠ t.hv → rdP m1 q f = rdP m q f := fun f hf => by rw [← hm1]; exact rdP_wrP_fld _ _ hf _
  have hq1hv : rdP m1 q t.hv = some (.u32 (t.kr.hash kq)) := by rw [← hm1]; exact rdP_wrP_self (by rw [hhv0]; rfl) _
  have hnotpar : ∀ f, f ∈ t.kr.flds ∨ f = t.nx ∨ f = t.hv ∨ f = t.inl → f ∉ t.parFields := by
    intro f hf h'
    simp only [parFields, List.mem_cons, List.not_mem_nil, or_false] at h'
    have hall := And.intro hd.bE_key (And.intro hd.bE_nx (And.intro hd.bE_hv (And.intro hd.bE_in
      (And.intro hd.bN_key (And.intro hd.bN_nx (And.intro hd.bN_hv (And.intro hd.bN_in
      (And.intro hd.cnt_key (And.intro hd.cnt_nx (And.intro hd.cnt_hv hd.cnt_in))))))))))
    rcases hf with hf | rfl | rfl | rfl <;> rcases h' with h | h | h <;> simp_all
  have hq2 : ∀ f, (f ∈ t.kr.flds ∨ f = t.nx ∨ f = t.hv ∨ f = t.inl) → (rdP m1 q f).isSome → rdP m2 q f = rdP m1 q f :=
    fun f hf hs => t.opW_keep hpw2 hs (fun a ha => ⟨(hSq a ha).symm, fun e => absurd e (hqne a ha)⟩)
      ⟨hSoq, fun _ => hnotpar f hf⟩ (fun b hb => by rw [hbE1] at hb; exact hqbk b hb)
  have hq2key : t.kr.get m2 q = some kq := by
    have hk : ∀ f ∈ t.kr.flds, rdP m2 q f = rdP m q f := fun f hf => by
      have hne : f ≠ t.hv := fun e => hd.key_hv (e ▸ hf)
      rw [hq2 f (Or.inl hf) (by rw [hq1 f hne]; exact t.kr.readable hkq f hf), hq1 f hne]
    rw [t.kr.frame hk]; exact hkq
  have hq2hv : rdP m2 q t.hv = some (.u32 (t.kr.hash kq)) := by
    rw [hq2 _ (Or.inr (Or.inr (Or.inl rfl))) (by rw [hq1hv]; rfl)]; exact hq1hv
  have hq2in : rdP m2 q t.inl = some (.bool false) := by
    rw [hq2 _ (Or.inr (Or.inr (Or.inr rfl))) (by rw [hq1 _ hd.hv_in.symm, hinl]; rfl), hq1 _ hd.hv_in.symm]; exact hinl
  have hq2nx : (rdP m2 q t.nx).isSome := by
    rw [hq2 _ (Or.inr (Or.inl rfl)) (by rw [hq1 _ hd.nx_hv]; exact hnxS), hq1 _ hd.nx_hv]; exact hnxS
  have hSr : ∀ a x, a ∈ rs → x ∈ rs → Sep a x := fun a x ha hx =>
    hsq a x (Or.inr (by simp [ha])) (Or.inr (by simp [hx]))
  have hSo : ∀ x ∈ rs, Sep o x := fun x hx => hsq o x (Or.inl rfl) (Or.inr (by simp [hx]))
  -- the rows' keys did not move
  have hkey2 : ∀ x ∈ rs, t.keyN m2 x = t.keyN m x := fun x hx => by
    obtain ⟨kv, hk⟩ := Option.isSome_iff_exists.mp (t.rep_key hr x hx)
    unfold keyN
    refine t.kr.frame (fun f hf => ?_)
    have h01 : rdP m1 x f = rdP m x f := by
      rw [← hm1]; exact rdP_wrP_sep' (hSq x hx) (fun e => absurd e.symm (hqne x hx))
    rw [t.opW_keep hpw2 (by rw [h01]; exact t.kr.readable hk f hf)
      (fun a ha => ⟨hSr a x ha hx, fun _ h' => by
        simp only [wFields, List.mem_cons, List.not_mem_nil, or_false] at h'
        rcases h' with rfl | rfl | rfl
        · exact hd.key_nx hf
        · exact hd.key_hv hf
        · exact hd.key_in hf⟩)
      ⟨hSo x hx, fun _ => hnotpar _ (Or.inl hf)⟩ (fun b hb => t.rep_rows_blk hr1 hb x hx), h01]
  -- the buckets after `Reserve`
  have hcnt2 : rdP m2 o t.cnt = some (.u32 (UInt32.ofNat rs.length)) := by
    obtain ⟨_, _, _, h, -⟩ := hr2; exact h
  obtain ⟨nb, chs, hbN', -, hcase, hperm, hnd, hfl, hkeys, hsep', hlen'⟩ := hr2
  have hnb30 : nb ≤ 2 ^ 30 := by
    rcases hcase with ⟨rfl, -⟩ | ⟨⟨j, -, hj, rfl⟩, -⟩
    · omega
    · exact Nat.pow_le_pow_right (by decide) hj
  have hnbeq : nb = nb2 := by
    rw [hbN2] at hbN'
    have := congrArg (fun v => match v with | some (.u32 a) => a.toNat | _ => 0) hbN'
    simp only [UInt32.toNat_ofNat'] at this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact this.symm
  subst hnbeq
  rcases hcase with ⟨rfl, -⟩ | ⟨⟨j, hj2, hj30, rfl⟩, b2, hbE2, hbk2, hob2, hrb2⟩
  · simp at hnb2
  -- the footprint so far
  have hpw01 : PWrites (t.opW m o (fun x => x = q ∨ x ∈ rs)) m m1 := by
    rw [← hm1]
    exact (PWrites.refl _ m).wrP (Or.inr (Or.inl ⟨q, t.hv, Or.inl rfl, by simp [wFields], rfl⟩)) _
  have hpw02 : PWrites (t.opW m o (fun x => x = q ∨ x ∈ rs)) m m2 := hpw01.trans (hpw2.mono (fun w hw => by
    rcases hw with h | ⟨a, f, ha, hf, e⟩ | ⟨b, hb, e⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨a, f, Or.inr ha, hf, e⟩)
    · exact Or.inr (Or.inr ⟨b, by rw [← hbE1]; exact hb, e⟩)))
  obtain ⟨hblk, hchl, hchs⟩ := hbk2
  let kk := (t.kr.hash kq).toNat % 2 ^ j
  have hkk : kk < chs.length := by rw [hchl]; exact Nat.mod_lt _ (Nat.two_pow_pos j)
  let idx : UInt32 := t.kr.hash kq &&& (UInt32.ofNat (2 ^ j) - 1)
  have hidxN : idx.toNat = kk := band_mask _ hj30
  have hpar2 : loc2.get? "parent" = some (.ptr o) := h2par
  have hblk' : m2.hp.get? b2 = some (.arr (chs.map (fun ch => encPtr ch.head?))) := by rw [← readMem_root]; exact hblk
  have hslot : (chs.map (fun ch => encPtr ch.head?))[idx.toNat]? = some (encPtr chs[kk].head?) := by
    rw [hidxN, List.getElem?_map, List.getElem?_eq_getElem hkk]; rfl
  have hchlen : chs[kk].length ≤ rs.length := Th.chain_length hperm hkk
  have hqb2 : q.root ≠ .blk b2 := by
    obtain ⟨vs, hvs, hpv⟩ := (show ∃ vs, readMem m2 ⟨.blk b2, []⟩ = some (.arr vs) ∧ ∀ v ∈ vs, IsPtrV v from
      ⟨_, hblk, fun v hv => by obtain ⟨ch, -, rfl⟩ := List.mem_map.mp hv; exact isPtrV_encPtr _⟩)
    exact fld_not_ptrarr hvs hpv (show (readMem m2 (fldPath q t.hv)).isSome by
      rw [show readMem m2 (fldPath q t.hv) = rdP m2 q t.hv from rfl, hq2hv]; rfl)
  -- no row of the set has `q`'s key unless one on its chain does
  have hiffc : (∀ r ∈ chs[kk], t.keyN m2 r ≠ some kq) ↔ (∀ r ∈ rs, t.keyN m r ≠ t.keyN m q) := by
    constructor
    · intro h r hr e
      rw [hkeyq, ← hkey2 r hr] at e
      exact h r (t.key_chain hperm (fun i hi => (hchs i hi).2) hr e hkk) e
    · intro h r hr e
      have hrr := Th.chain_mem hperm hkk hr
      rw [hkey2 r hrr] at e
      exact h r hrr (e.trans hkeyq.symm)
  -- the block, after `Reserve`, is the old one or a fresh one
  have hblkM : ∀ b', rdP m2 o t.bE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b' :=
    fun b' hb' => by
      rcases hblk2 b' hb' with ⟨b'', hb'', e⟩ | h
      · exact Or.inl ⟨b'', by rw [← hbE1]; exact hb'', e⟩
      · have : m1.next = m.next := by rw [← hm1]; exact wrP_next _ _ _ _
        exact Or.inr (by omega)
  obtain ⟨m', v, hc, rfl, hP⟩ := callAt_some (P := fun m' v => v = .bool true ∧ t.Rep m' o (q :: rs) ∧
      PWrites (t.opW m o (fun x => x = q ∨ x ∈ rs)) m m' ∧
      (∀ b', rdP m' o t.bE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
      rdP m' o t.bN = rdP m2 o t.bN) hlkI hfr (t.insertMaybeNu_body harg) (by
    simp only [insertNuSS]
    refine ex_cons hx1 (ex_when hflag ?_)
    simp only [if_true, insNuSS, List.cons_append]
    refine ex_cons hx2 (ex_cons hx3 (ex_when_res hcondR hargsR hcR (fun hf =>
      hsame (UInt32.ofNat nb1) hbN1v (by
        rw [decide_eq_false_iff_not, UInt32.le_iff_toNat_le] at hf
        simp only [UInt32.toNat_one]; omega)) ?_))
    refine s_var (w := .u32 idx) (by rw [h2idx]; rfl)
      (ev_bin_ok (by decide) (by decide) (ev_pq h2row hq2hv)
        (ev_bin_ok (by decide) (by decide) (ev_pq hpar2 hbN2) rfl rfl) rfl) ?_
    generalize hl4 : loc2.set "_idx" (.u32 idx) = loc4
    have h4 : ∀ y, y ≠ "_idx" → loc4.get? y = loc2.get? y := fun y hy => by rw [← hl4, Env.get?_set_ne _ hy]
    have h4idx : loc4.get? "_idx" = some (.u32 idx) := by rw [← hl4, Env.get?_set_self, h2idx]; rfl
    refine s_var (w := .ptr ⟨.blk b2, []⟩)
      (by rw [h4 _ (by decide), h2 _ (by decide), h1 _ (by decide)]; exact hsome "_b" (by simp))
      (ev_pq (by rw [h4 _ (by decide)]; exact hpar2) hbE2) ?_
    generalize hl5 : loc4.set "_b" (.ptr ⟨.blk b2, []⟩) = loc5
    have h5 : ∀ y, y ≠ "_b" → loc5.get? y = loc4.get? y := fun y hy => by rw [← hl5, Env.get?_set_ne _ hy]
    have h5b : loc5.get? "_b" = some (.ptr ⟨.blk b2, []⟩) := by
      rw [← hl5, Env.get?_set_self, h4 _ (by decide), h2 _ (by decide), h1 _ (by decide)]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_b" (by simp)); rw [hw]; rfl
    have h5idx : loc5.get? "_idx" = some (.u32 idx) := by rw [h5 _ (by decide)]; exact h4idx
    have hl'row : loc5.get? "row" = some (.ptr q) := by
      rw [h5 _ (by decide), h4 _ (by decide)]; exact h2row
    have hl'par : loc5.get? "parent" = some (.ptr o) := by
      rw [h5 _ (by decide), h4 _ (by decide)]; exact hpar2
    have hret5 : loc5.get? "_ret" = some (.bool true) := by
      rw [h5 _ (by decide), h4 _ (by decide), h2 _ (by decide)]; exact h1ret
    obtain ⟨wnx, hwnx⟩ := Option.isSome_iff_exists.mp hq2nx
    refine ex_cons (x_set_pq hl'row hwnx (ev_idx h5b h5idx hblk' hslot)) ?_
    have hblkP : (wrP m2 q t.nx (encPtr chs[kk].head?)).hp.get? b2 =
        some (.arr (chs.map (fun ch => encPtr ch.head?))) := by
      rw [← readMem_root, readMem_wrP_of (overlaps_root_ne (by simpa [fldPath] using hqb2))]; exact hblk
    refine ex_cons (x_set_idx h5b h5idx hblkP (by rw [hidxN]; simpa using hkk) (ev_var hl'row)) ?_
    have hget : (chs[kk]?.getD []) = chs[kk] := by rw [List.getElem?_eq_getElem hkk]; rfl
    have hpush : wrA (wrP m2 q t.nx (encPtr chs[kk].head?)) b2 (chs.map (fun ch => encPtr ch.head?)) idx.toNat
        (.ptr q) = pushM m2 t.nx b2 chs kk q := by
      rw [hidxN]; unfold pushM; rw [hget]
    rw [hpush]
    have hqinP : rdP (pushM m2 t.nx b2 chs kk q) q t.inl = some (.bool false) := by
      unfold pushM
      rw [show rdP (wrA _ b2 _ kk (.ptr q)) q t.inl = readMem (wrA (wrP m2 q t.nx (encPtr (chs[kk]?.getD []).head?))
        b2 (chs.map (fun ch => encPtr ch.head?)) kk (.ptr q)) (fldPath q t.inl) from rfl,
        readMem_wrA_ne (by simpa [fldPath] using hqb2)]
      rw [show readMem (wrP m2 q t.nx _) (fldPath q t.inl) = rdP (wrP m2 q t.nx (encPtr (chs[kk]?.getD []).head?)) q t.inl
        from rfl, rdP_wrP_fld _ _ hd.nx_in.symm]
      exact hq2in
    refine ex_cons (x_set_pq hl'row hqinP rfl) ?_
    have hcntP : rdP (wrP (pushM m2 t.nx b2 chs kk q) q t.inl (.bool true)) o t.cnt =
        some (.u32 (UInt32.ofNat rs.length)) := by
      rw [rdP_wrP_sep' hSoq.symm (fun _ => hd.cnt_in)]
      unfold pushM
      rw [show rdP (wrA _ b2 _ kk (.ptr q)) o t.cnt = readMem (wrA (wrP m2 q t.nx (encPtr (chs[kk]?.getD []).head?))
        b2 (chs.map (fun ch => encPtr ch.head?)) kk (.ptr q)) (fldPath o t.cnt) from rfl,
        readMem_wrA_ne (by simpa [fldPath] using hob2)]
      rw [show readMem (wrP m2 q t.nx _) (fldPath o t.cnt) = rdP (wrP m2 q t.nx (encPtr (chs[kk]?.getD []).head?)) o t.cnt
        from rfl, rdP_wrP_sep' hSoq.symm (fun _ => hd.cnt_nx)]
      exact hcnt2
    refine ex_cons (x_set_pq hl'par hcntP (ev_bin_ok (by decide) (by decide) (ev_pq hl'par hcntP) rfl rfl)) ?_
    refine ex_ret (x_ret_some (ev_var hret5)) ⟨_, rfl, rfl, ?_, ?_, ?_⟩
    · exact t.insert_final hd hj30 hj2 hbN2 hcnt2 hbE2 ⟨hblk, hchl, hchs⟩ hob2 hrb2 hperm hnd hfl hkeys hq hsq hqb2
        hq2key hq2hv hq2in hq2nx (fun h => by rw [hnu] at h; cases h) hcap
    · have hpwP : PWrites (t.opW m o (fun x => x = q ∨ x ∈ rs)) m (pushM m2 t.nx b2 chs kk q) := by
        unfold pushM
        have h1' := hpw02.wrP (Or.inr (Or.inl ⟨q, t.nx, Or.inl rfl, by simp [wFields], rfl⟩))
          (encPtr (chs[kk]?.getD []).head?)
        rcases hblk2 b2 hbE2 with hb | hb
        · obtain ⟨b', hb', e⟩ := hb
          cases e
          exact ThashC.PWrites.wrA h1' (Or.inr (Or.inr ⟨_, by rw [← hbE1]; exact hb', rfl⟩)) _ _ _
        · have : m1.next = m.next := by rw [← hm1]; exact wrP_next _ _ _ _
          exact PWrites.wrA_fresh' h1' hfresh (by omega) _ _ _
      exact (hpwP.wrP (Or.inr (Or.inl ⟨q, t.inl, Or.inl rfl, by simp [wFields], rfl⟩)) _).wrP
        (Or.inl ⟨t.cnt, by simp [parFields], rfl⟩) _
    · refine ⟨fun b' hb' => ?_, ?_⟩
      · refine hblkM b' ?_
        simp only [Store.toMem, Mem.toStore] at hb'
        rw [rdP_wrP_fld _ _ hd.cnt_bE.symm, rdP_wrP_sep' hSoq.symm (fun _ => hd.bE_in)] at hb'
        unfold pushM at hb'
        rw [show rdP (wrA _ b2 _ kk (.ptr q)) o t.bE = readMem (wrA (wrP m2 q t.nx (encPtr (chs[kk]?.getD []).head?))
          b2 (chs.map (fun ch => encPtr ch.head?)) kk (.ptr q)) (fldPath o t.bE) from rfl,
          readMem_wrA_ne (by simpa [fldPath] using hob2)] at hb'
        rw [show readMem (wrP m2 q t.nx _) (fldPath o t.bE) = rdP (wrP m2 q t.nx (encPtr (chs[kk]?.getD []).head?)) o t.bE
          from rfl, rdP_wrP_sep' hSoq.symm (fun _ => hd.bE_nx)] at hb'
        exact hb'
      · simp only [Store.toMem, Mem.toStore]
        rw [rdP_wrP_fld _ _ hd.cnt_bN.symm, rdP_wrP_sep' hSoq.symm (fun _ => hd.bN_in)]
        unfold pushM
        rw [show rdP (wrA _ b2 _ kk (.ptr q)) o t.bN = readMem (wrA (wrP m2 q t.nx (encPtr (chs[kk]?.getD []).head?))
          b2 (chs.map (fun ch => encPtr ch.head?)) kk (.ptr q)) (fldPath o t.bN) from rfl,
          readMem_wrA_ne (by simpa [fldPath] using hob2)]
        rw [show readMem (wrP m2 q t.nx _) (fldPath o t.bN) = rdP (wrP m2 q t.nx (encPtr (chs[kk]?.getD []).head?)) o t.bN
          from rfl, rdP_wrP_sep' hSoq.symm (fun _ => hd.bN_nx)])
  obtain ⟨hP1, hP2, hP3, hP4⟩ := hP
  refine ⟨m', hc, hP1, hP2, hP3, fun nb0 h0 hle => ?_⟩
  rw [hP4, hsame nb0 (by rw [hbN1]; exact h0) (by simpa using hle), hbN1]

/-- **A reserved `InsertMaybe` cannot trap**: under `insertMaybe_spec`'s
hypotheses, when the buckets already number at least `rs.length + 1` (as
after `Reserve(k)` with `k ≥ 1` on the same set), the call returns, as
`insertMaybe_spec` says, and the bucket count is unchanged — no allocation
happens. -/
theorem insertMaybe_reserved (hv : t.Valid) {p : Program}
    {harg : Expr} {dup : Stmt} {xs : List LocalDef}
    (hlkI : lookupFun p (t.c.fn "InsertMaybe") = .ok (Thash.insertMaybeG t.c harg dup xs))
    (hcode : t.InsertCode p harg dup xs)
    (hlkR : lookupFun p (t.c.fn "Reserve") = .ok (Thash.reserveDef t.c))
    (hlkA : lookupFun p (t.c.fn "AbsReserve") = .ok (Thash.absReserveDef t.c))
    {m : Mem} {o : Path} {rs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (hfresh : m.Fresh)
    {q : Path} (hq : q ∉ rs) (hrdy : t.Ready m q) (hsq : SepOn o (q :: rs)) (hcap : rs.length + 3 < 2 ^ 29)
    {nb : UInt32} (hbN : rdP m o t.bN = some (.u32 nb)) (hroom : rs.length + 1 ≤ nb.toNat) (d : Nat) :
    ∃ m' w, callAt p (d + 2) m (t.c.fn "InsertMaybe") (argsV t.c o ++ [.ptr q]) = .ok (m', some (.bool w)) ∧
      (w = true ↔ ∀ r ∈ rs, t.keyN m r ≠ t.keyN m q) ∧
      (w = true → t.Rep m' o (q :: rs)) ∧ (w = false → t.Rep m' o rs) ∧
      PWrites (t.opW m o (fun x => x = q ∨ x ∈ rs)) m m' ∧ rdP m' o t.bN = rdP m o t.bN := by
  rcases t.insertMaybe_spec hv hlkI hcode hlkR hlkA hown hr hfresh hq hrdy hsq hcap d with
    ⟨-, -, -, -, hfew⟩ | ⟨m', w, hc, h1, h2, h3, h4, -, h6⟩
  · exact absurd (hfew nb hbN) (by omega)
  · exact ⟨m', w, hc, h1, h2, h3, h4, h6 nb hbN hroom⟩

/-- **A reserved `InsertMaybe`, `unique:N`, cannot trap**: as
`insertMaybe_reserved`, for `insertMaybeNu_spec`. -/
theorem insertMaybeNu_reserved (hv : t.Valid) {p : Program}
    {harg : Expr} (hnu : t.uniq = false)
    (hlkI : lookupFun p (t.c.fn "InsertMaybe") = .ok (Thash.insertMaybeNuG t.c harg))
    (hcode : t.HashCode p harg)
    (hlkR : lookupFun p (t.c.fn "Reserve") = .ok (Thash.reserveDef t.c))
    (hlkA : lookupFun p (t.c.fn "AbsReserve") = .ok (Thash.absReserveDef t.c))
    {m : Mem} {o : Path} {rs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (hfresh : m.Fresh)
    {q : Path} (hq : q ∉ rs) (hrdy : t.Ready m q) (hsq : SepOn o (q :: rs)) (hcap : rs.length + 3 < 2 ^ 29)
    {nb : UInt32} (hbN : rdP m o t.bN = some (.u32 nb)) (hroom : rs.length + 1 ≤ nb.toNat) (d : Nat) :
    ∃ m', callAt p (d + 2) m (t.c.fn "InsertMaybe") (argsV t.c o ++ [.ptr q]) = .ok (m', some (.bool true)) ∧
      t.Rep m' o (q :: rs) ∧ PWrites (t.opW m o (fun x => x = q ∨ x ∈ rs)) m m' ∧ rdP m' o t.bN = rdP m o t.bN := by
  rcases t.insertMaybeNu_spec hv hnu hlkI hcode hlkR hlkA hown hr hfresh hq hrdy hsq hcap d with
    ⟨-, -, -, -, hfew⟩ | ⟨m', hc, h1, h2, -, h4⟩
  · exact absurd (hfew nb hbN) (by omega)
  · exact ⟨m', hc, h1, h2, h4 nb hbN hroom⟩




/-- **`N(o)`**: the number of rows. -/
theorem n_spec {p : Program} (hlk : lookupFun p (t.c.fn "N") = .ok (Thash.nDef t.c))
    {m : Mem} {o : Path} {rs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (d : Nat) :
    callAt p d m (t.c.fn "N") (argsV t.c o) = .ok (m, some (.u32 (UInt32.ofNat rs.length))) := by
  have hcnt : rdP m o t.cnt = some (.u32 (UInt32.ofNat rs.length)) := by obtain ⟨_, _, _, h, -⟩ := hr; exact h
  obtain ⟨loc, hfr, hpar⟩ := reader_frame (c := t.c) hown (t.rep_glob hr hown) (op := "N") (r := some (.scalar .u32))
    (body := [ret (t.c.rpf "n")]) rfl
  exact callAt_ret_read hlk hfr rfl (ev_pq hpar hcnt) d

/-- **`InHashQ(q)`**, `q` in the set: `true`. -/
theorem inHashQ_spec {p : Program} (hlk : lookupFun p (t.c.fn "InHashQ") = .ok (Thash.inHashQDef t.c))
    {m : Mem} {o : Path} {rs : List Path} (hr : t.Rep m o rs) {q : Path} (hq : q ∈ rs) (d : Nat) :
    callAt p d m (t.c.fn "InHashQ") [.ptr q] = .ok (m, some (.bool true)) := by
  obtain ⟨_, _, _, _, _, _, _, hfl, -⟩ := hr
  exact callAt_ret_read hlk row_frame rfl (ev_pq rfl (hfl q hq)) d

end G

/-! ## The scalar key

The key's parts of `InsertMaybe` for a scalar key (`insertCode`), and `Th`'s
statements, as before. -/

namespace Th

variable (t : Th)

/-- The search for another row with the key. -/
def dupLoop : Stmt :=
  loopW "_it" (.var "_bd") (land (notNull "_e" t.c.elem) (rv "_ret"))
    [ifte (eq (rf "_e" t.key) (rf "row" t.key)) [set (lv "_ret") (bl false)] [set (lv "_e") (rf "_e" (Thash.nextF t.c))]]

/-- **The duplicate search.** Walking chain `ch`, it ends with `_ret` true
exactly when no row on the chain has the key `kq`. -/
theorem dup_loop {p : Program} {c : Cl} {Q : CSubset.Store → Outcome → Prop} {as : List Stmt} {M : Mem}
    {ch : List Path} (hchain : Chain M t.nx ch.head? ch)
    (hkeys : ∀ r ∈ ch, ∃ kv, rdP M r t.key = some kv ∧ (decKey t.kt (some kv)).isSome)
    {q : Path} {kvq : Value} {kq : Nat} (hkq : decKey t.kt (some kvq) = some kq) (hqkey : rdP M q t.key = some kvq)
    {len : Nat} (hlen : ch.length ≤ len) (hlen32 : len + 1 < 2 ^ 32) {loc : Env}
    (he : loc.get? "_e" = some (encPtr ch.head?)) (hret : loc.get? "_ret" = some (.bool true))
    (hrow : loc.get? "row" = some (.ptr q)) (hbd : loc.get? "_bd" = some (.u32 (UInt32.ofNat len + 1)))
    (hit : (loc.get? "_it").isSome)
    (k : ∀ loc' (w : Bool), (w = true ↔ ∀ r ∈ ch, t.keyN M r ≠ some kq) → loc'.get? "_ret" = some (.bool w) →
      (∀ y, y ≠ "_e" → y ≠ "_ret" → y ≠ "_it" → loc'.get? y = loc.get? y) → Ex p c as (M.toStore loc') Q) :
    Ex p c (t.dupLoop :: as) (M.toStore loc) Q := by
  have hlen1 : (UInt32.ofNat len + 1).toNat = len + 1 := by
    rw [UInt32.toNat_add, UInt32.toNat_ofNat']; simp; omega
  let L : Nat → CSubset.Store → Prop := fun i σ => ∃ loc', σ = M.toStore loc' ∧
    (∀ y, y ≠ "_e" → y ≠ "_ret" → y ≠ "_it" → loc'.get? y = loc.get? y) ∧ (loc'.get? "_it").isSome ∧
    ((∃ pre suf, ch = pre ++ suf ∧ pre.length = i ∧ (∀ r ∈ pre, t.keyN M r ≠ some kq) ∧ Chain M t.nx suf.head? suf ∧
        loc'.get? "_e" = some (encPtr suf.head?) ∧ loc'.get? "_ret" = some (.bool true)) ∨
      ((∃ r ∈ ch, t.keyN M r = some kq) ∧ loc'.get? "_ret" = some (.bool false) ∧
        ∃ pv, loc'.get? "_e" = some (encPtr pv)))
  let E : CSubset.Store → Prop := fun σ => ∃ loc' w, σ = M.toStore loc' ∧ (w = true ↔ ∀ r ∈ ch, t.keyN M r ≠ some kq) ∧
    loc'.get? "_ret" = some (.bool w) ∧ (∀ y, y ≠ "_e" → y ≠ "_ret" → y ≠ "_it" → loc'.get? y = loc.get? y)
  refine ex_forW_inv (n := len + 1) (by rw [evalIndex_var hbd, hlen1]) L E ?_ ?_
    ⟨loc, rfl, fun _ _ _ _ => rfl, hit, Or.inl ⟨[], ch, rfl, rfl, fun _ h => by simp at h, hchain, he, hret⟩⟩
    (fun σ' ⟨loc', w, h1, h2, h3, h4⟩ => h1 ▸ k loc' w h2 h3 h4)
  · rintro i σ hi ⟨loc', rfl, hfr, hit', hst⟩
    rw [toStore_setLocal]
    have hfr' : ∀ y, y ≠ "_e" → y ≠ "_ret" → y ≠ "_it" →
        (loc'.set "_it" (.u32 (UInt32.ofNat i))).get? y = loc.get? y := fun y a b c' => by
      rw [Env.get?_set_ne _ c']; exact hfr y a b c'
    have hrow' := hfr' "row" (by decide) (by decide) (by decide)
    rw [hrow] at hrow'
    rcases hst with ⟨pre, suf, hch, hpl, hpre, hsuf, he', hret'⟩ | ⟨hfound, hret', pv, he'⟩
    · have he'' : (loc'.set "_it" (.u32 (UInt32.ofNat i))).get? "_e" = some (encPtr suf.head?) := by
        rw [Env.get?_set_ne _ (by decide)]; exact he'
      have hret'' : (loc'.set "_it" (.u32 (UInt32.ofNat i))).get? "_ret" = some (.bool true) := by
        rw [Env.get?_set_ne _ (by decide)]; exact hret'
      cases suf with
      | nil =>
        refine Or.inl ⟨ev_land_false (RbtreeC.ev_ne_null_ptr he'' _), _, true, rfl,
          ⟨fun _ r hr => hpre r (by rw [hch, List.append_nil] at hr; exact hr), fun _ => rfl⟩, hret'', hfr'⟩
      | cons r rest =>
        obtain ⟨-, nr, hnx, hrest⟩ := hsuf
        have hrc : r ∈ ch := by rw [hch]; simp
        obtain ⟨kvr, hkr, hdr⟩ := hkeys r hrc
        obtain ⟨kr, hkr'⟩ := Option.isSome_iff_exists.mp hdr
        have hkeyr : t.keyN M r = some kr := by unfold keyN; rw [hkr]; exact hkr'
        refine Or.inr ⟨ev_land_true (RbtreeC.ev_ne_null_ptr he'' _) (ev_var hret''), ?_⟩
        have hcmp : evalExpr (M.toStore (loc'.set "_it" (.u32 (UInt32.ofNat i)))) (eq (rf "_e" t.key) (rf "row" t.key)) =
            .ok (.bool (decide (kr = kq))) :=
          ev_bin_ok (by decide) (by decide) (ev_pq he'' hkr) (ev_pq hrow' hqkey) (key_eq hkr' hkq)
        refine ex_ifB hcmp (fun hb => ?_) (fun hb => ?_)
        · simp at hb; subst hb
          refine s_var (by rw [hret'']; rfl) rfl (ex_nil ⟨rfl, _, rfl, ?_, ?_, Or.inr ⟨⟨r, hrc, hkeyr⟩, ?_, some r, ?_⟩⟩)
          · intro y a b c'; rw [Env.get?_set_ne _ b]; exact hfr' y a b c'
          · rw [Env.isSome_get?_set, Env.isSome_get?_set]; exact hit'
          · rw [Env.get?_set_self, hret'']; rfl
          · rw [Env.get?_set_ne _ (by decide), he'']; rfl
        · simp at hb
          refine s_var (by rw [he'']; rfl) (ev_pq he'' hnx) (ex_nil ⟨rfl, _, rfl, ?_, ?_, Or.inl ⟨pre ++ [r], rest, ?_, ?_, ?_,
            hrest.head ▸ hrest, ?_, ?_⟩⟩)
          · intro y a b c'; rw [Env.get?_set_ne _ a]; exact hfr' y a b c'
          · rw [Env.isSome_get?_set, Env.isSome_get?_set]; exact hit'
          · rw [hch]; simp
          · simp [hpl]
          · intro r' hr'
            rcases List.mem_append.mp hr' with h | h
            · exact hpre r' h
            · simp at h; subst h; rw [hkeyr]; simpa using hb
          · rw [Env.get?_set_self, he'']; simp [hrest.head]
          · rw [Env.get?_set_ne _ (by decide)]; exact hret''
    · have he'' : (loc'.set "_it" (.u32 (UInt32.ofNat i))).get? "_e" = some (encPtr pv) := by
        rw [Env.get?_set_ne _ (by decide)]; exact he'
      have hret'' : (loc'.set "_it" (.u32 (UInt32.ofNat i))).get? "_ret" = some (.bool false) := by
        rw [Env.get?_set_ne _ (by decide)]; exact hret'
      have hg : evalExpr (M.toStore (loc'.set "_it" (.u32 (UInt32.ofNat i)))) (land (notNull "_e" t.c.elem) (rv "_ret")) =
          .ok (.bool false) := by
        cases pv with
        | none => exact ev_land_false (RbtreeC.ev_ne_null_ptr he'' _)
        | some _ => exact ev_land_true (RbtreeC.ev_ne_null_ptr he'' _) (ev_var hret'')
      refine Or.inl ⟨hg, _, false, rfl, ⟨(fun h => nomatch h), fun h => ?_⟩, hret'', hfr'⟩
      obtain ⟨r, hr, hkr⟩ := hfound
      exact absurd hkr (h r hr)
  · rintro σ ⟨loc', rfl, hfr, -, hst⟩
    rcases hst with ⟨pre, suf, hch, hpl, -⟩ | ⟨hfound, hret', -⟩
    · exfalso
      have : pre.length ≤ ch.length := by rw [hch]; simp
      omega
    · refine ⟨_, false, rfl, ⟨(fun h => nomatch h), fun h => ?_⟩, by rw [Env.get?_set_ne _ (by decide)]; exact hret',
        fun y a b c' => by rw [Env.get?_set_ne _ c']; exact hfr y a b c'⟩
      obtain ⟨r, hr, hkr⟩ := hfound
      exact absurd hkr (h r hr)

/-- A row ready to go in: flag clear, link and stored hash readable, key decodable. -/
def Ready (m : Mem) (q : Path) : Prop :=
  rdP m q t.inl = some (.bool false) ∧ (rdP m q t.nx).isSome ∧ (rdP m q t.hv).isSome ∧
    ∃ kv, rdP m q t.key = some kv ∧ (decKey t.kt (some kv)).isSome

theorem ready_toG {m : Mem} {q : Path} (h : t.Ready m q) : t.toG.Ready m q := by
  obtain ⟨h1, h2, h3, kv, hk, hd⟩ := h
  refine ⟨h1, h2, h3, ?_⟩
  show (decKey t.kt (rdP m q t.key)).isSome = true
  rw [hk]; exact hd

/-- The scalar key's `InsertMaybe` parts. -/
theorem insertCode {p : Program} (hlkH : lookupFun p (t.c.fn "Hash") = .ok (Thash.hashDef t.c t.kt)) :
    t.toG.InsertCode p (rf "row" t.key) t.dupLoop [] where
  consts _ h := by cases h
  fresh _ h := by cases h
  hash := @fun m loc q k d hrow hk => by
    change decKey t.kt (rdP m q t.key) = some k at hk
    cases e : rdP m q t.key with
    | none => rw [e] at hk; cases t.kt <;> simp [decKey] at hk
    | some kv =>
      rw [e] at hk
      refine ⟨kv, ev_pq hrow e, ?_⟩
      have h := hash_call hlkH (v := kv) (by rw [hk]; rfl) m d
      rw [hashV_eq hk] at h; exact h
  dup := @fun d Q as M ch hchain hks q kq hqk len hlen hlen32 loc he hret hrow hbd hit _ k => by
    change decKey t.kt (rdP M q t.key) = some kq at hqk
    cases e : rdP M q t.key with
    | none => rw [e] at hqk; cases t.kt <;> simp [decKey] at hqk
    | some kvq =>
      rw [e] at hqk
      refine t.dup_loop hchain (fun r hr => ?_) hqk e hlen hlen32 he hret hrow hbd hit
        (fun loc' w hw hret' hfr => k loc' w hw hret' (fun y a b c _ => hfr y a b c))
      obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.mp (hks r hr)
      change decKey t.kt (rdP M r t.key) = some k' at hk'
      cases e' : rdP M r t.key with
      | none => rw [e'] at hk'; cases t.kt <;> simp [decKey] at hk'
      | some kv => rw [e'] at hk'; exact ⟨kv, rfl, by rw [hk']; rfl⟩

/-- **`Reserve(o, k)`**: `AbsReserve(o, n + k)`. -/
theorem reserve_spec (hv : t.Valid) {p : Program}
    (hlk : lookupFun p (t.c.fn "Reserve") = .ok (Thash.reserveDef t.c))
    (hlkA : lookupFun p (t.c.fn "AbsReserve") = .ok (Thash.absReserveDef t.c))
    {m : Mem} {o : Path} {rs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (hfresh : m.Fresh) (k : UInt32)
    (hk : rs.length + k.toNat ≤ 2 ^ 30) (d : Nat) :
    (∃ kt nb', callAt p (d + 1) m (t.c.fn "Reserve") (argsV t.c o ++ [.u32 k]) = .error (.trap kt) ∧
      m.al.grant m.ah ⟨.ptr (.strct t.c.elem), some nb'⟩ = false ∧
      ∀ nb0 : UInt32, rdP m o t.bN = some (.u32 nb0) → nb0.toNat < rs.length + k.toNat) ∨
    ∃ m', callAt p (d + 1) m (t.c.fn "Reserve") (argsV t.c o ++ [.u32 k]) = .ok (m', none) ∧ t.Rep m' o rs ∧
      (∃ nb, rdP m' o t.bN = some (.u32 (UInt32.ofNat nb)) ∧ rs.length + k.toNat ≤ nb ∧ nb ≤ 2 ^ 30) ∧
      PWrites (t.opW m o (· ∈ rs)) m m' ∧
      (∀ b', rdP m' o t.bE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
      ∀ nb0 : UInt32, rdP m o t.bN = some (.u32 nb0) → rs.length + k.toNat ≤ nb0.toNat → m' = m := by
  rcases t.toG.reserve_spec hv hlk hlkA hown ((t.rep_iff).mp hr) hfresh k hk d with h | ⟨m', h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr ⟨m', h1, (t.rep_iff).mpr h2, h3⟩

/-- **`InsertMaybe(o, q)`**, `q` not in the set and ready: it traps when the
growth it needs is refused; otherwise it returns `true` exactly when no row
of the set has `q`'s key, and then the memory holds `q :: rs`, else still
`rs`; only the owner's fields, the rows' and `q`'s links, flags and stored
hashes, and the old block are written. -/
theorem insertMaybe_spec (hv : t.Valid) {p : Program}
    (hlkI : lookupFun p (t.c.fn "InsertMaybe") = .ok (Thash.insertMaybeDef t.c t.key))
    (hlkH : lookupFun p (t.c.fn "Hash") = .ok (Thash.hashDef t.c t.kt))
    (hlkR : lookupFun p (t.c.fn "Reserve") = .ok (Thash.reserveDef t.c))
    (hlkA : lookupFun p (t.c.fn "AbsReserve") = .ok (Thash.absReserveDef t.c))
    {m : Mem} {o : Path} {rs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (hfresh : m.Fresh)
    {q : Path} (hq : q ∉ rs) (hrdy : t.Ready m q) (hsq : SepOn o (q :: rs)) (hcap : rs.length + 3 < 2 ^ 29) (d : Nat) :
    (∃ kt nb', callAt p (d + 2) m (t.c.fn "InsertMaybe") (argsV t.c o ++ [.ptr q]) = .error (.trap kt) ∧
      m.al.grant m.ah ⟨.ptr (.strct t.c.elem), some nb'⟩ = false ∧
      ∀ nb0 : UInt32, rdP m o t.bN = some (.u32 nb0) → nb0.toNat < rs.length + 1) ∨
    ∃ m' w, callAt p (d + 2) m (t.c.fn "InsertMaybe") (argsV t.c o ++ [.ptr q]) = .ok (m', some (.bool w)) ∧
      (w = true ↔ ∀ r ∈ rs, t.keyN m r ≠ t.keyN m q) ∧
      (w = true → t.Rep m' o (q :: rs)) ∧ (w = false → t.Rep m' o rs) ∧
      PWrites (t.opW m o (fun x => x = q ∨ x ∈ rs)) m m' ∧
      (∀ b', rdP m' o t.bE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
      ∀ nb0 : UInt32, rdP m o t.bN = some (.u32 nb0) → rs.length + 1 ≤ nb0.toNat → rdP m' o t.bN = rdP m o t.bN := by
  rcases t.toG.insertMaybe_spec hv hlkI (t.insertCode hlkH) hlkR hlkA hown ((t.rep_iff).mp hr) hfresh hq
      (t.ready_toG hrdy) hsq hcap d with h | ⟨m', w, h1, h2, h3, h4, h5⟩
  · exact Or.inl h
  · exact Or.inr ⟨m', w, h1, h2, fun hw => (t.rep_iff).mpr (h3 hw), fun hw => (t.rep_iff).mpr (h4 hw), h5⟩

/-- **A reserved `InsertMaybe` cannot trap**: under `insertMaybe_spec`'s
hypotheses, when the buckets already number at least `rs.length + 1` (as
after `Reserve(k)` with `k ≥ 1` on the same set), the call returns, as
`insertMaybe_spec` says, and the bucket count is unchanged — no allocation
happens. -/
theorem insertMaybe_reserved (hv : t.Valid) {p : Program}
    (hlkI : lookupFun p (t.c.fn "InsertMaybe") = .ok (Thash.insertMaybeDef t.c t.key))
    (hlkH : lookupFun p (t.c.fn "Hash") = .ok (Thash.hashDef t.c t.kt))
    (hlkR : lookupFun p (t.c.fn "Reserve") = .ok (Thash.reserveDef t.c))
    (hlkA : lookupFun p (t.c.fn "AbsReserve") = .ok (Thash.absReserveDef t.c))
    {m : Mem} {o : Path} {rs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (hfresh : m.Fresh)
    {q : Path} (hq : q ∉ rs) (hrdy : t.Ready m q) (hsq : SepOn o (q :: rs)) (hcap : rs.length + 3 < 2 ^ 29)
    {nb : UInt32} (hbN : rdP m o t.bN = some (.u32 nb)) (hroom : rs.length + 1 ≤ nb.toNat) (d : Nat) :
    ∃ m' w, callAt p (d + 2) m (t.c.fn "InsertMaybe") (argsV t.c o ++ [.ptr q]) = .ok (m', some (.bool w)) ∧
      (w = true ↔ ∀ r ∈ rs, t.keyN m r ≠ t.keyN m q) ∧
      (w = true → t.Rep m' o (q :: rs)) ∧ (w = false → t.Rep m' o rs) ∧
      PWrites (t.opW m o (fun x => x = q ∨ x ∈ rs)) m m' ∧ rdP m' o t.bN = rdP m o t.bN := by
  obtain ⟨m', w, h1, h2, h3, h4, h5⟩ := t.toG.insertMaybe_reserved hv hlkI (t.insertCode hlkH) hlkR hlkA hown
    ((t.rep_iff).mp hr) hfresh hq (t.ready_toG hrdy) hsq hcap hbN hroom d
  exact ⟨m', w, h1, h2, fun hw => (t.rep_iff).mpr (h3 hw), fun hw => (t.rep_iff).mpr (h4 hw), h5⟩

/-- **`N(o)`**: the number of rows. -/
theorem n_spec {p : Program} (hlk : lookupFun p (t.c.fn "N") = .ok (Thash.nDef t.c))
    {m : Mem} {o : Path} {rs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (d : Nat) :
    callAt p d m (t.c.fn "N") (argsV t.c o) = .ok (m, some (.u32 (UInt32.ofNat rs.length))) :=
  t.toG.n_spec hlk hown ((t.rep_iff).mp hr) d

/-- **`InHashQ(q)`**, `q` in the set: `true`. -/
theorem inHashQ_spec {p : Program} (hlk : lookupFun p (t.c.fn "InHashQ") = .ok (Thash.inHashQDef t.c))
    {m : Mem} {o : Path} {rs : List Path} (hr : t.Rep m o rs) {q : Path} (hq : q ∈ rs) (d : Nat) :
    callAt p d m (t.c.fn "InHashQ") [.ptr q] = .ok (m, some (.bool true)) :=
  t.toG.inHashQ_spec hlk ((t.rep_iff).mp hr) hq d

/-- Every row's key is readable and decodes. -/
theorem rep_key {m : Mem} {o : Path} {rs : List Path} (hr : t.Rep m o rs) :
    ∀ x ∈ rs, ∃ kv, rdP m x t.key = some kv ∧ (decKey t.kt (some kv)).isSome := by
  intro x hx
  have h := t.toG.rep_key ((t.rep_iff).mp hr) x hx
  change (decKey t.kt (rdP m x t.key)).isSome = true at h
  cases e : rdP m x t.key with
  | none => rw [e] at h; cases t.kt <;> simp [decKey] at h
  | some kv => rw [e] at h; exact ⟨kv, rfl, h⟩

/-- A row's stored hash can be read. -/
theorem rep_hv {m : Mem} {o : Path} {rs : List Path} (hr : t.Rep m o rs) :
    ∀ x ∈ rs, (rdP m x t.hv).isSome := t.toG.rep_hv ((t.rep_iff).mp hr)

/-- The block a representation points at holds pointers. -/
theorem rep_blk {m : Mem} {o : Path} {rs : List Path} (hr : t.Rep m o rs) {b : Nat}
    (hb : rdP m o t.bE = some (.ptr ⟨.blk b, []⟩)) :
    ∃ vs, readMem m ⟨.blk b, []⟩ = some (.arr vs) ∧ ∀ v ∈ vs, IsPtrV v := t.toG.rep_blk ((t.rep_iff).mp hr) hb

/-- The rows are outside the bucket block. -/
theorem rep_rows_blk {m : Mem} {o : Path} {rs : List Path} (hr : t.Rep m o rs) {b : Nat}
    (hb : rdP m o t.bE = some (.ptr ⟨.blk b, []⟩)) : ∀ x ∈ rs, x.root ≠ .blk b :=
  t.toG.rep_rows_blk ((t.rep_iff).mp hr) hb


/-- A scalar `Thash` as one with any key, of uniqueness `u` (card
`thash-nonunique`: `u = false` for `unique:N`). -/
def toGU (u : Bool) : G := ⟨t.c, scalarKey t.key t.kt, u⟩

/-- The scalar key's `Find` parts, either uniqueness. -/
theorem findCodeU (u : Bool) {p : Program} (hlkH : lookupFun p (t.c.fn "Hash") = .ok (Thash.hashDef t.c t.kt)) :
    (t.toGU u).FindCode p [loopW "_it" (.var "_bd") (land (notNull "_e" t.c.elem) (ne (rf "_e" t.key) (rv "key")))
      [ set (lv "_e") (rf "_e" (Thash.nextF t.c)) ]] [] (fun _ kv k => decKey t.kt (some kv) = some k) :=
  have h := t.findCode hlkH
  ⟨h.consts, h.hash, h.scan⟩

/-- The scalar key's hashed argument, either uniqueness. -/
theorem hashCodeU (u : Bool) {p : Program} (hlkH : lookupFun p (t.c.fn "Hash") = .ok (Thash.hashDef t.c t.kt)) :
    (t.toGU u).HashCode p (rf "row" t.key) :=
  ⟨(t.insertCode hlkH).hash⟩

end Th

end Amcc.Gen.ThashC
