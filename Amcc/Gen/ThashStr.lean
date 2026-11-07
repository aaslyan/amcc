import Amcc.Gen.ThashFind
import Amcc.Gen.ThashInsert
import Amcc.Gen.SpanLibMem
import Amcc.Gen.SmallstrStrptr

/-!
# `Thash` with a string key (card `thash-strkey`)

The key is an `rpascal` `Smallstr` field `k` of the element: the bytes
`k[0 .. n_k)` (`strKey`). The hash is FNV-1a over them (`fnv`); `Find` takes
the key as a span and walks the chain with `span_eq`.

`hash_spec` is `Hash` as a call; `find_spec` is `Find`, from `G.find_spec`
with the string key's parts (`findCode`).
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.ThashStr

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen Amcc.Gen.MemStep
open Amcc.Gen.ThashC
open Amcc.Gen.SpanLib (win eqDef)
open Amcc.View (byteAt)
open Amcc.View.SpanLib (win_length win_getElem?)
open Amcc.Gen.Smallstr (cntF)
open Amcc.Gen.RbtreeC (encPtr)

/-! ## The key -/

/-- One FNV-1a step. -/
def fnvStep (h : UInt32) (b : UInt8) : UInt32 := (h ^^^ b.toUInt32) * 16777619

/-- **FNV-1a 32** over the bytes. -/
def fnv (w : List UInt8) : UInt32 := w.foldl fnvStep 2166136261

/-- An array's values as bytes, if they all are. -/
def decBytes : List Value → Option (List UInt8)
  | [] => some []
  | .u8 b :: vs => (decBytes vs).map (b :: ·)
  | _ :: _ => none

theorem decBytes_eq : ∀ {vs : List Value} {bs : List UInt8}, decBytes vs = some bs ↔ vs = bs.map .u8
  | [], bs => by cases bs <;> simp [decBytes]
  | .u8 b :: vs, bs => by
    constructor
    · intro h
      simp only [decBytes, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, rfl⟩ := h
      simp [decBytes_eq.mp hx]
    · intro h
      cases bs with
      | nil => cases h
      | cons b' bs' =>
        simp only [List.map_cons, List.cons.injEq, Value.u8.injEq] at h
        obtain ⟨rfl, h⟩ := h
        simp [decBytes, decBytes_eq.mpr h]
  | .u32 _ :: _, bs | .u64 _ :: _, bs | .bool _ :: _, bs | .null :: _, bs | .ptr _ :: _, bs
  | .strct _ :: _, bs | .arr _ :: _, bs | .span _ _ _ :: _, bs => by
    cases bs <;> simp [decBytes]

/-- **The string in field `fld` of row `r`**: the array's bytes up to the
count byte `n_fld`, when the array holds bytes and the count is within it. -/
def strGet (fld : Ident) (m : Mem) (r : Path) : Option (List UInt8) :=
  match rdP m r fld, rdP m r (cntF fld) with
  | some (.arr vs), some (.u8 k) =>
    match decBytes vs with
    | some bs => if k.toNat ≤ bs.length then some (win bs 0 k.toNat) else none
    | none => none
  | _, _ => none

theorem strGet_eq {fld : Ident} {m : Mem} {r : Path} {s : List UInt8} :
    strGet fld m r = some s ↔ ∃ bs k, rdP m r fld = some (.arr (bs.map .u8)) ∧
      rdP m r (cntF fld) = some (.u8 k) ∧ k.toNat ≤ bs.length ∧ win bs 0 k.toNat = s := by
  unfold strGet
  constructor
  · intro h
    split at h
    · rename_i vs k ha hc
      split at h
      · rename_i bs hbs
        split at h
        · rename_i hk
          cases h
          exact ⟨bs, k, by rw [ha, decBytes_eq.mp hbs], hc, hk, rfl⟩
        · cases h
      · cases h
    · cases h
  · rintro ⟨bs, k, ha, hc, hk, rfl⟩
    have hm : decBytes (bs.map Value.u8) = some bs := decBytes_eq.mpr rfl
    simp [ha, hc, hm, hk]

/-- **A string key**: field `fld` and its count. -/
def strKey (fld : Ident) : KeyR where
  K := List UInt8
  flds := [fld, cntF fld]
  get := strGet fld
  hash := fnv
  frame {m m' r} h := by
    unfold strGet
    rw [h fld (by simp), h (cntF fld) (by simp)]
  readable {m r k} h f hf := by
    obtain ⟨bs, kk, ha, hc, -, -⟩ := strGet_eq.mp h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · rw [ha]; rfl
    · rw [hc]; rfl

/-! ## `Hash` -/

theorem fnv_take_succ {w : List UInt8} {i : Nat} (hi : i < w.length) :
    fnv (w.take (i + 1)) = fnvStep (fnv (w.take i)) w[i] := by
  simp only [fnv]
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append]
  rfl

/-- `Hash`'s frame. -/
def hashFrame (kv hV iV nV : Value) : Env := [("key", kv), ("_h", hV), ("_i", iV), ("_n", nV)]

variable {q : Program}

/-- **`Hash`'s body, on one memory**: FNV-1a over the span's bytes. -/
theorem hash_mbody {cl : Cl} {m : Mem} {P : Path} {bs : List UInt8} {o n : Nat} (hV iV nV : Value)
    (hB : readMem m P = some (.arr (bs.map .u8))) (hin : o + n ≤ bs.length) (hn : n < 4294967296) :
    MR q cl [ set (lv "_h") (u32l 2166136261)
            , set (lv "_n") (.spanLen (rv "key"))
            , .forN "_i" (.var "_n") (blk
              [ set (lv "_h") (.bin .mul (.bin .bxor (rv "_h") (.cast .u32 (.spanAt (rv "key") (rv "_i"))))
                  (u32l 16777619)) ])
            , ret (rv "_h") ] m (hashFrame (.span P o n) hV iV nV)
      (fun _ r => outV r = some (.u32 (fnv (win bs o n)))) := by
  mstep
  mstep
  have hb : evalIndex (m.toStore (((hashFrame (.span P o n) hV iV nV).set "_h" (.u32 (2166136261 : Nat).toUInt32)).set
      "_n" (.u32 (UInt32.ofNat n)))) (.var "_n") = .ok n := by
    show (Except.ok (UInt32.ofNat n).toNat : Except Err Nat) = .ok n
    rw [UInt32.toNat_ofNat_of_lt' hn]
  have hwl := win_length hin
  refine mr_forN (n := n) hb
    (fun i loc => ∃ iV, loc = hashFrame (.span P o n) (.u32 (fnv ((win bs o n).take i))) iV (.u32 (UInt32.ofNat n)))
    ⟨iV, rfl⟩ (fun i loc hi ⟨iV, hloc⟩ => ?_) (fun loc ⟨iV, hloc⟩ => ?_)
  · subst hloc
    have hii : (UInt32.ofNat i).toNat = i :=
      UInt32.toNat_ofNat_of_lt' (show i < 4294967296 by omega)
    have hi' : (UInt32.ofNat i).toNat < n := by omega
    have hlt : o + (UInt32.ofNat i).toNat < bs.length := by omega
    have hw : (win bs o n)[i]'(by omega) = byteAt bs (o + i) := by
      have := win_getElem? hin hi
      rw [List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this
    refine mr_svar rfl (me_bin (by decide) (by decide)
      (me_bin (by decide) (by decide) (ev_var rfl)
        (me_cast (me_spanAt (ev_var rfl) (ev_var rfl) hB hin hi') rfl) rfl) rfl rfl) ?_
    refine mr_nil ⟨rfl, .u32 (UInt32.ofNat i), ?_⟩
    simp only [hashFrame, Env.set, hii, fnv_take_succ (show i < (win bs o n).length by omega), hw]
    rfl
  · subst hloc
    refine mr_ret (ev_var rfl) ?_
    simp only [outV]
    rw [List.take_of_length_le (Nat.le_of_eq hwl)]

/-- **`Hash(key)`, a span of `bs`**: FNV-1a of its bytes; memory unchanged. -/
theorem hash_spec {c : FieldCtx} (hlk : lookupFun q (c.fn "Hash") = .ok (Thash.hashStrDef c))
    {d : Nat} {m : Mem} {P : Path} {bs : List UInt8} {o n : Nat}
    (hB : readMem m P = some (.arr (bs.map .u8))) (hin : o + n ≤ bs.length) (hn : n < 4294967296) :
    callAt q d m (c.fn "Hash") [.span P o n] = .ok (m, some (.u32 (fnv (win bs o n)))) :=
  mr_callR (fr := hashFrame (.span P o n) (.u32 0) (.u32 0) (.u32 0)) hlk rfl rfl
    (hash_mbody _ _ _ hB hin hn)

/-! ## `Find` -/

/-- **A span argument standing for key `s`**: a window of a byte array. -/
def KA (m : Mem) (kv : Value) (s : List UInt8) : Prop :=
  ∃ P bs o n, kv = .span P o n ∧ readMem m P = some (.arr (bs.map .u8)) ∧ o + n ≤ bs.length ∧
    n < 4294967296 ∧ win bs o n = s

/-- `amcc_span_of(x->k, 0, x->n_k)` of a row whose key reads. -/
theorem ev_keySpan {m : Mem} {loc : Env} {x key : Ident} {r : Path} {s : List UInt8}
    (hx : loc.get? x = some (.ptr r)) (hs : strGet key m r = some s) :
    ∃ bs, ∃ kk : UInt8, evalExpr (m.toStore loc) (Thash.keySpan key x) = .ok (.span (fldPath r key) 0 kk.toNat) ∧
      readMem m (fldPath r key) = some (.arr (bs.map .u8)) ∧ kk.toNat ≤ bs.length ∧ win bs 0 kk.toNat = s := by
  obtain ⟨bs, kk, ha, hc, hk, rfl⟩ := strGet_eq.mp hs
  refine ⟨bs, kk, ?_, ha, hk, rfl⟩
  have hP : (m.toStore loc).readPath (fldPath r key) = some (.arr (bs.map .u8)) := readPath_of_readMem ha
  have hxl : (m.toStore loc).getLocal x = some (.ptr r) := hx
  show evalExpr _ (.spanOf (.fld (.deref x) key) (u32l 0) (.cast .u32 (rf x ("n_" ++ key)))) = _
  rw [evalExpr_spanOf_ok (Amcc.Gen.Smallstr.resolve_rowFld hxl hP) rfl
    (Amcc.Gen.Smallstr.ev_cast (ev_pq hx hc))]
  have := spanOfLoc_ok (σ := m.toStore loc) (o := 0) (n := kk.toUInt32) hP
    (by rw [List.length_map]; simp; omega)
  simpa using this

/-- **`Find`'s walk, string key**: `_e` stops at the first row of the chain
whose key is `k`. -/
theorem find_scan {p : Program} (key : Ident) (c : FieldCtx) (hlkE : lookupFun p "span_eq" = .ok eqDef)
    (d : Nat) {Q : CSubset.Store → Outcome → Prop} {as : List Stmt} {m : Mem}
    {ch : List Path} {kv : Value} {k : List UInt8} {len : Nat} {loc : Env}
    (hchc : Chain m (Thash.nextF c) ch.head? ch) (hks : ∀ r ∈ ch, (strGet key m r).isSome)
    (hk : KA m kv k) (hlen : ch.length ≤ len) (hlen32 : len + 1 < 2 ^ 32)
    (he0 : loc.get? "_e" = some (encPtr ch.head?)) (hkey : loc.get? "key" = some kv)
    (hbd : loc.get? "_bd" = some (.u32 (UInt32.ofNat len + 1))) (hit : (loc.get? "_it").isSome)
    (heq : (loc.get? "_eq").isSome)
    (kk : ∀ loc', loc'.get? "_e" = some (encPtr (ch.find? (fun r => decide (strGet key m r = some k)))) →
      Ex p (cl p (d + 1)) as (m.toStore loc') Q) :
    Ex p (cl p (d + 1)) (Thash.scanStr c key ++ as) (m.toStore loc) Q := by
  obtain ⟨P, bs', o, n, rfl, hB', hin', hn', hwk⟩ := hk
  have hlen1 : (UInt32.ofNat len + 1).toNat = len + 1 := by
    rw [UInt32.toNat_add, UInt32.toNat_ofNat']; simp; omega
  simp only [Thash.scanStr, List.cons_append]
  refine s_var (w := .bool false) heq rfl ?_
  let I : Nat → CSubset.Store → Prop := fun i σ => ∃ pre suf loc', ch = pre ++ suf ∧
    (∀ r ∈ pre, strGet key m r ≠ some k) ∧ Chain m (Thash.nextF c) suf.head? suf ∧ σ = m.toStore loc' ∧
    loc'.get? "_e" = some (encPtr suf.head?) ∧ loc'.get? "key" = some (.span P o n) ∧
    (loc'.get? "_it").isSome ∧
    ((loc'.get? "_eq" = some (.bool false) ∧ pre.length = i) ∨
     (loc'.get? "_eq" = some (.bool true) ∧ pre.length + 1 = i ∧
       ∃ r rest, suf = r :: rest ∧ strGet key m r = some k))
  let E : CSubset.Store → Prop := fun σ => ∃ pre suf loc', ch = pre ++ suf ∧
    (∀ r ∈ pre, strGet key m r ≠ some k) ∧
    (suf = [] ∨ ∃ r rest, suf = r :: rest ∧ strGet key m r = some k) ∧ σ = m.toStore loc' ∧
    loc'.get? "_e" = some (encPtr suf.head?)
  have hset : ∀ y, y ≠ "_eq" → (loc.set "_eq" (.bool false)).get? y = loc.get? y :=
    fun y hy => Env.get?_set_ne _ hy _
  refine ex_forW_inv (n := len + 1)
    (by rw [evalIndex_var (by rw [hset _ (by decide)]; exact hbd), hlen1]) I E ?_ ?_
    ⟨[], ch, _, rfl, fun _ h => by simp at h, hchc, rfl, by rw [hset _ (by decide)]; exact he0,
      by rw [hset _ (by decide)]; exact hkey, by rw [hset _ (by decide)]; exact hit,
      Or.inl ⟨by rw [Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp heq; rw [hw]; rfl, rfl⟩⟩ ?_
  · rintro i σ hi ⟨pre, suf, loc', hch, hpre, hsuf, rfl, he, hkey', hit', hst⟩
    rw [toStore_setLocal]
    generalize hl : loc'.set "_it" (.u32 (UInt32.ofNat i)) = l1
    have hl1 : ∀ y, y ≠ "_it" → l1.get? y = loc'.get? y := fun y hy => by rw [← hl, Env.get?_set_ne _ hy]
    have he' := (hl1 "_e" (by decide)).trans he
    have hkey'' := (hl1 "key" (by decide)).trans hkey'
    rcases hst with ⟨hq, hpl⟩ | ⟨hq, hpl, r, rest, rfl, hkr⟩
    · cases suf with
      | nil =>
        exact Or.inl ⟨ev_land_false (RbtreeC.ev_ne_null_ptr he' _), pre, [], l1, hch, hpre, Or.inl rfl, rfl, he'⟩
      | cons r rest =>
        obtain ⟨-, nr, hnx, hrest⟩ := hsuf
        have hrc : r ∈ ch := by rw [hch]; simp
        obtain ⟨sr, hsr⟩ := Option.isSome_iff_exists.mp (hks r hrc)
        have hq' := (hl1 "_eq" (by decide)).trans hq
        refine Or.inr ⟨ev_land_true (RbtreeC.ev_ne_null_ptr he' _) (by
          show evalExpr _ (.un .lnot (.rd (.var "_eq"))) = _
          rw [ev_lnot (ev_var hq')]; rfl), ?_⟩
        obtain ⟨bs, kr, hks1, hB, hkb, hw⟩ := ev_keySpan (x := "_e") (m := m) (loc := l1) he' hsr
        refine ex_call_to (d := d) (by rw [hq']; rfl) (args2 hks1 (ev_var hkey''))
          (Amcc.Gen.SpanLibMem.eq_mspec (q := p) hlkE hB (by omega) (Nat.lt_of_lt_of_le kr.toNat_lt (by decide)) hB' hin' hn') ?_
        rw [hw, hwk]
        have hq2 : (l1.set "_eq" (.bool (decide (sr = k)))).get? "_eq" = some (.bool (decide (sr = k))) := by
          rw [Env.get?_set_self, hq']; rfl
        have hl2 : ∀ y, y ≠ "_eq" → (l1.set "_eq" (.bool (decide (sr = k)))).get? y = l1.get? y :=
          fun y hy => Env.get?_set_ne _ hy _
        refine ex_when (β := !decide (sr = k)) (ev_lnot (ev_var hq2)) ?_
        by_cases hm : sr = k
        · have hd : decide (sr = k) = true := decide_eq_true hm
          rw [hd] at hq2 hl2 ⊢
          simp only [Bool.not_true, Bool.false_eq_true, if_false, List.nil_append]
          refine Amcc.Exec.ex_nil ⟨rfl, pre, r :: rest, _, hch, hpre, ⟨rfl, nr, hnx, hrest⟩, rfl,
            by rw [hl2 _ (by decide)]; exact he', by rw [hl2 _ (by decide)]; exact hkey'',
            by rw [hl2 _ (by decide), ← hl, Env.isSome_get?_set]; exact hit',
            Or.inr ⟨hq2, by omega, r, rest, rfl, hm ▸ hsr⟩⟩
        · have hd : decide (sr = k) = false := decide_eq_false hm
          rw [hd] at hq2 hl2 ⊢
          simp only [Bool.not_false, if_true, List.append_nil]
          refine s_var (by rw [hl2 _ (by decide), he']; rfl)
            (ev_pq (by rw [hl2 _ (by decide)]; exact he') hnx) (Amcc.Exec.ex_nil ⟨rfl, ?_⟩)
          refine ⟨pre ++ [r], rest, _, by rw [hch]; simp, fun r' hr' => ?_, hrest.head ▸ hrest, rfl,
            by rw [Env.get?_set_self, hl2 _ (by decide), he']; simp [hrest.head],
            by rw [Env.get?_set_ne _ (by decide), hl2 _ (by decide)]; exact hkey'',
            by rw [Env.isSome_get?_set, hl2 _ (by decide), ← hl, Env.isSome_get?_set]; exact hit', Or.inl ⟨by rw [Env.get?_set_ne _ (by decide)]; simpa using hq2, by simp [hpl]⟩⟩
          rcases List.mem_append.mp hr' with h | h
          · exact hpre r' h
          · simp at h; subst h; rw [hsr]; simpa using hm
    · have hq' := (hl1 "_eq" (by decide)).trans hq
      refine Or.inl ⟨ev_land_true (RbtreeC.ev_ne_null_ptr he' _) (by
          show evalExpr _ (.un .lnot (.rd (.var "_eq"))) = _
          rw [ev_lnot (ev_var hq')]; rfl),
        pre, r :: rest, l1, hch, hpre, Or.inr ⟨r, rest, rfl, hkr⟩, rfl, he'⟩
  · rintro σ ⟨pre, suf, loc', hch, -, -, -, -, -, -, hst⟩
    exfalso
    have : pre.length + suf.length ≤ len := by rw [← List.length_append, ← hch]; exact hlen
    rcases hst with ⟨-, hpl⟩ | ⟨-, hpl, r, rest, rfl, -⟩
    · omega
    · simp at this; omega
  · rintro σ' ⟨pre, suf, loc', hch, hpre, hsuf, rfl, he⟩
    refine kk loc' ?_
    rw [he, hch, find?_chain (fun r hr => by simpa using hpre r hr)]
    rcases hsuf with rfl | ⟨r, rest, rfl, hkr⟩
    · rfl
    · simp [hkr]

/-- A string-keyed `Thash` field. -/
def strG (c : FieldCtx) (key : Ident) (uniq : Bool := true) : G := ⟨c, strKey key, uniq⟩

/-- The string key's `Find` parts. -/
theorem findCode {p : Program} {c : FieldCtx} {key : Ident} {u : Bool}
    (hlkH : lookupFun p (c.fn "Hash") = .ok (Thash.hashStrDef c)) (hlkE : lookupFun p "span_eq" = .ok eqDef) :
    (strG c key u).FindCode p (Thash.scanStr c key) [boolL "_eq"] KA where
  consts ld h := by
    simp only [List.mem_singleton] at h; subst h; exact Or.inl ⟨_, rfl⟩
  hash := @fun m kv k d hk => by
    obtain ⟨P, bs, o, n, rfl, hB, hin, hn, rfl⟩ := hk
    exact hash_spec hlkH hB hin hn
  scan := @fun d _ _ _ _ _ _ _ _ hc hks hk hl hl32 he hkey hbd hit hxs kk =>
    find_scan key c hlkE d hc hks hk hl hl32 he hkey hbd hit (hxs "_eq" (by simp [boolL, LocalDef.zeroed])) kk

/-- **`Find(o, key)`, string key**: for a span holding the bytes `k`, the row
of `rs` whose key is `k`, or `NULL` if none; nothing is written. -/
theorem find_spec {p : Program} {c : FieldCtx} {key : Ident}
    (hlk : lookupFun p (c.fn "Find") = .ok (Thash.findStrDef c key))
    (hlkH : lookupFun p (c.fn "Hash") = .ok (Thash.hashStrDef c)) (hlkE : lookupFun p "span_eq" = .ok eqDef)
    {m : Mem} {o : Path} {rs : List Path} (hown : OwnerAt c o) (hr : (strG c key).Rep m o rs)
    {kv : Value} {k : List UInt8} (hk : KA m kv k) (d : Nat) :
    callAt p (d + 1) m (c.fn "Find") (argsV c o ++ [kv]) =
      .ok (m, some (encPtr (rs.find? (fun r => decide (strGet key m r = some k))))) :=
  (strG c key).find_spec (kty := .span) hlk (findCode hlkH hlkE) hown hr hk d

/-! ## `InsertMaybe` -/

/-- **The duplicate search, string key**: walking chain `ch` with `span_eq`, it
ends with `_ret` true exactly when no row on the chain has `q`'s key. -/
theorem dup_scan {p : Program} (key : Ident) (c : FieldCtx) (hlkE : lookupFun p "span_eq" = .ok eqDef)
    (d : Nat) {Q : CSubset.Store → Outcome → Prop} {as : List Stmt} {M : Mem} {ch : List Path}
    (hchain : Chain M (Thash.nextF c) ch.head? ch) (hks : ∀ r ∈ ch, (strGet key M r).isSome)
    {q : Path} {kq : List UInt8} (hqk : strGet key M q = some kq) {len : Nat} (hlen : ch.length ≤ len)
    (hlen32 : len + 1 < 2 ^ 32) {loc : Env}
    (he : loc.get? "_e" = some (encPtr ch.head?)) (hret : loc.get? "_ret" = some (.bool true))
    (hrow : loc.get? "row" = some (.ptr q)) (hbd : loc.get? "_bd" = some (.u32 (UInt32.ofNat len + 1)))
    (hit : (loc.get? "_it").isSome) (heq : (loc.get? "_eq").isSome)
    (k : ∀ loc' (w : Bool), (w = true ↔ ∀ r ∈ ch, strGet key M r ≠ some kq) → loc'.get? "_ret" = some (.bool w) →
      (∀ y, y ≠ "_e" → y ≠ "_ret" → y ≠ "_it" → y ≠ "_eq" → loc'.get? y = loc.get? y) →
      Ex p (cl p (d + 1)) as (M.toStore loc') Q) :
    Ex p (cl p (d + 1)) (Thash.dupStr c key :: as) (M.toStore loc) Q := by
  have hlen1 : (UInt32.ofNat len + 1).toNat = len + 1 := by
    rw [UInt32.toNat_add, UInt32.toNat_ofNat']; simp; omega
  let Fr : Env → Prop := fun loc' => ∀ y, y ≠ "_e" → y ≠ "_ret" → y ≠ "_it" → y ≠ "_eq" → loc'.get? y = loc.get? y
  let L : Nat → CSubset.Store → Prop := fun i σ => ∃ loc', σ = M.toStore loc' ∧ Fr loc' ∧
    (loc'.get? "_it").isSome ∧ (loc'.get? "_eq").isSome ∧
    ((∃ pre suf, ch = pre ++ suf ∧ pre.length = i ∧ (∀ r ∈ pre, strGet key M r ≠ some kq) ∧
        Chain M (Thash.nextF c) suf.head? suf ∧
        loc'.get? "_e" = some (encPtr suf.head?) ∧ loc'.get? "_ret" = some (.bool true)) ∨
      ((∃ r ∈ ch, strGet key M r = some kq) ∧ loc'.get? "_ret" = some (.bool false) ∧
        ∃ pv, loc'.get? "_e" = some (encPtr pv)))
  let E : CSubset.Store → Prop := fun σ => ∃ loc' w, σ = M.toStore loc' ∧
    (w = true ↔ ∀ r ∈ ch, strGet key M r ≠ some kq) ∧ loc'.get? "_ret" = some (.bool w) ∧ Fr loc'
  refine ex_forW_inv (n := len + 1) (by rw [evalIndex_var hbd, hlen1]) L E ?_ ?_
    ⟨loc, rfl, fun _ _ _ _ _ => rfl, hit, heq, Or.inl ⟨[], ch, rfl, rfl, fun _ h => by simp at h, hchain, he, hret⟩⟩
    (fun σ' ⟨loc', w, h1, h2, h3, h4⟩ => h1 ▸ k loc' w h2 h3 h4)
  · rintro i σ hi ⟨loc', rfl, hfr, hit', heq', hst⟩
    rw [toStore_setLocal]
    generalize hl : loc'.set "_it" (.u32 (UInt32.ofNat i)) = l1
    have hl1 : ∀ y, y ≠ "_it" → l1.get? y = loc'.get? y := fun y hy => by rw [← hl, Env.get?_set_ne _ hy]
    have hfr' : Fr l1 := fun y a b c' e => by rw [hl1 y c']; exact hfr y a b c' e
    have hrow' : l1.get? "row" = some (.ptr q) := by
      rw [hfr' "row" (by decide) (by decide) (by decide) (by decide)]; exact hrow
    have hit1 : (l1.get? "_it").isSome := by rw [← hl, Env.isSome_get?_set]; exact hit'
    have heq1 : (l1.get? "_eq").isSome := by rw [hl1 _ (by decide)]; exact heq'
    rcases hst with ⟨pre, suf, hch, hpl, hpre, hsuf, he', hret'⟩ | ⟨hfound, hret', pv, he'⟩
    · have he'' := (hl1 "_e" (by decide)).trans he'
      have hret'' := (hl1 "_ret" (by decide)).trans hret'
      cases suf with
      | nil =>
        refine Or.inl ⟨ev_land_false (RbtreeC.ev_ne_null_ptr he'' _), _, true, rfl,
          ⟨fun _ r hr => hpre r (by rw [hch, List.append_nil] at hr; exact hr), fun _ => rfl⟩, hret'', hfr'⟩
      | cons r rest =>
        obtain ⟨-, nr, hnx, hrest⟩ := hsuf
        have hrc : r ∈ ch := by rw [hch]; simp
        obtain ⟨sr, hsr⟩ := Option.isSome_iff_exists.mp (hks r hrc)
        refine Or.inr ⟨ev_land_true (RbtreeC.ev_ne_null_ptr he'' _) (ev_var hret''), ?_⟩
        obtain ⟨bs, kr, hks1, hB, hkb, hw⟩ := ev_keySpan (x := "_e") (m := M) (loc := l1) he'' hsr
        obtain ⟨bsq, kkq, hks2, hBq, hkbq, hwq⟩ := ev_keySpan (x := "row") (m := M) (loc := l1) hrow' hqk
        refine ex_call_to (d := d) heq1 (args2 hks1 hks2)
          (Amcc.Gen.SpanLibMem.eq_mspec (q := p) hlkE hB (by omega) (Nat.lt_of_lt_of_le kr.toNat_lt (by decide))
            hBq (by omega) (Nat.lt_of_lt_of_le kkq.toNat_lt (by decide))) ?_
        rw [hw, hwq]
        generalize hl2 : l1.set "_eq" (.bool (decide (sr = kq))) = l2
        have hq2 : l2.get? "_eq" = some (.bool (decide (sr = kq))) := by
          rw [← hl2, Env.get?_set_self]; obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp heq1; rw [hv]; rfl
        have h2 : ∀ y, y ≠ "_eq" → l2.get? y = l1.get? y := fun y hy => by rw [← hl2, Env.get?_set_ne _ hy]
        refine ex_ifB (ev_var hq2) (fun hb => ?_) (fun hb => ?_)
        · have hm : sr = kq := of_decide_eq_true hb
          refine s_var (by rw [h2 _ (by decide), hret'']; rfl) rfl (Amcc.Exec.ex_nil ⟨rfl, _, rfl, ?_, ?_, ?_,
            Or.inr ⟨⟨r, hrc, hm ▸ hsr⟩, ?_, some r, ?_⟩⟩)
          · intro y a b c' e; rw [Env.get?_set_ne _ b, h2 y e]; exact hfr' y a b c' e
          · rw [Env.isSome_get?_set, h2 _ (by decide)]; exact hit1
          · rw [Env.get?_set_ne _ (by decide), hq2]; rfl
          · rw [Env.get?_set_self, h2 _ (by decide), hret'']; rfl
          · rw [Env.get?_set_ne _ (by decide), h2 _ (by decide), he'']; rfl
        · have hm : sr ≠ kq := of_decide_eq_false hb
          refine s_var (by rw [h2 _ (by decide), he'']; rfl) (ev_pq (by rw [h2 _ (by decide)]; exact he'') hnx)
            (Amcc.Exec.ex_nil ⟨rfl, _, rfl, ?_, ?_, ?_, Or.inl ⟨pre ++ [r], rest, ?_, ?_, ?_, hrest.head ▸ hrest, ?_, ?_⟩⟩)
          · intro y a b c' e; rw [Env.get?_set_ne _ a, h2 y e]; exact hfr' y a b c' e
          · rw [Env.isSome_get?_set, h2 _ (by decide)]; exact hit1
          · rw [Env.get?_set_ne _ (by decide), hq2]; rfl
          · rw [hch]; simp
          · simp [hpl]
          · intro r' hr'
            rcases List.mem_append.mp hr' with h | h
            · exact hpre r' h
            · simp at h; subst h; rw [hsr]; simpa using hm
          · rw [Env.get?_set_self, h2 _ (by decide), he'']; simp [hrest.head]
          · rw [Env.get?_set_ne _ (by decide), h2 _ (by decide)]; exact hret''
    · have he'' := (hl1 "_e" (by decide)).trans he'
      have hret'' := (hl1 "_ret" (by decide)).trans hret'
      have hg : evalExpr (M.toStore l1) (land (notNull "_e" c.elem) (rv "_ret")) = .ok (.bool false) := by
        cases pv with
        | none => exact ev_land_false (RbtreeC.ev_ne_null_ptr he'' _)
        | some _ => exact ev_land_true (RbtreeC.ev_ne_null_ptr he'' _) (ev_var hret'')
      refine Or.inl ⟨hg, _, false, rfl, ⟨(fun h => nomatch h), fun h => ?_⟩, hret'', hfr'⟩
      obtain ⟨r, hr, hkr⟩ := hfound
      exact absurd hkr (h r hr)
  · rintro σ ⟨loc', rfl, hfr, -, -, hst⟩
    rcases hst with ⟨pre, suf, hch, hpl, -⟩ | ⟨hfound, hret', -⟩
    · exfalso
      have : pre.length ≤ ch.length := by rw [hch]; simp
      omega
    · refine ⟨_, false, rfl, ⟨(fun h => nomatch h), fun h => ?_⟩, by rw [Env.get?_set_ne _ (by decide)]; exact hret',
        fun y a b c' e => by rw [Env.get?_set_ne _ c']; exact hfr y a b c' e⟩
      obtain ⟨r, hr, hkr⟩ := hfound
      exact absurd hkr (h r hr)

/-- The string key's `InsertMaybe` parts. -/
theorem insertCode {p : Program} {c : FieldCtx} {key : Ident}
    (hlkH : lookupFun p (c.fn "Hash") = .ok (Thash.hashStrDef c)) (hlkE : lookupFun p "span_eq" = .ok eqDef) :
    (strG c key).InsertCode p (Thash.keySpan key "row") (Thash.dupStr c key) [boolL "_eq"] where
  consts ld h := by simp only [List.mem_singleton] at h; subst h; exact Or.inl ⟨_, rfl⟩
  fresh y h := by simp [boolL, LocalDef.zeroed] at h; subst h; decide
  hash := @fun m loc q k d hrow hk => by
    obtain ⟨bs, kk, hev, hB, hkb, hw⟩ := ev_keySpan hrow hk
    refine ⟨_, hev, ?_⟩
    rw [← hw]
    exact hash_spec hlkH hB (by omega) (Nat.lt_of_lt_of_le kk.toNat_lt (by decide))
  dup := @fun d Q as M ch hchain hks q kq hqk len hlen hlen32 loc he hret hrow hbd hit hxs k =>
    dup_scan key c hlkE d hchain hks hqk hlen hlen32 he hret hrow hbd hit
      (hxs "_eq" (by simp [boolL, LocalDef.zeroed]))
      (fun loc' w hw hret' hfr => k loc' w hw hret' (fun y a b c' e => hfr y a b c' (by
        simpa [boolL, LocalDef.zeroed] using e)))

/-- The string key's hashed argument, either uniqueness (card `thash-nonunique`). -/
theorem hashCode {p : Program} {c : FieldCtx} {key : Ident} {u : Bool}
    (hlkH : lookupFun p (c.fn "Hash") = .ok (Thash.hashStrDef c)) :
    (strG c key u).HashCode p (Thash.keySpan key "row") where
  hash := @fun m loc q k d hrow hk => by
    obtain ⟨bs, kk, hev, hB, hkb, hw⟩ := ev_keySpan hrow hk
    refine ⟨_, hev, ?_⟩
    rw [← hw]
    exact hash_spec hlkH hB (by omega) (Nat.lt_of_lt_of_le kk.toNat_lt (by decide))

/-- **`Find(o, key)`, string key, `unique:N`**: `NULL` exactly when no row of
`rs` has the key bytes `k`, else a row of `rs` with them; nothing is written. -/
theorem find_spec_nu {p : Program} {c : FieldCtx} {key : Ident} {u : Bool}
    (hlk : lookupFun p (c.fn "Find") = .ok (Thash.findStrDef c key))
    (hlkH : lookupFun p (c.fn "Hash") = .ok (Thash.hashStrDef c)) (hlkE : lookupFun p "span_eq" = .ok eqDef)
    {m : Mem} {o : Path} {rs : List Path} (hown : OwnerAt c o) (hr : (strG c key u).Rep m o rs)
    {kv : Value} {k : List UInt8} (hk : KA m kv k) (d : Nat) :
    ∃ x, callAt p (d + 1) m (c.fn "Find") (argsV c o ++ [kv]) = .ok (m, some (encPtr x)) ∧
      (strG c key u).FindRel m rs k x :=
  (strG c key u).find_spec_nu (kty := .span) hlk (findCode hlkH hlkE) hown hr hk d

/-! ## Requirement properties (on lists) -/

/-- `Find` returns `r` only if `r` is in and its key bytes are `k`. -/
theorem find_some {rs : List Path} {get : Path → Option (List UInt8)} {k : List UInt8} {r : Path}
    (h : rs.find? (fun r => decide (get r = some k)) = some r) : r ∈ rs ∧ get r = some k :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- `Find` returns `NULL` only if no row's key bytes are `k`. -/
theorem find_none {rs : List Path} {get : Path → Option (List UInt8)} {k : List UInt8}
    (h : rs.find? (fun r => decide (get r = some k)) = none) : ∀ r ∈ rs, get r ≠ some k :=
  fun r hr e => by simpa [e] using List.find?_eq_none.mp h r hr

/-- The indexed rows have pairwise different key bytes. -/
theorem keys_distinct {c : FieldCtx} {key : Ident} {m : Mem} {o : Path} {rs : List Path}
    (hr : (strG c key).Rep m o rs) : rs.Pairwise (fun a b => strGet key m a ≠ strGet key m b) := by
  obtain ⟨_, _, _, _, _, _, _, _, hkeys, -⟩ := hr
  exact hkeys rfl

/-! ## The key as `XrefMaybe`'s `Find` argument (card `thash-g-ixspec`) -/

/-- **`keyArg true key` on a row whose key is `k`** evaluates, in any frame
whose `row` is that row, to one span standing for `k`. -/
theorem keyArg_ka {key : Ident} {m : Mem} {q : Path} {k : List UInt8} (hs : strGet key m q = some k) :
    ∃ kv, (∀ loc : Env, loc.get? "row" = some (.ptr q) →
      evalExpr (m.toStore loc) (keyArg true key) = .ok kv) ∧ KA m kv k := by
  obtain ⟨bs, kk, ha, hc, hk, rfl⟩ := strGet_eq.mp hs
  refine ⟨.span (fldPath q key) 0 kk.toNat, fun loc hx => ?_,
    ⟨fldPath q key, bs, 0, kk.toNat, rfl, ha, by omega, by have := kk.toNat_lt; omega, rfl⟩⟩
  have hP : (m.toStore loc).readPath (fldPath q key) = some (.arr (bs.map .u8)) := readPath_of_readMem ha
  have hxl : (m.toStore loc).getLocal "row" = some (.ptr q) := hx
  show evalExpr _ (.spanOf (.fld (.deref "row") key) (u32l 0) (.cast .u32 (rf "row" ("n_" ++ key)))) = _
  rw [evalExpr_spanOf_ok (Amcc.Gen.Smallstr.resolve_rowFld hxl hP) rfl
    (Amcc.Gen.Smallstr.ev_cast (ev_pq hx hc))]
  have := spanOfLoc_ok (σ := m.toStore loc) (o := 0) (n := kk.toUInt32) hP
    (by rw [List.length_map]; simp; omega)
  simpa using this

end Amcc.Gen.ThashStr
