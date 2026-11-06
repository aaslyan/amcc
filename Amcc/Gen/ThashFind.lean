import Amcc.Gen.ThashC

/-!
# `Thash`: `Find`

`Find(parent, key)` hashes the key, takes its bucket's chain and walks it
until a row with the key or `NULL`, at most `n + 1` steps. With the
representation (`Th.Rep`) the walk returns the row of `rs` with the key, or
`NULL` when none has it: a row with the key would hash to this bucket.

`G.find_spec` proves this for any key (card `thash-strkey`), given what the
key's own parts do (`G.FindCode`): the hash call, and the walk, which finds
the first row of its chain with the key. `Th.findCode` is the scalar key's,
and `Th.find_spec` the scalar statement, as before.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.ThashC

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.RbtreeC (encPtr decKey key_eq ev_ne_null_ptr)

/-- `a != b` on two keys of one type is the numbers' inequality. -/
theorem key_ne {kt : ScalarTy} {v w : Value} {a b : Nat} (ha : decKey kt (some v) = some a)
    (hb : decKey kt (some w) = some b) : evalBin .ne v w = .ok (.bool (decide (a ≠ b))) := by
  cases kt <;> cases v <;> cases w <;> simp [decKey] at ha hb <;> subst ha hb <;>
    simp only [evalBin] <;> rename_i x y <;> by_cases e : x = y <;>
    simp [e, UInt8.toNat_inj, UInt32.toNat_inj, UInt64.toNat_inj]

namespace Th

variable (t : Th)

/-- A row of the set is on some chain. -/
theorem mem_chain {chs : List (List Path)} {rs : List Path} (hp : chs.flatten.Perm rs) {r : Path} (hr : r ∈ rs) :
    ∃ i, ∃ h : i < chs.length, r ∈ chs[i] := by
  obtain ⟨ch, hch, hrc⟩ := List.mem_flatten.mp (hp.mem_iff.mpr hr)
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hch
  exact ⟨i, hi, e ▸ hrc⟩

/-- A row on a chain is in the set. -/
theorem chain_mem {chs : List (List Path)} {rs : List Path} (hp : chs.flatten.Perm rs) {i : Nat}
    (hi : i < chs.length) {r : Path} (hr : r ∈ chs[i]) : r ∈ rs :=
  hp.mem_iff.mp (List.mem_flatten.mpr ⟨_, List.getElem_mem hi, hr⟩)

theorem length_le_flatten {α : Type} : ∀ {L : List (List α)} {l : List α}, l ∈ L → l.length ≤ L.flatten.length
  | a :: L, l, h => by
    rw [List.flatten_cons, List.length_append]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := length_le_flatten h; omega

/-- A chain is no longer than the set. -/
theorem chain_length {chs : List (List Path)} {rs : List Path} (hp : chs.flatten.Perm rs) {i : Nat}
    (hi : i < chs.length) : chs[i].length ≤ rs.length := by
  rw [← hp.length_eq]
  exact length_le_flatten (List.getElem_mem hi)

/-- Under the root, the owner's global exists. -/
theorem rep_glob {m : Mem} {o : Path} {rs : List Path} (hr : t.Rep m o rs) (hown : OwnerAt t.c o) :
    ∀ g, t.c.glob = some g → ∃ v, Env.get? m.glb g = some v := by
  intro g hg
  obtain ⟨nb, -, hbN, -⟩ := hr
  unfold OwnerAt at hown; rw [hg] at hown; subst hown
  exact glob_of_rdP hbN

/-- The row of key `k`, if any, is on the chain its key hashes to. -/
theorem key_chain {m : Mem} {nb : Nat} {chs : List (List Path)} {rs : List Path}
    (hp : chs.flatten.Perm rs) (hpl : ∀ i (h : i < chs.length), ∀ r ∈ chs[i], t.Placed m nb i r)
    {kv : Value} {k : Nat} (hk : decKey t.kt (some kv) = some k) {r : Path} (hr : r ∈ rs)
    (hkr : t.keyN m r = some k) (hi : (hashV kv).toNat % nb < chs.length) :
    r ∈ chs[(hashV kv).toNat % nb] := by
  obtain ⟨i, hi', hri⟩ := mem_chain hp hr
  obtain ⟨kv', hkv', -, -, hh⟩ := hpl i hi' r hri
  have : kv' = kv := by
    unfold keyN at hkr; rw [hkv'] at hkr; exact decKey_inj hkr hk
  subst this
  simp only [hh]; exact hri

/-- `Find`'s statements. -/
def findSS : List Stmt :=
    [ when (eq (t.c.rpf "buckets_n") (u32l 0)) [ret t.c.enul]
    , callTo "_idx" (t.c.fn "Hash") [rv "key"]
    , set (lv "_idx") (.bin .band (rv "_idx") (sub (t.c.rpf "buckets_n") (u32l 1)))
    , set (lv "_b") (t.c.rpf "buckets_elems")
    , set (lv "_e") (.rd (Thash.slot "_b" "_idx"))
    , set (lv "_bd") (add (t.c.rpf "n") (u32l 1))
    , loopW "_it" (.var "_bd") (land (notNull "_e" t.c.elem) (ne (rf "_e" t.key) (rv "key")))
      [ set (lv "_e") (rf "_e" (Thash.nextF t.c)) ]
    , ret (rv "_e") ]

theorem find_body : (Thash.findDef t.c t.key t.kt).body = Stmt.block t.findSS := rfl

end Th

/-- The frame of a `Thash` function, looked up. -/
macro "th_get" hown:term : tactic => `(tactic| (
  revert $hown; unfold OwnerAt; (try unfold frameOf); (try unfold frameOfV);
    cases (FieldCtx.glob _) <;> intro hh <;> (try subst hh) <;>
    simp [Env.get?, bp, nl, nlv, initV, ptrL, u32L, u64L, boolL, nul, LocalDef.zeroed, Thash.bucketsL]))

/-! ## Any key (card `thash-strkey`) -/

theorem Env.get?_isSome_of_mem : ∀ {e : Env} {y : Ident}, y ∈ e.map Prod.fst → (e.get? y).isSome
  | [], _, h => by simp at h
  | (k, v) :: rest, y, h => by
    simp only [Env.get?]
    split
    · rfl
    · rename_i hk
      simp only [List.map_cons, List.mem_cons] at h
      rcases h with rfl | h
      · exact absurd rfl hk
      · exact Env.get?_isSome_of_mem h

/-- Every local of a frame is bound. -/
theorem frameOfV_isSome {c : FieldCtx} {o : Path} {ps : List (Ident × ValTy)} {vs : List Value}
    {ls : List LocalDef} {y : Ident} (hy : y ∈ ls.map (·.name)) : ((frameOfV c o ps vs ls).get? y).isSome := by
  apply Env.get?_isSome_of_mem
  have : y ∈ (nlv ls).map Prod.fst := by simpa [nlv] using hy
  unfold frameOfV
  cases c.glob <;> simp_all

theorem find?_chain {α : Type} {P : α → Bool} {pre suf : List α} (hpre : ∀ r ∈ pre, P r = false) :
    (pre ++ suf).find? P = suf.find? P := by
  rw [List.find?_append, List.find?_eq_none.mpr (fun r hr => by simp [hpre r hr])]; rfl

namespace G

variable (t : G)

/-- Under the root, the owner's global exists. -/
theorem rep_glob {m : Mem} {o : Path} {rs : List Path} (hr : t.Rep m o rs) (hown : OwnerAt t.c o) :
    ∀ g, t.c.glob = some g → ∃ v, Env.get? m.glb g = some v := by
  intro g hg
  obtain ⟨nb, -, hbN, -⟩ := hr
  unfold OwnerAt at hown; rw [hg] at hown; subst hown
  exact glob_of_rdP hbN

/-- The row of key `k`, if any, is on the chain its key hashes to. -/
theorem key_chain {m : Mem} {nb : Nat} {chs : List (List Path)} {rs : List Path}
    (hp : chs.flatten.Perm rs) (hpl : ∀ i (h : i < chs.length), ∀ r ∈ chs[i], t.Placed m nb i r)
    {k : t.kr.K} {r : Path} (hr : r ∈ rs) (hkr : t.kr.get m r = some k) (hi : (t.kr.hash k).toNat % nb < chs.length) :
    r ∈ chs[(t.kr.hash k).toNat % nb] := by
  obtain ⟨i, hi', hri⟩ := Th.mem_chain hp hr
  obtain ⟨k', hk', -, hh⟩ := hpl i hi' r hri
  rw [hkr] at hk'; cases hk'
  simp only [hh]; exact hri

/-- `Find`'s statements before the walk. -/
def findPre : List Stmt :=
  [ when (eq (t.c.rpf "buckets_n") (u32l 0)) [ret t.c.enul]
  , callTo "_idx" (t.c.fn "Hash") [rv "key"]
  , set (lv "_idx") (.bin .band (rv "_idx") (sub (t.c.rpf "buckets_n") (u32l 1)))
  , set (lv "_b") (t.c.rpf "buckets_elems")
  , set (lv "_e") (.rd (Thash.slot "_b" "_idx"))
  , set (lv "_bd") (add (t.c.rpf "n") (u32l 1)) ]

/-- **What `Find`'s key-dependent parts do** in program `p`: the key's own
locals start at constants and are apart from the others; `Hash` of an
argument that stands for key `k` (`KA`) returns the key's hash; and the walk,
from the head of a chain, leaves in `_e` the first row of the chain with the
key, or `NULL`. -/
structure FindCode (p : Program) (scan : List Stmt) (xs : List LocalDef) (KA : Mem → Value → t.kr.K → Prop) :
    Prop where
  consts : ∀ ld ∈ xs, ConstInit ld.init
  hash : ∀ {m : Mem} {kv : Value} {k : t.kr.K} (d : Nat), KA m kv k →
    callAt p d m (t.c.fn "Hash") [kv] = .ok (m, some (.u32 (t.kr.hash k)))
  scan : ∀ (d : Nat) {Q : CSubset.Store → Outcome → Prop} {as : List Stmt} {m : Mem} {ch : List Path} {kv : Value}
    {k : t.kr.K} {len : Nat} {loc : Env}, Chain m t.nx ch.head? ch → (∀ r ∈ ch, (t.kr.get m r).isSome) →
    KA m kv k → ch.length ≤ len → len + 1 < 2 ^ 32 →
    loc.get? "_e" = some (encPtr ch.head?) → loc.get? "key" = some kv →
    loc.get? "_bd" = some (.u32 (UInt32.ofNat len + 1)) → (loc.get? "_it").isSome →
    (∀ y ∈ xs.map (·.name), (loc.get? y).isSome) →
    (∀ loc', loc'.get? "_e" = some (encPtr (ch.find? (fun r => decide (t.kr.get m r = some k)))) →
      Ex p (cl p (d + 1)) as (m.toStore loc') Q) →
    Ex p (cl p (d + 1)) (scan ++ as) (m.toStore loc) Q

/-- What `Find` may answer for key `k` over the set `rs` (card
`thash-nonunique`): `NULL` exactly when no row has the key, else a row of the
set with it. -/
def FindRel (m : Mem) (rs : List Path) (k : t.kr.K) (x : Option Path) : Prop :=
  (x = none ↔ ∀ r ∈ rs, t.kr.get m r ≠ some k) ∧ ∀ r, x = some r → r ∈ rs ∧ t.kr.get m r = some k

/-- **`Find(o, kv)`, any key, any uniqueness**: for an argument standing for
key `k`, `NULL` exactly when no row of `rs` has key `k`, else a row of `rs`
with it; nothing is written. -/
theorem find_spec_nu {p : Program} {kty : ValTy} {scan : List Stmt} {xs : List LocalDef}
    {KA : Mem → Value → t.kr.K → Prop}
    (hlk : lookupFun p (t.c.fn "Find") = .ok (Thash.findG t.c kty scan xs)) (hcode : t.FindCode p scan xs KA)
    {m : Mem} {o : Path} {rs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs)
    {kv : Value} {k : t.kr.K} (hk : KA m kv k) (d : Nat) :
    ∃ x, callAt p (d + 1) m (t.c.fn "Find") (argsV t.c o ++ [kv]) = .ok (m, some (encPtr x)) ∧
      t.FindRel m rs k x := by
  suffices h : ∃ m' v, callAt p (d + 1) m (t.c.fn "Find") (argsV t.c o ++ [kv]) = .ok (m', some v) ∧
      (m' = m ∧ ∃ x, v = encPtr x ∧ t.FindRel m rs k x) by
    obtain ⟨m', v, hc, rfl, x, rfl, hx⟩ := h
    exact ⟨x, hc, hx⟩
  have hg := t.rep_glob hr hown
  obtain ⟨nb, chs, hbN, hcnt, hcase, hperm, hnd, hfl, hkeys, hsep, hlen⟩ := hr
  have hfr := frame_fnPV (c := t.c) (m := m) hown hg (op := "Find") (ps := [("key", kty)])
    (r := some t.c.eT) (ls := [u32L "_idx", u32L "_it", u32L "_bd", Thash.bucketsL t.c "_b", ptrL "_e" t.c.elem] ++ xs)
    (body := t.findPre ++ scan ++ [ret (rv "_e")]) rfl (by
      intro ld hld
      rcases List.mem_append.mp hld with hld | hld
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hld
        rcases hld with rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩
      · exact hcode.consts ld hld)
    (vs := [kv]) rfl
  generalize hloc : frameOfV t.c o [("key", kty)] [kv]
    ([u32L "_idx", u32L "_it", u32L "_bd", Thash.bucketsL t.c "_b", ptrL "_e" t.c.elem] ++ xs) = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by rw [← hloc]; th_get hown
  have hkey : loc0.get? "key" = some kv := by rw [← hloc]; th_get hown
  have hsome : ∀ y ∈ ["_idx", "_it", "_bd", "_b", "_e"] ++ xs.map (·.name), (loc0.get? y).isSome := by
    intro y hy
    rw [← hloc]; apply frameOfV_isSome
    simpa [u32L, ptrL, Thash.bucketsL, LocalDef.zeroed] using hy
  have hidx := hsome "_idx" (by simp)
  have hit := hsome "_it" (by simp)
  have hbd := hsome "_bd" (by simp)
  have hb0 := hsome "_b" (by simp)
  have he0 := hsome "_e" (by simp)
  refine callAt_some hlk hfr rfl ?_
  simp only [findPre, List.cons_append]
  have hz : evalExpr (m.toStore loc0) (eq (t.c.rpf "buckets_n") (u32l 0)) = .ok (.bool (UInt32.ofNat nb == 0)) :=
    ev_bin_ok (by decide) (by decide) (ev_pq hpar hbN) rfl rfl
  rcases hcase with ⟨rfl, -, rfl⟩ | ⟨⟨j, hj2, hj30, rfl⟩, b, hbE, hbk, -, -⟩
  · -- no buckets: no rows
    have hrs : rs = [] := (List.Perm.nil_eq hperm).symm
    subst hrs
    refine ex_when hz ?_
    exact ex_ret (x_ret_some rfl) ⟨_, rfl, rfl, none, rfl, ⟨by simp, fun _ h => by cases h⟩⟩
  have hpj : 2 ^ j ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hj30
  have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
  have hofn : (UInt32.ofNat (2 ^ j)).toNat = 2 ^ j := by
    rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hnz : (UInt32.ofNat (2 ^ j) == 0) = false := by
    rw [beq_eq_false_iff_ne]; intro e
    have := congrArg UInt32.toNat e; rw [hofn] at this; simp at this
  refine ex_when hz ?_
  rw [hnz]; simp only [Bool.false_eq_true, if_false, List.nil_append]
  obtain ⟨hblk, hchl, hchs⟩ := hbk
  -- the hash
  refine ex_call_to (d := d) hidx (args1 (ev_var hkey)) (hcode.hash d hk) ?_
  generalize hl1 : loc0.set "_idx" (.u32 (t.kr.hash k)) = loc1
  have h1idx : loc1.get? "_idx" = some (.u32 (t.kr.hash k)) := by
    rw [← hl1, Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hidx; rw [hw]; rfl
  have h1 : ∀ y, y ≠ "_idx" → loc1.get? y = loc0.get? y := fun y hy => by rw [← hl1, Env.get?_set_ne _ hy]
  -- the bucket
  let idx : UInt32 := t.kr.hash k &&& (UInt32.ofNat (2 ^ j) - 1)
  have hidxN : idx.toNat = (t.kr.hash k).toNat % 2 ^ j := band_mask _ hj30
  refine s_var (w := .u32 idx) (by rw [h1idx]; rfl)
    (ev_bin_ok (by decide) (by decide) (ev_var h1idx)
      (ev_bin_ok (by decide) (by decide) (ev_pq (by rw [h1 _ (by decide)]; exact hpar) hbN) rfl rfl) rfl) ?_
  generalize hl2 : loc1.set "_idx" (.u32 idx) = loc2
  have h2 : ∀ y, y ≠ "_idx" → loc2.get? y = loc0.get? y := fun y hy => by rw [← hl2, Env.get?_set_ne _ hy, h1 _ hy]
  refine s_var (w := .ptr ⟨.blk b, []⟩) (by rw [h2 _ (by decide)]; exact hb0)
    (ev_pq (by rw [h2 _ (by decide)]; exact hpar) hbE) ?_
  generalize hl3 : loc2.set "_b" (.ptr ⟨.blk b, []⟩) = loc3
  have h3b : loc3.get? "_b" = some (.ptr ⟨.blk b, []⟩) := by
    rw [← hl3, Env.get?_set_self, h2 _ (by decide)]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hb0; rw [hw]; rfl
  have h3 : ∀ y, y ≠ "_b" → loc3.get? y = loc2.get? y := fun y hy => by rw [← hl3, Env.get?_set_ne _ hy]
  have h2idx : loc2.get? "_idx" = some (.u32 idx) := by rw [← hl2, Env.get?_set_self, h1idx]; rfl
  let i := (t.kr.hash k).toNat % 2 ^ j
  have hi : i < chs.length := by rw [hchl]; exact Nat.mod_lt _ hpos
  let ch := chs[i]
  have hslot : (chs.map (fun ch => encPtr ch.head?))[idx.toNat]? = some (encPtr ch.head?) := by
    rw [hidxN, List.getElem?_map, List.getElem?_eq_getElem hi]; rfl
  refine s_var (w := encPtr ch.head?) (by rw [h3 _ (by decide), h2 _ (by decide)]; exact he0)
    (ev_idx h3b (by rw [h3 _ (by decide)]; exact h2idx) (by rw [← readMem_root]; exact hblk) hslot) ?_
  generalize hl4 : loc3.set "_e" (encPtr ch.head?) = loc4
  have h4 : ∀ y, y ≠ "_e" → loc4.get? y = loc3.get? y := fun y hy => by rw [← hl4, Env.get?_set_ne _ hy]
  have h4e : loc4.get? "_e" = some (encPtr ch.head?) := by
    rw [← hl4, Env.get?_set_self, h3 _ (by decide), h2 _ (by decide)]
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp he0; rw [hw]; rfl
  refine s_var (w := .u32 (UInt32.ofNat rs.length + 1)) (by rw [h4 _ (by decide), h3 _ (by decide), h2 _ (by decide)]; exact hbd)
    (ev_bin_ok (by decide) (by decide)
      (ev_pq (by rw [h4 _ (by decide), h3 _ (by decide), h2 _ (by decide)]; exact hpar) hcnt) rfl rfl) ?_
  generalize hl5 : loc4.set "_bd" (.u32 (UInt32.ofNat rs.length + 1)) = loc5
  have h5 : ∀ y, y ≠ "_bd" → loc5.get? y = loc4.get? y := fun y hy => by rw [← hl5, Env.get?_set_ne _ hy]
  have h5bd : loc5.get? "_bd" = some (.u32 (UInt32.ofNat rs.length + 1)) := by
    rw [← hl5, Env.get?_set_self, h4 _ (by decide), h3 _ (by decide), h2 _ (by decide)]
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hbd; rw [hw]; rfl
  have h5some : ∀ y, (loc0.get? y).isSome → (loc5.get? y).isSome := fun y hy => by
    rw [← hl5, ← hl4, ← hl3, ← hl2, ← hl1]; simp only [Env.isSome_get?_set]; exact hy
  -- the walk
  have hchlen := Th.chain_length hperm hi
  refine hcode.scan d (hchs i hi).1 (fun r hr => by
      obtain ⟨k', hk', -⟩ := (hchs i hi).2 r hr; rw [hk']; rfl) hk hchlen (by omega)
    (by rw [h5 _ (by decide)]; exact h4e)
    (by rw [h5 _ (by decide), h4 _ (by decide), h3 _ (by decide), h2 _ (by decide)]; exact hkey) h5bd
    (h5some _ hit) (fun y hy => h5some _ (hsome y (by simp [hy]))) (fun loc' he => ?_)
  refine ex_ret (x_ret_some (ev_var he)) ⟨_, rfl, rfl, _, rfl, ⟨⟨fun hf r hr hkr => ?_, fun h => ?_⟩, fun r hf => ?_⟩⟩
  · have hrc := t.key_chain hperm (fun i h => (hchs i h).2) hr hkr hi
    have := List.find?_eq_none.mp hf r hrc
    simp [hkr] at this
  · exact List.find?_eq_none.mpr (fun r hrc => by
      simpa using h r (Th.chain_mem hperm hi hrc))
  · exact ⟨Th.chain_mem hperm hi (List.mem_of_find?_eq_some hf), by simpa using List.find?_some hf⟩

/-- **`Find(o, kv)`, any key, unique**: for an argument standing for key `k`,
the row of `rs` whose key is `k`, or `NULL` if none; nothing is written. -/
theorem find_spec {p : Program} {kty : ValTy} {scan : List Stmt} {xs : List LocalDef}
    {KA : Mem → Value → t.kr.K → Prop}
    (hlk : lookupFun p (t.c.fn "Find") = .ok (Thash.findG t.c kty scan xs)) (hcode : t.FindCode p scan xs KA)
    {m : Mem} {o : Path} {rs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs)
    {kv : Value} {k : t.kr.K} (hk : KA m kv k) (d : Nat) (hu : t.uniq = true := by rfl) :
    callAt p (d + 1) m (t.c.fn "Find") (argsV t.c o ++ [kv]) =
      .ok (m, some (encPtr (rs.find? (fun r => decide (t.kr.get m r = some k))))) := by
  obtain ⟨x, hc, hnone, hsome⟩ := t.find_spec_nu hlk hcode hown hr hk d
  obtain ⟨-, -, -, -, -, -, -, -, hkeys, -⟩ := hr
  rw [hc]
  cases x with
  | none => rw [find_none_k (f := t.kr.get m) (hnone.mp rfl)]
  | some r =>
    obtain ⟨hr', hkr⟩ := hsome r rfl
    rw [find_unique_k (f := t.kr.get m) (hkeys hu) hr' hkr]

end G

namespace Th

variable (t : Th)

/-- `Find`'s walk, scalar key: `_e` stops at the first row of the chain with
key `k`. -/
theorem find_scan {p : Program} (d : Nat) {Q : CSubset.Store → Outcome → Prop} {as : List Stmt} {m : Mem}
    {ch : List Path} {kv : Value} {k : Nat} {len : Nat} {loc : Env}
    (hchc : Chain m t.nx ch.head? ch) (hks : ∀ r ∈ ch, (t.toG.kr.get m r).isSome)
    (hk : decKey t.kt (some kv) = some k) (hlen : ch.length ≤ len) (hlen32 : len + 1 < 2 ^ 32)
    (he0 : loc.get? "_e" = some (encPtr ch.head?)) (hkey : loc.get? "key" = some kv)
    (hbd : loc.get? "_bd" = some (.u32 (UInt32.ofNat len + 1))) (hit : (loc.get? "_it").isSome)
    (kk : ∀ loc', loc'.get? "_e" = some (encPtr (ch.find? (fun r => decide (t.toG.kr.get m r = some k)))) →
      Ex p (cl p (d + 1)) as (m.toStore loc') Q) :
    Ex p (cl p (d + 1)) ([loopW "_it" (.var "_bd") (land (notNull "_e" t.c.elem) (ne (rf "_e" t.key) (rv "key")))
      [ set (lv "_e") (rf "_e" (Thash.nextF t.c)) ]] ++ as) (m.toStore loc) Q := by
  have hlen1 : (UInt32.ofNat len + 1).toNat = len + 1 := by
    rw [UInt32.toNat_add, UInt32.toNat_ofNat']; simp; omega
  let I : Nat → CSubset.Store → Prop := fun n σ => ∃ pre suf loc', ch = pre ++ suf ∧ pre.length = n ∧
    (∀ r ∈ pre, t.keyN m r ≠ some k) ∧ Chain m t.nx suf.head? suf ∧ σ = m.toStore loc' ∧
    loc'.get? "_e" = some (encPtr suf.head?) ∧ loc'.get? "key" = some kv ∧ (loc'.get? "_it").isSome
  let E : CSubset.Store → Prop := fun σ => ∃ pre suf loc', ch = pre ++ suf ∧ (∀ r ∈ pre, t.keyN m r ≠ some k) ∧
    (suf = [] ∨ ∃ r rest, suf = r :: rest ∧ t.keyN m r = some k) ∧ σ = m.toStore loc' ∧
    loc'.get? "_e" = some (encPtr suf.head?)
  refine ex_forW_inv (n := len + 1) (by rw [evalIndex_var hbd, hlen1]) I E ?_ ?_
    ⟨[], ch, loc, rfl, rfl, fun _ h => by simp at h, hchc, rfl, he0, hkey, hit⟩ ?_
  · rintro n σ hn ⟨pre, suf, loc', hch, hpl, hpre, hsuf, rfl, he, hkey', hit'⟩
    rw [toStore_setLocal]
    have he' : (loc'.set "_it" (.u32 (UInt32.ofNat n))).get? "_e" = some (encPtr suf.head?) := by
      rw [Env.get?_set_ne _ (by decide)]; exact he
    have hkey'' : (loc'.set "_it" (.u32 (UInt32.ofNat n))).get? "key" = some kv := by
      rw [Env.get?_set_ne _ (by decide)]; exact hkey'
    cases suf with
    | nil =>
      refine Or.inl ⟨ev_land_false (RbtreeC.ev_ne_null_ptr he' _), pre, [], _, hch, hpre, Or.inl rfl, rfl, he'⟩
    | cons r rest =>
      obtain ⟨-, nr, hnx, hrest⟩ := hsuf
      have hrc : r ∈ ch := by rw [hch]; simp
      obtain ⟨kr, hkr'⟩ := Option.isSome_iff_exists.mp (hks r hrc)
      change decKey t.kt (rdP m r t.key) = some kr at hkr'
      cases hkr : rdP m r t.key with
      | none => rw [hkr] at hkr'; cases t.kt <;> simp [decKey] at hkr'
      | some kvr =>
      rw [hkr] at hkr'
      have hkeyr : t.keyN m r = some kr := by unfold keyN; rw [hkr]; exact hkr'
      have hg : evalExpr (m.toStore (loc'.set "_it" (.u32 (UInt32.ofNat n))))
          (land (notNull "_e" t.c.elem) (ne (rf "_e" t.key) (rv "key"))) = .ok (.bool (decide (kr ≠ k))) :=
        ev_land_true (RbtreeC.ev_ne_null_ptr he' _)
          (ev_bin_ok (by decide) (by decide) (ev_pq he' hkr) (ev_var hkey'') (key_ne hkr' hk))
      by_cases hkk : kr = k
      · subst hkk
        refine Or.inl ⟨by rw [hg]; simp, pre, r :: rest, _, hch, hpre, Or.inr ⟨r, rest, rfl, hkeyr⟩, rfl, he'⟩
      · refine Or.inr ⟨by rw [hg]; simp [hkk], ?_⟩
        refine s_var (by rw [he']; rfl) (ev_pq he' hnx) (ex_nil ⟨rfl, ?_⟩)
        refine ⟨pre ++ [r], rest, _, by rw [hch]; simp, by simp [hpl], fun r' hr' => ?_, hrest.head ▸ hrest, rfl,
          by rw [Env.get?_set_self, he']; simp [hrest.head], by rw [Env.get?_set_ne _ (by decide)]; exact hkey'',
          by rw [Env.isSome_get?_set, Env.isSome_get?_set]; exact hit'⟩
        rcases List.mem_append.mp hr' with h | h
        · exact hpre r' h
        · simp at h; subst h; rw [hkeyr]; simpa using hkk
  · rintro σ ⟨pre, suf, loc', hch, hpl, -, -, -, -, -, -⟩
    exfalso
    have : pre.length ≤ ch.length := by rw [hch]; simp
    omega
  · rintro σ' ⟨pre, suf, loc', hch, hpre, hsuf, rfl, he⟩
    refine kk loc' ?_
    rw [he, hch, find?_chain (fun r hr => by simpa using hpre r hr)]
    rcases hsuf with rfl | ⟨r, rest, rfl, hkr⟩
    · rfl
    · have : t.toG.kr.get m r = some k := hkr
      simp [this]

/-- The scalar key's `Find` parts. -/
theorem findCode {p : Program} (hlkH : lookupFun p (t.c.fn "Hash") = .ok (Thash.hashDef t.c t.kt)) :
    t.toG.FindCode p [loopW "_it" (.var "_bd") (land (notNull "_e" t.c.elem) (ne (rf "_e" t.key) (rv "key")))
      [ set (lv "_e") (rf "_e" (Thash.nextF t.c)) ]] [] (fun _ kv k => decKey t.kt (some kv) = some k) where
  consts _ h := by cases h
  hash := @fun m kv _ d hk => by
    have h := hash_call hlkH (v := kv) (by rw [hk]; rfl) m d
    rw [hashV_eq hk] at h; exact h
  scan := @fun d _ _ _ _ _ _ _ _ hc hks hk hl hl32 he hkey hbd hit _ kk => t.find_scan d hc hks hk hl hl32 he hkey hbd hit kk

/-- **`Find(o, kv)`**: the row of `rs` whose key is `k`, or `NULL` if none;
nothing is written. -/
theorem find_spec {p : Program} (hlk : lookupFun p (t.c.fn "Find") = .ok (Thash.findDef t.c t.key t.kt))
    (hlkH : lookupFun p (t.c.fn "Hash") = .ok (Thash.hashDef t.c t.kt))
    {m : Mem} {o : Path} {rs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs)
    {kv : Value} {k : Nat} (hk : decKey t.kt (some kv) = some k) (d : Nat) :
    callAt p (d + 1) m (t.c.fn "Find") (argsV t.c o ++ [kv]) =
      .ok (m, some (encPtr (rs.find? (fun r => t.keyN m r == some k)))) := by
  refine (t.toG.find_spec (kty := .scalar t.kt) hlk (t.findCode hlkH) hown ((t.rep_iff).mp hr) hk d).trans ?_
  congr 4
  apply congrArg (List.find? · rs)
  funext r
  show decide (t.keyN m r = some k) = (t.keyN m r == some k)
  cases t.keyN m r with
  | none => rfl
  | some a => by_cases h : a = k <;> simp [h]

end Th

end Amcc.Gen.ThashC
