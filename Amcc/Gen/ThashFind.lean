import Amcc.Gen.ThashC

/-!
# `Thash`: `Find`

`Find(parent, key)` hashes the key, takes its bucket's chain and walks it
until a row with the key or `NULL`, at most `n + 1` steps. With the
representation (`Th.Rep`) the walk returns the row of `rs` with the key, or
`NULL` when none has it: a row with the key would hash to this bucket.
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

namespace Th

variable (t : Th)

/-- **`Find(o, kv)`**: the row of `rs` whose key is `k`, or `NULL` if none;
nothing is written. -/
theorem find_spec {p : Program} (hlk : lookupFun p (t.c.fn "Find") = .ok (Thash.findDef t.c t.key t.kt))
    (hlkH : lookupFun p (t.c.fn "Hash") = .ok (Thash.hashDef t.c t.kt))
    {m : Mem} {o : Path} {rs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs)
    {kv : Value} {k : Nat} (hk : decKey t.kt (some kv) = some k) (d : Nat) :
    callAt p (d + 1) m (t.c.fn "Find") (argsV t.c o ++ [kv]) =
      .ok (m, some (encPtr (rs.find? (fun r => t.keyN m r == some k)))) := by
  have hg := t.rep_glob hr hown
  obtain ⟨nb, chs, hbN, hcnt, hcase, hperm, hnd, hfl, hkeys, hsep, hlen⟩ := hr
  have hfr := frame_fnPV (c := t.c) (m := m) hown hg (op := "Find") (ps := [("key", .scalar t.kt)])
    (r := some t.c.eT) (ls := [u32L "_idx", u32L "_it", u32L "_bd", Thash.bucketsL t.c "_b", ptrL "_e" t.c.elem])
    (body := t.findSS) rfl (by
      intro ld hld
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := [kv]) rfl
  generalize hloc : frameOfV t.c o [("key", .scalar t.kt)] [kv]
    [u32L "_idx", u32L "_it", u32L "_bd", Thash.bucketsL t.c "_b", ptrL "_e" t.c.elem] = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by rw [← hloc]; th_get hown
  have hkey : loc0.get? "key" = some kv := by rw [← hloc]; th_get hown
  have hidx : (loc0.get? "_idx").isSome := by rw [← hloc]; th_get hown
  have hit : (loc0.get? "_it").isSome := by rw [← hloc]; th_get hown
  have hbd : (loc0.get? "_bd").isSome := by rw [← hloc]; th_get hown
  have hb0 : (loc0.get? "_b").isSome := by rw [← hloc]; th_get hown
  have he0 : (loc0.get? "_e").isSome := by rw [← hloc]; th_get hown
  have hkS : (decKey t.kt (some kv)).isSome := by rw [hk]; rfl
  refine callAt_val hlk hfr t.find_body ?_
  simp only [findSS]
  have hz : evalExpr (m.toStore loc0) (eq (t.c.rpf "buckets_n") (u32l 0)) = .ok (.bool (UInt32.ofNat nb == 0)) :=
    ev_bin_ok (by decide) (by decide) (ev_pq hpar hbN) rfl rfl
  rcases hcase with ⟨rfl, -, rfl⟩ | ⟨⟨j, hj2, hj30, rfl⟩, b, hbE, hbk, -, -⟩
  · -- no buckets: no rows
    have hrs : rs = [] := (List.Perm.nil_eq hperm).symm
    subst hrs
    refine ex_when hz ?_
    exact ex_ret (x_ret_some rfl) ⟨rfl, rfl⟩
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
  refine ex_call_to (d := d) hidx (args1 (ev_var hkey)) (hash_call hlkH hkS m d) ?_
  generalize hl1 : loc0.set "_idx" (.u32 (hashV kv)) = loc1
  have h1idx : loc1.get? "_idx" = some (.u32 (hashV kv)) := by
    rw [← hl1, Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hidx; rw [hw]; rfl
  have h1 : ∀ y, y ≠ "_idx" → loc1.get? y = loc0.get? y := fun y hy => by rw [← hl1, Env.get?_set_ne _ hy]
  -- the bucket
  let idx : UInt32 := hashV kv &&& (UInt32.ofNat (2 ^ j) - 1)
  have hidxN : idx.toNat = (hashV kv).toNat % 2 ^ j := band_mask _ hj30
  refine s_var (w := .u32 idx) (by rw [h1idx]; rfl)
    (ev_bin_ok (by decide) (by decide) (ev_var h1idx)
      (ev_bin_ok (by decide) (by decide) (ev_pq (by rw [h1 _ (by decide)]; exact hpar) hbN) rfl rfl) rfl) ?_
  generalize hl2 : loc1.set "_idx" (.u32 idx) = loc2
  have h2idx : loc2.get? "_idx" = some (.u32 idx) := by rw [← hl2, Env.get?_set_self, h1idx]; rfl
  have h2 : ∀ y, y ≠ "_idx" → loc2.get? y = loc0.get? y := fun y hy => by rw [← hl2, Env.get?_set_ne _ hy, h1 _ hy]
  refine s_var (w := .ptr ⟨.blk b, []⟩) (by rw [h2 _ (by decide)]; exact hb0)
    (ev_pq (by rw [h2 _ (by decide)]; exact hpar) hbE) ?_
  generalize hl3 : loc2.set "_b" (.ptr ⟨.blk b, []⟩) = loc3
  have h3b : loc3.get? "_b" = some (.ptr ⟨.blk b, []⟩) := by
    rw [← hl3, Env.get?_set_self, h2 _ (by decide)]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hb0; rw [hw]; rfl
  have h3 : ∀ y, y ≠ "_b" → loc3.get? y = loc2.get? y := fun y hy => by rw [← hl3, Env.get?_set_ne _ hy]
  let i := (hashV kv).toNat % 2 ^ j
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
  have hlen1 : (UInt32.ofNat rs.length + 1).toNat = rs.length + 1 := by
    rw [UInt32.toNat_add, UInt32.toNat_ofNat']; simp; omega
  refine s_var (w := .u32 (UInt32.ofNat rs.length + 1)) (by rw [h4 _ (by decide), h3 _ (by decide), h2 _ (by decide)]; exact hbd)
    (ev_bin_ok (by decide) (by decide)
      (ev_pq (by rw [h4 _ (by decide), h3 _ (by decide), h2 _ (by decide)]; exact hpar) hcnt) rfl rfl) ?_
  generalize hl5 : loc4.set "_bd" (.u32 (UInt32.ofNat rs.length + 1)) = loc5
  have h5 : ∀ y, y ≠ "_bd" → loc5.get? y = loc4.get? y := fun y hy => by rw [← hl5, Env.get?_set_ne _ hy]
  have h5bd : loc5.get? "_bd" = some (.u32 (UInt32.ofNat rs.length + 1)) := by
    rw [← hl5, Env.get?_set_self, h4 _ (by decide), h3 _ (by decide), h2 _ (by decide)]
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hbd; rw [hw]; rfl
  -- the walk
  have hchc := (hchs i hi).1
  have hplc := (hchs i hi).2
  have hchlen := chain_length hperm hi
  let I : Nat → CSubset.Store → Prop := fun n σ => ∃ pre suf loc, ch = pre ++ suf ∧ pre.length = n ∧
    (∀ r ∈ pre, t.keyN m r ≠ some k) ∧ Chain m t.nx suf.head? suf ∧ σ = m.toStore loc ∧
    loc.get? "_e" = some (encPtr suf.head?) ∧ loc.get? "key" = some kv ∧ (loc.get? "_it").isSome
  let E : CSubset.Store → Prop := fun σ => ∃ pre suf loc, ch = pre ++ suf ∧ (∀ r ∈ pre, t.keyN m r ≠ some k) ∧
    (suf = [] ∨ ∃ r rest, suf = r :: rest ∧ t.keyN m r = some k) ∧ σ = m.toStore loc ∧
    loc.get? "_e" = some (encPtr suf.head?)
  refine ex_forW_inv (n := rs.length + 1) (by rw [evalIndex_var h5bd, hlen1]) I E ?_ ?_
    ⟨[], ch, loc5, rfl, rfl, fun _ h => by simp at h, hchc, rfl, by rw [h5 _ (by decide)]; exact h4e,
      by rw [h5 _ (by decide), h4 _ (by decide), h3 _ (by decide), h2 _ (by decide)]; exact hkey,
      by rw [h5 _ (by decide), h4 _ (by decide), h3 _ (by decide), h2 _ (by decide)]; exact hit⟩ ?_
  · rintro n σ hn ⟨pre, suf, loc, hch, hpl, hpre, hsuf, rfl, he, hkey', hit'⟩
    rw [toStore_setLocal]
    have he' : (loc.set "_it" (.u32 (UInt32.ofNat n))).get? "_e" = some (encPtr suf.head?) := by
      rw [Env.get?_set_ne _ (by decide)]; exact he
    have hkey'' : (loc.set "_it" (.u32 (UInt32.ofNat n))).get? "key" = some kv := by
      rw [Env.get?_set_ne _ (by decide)]; exact hkey'
    cases suf with
    | nil =>
      refine Or.inl ⟨ev_land_false (RbtreeC.ev_ne_null_ptr he' _), pre, [], _, hch, hpre, Or.inl rfl, rfl, he'⟩
    | cons r rest =>
      obtain ⟨-, nr, hnx, hrest⟩ := hsuf
      have hrc : r ∈ ch := by rw [hch]; simp
      obtain ⟨kvr, hkr, hdr, -, -⟩ := hplc r hrc
      obtain ⟨kr, hkr'⟩ := Option.isSome_iff_exists.mp hdr
      have hkeyr : t.keyN m r = some kr := by unfold keyN; rw [hkr]; exact hkr'
      have hg : evalExpr (m.toStore (loc.set "_it" (.u32 (UInt32.ofNat n))))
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
  · rintro σ ⟨pre, suf, loc, hch, hpl, -, -, -, -, -, -⟩
    exfalso
    have : pre.length ≤ ch.length := by rw [hch]; simp
    have h2 : ch.length ≤ rs.length := hchlen
    omega
  · rintro σ' ⟨pre, suf, loc, hch, hpre, hsuf, rfl, he⟩
    refine ex_ret (x_ret_some (ev_var he)) ⟨rfl, ?_⟩
    show some (encPtr suf.head?) = some (encPtr (rs.find? (fun r => t.keyN m r == some k)))
    rcases hsuf with rfl | ⟨r, rest, rfl, hkr⟩
    · rw [find_none (fun r hr hkr => ?_)]
      · rfl
      · have hrc := t.key_chain hperm (fun i h => (hchs i h).2) hk hr hkr hi
        have : r ∈ pre := by
          have := hrc; simp only [ch] at hch; rw [hch] at this; simpa using this
        exact hpre r this hkr
    · have hrc : r ∈ ch := by rw [hch]; simp
      rw [find_unique hkeys (chain_mem hperm hi hrc) hkr]; rfl

end Th

end Amcc.Gen.ThashC
