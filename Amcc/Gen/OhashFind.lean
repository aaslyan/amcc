import Amcc.Gen.OhashProbe

/-!
# The open `Thash`: `Find`, `N`, `InHashQ`, and what the representation reads

* `find_spec`: `Find(key)` hashes the key and runs the probe
  (`OhashProbe.probe_loop`) from its home slot; it returns the row of `rs`
  with the key, or `NULL` when none has it — the probe stops at an empty
  slot only when no row has the key (the table's probe contiguity).
* `n_spec`, `inHashQ_spec`, as for the chained table.
* `rep_frame`: `Rep` reads only `repFp` — the owner's three fields, the rows'
  key, stored hash and flag, and the slot array — so anything keeping those
  keeps it (fact 5, the frame).
* The small facts of `Rep` the other proofs use (`rep_cnt`, `rep_rows`,
  `rep_nodup`, `rep_sep`).
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.OhashC

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.RbtreeC (encPtr decKey key_eq)
open Amcc.Gen.Rbtree (SepOn)
open Amcc.Gen.ThashC (hashV band_mask hash_call find_unique find_none)
open Amcc.Gen.Ohash (wrap dist slot HashOK)

namespace Oh

variable (t : Oh)

/-! ## What `Rep` says -/

theorem rep_cnt {m : Mem} {o : Path} {rs : List Path} (hr : t.Rep m o rs) :
    rdP m o t.cnt = some (.u32 (UInt32.ofNat rs.length)) := by
  obtain ⟨_, _, _, h, -⟩ := hr; exact h

theorem rep_rows {m : Mem} {o : Path} {rs : List Path} (hr : t.Rep m o rs) : ∀ r ∈ rs, t.Row m r := by
  obtain ⟨_, _, _, _, _, h, -⟩ := hr; exact h

theorem rep_nodup {m : Mem} {o : Path} {rs : List Path} (hr : t.Rep m o rs) : rs.Nodup := by
  obtain ⟨_, _, _, _, hcase, -⟩ := hr
  rcases hcase with ⟨-, -, rfl⟩ | ⟨-, b, -, -, -, -, -, -, hok⟩
  · exact List.nodup_nil
  · exact hok.nodup

theorem rep_keys {m : Mem} {o : Path} {rs : List Path} (hr : t.Rep m o rs) :
    rs.Pairwise (fun a b => t.keyN m a ≠ t.keyN m b) := by
  obtain ⟨_, _, _, _, _, _, h, -⟩ := hr; exact h

theorem rep_sep {m : Mem} {o : Path} {rs : List Path} (hr : t.Rep m o rs) : SepOn o rs := by
  obtain ⟨_, _, _, _, _, _, _, h, -⟩ := hr; exact h

theorem rep_len {m : Mem} {o : Path} {rs : List Path} (hr : t.Rep m o rs) : rs.length + 2 < 2 ^ 29 := by
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ := hr; exact h

/-- A row of the set: its key decodes, its stored hash is its key's, its flag is set. -/
theorem rep_key {m : Mem} {o : Path} {rs : List Path} (hr : t.Rep m o rs) {r : Path} (hrr : r ∈ rs) :
    ∃ kv, rdP m r t.key = some kv ∧ (decKey t.kt (some kv)).isSome ∧ rdP m r t.hv = some (.u32 (hashV kv)) :=
  (t.rep_rows hr r hrr).2

theorem rep_inl {m : Mem} {o : Path} {rs : List Path} (hr : t.Rep m o rs) {r : Path} (hrr : r ∈ rs) :
    rdP m r t.inl = some (.bool true) :=
  (t.rep_rows hr r hrr).1

/-! ## The frame -/

/-- **`Rep` is kept by anything that keeps what it reads.** -/
theorem rep_frame {m m' : Mem} {o : Path} {rs : List Path} (hr : t.Rep m o rs)
    (hag : ∀ r, t.repFp m o rs r → readMem m' r = readMem m r) : t.Rep m' o rs := by
  obtain ⟨S, T, hsN, hcnt, hcase, hrows, hkeys, hsep, hlen⟩ := hr
  have hO : ∀ f, f ∈ t.parFields → rdP m' o f = rdP m o f := fun f hf => hag _ (Or.inl ⟨f, hf, rfl⟩)
  have hR : ∀ x ∈ rs, ∀ f, f ∈ t.rowFields → rdP m' x f = rdP m x f :=
    fun x hx f hf => hag _ (Or.inr (Or.inl ⟨x, f, hx, hf, rfl⟩))
  have hkey : ∀ x ∈ rs, t.keyN m' x = t.keyN m x := fun x hx => by
    unfold keyN; rw [hR x hx t.key (by simp [rowFields])]
  have hhv : ∀ x ∈ rs, t.hvN m' x = t.hvN m x := fun x hx => by
    unfold hvN; rw [hR x hx t.hv (by simp [rowFields])]
  refine ⟨S, T, by rw [hO _ (by simp [parFields])]; exact hsN, by rw [hO _ (by simp [parFields])]; exact hcnt, ?_,
    fun r hr' => ?_, hkeys.imp_of_mem (fun {a b} ha hb hne => by rw [hkey a ha, hkey b hb]; exact hne), hsep, hlen⟩
  · rcases hcase with ⟨h1, h2, h3⟩ | ⟨hpow, b, hsE, hTl, hT, hsl, hob, hrb, hok⟩
    · exact Or.inl ⟨h1, by rw [hO _ (by simp [parFields])]; exact h2, h3⟩
    · have hB : ∀ P : Path, P.root = .blk b → readMem m' P = readMem m P := fun P hP => by
        obtain ⟨r0, s0⟩ := P; simp only at hP; subst hP
        exact hag _ (Or.inr (Or.inr ⟨b, hsE, s0, rfl⟩))
      refine Or.inr ⟨hpow, b, by rw [hO _ (by simp [parFields])]; exact hsE, hTl, fun i hi => ?_,
        hsl.keep (hB _ rfl), hob, hrb, hok.congr (fun a ha => hhv a ha)⟩
      obtain ⟨h1, h2, hc, h3, h4⟩ := hT i hi
      have e1 : readMem m' (slotP b i) = readMem m (slotP b i) := hB _ rfl
      have e2 : rdP m' (slotP b i) Ohash.rowF = rdP m (slotP b i) Ohash.rowF := hB _ rfl
      have e3 : rdP m' (slotP b i) Ohash.hcF = rdP m (slotP b i) Ohash.hcF := hB _ rfl
      refine ⟨by rw [e1]; exact h1, by rw [e2]; exact h2, hc, by rw [e3]; exact h3, fun a ha => ?_⟩
      rw [h4 a ha, hhv a (hok.mem.mpr ⟨i, ha⟩)]
  · obtain ⟨h1, kv, h2, h3, h4⟩ := hrows r hr'
    exact ⟨by rw [hR r hr' _ (by simp [rowFields])]; exact h1, kv, by rw [hR r hr' _ (by simp [rowFields])]; exact h2,
      h3, by rw [hR r hr' _ (by simp [rowFields])]; exact h4⟩

/-! ## `Find` -/

/-- `Find`'s statements. -/
def findSS : List Stmt :=
    [ when (eq (t.c.rpf "slots_n") (u32l 0)) [ret t.c.enul]
    , callTo "_h" (t.c.fn "Hash") [rv "key"]
    , set (lv "_m") (sub (t.c.rpf "slots_n") (u32l 1))
    , set (lv "_s") (t.c.rpf "slots")
    , set (lv "_i") (.bin .band (rv "_h") (rv "_m"))
    , set (lv "_e") (.rd (Ohash.rowAt "_s" "_i"))
    , set (lv "_bd") (add (t.c.rpf "n") (u32l 1))
    , loopW "_it" (.var "_bd") (Ohash.probeG t.c t.key "_h" (rv "key")) Ohash.stepSS
    , ret (rv "_e") ]

theorem find_body : (Ohash.findDef t.c t.key t.kt).body = Stmt.block t.findSS := rfl

/-- **`Find(o, kv)`**: the row of `rs` whose key is `k`, or `NULL` if none;
nothing is written. -/
theorem find_spec {p : Program} (hlk : lookupFun p (t.c.fn "Find") = .ok (Ohash.findDef t.c t.key t.kt))
    (hlkH : lookupFun p (t.c.fn "Hash") = .ok (Thash.hashDef t.c t.kt))
    {m : Mem} {o : Path} {rs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs)
    {kv : Value} {k : Nat} (hk : decKey t.kt (some kv) = some k) (d : Nat) :
    callAt p (d + 1) m (t.c.fn "Find") (argsV t.c o ++ [kv]) =
      .ok (m, some (encPtr (rs.find? (fun r => t.keyN m r == some k)))) := by
  have hg := t.rep_glob hr hown
  obtain ⟨S, T, hsN, hcnt, hcase, hrows, hkeys, hsep, hlen⟩ := hr
  have hfr := frame_fnPV (c := t.c) (m := m) hown hg (op := "Find") (ps := [("key", .scalar t.kt)])
    (r := some t.c.eT)
    (ls := [u32L "_h", u32L "_m", u32L "_i", u32L "_it", u32L "_bd", Ohash.slotsL t.c "_s", ptrL "_e" t.c.elem])
    (body := t.findSS) rfl (by
      intro ld hld
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := [kv]) rfl
  generalize hloc : frameOfV t.c o [("key", .scalar t.kt)] [kv]
    [u32L "_h", u32L "_m", u32L "_i", u32L "_it", u32L "_bd", Ohash.slotsL t.c "_s", ptrL "_e" t.c.elem] = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by rw [← hloc]; oh_get hown
  have hkey : loc0.get? "key" = some kv := by rw [← hloc]; oh_get hown
  have hh0 : (loc0.get? "_h").isSome := by rw [← hloc]; oh_get hown
  have hm0 : (loc0.get? "_m").isSome := by rw [← hloc]; oh_get hown
  have hi0 : (loc0.get? "_i").isSome := by rw [← hloc]; oh_get hown
  have hbd0 : (loc0.get? "_bd").isSome := by rw [← hloc]; oh_get hown
  have hs0 : (loc0.get? "_s").isSome := by rw [← hloc]; oh_get hown
  have he0 : (loc0.get? "_e").isSome := by rw [← hloc]; oh_get hown
  have hkS : (decKey t.kt (some kv)).isSome := by rw [hk]; rfl
  refine callAt_val hlk hfr t.find_body ?_
  simp only [findSS]
  have hz : evalExpr (m.toStore loc0) (eq (t.c.rpf "slots_n") (u32l 0)) = .ok (.bool (UInt32.ofNat S == 0)) :=
    ev_bin_ok (by decide) (by decide) (ev_pq hpar hsN) rfl rfl
  rcases hcase with ⟨rfl, -, rfl⟩ | ⟨⟨j, hj2, hj30, rfl⟩, b, hsE, hTl, hT, -, -, -, hok⟩
  · -- no slots: no rows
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
  -- the hash
  refine ex_call_to (d := d) hh0 (args1 (ev_var hkey)) (hash_call hlkH hkS m d) ?_
  generalize hl1 : loc0.set "_h" (.u32 (hashV kv)) = loc1
  have h1 : ∀ y, y ≠ "_h" → loc1.get? y = loc0.get? y := fun y hy => by rw [← hl1, Env.get?_set_ne _ hy]
  have h1h : loc1.get? "_h" = some (.u32 (hashV kv)) := by
    rw [← hl1, Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hh0; rw [hw]; rfl
  -- the mask
  refine s_var (w := .u32 (UInt32.ofNat (2 ^ j) - 1)) (by rw [h1 _ (by decide)]; exact hm0)
    (ev_bin_ok (by decide) (by decide) (ev_pq (by rw [h1 _ (by decide)]; exact hpar) hsN) rfl rfl) ?_
  generalize hl2 : loc1.set "_m" (.u32 (UInt32.ofNat (2 ^ j) - 1)) = loc2
  have h2 : ∀ y, y ≠ "_m" → loc2.get? y = loc1.get? y := fun y hy => by rw [← hl2, Env.get?_set_ne _ hy]
  have h2m : loc2.get? "_m" = some (.u32 (UInt32.ofNat (2 ^ j) - 1)) := by
    rw [← hl2, Env.get?_set_self, h1 _ (by decide)]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hm0; rw [hw]; rfl
  -- the slots
  refine s_var (w := .ptr ⟨.blk b, []⟩) (by rw [h2 _ (by decide), h1 _ (by decide)]; exact hs0)
    (ev_pq (by rw [h2 _ (by decide), h1 _ (by decide)]; exact hpar) hsE) ?_
  generalize hl3 : loc2.set "_s" (.ptr ⟨.blk b, []⟩) = loc3
  have h3 : ∀ y, y ≠ "_s" → loc3.get? y = loc2.get? y := fun y hy => by rw [← hl3, Env.get?_set_ne _ hy]
  have h3s : loc3.get? "_s" = some (.ptr ⟨.blk b, []⟩) := by
    rw [← hl3, Env.get?_set_self, h2 _ (by decide), h1 _ (by decide)]
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hs0; rw [hw]; rfl
  -- the home slot
  let i0 : UInt32 := hashV kv &&& (UInt32.ofNat (2 ^ j) - 1)
  have hi0N : i0.toNat = (hashV kv).toNat % 2 ^ j := band_mask _ hj30
  refine s_var (w := .u32 i0) (by rw [h3 _ (by decide), h2 _ (by decide), h1 _ (by decide)]; exact hi0)
    (ev_bin_ok (by decide) (by decide) (ev_var (by rw [h3 _ (by decide), h2 _ (by decide)]; exact h1h))
      (ev_var (by rw [h3 _ (by decide)]; exact h2m)) rfl) ?_
  generalize hl4 : loc3.set "_i" (.u32 i0) = loc4
  have h4 : ∀ y, y ≠ "_i" → loc4.get? y = loc3.get? y := fun y hy => by rw [← hl4, Env.get?_set_ne _ hy]
  have h4i : loc4.get? "_i" = some (.u32 i0) := by
    rw [← hl4, Env.get?_set_self, h3 _ (by decide), h2 _ (by decide), h1 _ (by decide)]
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hi0; rw [hw]; rfl
  have hi0l : i0.toNat < T.length := by rw [hTl, hi0N]; exact Nat.mod_lt _ hpos
  obtain ⟨-, hrow0, -⟩ := hT _ hi0l
  refine s_var (w := encPtr (slot T i0.toNat))
    (by rw [h4 _ (by decide), h3 _ (by decide), h2 _ (by decide), h1 _ (by decide)]; exact he0)
    (ev_slot Ohash.rowF (by rw [h4 _ (by decide)]; exact h3s) h4i hrow0) ?_
  generalize hl5 : loc4.set "_e" (encPtr (slot T i0.toNat)) = loc5
  have h5 : ∀ y, y ≠ "_e" → loc5.get? y = loc4.get? y := fun y hy => by rw [← hl5, Env.get?_set_ne _ hy]
  have h5e : loc5.get? "_e" = some (encPtr (slot T i0.toNat)) := by
    rw [← hl5, Env.get?_set_self, h4 _ (by decide), h3 _ (by decide), h2 _ (by decide), h1 _ (by decide)]
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp he0; rw [hw]; rfl
  refine s_var (w := .u32 (UInt32.ofNat rs.length + 1))
    (by rw [h5 _ (by decide), h4 _ (by decide), h3 _ (by decide), h2 _ (by decide), h1 _ (by decide)]; exact hbd0)
    (ev_bin_ok (by decide) (by decide)
      (ev_pq (by rw [h5 _ (by decide), h4 _ (by decide), h3 _ (by decide), h2 _ (by decide), h1 _ (by decide)]; exact hpar)
        hcnt) rfl rfl) ?_
  generalize hl6 : loc5.set "_bd" (.u32 (UInt32.ofNat rs.length + 1)) = loc6
  have h6 : ∀ y, y ≠ "_bd" → loc6.get? y = loc5.get? y := fun y hy => by rw [← hl6, Env.get?_set_ne _ hy]
  have h6bd : loc6.get? "_bd" = some (.u32 (UInt32.ofNat rs.length + 1)) := by
    rw [← hl6, Env.get?_set_self, h5 _ (by decide), h4 _ (by decide), h3 _ (by decide), h2 _ (by decide),
      h1 _ (by decide)]
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hbd0; rw [hw]; rfl
  -- the probe
  refine t.probe_loop hT hTl (by omega) hj30 hok hrows hk
    (by rw [h6 _ (by decide), h5 _ (by decide), h4 _ (by decide)]; exact h3s)
    (by rw [h6 _ (by decide), h5 _ (by decide), h4 _ (by decide), h3 _ (by decide)]; exact h2m)
    (by rw [h6 _ (by decide), h5 _ (by decide), h4 _ (by decide), h3 _ (by decide), h2 _ (by decide)]; exact h1h)
    (by rw [h6 _ (by decide), h5 _ (by decide)]; exact h4i) hi0N
    (by rw [h6 _ (by decide)]; exact h5e) h6bd
    (fun loc hk' => ev_var (by
      rw [hk' _ (by decide) (by decide) (by decide), h6 _ (by decide), h5 _ (by decide), h4 _ (by decide),
        h3 _ (by decide), h2 _ (by decide), h1 _ (by decide)]; exact hkey))
    (fun loc u r _ _ _ he hsome hnone => ?_)
  refine ex_ret (x_ret_some (ev_var he)) ⟨rfl, ?_⟩
  show some (encPtr r) = some (encPtr (rs.find? (fun r => t.keyN m r == some k)))
  cases r with
  | none => rw [find_none (hnone rfl).1]
  | some a =>
    obtain ⟨ha, hka, -⟩ := hsome a rfl
    rw [find_unique hkeys ha hka]

/-! ## `N`, `InHashQ` -/

/-- **`N(o)`**: the number of rows. -/
theorem n_spec {p : Program} (hlk : lookupFun p (t.c.fn "N") = .ok (Ohash.nDef t.c))
    {m : Mem} {o : Path} {rs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (d : Nat) :
    callAt p d m (t.c.fn "N") (argsV t.c o) = .ok (m, some (.u32 (UInt32.ofNat rs.length))) := by
  obtain ⟨loc, hfr, hpar⟩ := reader_frame (c := t.c) hown (t.rep_glob hr hown) (op := "N") (r := some (.scalar .u32))
    (body := [ret (t.c.rpf "n")]) rfl
  exact callAt_ret_read hlk hfr rfl (ev_pq hpar (t.rep_cnt hr)) d

/-- **`InHashQ(q)`**, `q` in the set: `true`. -/
theorem inHashQ_spec {p : Program} (hlk : lookupFun p (t.c.fn "InHashQ") = .ok (Ohash.inHashQDef t.c))
    {m : Mem} {o : Path} {rs : List Path} (hr : t.Rep m o rs) {q : Path} (hq : q ∈ rs) (d : Nat) :
    callAt p d m (t.c.fn "InHashQ") [.ptr q] = .ok (m, some (.bool true)) :=
  callAt_ret_read hlk row_frame rfl (ev_pq rfl (t.rep_inl hr hq)) d

end Oh

end Amcc.Gen.OhashC
