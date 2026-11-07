import Amcc.Gen.Cascdel
import Amcc.Gen.LlistProof
import Amcc.Gen.PtraryC
import Amcc.Gen.ThashFind
import Amcc.Gen.PtrIx

/-!
# `Cascdel`, proved (card `cascdel`)

What `Delete` does to the database depends on every index of the element
(`Delete.delete_spec`), so each theorem takes it as a hypothesis on an
invariant `I` of the client's choosing, as `Lary.removeAll_after` takes
`Unxref`'s: `I m xs` says (at least) that the index holds `xs`, and
`Delete` of the row the cascade picks next, from any memory with `I m xs`,
returns with `I` of the index without that row. Then `Cascdel` returns with
`I m' []`: every row went to `Delete`, and the index is empty.

* `llist_after`: the head, `xs.tail`;
* `ptrary_after`: the last row, `xs.dropLast`;
* `thash_after`: a bucket's head, `rs.erase q`; the hypothesis also keeps the
  bucket count, the bucket block and the rows' stored hashes as they were
  (`Remove` writes none of them), which places every remaining row in a
  bucket the walk has not passed.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.Cascdel

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen

/-! ## `Llist` -/

section llist

variable {c : FieldCtx} {del : Ident}

theorem llistDef_body : (llistDef c del).body = Stmt.block
    [set (lv "_k") (c.rpf "n"),
     .forN "_i" (.var "_k") (blk [callTo "_r" (c.fn "First") c.args, call del [rv "_r"]])] := rfl

/-- **`Cascdel()` of a `Llist`**: given that `Delete` of the head takes it
off (`I m (q :: qs)` to `I m' qs`), every row goes and the list is empty. -/
theorem llist_after {p : Program}
    (hlk : lookupFun p (c.fn "Cascdel") = .ok (llistDef c del))
    (hlkF : lookupFun p (c.fn "First") = .ok (Llist.firstDef c))
    {o : Path} (hown : OwnerAt c o) {d : Nat}
    (I : Mem → List Path → Prop) (hI : ∀ m qs, I m qs → Llist.Rep c m o qs)
    (hD : ∀ m q qs, I m (q :: qs) → ∃ m', callAt p d m del [.ptr q] = .ok (m', none) ∧ I m' qs)
    {m : Mem} {qs : List Path} (h0 : I m qs) (hlen : qs.length < 2 ^ 32) :
    ∃ m', callAt p (d + 1) m (c.fn "Cascdel") (argsV c o) = .ok (m', none) ∧ I m' [] := by
  obtain ⟨s, hc, he, -⟩ := hI m qs h0
  have hfr := frame_fnPV (c := c) (m := m) hown (he.glob hown) (op := "Cascdel") (ps := [])
    (r := none) (ls := [u32L "_k", u32L "_i", ptrL "_r" c.elem])
    (body := [set (lv "_k") (c.rpf "n"),
      .forN "_i" (.var "_k") (blk [callTo "_r" (c.fn "First") c.args, call del [rv "_r"]])])
    rfl (by
      intro ld hld
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := []) rfl
  rw [List.append_nil] at hfr
  generalize hloc : frameOfV c o [] [] [u32L "_k", u32L "_i", ptrL "_r" c.elem] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have hk : (loc.get? "_k").isSome := by rw [← hloc]; frame_get hown
  have hr0 : (loc.get? "_r").isSome := by rw [← hloc]; frame_get hown
  have hn : rdP m o (c.pfN "n") = some (.u32 (UInt32.ofNat qs.length)) := by
    rw [he.1.2.2, ← Llist.vlens_par, hc.count]
  let n := qs.length
  have hnk : (UInt32.ofNat n).toNat = n := by
    rw [UInt32.toNat_ofNat_of_lt' (by rw [show UInt32.size = 2 ^ 32 from rfl]; omega)]
  let J : Nat → CSubset.Store → Prop := fun i σ => ∃ mi l, σ = mi.toStore l ∧
    l.get? "parent" = some (.ptr o) ∧ (l.get? "_r").isSome ∧ I mi (qs.drop i)
  have hk1 : (loc.set "_k" (.u32 (UInt32.ofNat n))).get? "_k" = some (.u32 (UInt32.ofNat n)) := by
    obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hk
    rw [Env.get?_set_self, hv0]; rfl
  refine callAt_none (P := fun m' => I m' []) hlk hfr llistDef_body ?_
  refine s_var hk (ev_pq hpar hn) ?_
  refine ex_forN_inv (evalIndex_var hk1) J (fun i σ hi hJ => ?_) ?_ (fun σ' hJ => ?_)
  · obtain ⟨mi, l, rfl, hpl, hrl, hIi⟩ := hJ
    rw [toStore_setLocal]
    have hpl' : (l.set "_i" (.u32 (UInt32.ofNat i))).get? "parent" = some (.ptr o) := by
      rw [Env.get?_set_ne _ (by decide)]; exact hpl
    have hrl' : ((l.set "_i" (.u32 (UInt32.ofNat i))).get? "_r").isSome := get?_set_isSome hrl
    rw [hnk] at hi
    obtain ⟨q, rest, hqr⟩ : ∃ q rest, qs.drop i = q :: rest :=
      List.exists_cons_of_ne_nil (by simp; omega)
    rw [hqr] at hIi
    have hF := Llist.rep_first hlkF hown (hI _ _ hIi) d
    rw [List.head?_cons] at hF
    refine ex_call_to hrl' (Llist.args_own (fun _ => hpl')) hF ?_
    obtain ⟨m1, hc1, hI1⟩ := hD mi q rest hIi
    have hrq : ((l.set "_i" (.u32 (UInt32.ofNat i))).set "_r" (Llist.encP (some q))).get? "_r" =
        some (.ptr q) := by
      rw [Env.get?_set_self]
      obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hrl'; rw [hv0]; rfl
    refine ex_call (args1 (ev_var hrq)) hc1 (ex_nil ⟨rfl, m1, _, rfl, ?_, ?_, ?_⟩)
    · rw [Env.get?_set_ne _ (by decide)]; exact hpl'
    · rw [hrq]; rfl
    · rw [← List.tail_drop, hqr]; exact hI1
  · exact ⟨m, _, rfl, by rw [Env.get?_set_ne _ (by decide)]; exact hpar, get?_set_isSome hr0, by simpa using h0⟩
  · obtain ⟨mi, l, rfl, -, -, hIi⟩ := hJ
    rw [hnk, List.drop_length] at hIi
    rw [toStore_setLocal]
    exact ex_nil ⟨rfl, hIi⟩

end llist

/-! ## `Ptrary` -/

section ptrary

variable {t : PtraryC.Pa} {del : Ident}

theorem ptraryDef_body : (ptraryDef t.c del).body = Stmt.block
    [set (lv "_k") (t.c.rpf "n"),
     .forN "_i" (.var "_k") (blk [callTo "_r" (t.c.fn "qLast") t.c.args, call del [rv "_r"]])] := rfl

/-- **`Cascdel()` of a `Ptrary`**: given that `Delete` of the last row takes
it out (`I m A` to `I m' A.dropLast`), every row goes, last to first, and
the array is empty. -/
theorem ptrary_after {p : Program}
    (hlk : lookupFun p (t.c.fn "Cascdel") = .ok (ptraryDef t.c del))
    (hlkL : lookupFun p (t.c.fn "qLast") = .ok (Ptrary.qLastDef t.c))
    {o : Path} (hown : OwnerAt t.c o) {d : Nat}
    (I : Mem → List Path → Prop) (hI : ∀ m A, I m A → t.Rep m o A)
    (hD : ∀ m A (h : A ≠ []), I m A → ∃ m', callAt p d m del [.ptr (A.getLast h)] = .ok (m', none) ∧
      I m' A.dropLast)
    {m : Mem} {A : List Path} (h0 : I m A) :
    ∃ m', callAt p (d + 1) m (t.c.fn "Cascdel") (argsV t.c o) = .ok (m', none) ∧ I m' [] := by
  have hr := hI m A h0
  have hfr := frame_fnPV (c := t.c) (m := m) hown (t.rep_glob hr hown) (op := "Cascdel") (ps := [])
    (r := none) (ls := [u32L "_k", u32L "_i", ptrL "_r" t.c.elem])
    (body := [set (lv "_k") (t.c.rpf "n"),
      .forN "_i" (.var "_k") (blk [callTo "_r" (t.c.fn "qLast") t.c.args, call del [rv "_r"]])])
    rfl (by
      intro ld hld
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := []) rfl
  rw [List.append_nil] at hfr
  generalize hloc : frameOfV t.c o [] [] [u32L "_k", u32L "_i", ptrL "_r" t.c.elem] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have hk : (loc.get? "_k").isSome := by rw [← hloc]; frame_get hown
  have hr0 : (loc.get? "_r").isSome := by rw [← hloc]; frame_get hown
  let n := A.length
  have hnk : (UInt32.ofNat n).toNat = n := by
    have := t.rep_len hr
    rw [UInt32.toNat_ofNat_of_lt' (by rw [show UInt32.size = 2 ^ 32 from rfl]; omega)]
  let J : Nat → CSubset.Store → Prop := fun i σ => ∃ mi l A', σ = mi.toStore l ∧
    l.get? "parent" = some (.ptr o) ∧ (l.get? "_r").isSome ∧ I mi A' ∧ A'.length + i = n
  have hk1 : (loc.set "_k" (.u32 (UInt32.ofNat n))).get? "_k" = some (.u32 (UInt32.ofNat n)) := by
    obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hk
    rw [Env.get?_set_self, hv0]; rfl
  refine callAt_none (P := fun m' => I m' []) hlk hfr ptraryDef_body ?_
  refine s_var hk (ev_pq hpar (t.rep_n hr)) ?_
  refine ex_forN_inv (evalIndex_var hk1) J (fun i σ hi hJ => ?_) ?_ (fun σ' hJ => ?_)
  · obtain ⟨mi, l, A', rfl, hpl, hrl, hIi, hlen⟩ := hJ
    rw [toStore_setLocal]
    have hpl' : (l.set "_i" (.u32 (UInt32.ofNat i))).get? "parent" = some (.ptr o) := by
      rw [Env.get?_set_ne _ (by decide)]; exact hpl
    have hrl' : ((l.set "_i" (.u32 (UInt32.ofNat i))).get? "_r").isSome := get?_set_isSome hrl
    rw [hnk] at hi
    have hne : A' ≠ [] := fun e => by subst e; simp at hlen; omega
    have hL := t.qLast_spec hlkL hown (hI _ _ hIi) hne d
    refine ex_call_to hrl' (Llist.args_own (fun _ => hpl')) hL ?_
    obtain ⟨m1, hc1, hI1⟩ := hD mi A' hne hIi
    have hrq : ((l.set "_i" (.u32 (UInt32.ofNat i))).set "_r" (.ptr (A'.getLast hne))).get? "_r" =
        some (.ptr (A'.getLast hne)) := by
      rw [Env.get?_set_self]
      obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hrl'; rw [hv0]; rfl
    refine ex_call (args1 (ev_var hrq)) hc1 (ex_nil ⟨rfl, m1, _, A'.dropLast, rfl, ?_, ?_, hI1, ?_⟩)
    · rw [Env.get?_set_ne _ (by decide)]; exact hpl'
    · rw [hrq]; rfl
    · rw [List.length_dropLast]
      have : 0 < A'.length := List.length_pos_iff.mpr hne
      omega
  · exact ⟨m, _, A, rfl, by rw [Env.get?_set_ne _ (by decide)]; exact hpar, get?_set_isSome hr0, h0, by simp [n]⟩
  · obtain ⟨mi, l, A', rfl, -, -, hIi, hlen⟩ := hJ
    rw [hnk] at hlen
    have he : A' = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst he
    rw [toStore_setLocal]
    exact ex_nil ⟨rfl, hIi⟩

end ptrary

/-! ## `Ptr` (card `tier3-small`) -/

section ptr

variable {c : FieldCtx} {del : Ident}

theorem ptrDef_body : (ptrDef c del).body = Stmt.block
    [set (lv "_r") (.rd (fx "parent" c.fld)), when (notNull "_r" c.elem) [call del [rv "_r"]]] := rfl

/-- **`Cascdel()` of a `Ptr` under an xref**: given that `Delete` of the row
it holds takes it out (`I m [q]` to `I m' []`), the row goes and the field
is empty. -/
theorem ptr_after {p : Program}
    (hlk : lookupFun p (c.fn "Cascdel") = .ok (ptrDef c del))
    {o : Path} (hown : OwnerAt c o) {d : Nat}
    (I : Mem → List Path → Prop) (hI : ∀ m v, I m v → Ptr.Rep c m o v)
    (hD : ∀ m q, I m [q] → ∃ m', callAt p d m del [.ptr q] = .ok (m', none) ∧ I m' [])
    {m : Mem} {v : List Path} (h0 : I m v) :
    ∃ m', callAt p (d + 1) m (c.fn "Cascdel") (argsV c o) = .ok (m', none) ∧ I m' [] := by
  have hr := hI m v h0
  have hfr := frame_fnPV (c := c) (m := m) hown (Ptr.glob_of hown hr.1) (op := "Cascdel") (ps := [])
    (r := none) (ls := [ptrL "_r" c.elem])
    (body := [set (lv "_r") (.rd (fx "parent" c.fld)), when (notNull "_r" c.elem) [call del [rv "_r"]]])
    rfl (by
      intro ld hld
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hld
      subst hld; exact Or.inr ⟨_, rfl⟩)
    (vs := []) rfl
  rw [List.append_nil] at hfr
  generalize hloc : frameOfV c o [] [] [ptrL "_r" c.elem] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have hr0 : (loc.get? "_r").isSome := by rw [← hloc]; frame_get hown
  refine callAt_none (P := fun m' => I m' []) hlk hfr ptrDef_body ?_
  refine s_var hr0 (ev_pq hpar hr.1) ?_
  have hr1 : (loc.set "_r" (Ptr.encV v)).get? "_r" = some (Ptr.encV v) := by
    obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hr0
    rw [Env.get?_set_self, hv0]; rfl
  match v, hr.2.1, h0, hr1 with
  | [], _, h0, hr1 =>
    refine ex_when ((ev_ne_null hr1 _).trans rfl) ?_
    simp only [Bool.false_eq_true, if_false, List.nil_append]
    exact ex_nil ⟨rfl, by simpa [Store.toMem_toStore] using h0⟩
  | [q], _, h0, hr1 =>
    refine ex_when ((ev_ne_null hr1 _).trans rfl) ?_
    simp only [if_true, List.nil_append]
    obtain ⟨m1, hc1, hI1⟩ := hD m q h0
    exact ex_call (args1 (ev_var hr1)) hc1 (ex_nil ⟨rfl, by simpa [Store.toMem_toStore] using hI1⟩)

end ptr

/-! ## chained `Thash` -/

section thash

open Amcc.Gen.RbtreeC (encPtr)

variable {t : ThashC.G} {del : Ident}

private theorem gss {e : Env} {x : Ident} {v : Value} (h : (e.get? x).isSome) : (e.set x v).get? x = some v := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h; rw [Env.get?_set_self, hw]; rfl

theorem thashDef_body : (thashDef t.c del).body = Stmt.block
    [ set (lv "_k") (t.c.rpf "n"), set (lv "_nb") (t.c.rpf "buckets_n"), set (lv "_a") (t.c.rpf "buckets_elems")
    , .forN "_b" (.var "_nb") (blk [loopW "_j" (.var "_k") (ne headE t.c.enul) [call del [headE]]]) ] := rfl

/-- **The buckets, seen from a later memory**: when the bucket count, the
bucket pointer and the rows' stored hashes read as at the start (`m`), the
later table's block is the start's, its chains are `nb` many, and each row
sits on the chain its starting stored hash names. -/
theorem rep_stable {m mi : Mem} {o : Path} {rsi : List Path} {nb B : Nat}
    (hbN : rdP m o t.bN = some (.u32 (UInt32.ofNat nb))) (hpow : ThashC.Th.IsPow nb)
    (hbE : rdP m o t.bE = some (.ptr ⟨.blk B, []⟩))
    (hr : t.Rep mi o rsi) (h1 : rdP mi o t.bN = rdP m o t.bN) (h2 : rdP mi o t.bE = rdP m o t.bE)
    (h3 : ∀ r ∈ rsi, rdP mi r t.hv = rdP m r t.hv) :
    ∃ chs : List (List Path), mi.hp.get? B = some (.arr (chs.map (fun ch => encPtr ch.head?))) ∧ chs.length = nb ∧
      (∀ i (h : i < chs.length), ∀ r ∈ chs[i], r ∈ rsi ∧ ∃ hh, rdP m r t.hv = some (.u32 hh) ∧ hh.toNat % nb = i) ∧
      (∀ r ∈ rsi, ∃ i, ∃ h : i < chs.length, r ∈ chs[i]) := by
  obtain ⟨nb', chs, hbN', -, hcase, hperm, -⟩ := hr
  rcases hcase with ⟨-, hnull, -⟩ | ⟨⟨j', -, hj', rfl⟩, b', hbE', ⟨hblk, hlen, hchs⟩, -, -⟩
  · rw [h2, hbE] at hnull; cases hnull
  rw [h2, hbE] at hbE'
  have hb : b' = B := by cases hbE'; rfl
  subst hb
  obtain ⟨j, -, hj, rfl⟩ := hpow
  have e1 : 2 ^ j' = 2 ^ j := by
    rw [h1, hbN] at hbN'
    have hp1 : 2 ^ j' ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hj'
    have hp2 : 2 ^ j ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hj
    exact BheapC.Bh.ofNat_inj (by omega) (by omega) (Value.u32.inj (Option.some.inj hbN')).symm
  rw [e1] at hlen hchs
  refine ⟨chs, by rw [← ThashC.readMem_root]; exact hblk, hlen, fun i h r hr => ?_, fun r hr => ThashC.Th.mem_chain hperm hr⟩
  have hrs : r ∈ rsi := ThashC.Th.chain_mem hperm h hr
  obtain ⟨k, -, hhv, hmod⟩ := (hchs i h).2 r hr
  exact ⟨hrs, _, by rw [← h3 r hrs]; exact hhv, hmod⟩

/-- **`Cascdel()` of a chained `Thash`**: given that `Delete` of any row
takes it out (`I m rs` to `I m' (rs.erase q)`) and keeps the bucket count,
the bucket pointer and the remaining rows' stored hashes as they were at the
call (`Remove` writes none of them), every row goes and the table is
empty. -/
theorem thash_after {p : Program}
    (hlk : lookupFun p (t.c.fn "Cascdel") = .ok (thashDef t.c del))
    {o : Path} (hown : OwnerAt t.c o) {d : Nat} {m : Mem}
    (I : Mem → List Path → Prop)
    (hI : ∀ m' rs, I m' rs → t.Rep m' o rs ∧ rdP m' o t.bN = rdP m o t.bN ∧ rdP m' o t.bE = rdP m o t.bE ∧
      ∀ r ∈ rs, rdP m' r t.hv = rdP m r t.hv)
    (hD : ∀ m' rs q, I m' rs → q ∈ rs → ∃ m'', callAt p d m' del [.ptr q] = .ok (m'', none) ∧ I m'' (rs.erase q))
    {rs : List Path} (h0 : I m rs) :
    ∃ m', callAt p (d + 1) m (t.c.fn "Cascdel") (argsV t.c o) = .ok (m', none) ∧ I m' [] := by
  have hr := (hI m rs h0).1
  have hg := t.rep_glob hr hown
  obtain ⟨nb, chs0, hbN, hcnt, hcase, hperm0, -, -, -, -, hlen0⟩ := hr
  have hfr := frame_fnPV (c := t.c) (m := m) hown hg (op := "Cascdel") (ps := []) (r := none)
    (ls := [u32L "_k", u32L "_nb", u32L "_b", u32L "_j", Thash.bucketsL t.c "_a"])
    (body := [ set (lv "_k") (t.c.rpf "n"), set (lv "_nb") (t.c.rpf "buckets_n"), set (lv "_a") (t.c.rpf "buckets_elems")
      , .forN "_b" (.var "_nb") (blk [loopW "_j" (.var "_k") (ne headE t.c.enul) [call del [headE]]]) ])
    rfl (by
      intro ld hld
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := []) rfl
  rw [List.append_nil] at hfr
  generalize hloc : frameOfV t.c o [] [] [u32L "_k", u32L "_nb", u32L "_b", u32L "_j", Thash.bucketsL t.c "_a"] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; th_get hown
  have hk : (loc.get? "_k").isSome := by rw [← hloc]; th_get hown
  have hnb : (loc.get? "_nb").isSome := by rw [← hloc]; th_get hown
  have hj0 : (loc.get? "_j").isSome := by rw [← hloc]; th_get hown
  have ha0 : (loc.get? "_a").isSome := by rw [← hloc]; th_get hown
  have hb0 : (loc.get? "_b").isSome := by rw [← hloc]; th_get hown
  have hrs.length : (UInt32.ofNat rs.length).toNat = rs.length := BheapC.Bh.toNat_ofNat (by omega)
  -- the bucket pointer, either case
  obtain ⟨av, hav⟩ : ∃ av, rdP m o t.bE = some av := by
    rcases hcase with ⟨-, h, -⟩ | ⟨-, b, h, -⟩
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  let l1 := loc.set "_k" (.u32 (UInt32.ofNat rs.length))
  let l2 := l1.set "_nb" (.u32 (UInt32.ofNat nb))
  let l3 := l2.set "_a" av
  have h3p : l3.get? "parent" = some (.ptr o) := by
    simp only [l3, l2, l1]; rw [Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide),
      Env.get?_set_ne _ (by decide)]; exact hpar
  have h3k : l3.get? "_k" = some (.u32 (UInt32.ofNat rs.length)) := by
    simp only [l3, l2, l1]; rw [Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide)]; exact gss hk
  have h3nb : l3.get? "_nb" = some (.u32 (UInt32.ofNat nb)) := by
    simp only [l3, l2, l1]; rw [Env.get?_set_ne _ (by decide)]; exact gss (get?_set_isSome hnb)
  have h3a : l3.get? "_a" = some av := by
    simp only [l3, l2]; exact gss (get?_set_isSome (get?_set_isSome ha0))
  have h3j : (l3.get? "_j").isSome := get?_set_isSome (get?_set_isSome (get?_set_isSome hj0))
  have h3b : (l3.get? "_b").isSome := get?_set_isSome (get?_set_isSome (get?_set_isSome hb0))
  refine callAt_none (P := fun m' => I m' []) hlk hfr thashDef_body ?_
  refine s_var hk (ev_pq hpar hcnt) (s_var (get?_set_isSome hnb) (ev_pq (by rw [Env.get?_set_ne _ (by decide)]; exact hpar) hbN)
    (s_var (get?_set_isSome (get?_set_isSome ha0))
      (ev_pq (by rw [Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide)]; exact hpar) hav) ?_))
  change Ex p (cl p (d + 1)) _ (m.toStore l3) _
  rcases hcase with ⟨rfl, -, rfl⟩ | ⟨hpow, B, hbE, -, -, -⟩
  · -- no buckets: no rows, no rounds
    have hrs : rs = [] := (List.Perm.nil_eq hperm0).symm
    refine ex_forN_inv (evalIndex_var h3nb) (fun _ σ => ∃ mi l, σ = mi.toStore l ∧ I mi [])
      (fun i σ hi _ => absurd hi (by simp)) ⟨m, l3, rfl, hrs ▸ h0⟩ (fun σ' hK => ?_)
    obtain ⟨mi, l, rfl, hIi⟩ := hK
    rw [toStore_setLocal]; exact ex_nil ⟨rfl, hIi⟩
  rw [hbE] at hav; cases hav
  obtain ⟨jp, hj2, hjp, rfl⟩ := hpow
  have hpos : 0 < 2 ^ jp := Nat.two_pow_pos jp
  have hpj : 2 ^ jp ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hjp
  have hnbN : (UInt32.ofNat (2 ^ jp)).toNat = 2 ^ jp := BheapC.Bh.toNat_ofNat (by omega)
  -- the walk has passed the buckets below `b`
  let Past (b : Nat) (rsi : List Path) : Prop :=
    ∀ r ∈ rsi, ∀ hh, rdP m r t.hv = some (.u32 hh) → b ≤ hh.toNat % 2 ^ jp
  let K : Nat → CSubset.Store → Prop := fun b σ => ∃ mi l rsi, σ = mi.toStore l ∧
    l.get? "parent" = some (.ptr o) ∧ l.get? "_a" = some (.ptr ⟨.blk B, []⟩) ∧
    l.get? "_k" = some (.u32 (UInt32.ofNat rs.length)) ∧ (l.get? "_j").isSome ∧ (l.get? "_b").isSome ∧
    I mi rsi ∧ rsi.length ≤ rs.length ∧ Past b rsi
  refine ex_forN_inv (evalIndex_var h3nb) K (fun b σ hb hK => ?_)
    ⟨m, l3, rs, rfl, h3p, h3a, h3k, h3j, h3b, h0, Nat.le_refl _, fun _ _ _ _ => Nat.zero_le _⟩ (fun σ' hK => ?_)
  · -- bucket `b`
    rw [hnbN] at hb
    obtain ⟨mi, l, rsi, rfl, hlp, hla, hlk', hlj, hlb, hIi, hlen, hpast⟩ := hK
    rw [toStore_setLocal]
    let lb := l.set "_b" (.u32 (UInt32.ofNat b))
    have hbN32 : (UInt32.ofNat b).toNat = b := BheapC.Bh.toNat_ofNat (by omega)
    have hrs32 : (UInt32.ofNat rs.length).toNat = rs.length := BheapC.Bh.toNat_ofNat (by omega)
    -- round `j` of the walk of bucket `b`
    let J : Nat → CSubset.Store → Prop := fun j σ => ∃ mj l' rsj, σ = mj.toStore l' ∧
      l'.get? "parent" = some (.ptr o) ∧ l'.get? "_a" = some (.ptr ⟨.blk B, []⟩) ∧
      l'.get? "_k" = some (.u32 (UInt32.ofNat rs.length)) ∧ (l'.get? "_j").isSome ∧
      l'.get? "_b" = some (.u32 (UInt32.ofNat b)) ∧
      I mj rsj ∧ rsj.length + j ≤ rs.length ∧ Past b rsj
    have hkb : lb.get? "_k" = some (.u32 (UInt32.ofNat rs.length)) := by
      simp only [lb]; rw [Env.get?_set_ne _ (by decide)]; exact hlk'
    have hb0' : ∀ y, y ≠ "_b" → lb.get? y = l.get? y := fun y hy => by simp only [lb]; rw [Env.get?_set_ne _ hy]
    refine ex_forW_inv (evalIndex_var hkb) J (fun σ => K (b + 1) σ) (fun j σ hj hJ => ?_) (fun σ hJ => ?_)
      ⟨mi, lb, rsi, rfl, by rw [hb0' _ (by decide)]; exact hlp, by rw [hb0' _ (by decide)]; exact hla, hkb,
        by rw [hb0' _ (by decide)]; exact hlj, gss hlb, hIi, by omega, hpast⟩ (fun σ' hE => ex_nil ⟨rfl, hE⟩)
    · rw [hrs32] at hj
      obtain ⟨mj, l', rsj, rfl, hjp', hja, hjk, hjj, hjb, hIj, hjlen, hjpast⟩ := hJ
      rw [toStore_setLocal]
      let lj := l'.set "_j" (.u32 (UInt32.ofNat j))
      have hj' : ∀ y, y ≠ "_j" → lj.get? y = l'.get? y := fun y hy => by simp only [lj]; rw [Env.get?_set_ne _ hy]
      obtain ⟨hrj, s1, s2, s3⟩ := hI mj rsj hIj
      obtain ⟨chs, hblk, hchl, hpl, hin⟩ := rep_stable hbN ⟨jp, hj2, hjp, rfl⟩ hbE hrj s1 s2 s3
      have hbc : b < chs.length := by rw [hchl]; exact hb
      have hslot : (chs.map (fun ch => encPtr ch.head?))[(UInt32.ofNat b).toNat]? = some (encPtr chs[b].head?) := by
        rw [hbN32, List.getElem?_map, List.getElem?_eq_getElem hbc]; rfl
      have hhead : evalExpr (mj.toStore lj) headE = .ok (encPtr chs[b].head?) :=
        ev_idx (by rw [hj' _ (by decide)]; exact hja) (by rw [hj' _ (by decide)]; exact hjb) hblk hslot
      have hpl' := hpl b hbc
      generalize hcb : chs[b] = cb at hhead hpl'
      cases cb with
      | nil =>
        refine Or.inl ⟨ev_bin_ok (by decide) (by decide) hhead (ev_null _) rfl, mj, lj, rsj, rfl,
          by rw [hj' _ (by decide)]; exact hjp', by rw [hj' _ (by decide)]; exact hja,
          by rw [hj' _ (by decide)]; exact hjk, get?_set_isSome hjj, by rw [hj' _ (by decide), hjb]; rfl,
          hIj, by omega, fun r hr hh hhv => ?_⟩
        obtain ⟨i, hi, hri⟩ := hin r hr
        obtain ⟨-, hh', hhv', hmod⟩ := hpl i hi r hri
        rw [hhv] at hhv'; cases hhv'
        have h1 := hjpast r hr hh hhv
        rcases Nat.lt_or_ge b (hh.toNat % 2 ^ jp) with h2 | h2
        · exact h2
        · have e : i = b := by omega
          subst e; rw [hcb] at hri; cases hri
      | cons q rest =>
        obtain ⟨hq, -⟩ := hpl' q List.mem_cons_self
        obtain ⟨m1, hc1, hI1⟩ := hD mj rsj q hIj hq
        refine Or.inr ⟨ev_bin_ok (by decide) (by decide) hhead (ev_null _) rfl, ?_⟩
        refine ex_call (args1 hhead) hc1 (ex_nil ⟨rfl, m1, lj, rsj.erase q, rfl,
          by rw [hj' _ (by decide)]; exact hjp', by rw [hj' _ (by decide)]; exact hja,
          by rw [hj' _ (by decide)]; exact hjk, get?_set_isSome hjj, by rw [hj' _ (by decide)]; exact hjb,
          hI1, ?_, fun r hr => hjpast r (List.mem_of_mem_erase hr)⟩)
        rw [List.length_erase_of_mem hq]
        have : 0 < rsj.length := List.length_pos_of_mem hq
        omega
    · obtain ⟨mj, l', rsj, rfl, hjp', hja, hjk, hjj, hjb, hIj, hjlen, hjpast⟩ := hJ
      rw [toStore_setLocal]
      rw [hrs32] at hjlen
      have he : rsj = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst he
      refine ⟨mj, _, [], rfl, ?_, ?_, ?_, get?_set_isSome hjj, ?_, hIj, Nat.zero_le _, fun r hr => by cases hr⟩
      · rw [Env.get?_set_ne _ (by decide)]; exact hjp'
      · rw [Env.get?_set_ne _ (by decide)]; exact hja
      · rw [Env.get?_set_ne _ (by decide)]; exact hjk
      · rw [Env.get?_set_ne _ (by decide), hjb]; rfl
  · obtain ⟨mi, l, rsi, rfl, -, -, -, -, -, hIi, -, hpast⟩ := hK
    rw [toStore_setLocal]
    obtain ⟨hri, s1, s2, s3⟩ := hI mi rsi hIi
    obtain ⟨chs, -, hchl, hpl, hin⟩ := rep_stable hbN ⟨jp, hj2, hjp, rfl⟩ hbE hri s1 s2 s3
    have he : rsi = [] := by
      cases rsi with
      | nil => rfl
      | cons r rest =>
        exfalso
        obtain ⟨i, hi, hri'⟩ := hin r List.mem_cons_self
        obtain ⟨-, hh, hhv, hmod⟩ := hpl i hi r hri'
        have := hpast r List.mem_cons_self hh hhv
        rw [hnbN] at this
        rw [hchl] at hi
        omega
    subst he
    exact ex_nil ⟨rfl, hIi⟩

end thash

/-! ## `Thash.GetOrCreate` -/

section goc

variable {c : FieldCtx} {del al xm key : Ident} {kt : ScalarTy}

theorem getOrCreate_frame {m : Mem} {kv : Value} :
    buildFrame m (getOrCreateDef c del al xm key kt) [kv] =
      .ok [("key", kv), ("_r", .null), ("_ok", .bool false)] := rfl

theorem getOrCreate_body : (getOrCreateDef c del al xm key kt).body = Stmt.block
    [ callTo "_r" (c.fn "Find") [rv "key"]
    , when (isNull "_r" c.elem)
      [ callTo "_r" al [], set (fx "_r" key) (rv "key"), callTo "_ok" xm [rv "_r"]
      , when (lnot (rv "_ok")) [call del [rv "_r"], .trap trapCreate] ]
    , ret (rv "_r") ] := rfl

/-- **`GetOrCreate(key)`, found**: when `Find` answers row `r`
(`ThashC.G.find_spec_nu`), the call returns it and writes nothing. -/
theorem getOrCreate_found {p : Program}
    (hlk : lookupFun p (c.fn "GetOrCreate") = .ok (getOrCreateDef c del al xm key kt))
    {m : Mem} {kv : Value} {r : Path} {d : Nat}
    (hF : callAt p d m (c.fn "Find") [kv] = .ok (m, some (.ptr r))) :
    callAt p (d + 1) m (c.fn "GetOrCreate") [kv] = .ok (m, some (.ptr r)) := by
  obtain ⟨m', v, hc, rfl, rfl⟩ := callAt_some (P := fun m' v => m' = m ∧ v = .ptr r) hlk getOrCreate_frame
    getOrCreate_body (by
      refine ex_call_to (d := d) rfl (args1 (ev_var rfl)) hF ?_
      refine ex_when (ev_eq_null (x := "_r") rfl _ |>.trans rfl) ?_
      exact ex_ret (x_ret_some (ev_var rfl)) ⟨_, rfl, rfl, rfl⟩)
  exact hc

/-- **`GetOrCreate(key)`, created**: when `Find` answers `NULL`, the pool's
`Alloc` row `q` (`Tpool.alloc_ok`), and `XrefMaybe` takes `q` with its key
set (`Xref.xrefMaybe_spec`), the call returns `q` in what `XrefMaybe` left. -/
theorem getOrCreate_created {p : Program}
    (hlk : lookupFun p (c.fn "GetOrCreate") = .ok (getOrCreateDef c del al xm key kt))
    {m m1 m3 : Mem} {kv w0 : Value} {q : Path} {d : Nat}
    (hF : callAt p d m (c.fn "Find") [kv] = .ok (m, some .null))
    (hA : callAt p d m al [] = .ok (m1, some (.ptr q))) (hk : rdP m1 q key = some w0)
    (hX : callAt p d (wrP m1 q key kv) xm [.ptr q] = .ok (m3, some (.bool true))) :
    callAt p (d + 1) m (c.fn "GetOrCreate") [kv] = .ok (m3, some (.ptr q)) := by
  obtain ⟨m', v, hc, rfl, rfl⟩ := callAt_some (P := fun m' v => m' = m3 ∧ v = .ptr q) hlk getOrCreate_frame
    getOrCreate_body (by
      refine ex_call_to (d := d) rfl (args1 (ev_var rfl)) hF ?_
      refine ex_when (ev_eq_null (x := "_r") rfl _ |>.trans rfl) ?_
      simp only [if_true, List.cons_append, List.nil_append]
      refine ex_call_to (d := d) rfl rfl hA ?_
      refine ex_cons (x_set_pq rfl hk (ev_var rfl)) ?_
      refine ex_call_to (d := d) rfl (args1 (ev_var rfl)) hX ?_
      refine ex_when (β := false) rfl ?_
      exact ex_ret (x_ret_some (ev_var rfl)) ⟨_, rfl, rfl, rfl⟩)
  exact hc

/-- **`GetOrCreate(key)`, refused**: when `XrefMaybe` refuses the new row,
it goes back to the pool (`Delete.delete_spec`) and the call traps. -/
theorem getOrCreate_refused {p : Program}
    (hlk : lookupFun p (c.fn "GetOrCreate") = .ok (getOrCreateDef c del al xm key kt))
    {m m1 m3 m4 : Mem} {kv w0 : Value} {q : Path} {d : Nat}
    (hF : callAt p d m (c.fn "Find") [kv] = .ok (m, some .null))
    (hA : callAt p d m al [] = .ok (m1, some (.ptr q))) (hk : rdP m1 q key = some w0)
    (hX : callAt p d (wrP m1 q key kv) xm [.ptr q] = .ok (m3, some (.bool false)))
    (hD : callAt p d m3 del [.ptr q] = .ok (m4, none)) :
    callAt p (d + 1) m (c.fn "GetOrCreate") [kv] = .error (.trap trapCreate) := by
  suffices hx : ExK p (cl p (d + 1)) [ callTo "_r" (c.fn "Find") [rv "key"]
      , when (isNull "_r" c.elem)
        [ callTo "_r" al [], set (fx "_r" key) (rv "key"), callTo "_ok" xm [rv "_r"]
        , when (lnot (rv "_ok")) [call del [rv "_r"], .trap trapCreate] ]
      , ret (rv "_r") ]
      (m.toStore [("key", kv), ("_r", .null), ("_ok", .bool false)])
      (fun σ o => (fun _ _ => False) σ.toMem (outV o)) (· = trapCreate) by
    rcases callAt_exk (d := d + 1) (R := fun _ _ => False) hlk getOrCreate_frame getOrCreate_body hx with ⟨_, _, -, h⟩ | ⟨k, rfl, h⟩
    · exact h.elim
    · exact h
  refine exk_cons (x_call_some (d := d) rfl (args1 (ev_var rfl)) hF) ?_
  refine exk_cond (ev_eq_null (x := "_r") rfl _ |>.trans rfl) ?_
  simp only [if_true]
  refine exk_blk (exk_cons (x_call_some (d := d) rfl rfl hA) ?_)
  refine exk_cons (x_set_pq rfl hk (ev_var rfl)) ?_
  refine exk_cons (x_call_some (d := d) rfl (args1 (ev_var rfl)) hX) ?_
  refine exk_cond (β := true) rfl ?_
  simp only [if_true]
  refine exk_blk (exk_cons (x_call_none (d := d) (args1 (ev_var rfl)) hD) ?_)
  exact exk_head rfl rfl

/-- **`GetOrCreate(key)`, no memory**: when `Find` answers `NULL` and the
pool's `Alloc` traps (`Tpool.alloc_trap`), so does the call. -/
theorem getOrCreate_noMem {p : Program}
    (hlk : lookupFun p (c.fn "GetOrCreate") = .ok (getOrCreateDef c del al xm key kt))
    {m : Mem} {kv : Value} {d k : Nat}
    (hF : callAt p d m (c.fn "Find") [kv] = .ok (m, some .null))
    (hA : callAt p d m al [] = .error (.trap k)) :
    callAt p (d + 1) m (c.fn "GetOrCreate") [kv] = .error (.trap k) := by
  suffices hx : ExK p (cl p (d + 1)) [ callTo "_r" (c.fn "Find") [rv "key"]
      , when (isNull "_r" c.elem)
        [ callTo "_r" al [], set (fx "_r" key) (rv "key"), callTo "_ok" xm [rv "_r"]
        , when (lnot (rv "_ok")) [call del [rv "_r"], .trap trapCreate] ]
      , ret (rv "_r") ]
      (m.toStore [("key", kv), ("_r", .null), ("_ok", .bool false)])
      (fun σ o => (fun _ _ => False) σ.toMem (outV o)) (· = k) by
    rcases callAt_exk (d := d + 1) (R := fun _ _ => False) hlk getOrCreate_frame getOrCreate_body hx with ⟨_, _, -, h⟩ | ⟨k', rfl, h⟩
    · exact h.elim
    · exact h
  refine exk_cons (x_call_some (d := d) rfl (args1 (ev_var rfl)) hF) ?_
  refine exk_cond (ev_eq_null (x := "_r") rfl _ |>.trans rfl) ?_
  simp only [if_true]
  exact exk_blk (exk_head rfl (x_call_trap (d := d) rfl hA))

end goc

end Amcc.Gen.Cascdel
