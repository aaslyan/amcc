import Amcc.Gen.RbtreeProof
import Amcc.Gen.CursL
import Amcc.Gen.CascdelProof

/-!
# The rest of `amc`'s `Atree` API on the `Rbtree` (card `tier4`)

An `Atree` field is generated as an `Rbtree` (`Gen.atreeAsRbtree`,
`docs/DIVERGENCE.md` §4.26); these are the `Atree` functions the `Rbtree`
did not have, each on `Rep t m o zs` (the ordered list `zs`):

* `rep_elemLt`: `ElemLt(a, b)`, two listed rows' keys compared;
* `rep_removeFirst`: the first row taken out (`Remove` of the head);
* `rep_lastLt`: the last row whose key is below `k` — the row before the
  lower bound (`prevB`), or the tail when there is none (`prevB_lastLt`);
* `rep_removeAll`: `RemoveFirst` `n` times, every row out;
* `rReset_spec`, `rNext_spec`: the list cursor (`Curs.llistFuns "curs"`) on
  the threaded list, as `Curs.LCur`; `ValidQ` and `Access` are
  `Curs.lValidQ_spec`/`lAccess_spec` as they are; `rkeeps` the frame;
* `Cascdel.rbtree_after`: `Cascdel.llistDef` on the tree, as `llist_after`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Amcc.Gen.Rbtree

open CSubset Amcc.Logic Amcc.Gen Amcc.Gen.RbtreeC
open Amcc.Gen.RbtreeC.Tr (sideFp Valid Rep parFields rowFields wFields)
open Amcc.Gen.Rbtree.Tree (Node keyOf)
open Amcc.Exec
open Amcc.Containers (nextAfter prevB nextAfter_mid)

/-! ## On lists -/

section lists
variable {α : Type} [DecidableEq α]

/-- **The row before the lower bound is the last row below `k`.** On a list
sorted by key, if `a` is the first element of key at least `k`, the element
before it (`b` before the first) is the last of key below `k` (`b` if none). -/
theorem prevB_lastLt {N : α → Option (Node α)} {k : Nat} {a : α} :
    ∀ {xs : List α} (b : Option α), Tree.Sorted N xs →
      xs.find? (fun y => decide (k ≤ keyOf N y)) = some a →
      prevB b xs a = ((xs.filter (fun y => decide (keyOf N y < k))).getLast?).or b
  | [], _, _, hf => by cases hf
  | x :: r, b, hs, hf => by
    unfold Tree.Sorted at hs
    rw [List.pairwise_cons] at hs
    by_cases hx : k ≤ keyOf N x
    · simp only [List.find?_cons, hx, decide_true, Option.some.injEq] at hf
      subst hf
      have hnil : r.filter (fun y => decide (keyOf N y < k)) = [] := by
        rw [List.filter_eq_nil_iff]; intro y hy; have := hs.1 y hy; simp; omega
      have hxn : ¬ keyOf N x < k := by omega
      simp [prevB, List.filter_cons, hxn, hnil]
    · simp only [List.find?_cons, hx, decide_false] at hf
      have hxa : x ≠ a := fun e => hx (by
        subst e; have := List.find?_some hf; simpa using this)
      have ih := prevB_lastLt (some x) hs.2 hf
      have hxk : keyOf N x < k := by omega
      simp only [prevB, hxa, if_false, ih, List.filter_cons, hxk, decide_true, if_true]
      cases h : (r.filter (fun y => decide (keyOf N y < k))).getLast? with
      | none =>
        rw [List.getLast?_eq_none_iff] at h
        simp [h]
      | some z =>
        simp only [Option.some_or]
        rw [List.getLast?_cons, h]; rfl

/-- With no element of key at least `k`, every element is below `k`. -/
theorem filter_lt_all {N : α → Option (Node α)} {k : Nat} {xs : List α}
    (hf : xs.find? (fun y => decide (k ≤ keyOf N y)) = none) :
    xs.filter (fun y => decide (keyOf N y < k)) = xs := by
  rw [List.filter_eq_self]
  intro y hy
  have := List.find?_eq_none.mp hf y hy
  simp at this ⊢; omega

end lists

/-! ## On the representation -/

section rep
variable {t : Tr} {m : Mem} {o : Path} {zs : List Path}

/-- A tree's rows are distinct. -/
theorem _root_.Amcc.Gen.RbtreeC.Tr.Rep.nodup (hr : t.Rep m o zs) : zs.Nodup := by
  obtain ⟨⟨⟨tr, htr, e⟩, -, -⟩, -⟩ := hr
  simp only [if_true] at e
  exact e ▸ htr.nodup

/-- The tree's rows are in key order (keys as `node t m` reads them). -/
theorem _root_.Amcc.Gen.RbtreeC.Tr.Rep.sorted (hr : t.Rep m o zs) : Tree.Sorted (node t m) zs := by
  have hsorted : Tree.Sorted (t.sproj m o zs).tree.nodes zs := by
    obtain ⟨⟨⟨tr, htr, e⟩, -, -⟩, -⟩ := hr
    simp only [if_true] at e
    exact e ▸ htr.sorted
  have hkn : ∀ b ∈ zs, keyOf (t.sproj m o zs).tree.nodes b = keyOf (node t m) b := fun b hb => by
    simp [keyOf, Tr.sproj, Lens.heapOf, hb]
  unfold Tree.Sorted at hsorted ⊢
  exact hsorted.imp_of_mem (fun ha hb h => by rw [← hkn _ ha, ← hkn _ hb]; exact h)

/-- A listed row's key value, of the key type, decoding to its `keyOf`. -/
theorem _root_.Amcc.Gen.RbtreeC.Tr.Rep.key (hr : t.Rep m o zs) {a : Path} (ha : a ∈ zs) :
    ∃ va, rdP m a t.key = some va ∧ decKey t.kt (some va) = some (keyOf (node t m) a) := by
  obtain ⟨n, hn⟩ := hr.node ha
  have hka := (Lens.node_some hn).1
  have hk : keyOf (node t m) a = n.key := by simp [keyOf, hn]
  rw [hk]
  cases h : rdP m a t.key with
  | none => rw [h] at hka; cases t.kt <;> simp [decKey] at hka
  | some va => rw [h] at hka; exact ⟨va, rfl, hka⟩

/-- **A row off the side keeps its flag** over a side function's writes:
it is not one of the rows written, and apart from the owner. -/
theorem flag_keep (hv : t.Valid) {S : List Path} {m' : Mem} {q : Path} (hw : PWrites (t.sideFp o S) m m')
    (hso : Sep o q) (hsep : ∀ x ∈ S, Sep x q ∧ x ≠ q) {w : Value} (h : rdP m q t.inl = some w) :
    rdP m' q t.inl = some w := by
  have hnd : ∀ f ∈ t.parFields, f ≠ t.inl := fun f hf e => by
    have := (List.nodup_append.mp hv).2.2 t.inl (by simp [Tr.rowFields]) f hf
    exact this e.symm
  have hd' : ∀ x, t.sideFp o S x → x.overlaps (fldPath q t.inl) = false := by
    rintro x (⟨a, f, ha, -, rfl⟩ | ⟨f, hf, rfl⟩)
    · obtain ⟨hs, hne⟩ := hsep a ha
      exact fldPath_disjoint (hs.resolve_left hne)
    · by_cases e : o = q
      · subst e; exact fldPath_ne_disjoint (hnd f hf)
      · exact fldPath_disjoint (hso.resolve_left e)
  simp only [rdP] at h ⊢
  rw [hw.2 _ hd' (by rw [h]; rfl), h]

end rep

/-! ## The API -/

section api
variable {t : Tr} {p : Program} {m : Mem} {o : Path} {zs : List Path}

/-- **`ElemLt(a, b)`**, two listed rows: whether `a`'s key is below `b`'s;
nothing is written. -/
theorem rep_elemLt (hlk : lookupFun p (t.c.fn "ElemLt") = .ok (elemLtDef t.c t.key))
    (hr : t.Rep m o zs) {a b : Path} (ha : a ∈ zs) (hb : b ∈ zs) (d : Nat) :
    callAt p d m (t.c.fn "ElemLt") [.ptr a, .ptr b] =
      .ok (m, some (.bool (decide (keyOf (node t m) a < keyOf (node t m) b)))) := by
  obtain ⟨va, hva, hka⟩ := hr.key ha
  obtain ⟨vb, hvb, hkb⟩ := hr.key hb
  exact callAt_ret_read hlk rfl rfl
    (ev_bin_ok (by decide) (by decide) (ev_pq rfl hva) (ev_pq rfl hvb) (key_lt hka hkb)) d

theorem removeFirstDef_body : (removeFirstDef t.c).body = Stmt.block
    [set (lv "_r") (t.c.rpf "head"),
     when (notN t.c "_r") [call (t.c.fn "Remove") (t.c.args ++ [rv "_r"])], ret (rv "_r")] := rfl

/-- **`RemoveFirst()`**: the first row (`NULL` if none), taken out — the list
loses its head, whose flag is clear, its links `NULL`; only the side's
fields of `zs` and the owner change. -/
theorem rep_removeFirst (hv : t.Valid) (hok : TreeNamesOk p t)
    (hlkR : lookupFun p (t.c.fn "RemoveImpl") = .ok (removeImplDef t.c))
    (hlkM : lookupFun p (t.c.fn "Remove") = .ok (removeDef t.c))
    (hlk : lookupFun p (t.c.fn "RemoveFirst") = .ok (removeFirstDef t.c))
    (hown : OwnerAt t.c o) (hr : t.Rep m o zs) (hc : zs.length + 1 < 2 ^ 32) (d : Nat) :
    ∃ m', callAt p (d + 5) m (t.c.fn "RemoveFirst") (argsV t.c o) = .ok (m', some (encPtr zs.head?)) ∧
      t.Rep m' o zs.tail ∧ PWrites (t.sideFp o zs) m m' ∧
      ∀ q, zs.head? = some q → rdP m' q t.inl = some (.bool false) ∧ (∃ n, node t m' q = some n) ∧
        rdP m' q t.next = some .null ∧ rdP m' q t.prev = some .null := by
  have hfr := frame_fnP (ps := []) (vs := []) (ls := [ptrL "_r" t.c.elem]) (op := "RemoveFirst")
    (r := some t.c.eT) (body := [set (lv "_r") (t.c.rpf "head"),
      when (notN t.c "_r") [call (t.c.fn "Remove") (t.c.args ++ [rv "_r"])], ret (rv "_r")])
    hown (hr.glob hown) rfl (by simp [ptrL, nul]) rfl
  rw [List.append_nil] at hfr
  generalize hloc : frameOf t.c o [] [] [ptrL "_r" t.c.elem] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have hr0 : loc.get? "_r" = some .null := by rw [← hloc]; frame_get hown
  have hpar1 : (loc.set "_r" (encPtr zs.head?)).get? "parent" = some (.ptr o) := by
    rw [Env.get?_set_ne _ (by decide)]; exact hpar
  have hr1 : (loc.set "_r" (encPtr zs.head?)).get? "_r" = some (encPtr zs.head?) := by
    rw [Env.get?_set_self, hr0]; rfl
  cases hq : zs with
  | nil =>
    rw [hq] at hr1 hr
    obtain ⟨m', v, hcall, hm, hv'⟩ := callAt_some (P := fun m' v => m' = m ∧ v = encPtr none) hlk hfr
      removeFirstDef_body (by
        refine s_var (by rw [hr0]; rfl) (ev_pq hpar hr.head) ?_
        refine ex_when (ev_ne_null_ptr hr1 _) ?_
        exact ex_ret (x_ret_some (ev_var hr1)) ⟨_, rfl, rfl, rfl⟩)
    rw [hm, hv'] at hcall
    exact ⟨_, hcall, hr, PWrites.refl _ _, fun q h => by simp at h⟩
  | cons q rest =>
    rw [hq] at hr1 hpar1 hr hc
    obtain ⟨m', hcall, hr', hfl, hw, hn, hnx, hpv⟩ := rep_remove hv hok hlkR hlkM hown hr List.mem_cons_self hc d
    obtain ⟨m'', v, hcall', hm, hv'⟩ := callAt_some (P := fun m'' v => m'' = m' ∧ v = encPtr (some q)) hlk hfr
      removeFirstDef_body (by
        refine s_var (by rw [hr0]; rfl) (ev_pq hpar hr.head) ?_
        refine ex_when (ev_ne_null_ptr hr1 _) ?_
        simp only [Option.isSome_some, if_true, List.cons_append, List.nil_append]
        refine ex_call (args_eval hown hpar1 hr1) hcall ?_
        exact ex_ret (x_ret_some (ev_var hr1)) ⟨_, rfl, rfl, rfl⟩)
    rw [hm, hv'] at hcall'
    refine ⟨_, hcall', by simpa using hr', hw, fun x hx => ?_⟩
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst hx
    exact ⟨hfl, hn, hnx, hpv⟩

/-- **`LastLt(key)`**: the last row, in order, whose key is below `key`
(`NULL` if none); nothing is written. -/
theorem rep_lastLt (hv : t.Valid) (hok : TreeNamesOk p t)
    (hlk : lookupFun p (t.c.fn "LastLt") = .ok (lastLtDef t.c t.kt))
    (hown : OwnerAt t.c o) (hr : t.Rep m o zs) (hc : zs.length + 1 < 2 ^ 32)
    {kv : Value} {k : Nat} (hk : decKey t.kt (some kv) = some k) (d : Nat) :
    callAt p (d + 1) m (t.c.fn "LastLt") (argsV t.c o ++ [kv]) =
      .ok (m, some (encPtr ((zs.filter (fun b => decide (keyOf (node t m) b < k))).getLast?))) := by
  have hfr := frame_fnP (ps := [("key", .scalar t.kt)]) (vs := [kv]) (ls := [ptrL "_r" t.c.elem])
    (op := "LastLt") (r := some t.c.eT)
    (body := [ callTo "_r" (t.c.fn "LowerBound") [Rbtree.pa, rv "key"]
            , when (Rbtree.isN t.c "_r") [ret (t.c.rpf "tail")]
            , ret (rf "_r" (Rbtree.P t.c)) ])
    hown (hr.glob hown) rfl (by simp [ptrL, nul]) rfl
  generalize hloc : frameOf t.c o [("key", .scalar t.kt)] [kv] [ptrL "_r" t.c.elem] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have hkey : loc.get? "key" = some kv := by rw [← hloc]; frame_get hown
  have hr0 : loc.get? "_r" = some .null := by rw [← hloc]; frame_get hown
  generalize hR : zs.find? (fun b => decide (k ≤ keyOf (node t m) b)) = R
  have hR' := hR
  refine callAt_val hlk hfr rfl ?_
  refine ex_call_to (d := d) (by simp [hr0]) (args2 (ev_var hpar) (ev_var hkey)) (lb_call hv hok hr hc hk d) ?_
  rw [hR]
  have hr1 : (loc.set "_r" (encPtr R)).get? "_r" = some (encPtr R) := by rw [Env.get?_set_self, hr0]; rfl
  have hpar1 : (loc.set "_r" (encPtr R)).get? "parent" = some (.ptr o) := by
    rw [Env.get?_set_ne _ (by decide)]; exact hpar
  refine ex_when (ev_eq_null_ptr hr1 _) ?_
  cases R with
  | none =>
    simp only [Option.isNone_none, if_true, List.cons_append, List.nil_append]
    rw [filter_lt_all hR']
    exact ex_ret (x_ret_some (ev_pq hpar1 hr.tail)) ⟨rfl, rfl⟩
  | some a =>
    simp only [Option.isNone_some, Bool.false_eq_true, if_false, List.nil_append]
    have ha : a ∈ zs := List.mem_of_find?_eq_some hR'
    have e := prevB_lastLt (N := node t m) (b := none) hr.sorted hR'
    simp only [Option.or_none] at e
    rw [← e]
    exact ex_ret (x_ret_some (ev_pq hr1 (hr.prev ha))) ⟨rfl, rfl⟩

theorem removeAllDef_body : (removeAllDef t.c).body = Stmt.block
    [set (lv "_k") (t.c.rpf "n"), .forN "_i" (.var "_k") (blk [call (t.c.fn "RemoveFirst") t.c.args])] := rfl

/-- **`RemoveAll()`**: every row leaves the tree — the list is empty, and
each row that was in reads as not in; only the side's fields of `zs` and
the owner change. -/
theorem rep_removeAll (hv : t.Valid) (hok : TreeNamesOk p t)
    (hlkR : lookupFun p (t.c.fn "RemoveImpl") = .ok (removeImplDef t.c))
    (hlkM : lookupFun p (t.c.fn "Remove") = .ok (removeDef t.c))
    (hlkF : lookupFun p (t.c.fn "RemoveFirst") = .ok (removeFirstDef t.c))
    (hlk : lookupFun p (t.c.fn "RemoveAll") = .ok (removeAllDef t.c))
    (hown : OwnerAt t.c o) (hr : t.Rep m o zs) (hc : zs.length + 1 < 2 ^ 32) (d : Nat) :
    ∃ m', callAt p (d + 6) m (t.c.fn "RemoveAll") (argsV t.c o) = .ok (m', none) ∧
      t.Rep m' o [] ∧ (∀ q ∈ zs, rdP m' q t.inl = some (.bool false)) ∧
      PWrites (t.sideFp o zs) m m' := by
  have hsep := hr.2.2.1
  have hnd := hr.nodup
  have hfr := frame_fnPV (c := t.c) (m := m) hown (hr.glob hown) (op := "RemoveAll") (ps := [])
    (r := none) (ls := [u32L "_k", u32L "_i"])
    (body := [set (lv "_k") (t.c.rpf "n"), .forN "_i" (.var "_k") (blk [call (t.c.fn "RemoveFirst") t.c.args])])
    rfl (by
      intro ld hld
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := []) rfl
  rw [List.append_nil] at hfr
  generalize hloc : frameOfV t.c o [] [] [u32L "_k", u32L "_i"] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have hk : (loc.get? "_k").isSome := by rw [← hloc]; frame_get hown
  let n := zs.length
  have hnk : (UInt32.ofNat n).toNat = n := by
    rw [UInt32.toNat_ofNat_of_lt' (by rw [show UInt32.size = 2 ^ 32 from rfl]; omega)]
  -- after `i` rounds: the tree holds `zs.drop i`, the first `i` rows are out
  let I : Nat → CSubset.Store → Prop := fun i σ => ∃ mi l, σ = mi.toStore l ∧
    l.get? "parent" = some (.ptr o) ∧ t.Rep mi o (zs.drop i) ∧
    (∀ q ∈ zs.take i, rdP mi q t.inl = some (.bool false)) ∧ PWrites (t.sideFp o zs) m mi
  have hdis : ∀ i, ∀ q ∈ zs.take i, ∀ x ∈ zs.drop i, x ≠ q := fun i q hq x hx e => by
    have h := List.take_append_drop i zs ▸ hnd
    exact (List.nodup_append.mp h).2.2 q hq x hx e.symm
  have hk1 : (loc.set "_k" (.u32 (UInt32.ofNat n))).get? "_k" = some (.u32 (UInt32.ofNat n)) := by
    obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hk
    rw [Env.get?_set_self, hv0]; rfl
  have hpk : (loc.set "_k" (.u32 (UInt32.ofNat n))).get? "parent" = some (.ptr o) := by
    rw [Env.get?_set_ne _ (by decide)]; exact hpar
  have hfp : ∀ i, ∀ w, t.sideFp o (zs.drop i) w → t.sideFp o zs w := by
    rintro i w (⟨a, f, ha, hf, rfl⟩ | h)
    · exact Or.inl ⟨a, f, List.mem_of_mem_drop ha, hf, rfl⟩
    · exact Or.inr h
  obtain ⟨m', hcall, hP⟩ := callAt_none (P := fun m' => t.Rep m' o [] ∧
      (∀ q ∈ zs, rdP m' q t.inl = some (.bool false)) ∧ PWrites (t.sideFp o zs) m m')
    (d := d + 6) hlk hfr removeAllDef_body (by
      refine s_var hk (ev_pq hpar hr.cnt) ?_
      refine ex_forN_inv (evalIndex_var hk1) I (fun i σ hi hI => ?_) ?_ (fun σ' hI => ?_)
      · obtain ⟨mi, l, rfl, hpl, hri, hout, hwi⟩ := hI
        have hpl' : (l.set "_i" (.u32 (UInt32.ofNat i))).get? "parent" = some (.ptr o) := by
          rw [Env.get?_set_ne _ (by decide)]; exact hpl
        have hci : (zs.drop i).length + 1 < 2 ^ 32 := by simp; omega
        obtain ⟨m1, hc1, hr1, hw1, hek1⟩ := rep_removeFirst hv hok hlkR hlkM hlkF hown hri hci d
        rw [toStore_setLocal]
        refine ex_cons (x_call_none (Llist.args_own (fun _ => hpl')) hc1) ?_
        refine ex_nil ⟨rfl, m1, _, rfl, hpl', by rw [← List.tail_drop]; exact hr1, ?_,
          hwi.trans (hw1.mono (hfp i))⟩
        intro q hq
        rw [List.take_add_one, List.mem_append] at hq
        rcases hq with hq | hq
        · have hqm : q ∈ zs := List.mem_of_mem_take hq
          exact flag_keep hv hw1 (hsep o q (Or.inl rfl) (Or.inr hqm))
            (fun x hx => ⟨hsep x q (Or.inr (List.mem_of_mem_drop hx)) (Or.inr hqm), hdis i q hq x hx⟩)
            (hout q hq)
        · exact (hek1 q (by rw [List.head?_drop]; simpa using hq)).1
      · exact ⟨m, _, rfl, hpk, by simpa using hr, by simp, PWrites.refl _ m⟩
      · obtain ⟨mi, l, rfl, -, hri, hout, hwi⟩ := hI
        rw [toStore_setLocal]
        refine ex_nil ⟨rfl, ?_, fun q hq => hout q ?_, hwi⟩
        · rw [hnk, List.drop_length] at hri; exact hri
        · rw [hnk, List.take_length]; exact hq)
  exact ⟨m', hcall, hP⟩

end api

/-! ## The cursor (`Curs.llistFuns "curs"`) -/

section curs
open Amcc.Gen.Curs (LCur CW fnN lResetDef lNextDef rc cf frameR frame_resetN frameR_curs frameR_parent frameR_r
  frame_fnC0 next_of_suffix)
variable {t : Tr} {k : String} {p : Program}

theorem encP_eq (x : Option Path) : Llist.encP x = encPtr x := by cases x <;> rfl

/-- **`Reset(curs, o)`**: the rest is the whole list; only `row` is written. -/
theorem rReset_spec (hlk : lookupFun p (fnN t.c k "Reset") = .ok (lResetDef t.c k false))
    (hlkF : lookupFun p (t.c.fn "First") = .ok (firstDef t.c))
    {m : Mem} {cp o : Path} {zs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o zs)
    (hok : (rdP m cp "row").isSome) (d : Nat) :
    ∃ m', callAt p (d + 1) m (fnN t.c k "Reset") (.ptr cp :: argsV t.c o) = .ok (m', none) ∧ LCur m' cp zs zs ∧
      CW cp ["row"] m m' := by
  have hfr : buildFrame m (lResetDef t.c k false) (.ptr cp :: argsV t.c o) =
      .ok (frameR t.c o cp [ptrL "_r" t.c.elem]) :=
    frame_resetN (fun h => by
      obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp h
      simp only [FieldCtx.args, hg]; rfl) (by simp [ptrL, nul])
  obtain ⟨w0, hw0⟩ := Option.isSome_iff_exists.mp hok
  let loc := frameR t.c o cp [ptrL "_r" t.c.elem]
  have hr1 : (loc.set "_r" (encPtr zs.head?)).get? "_r" = some (encPtr zs.head?) := by
    rw [Env.get?_set_self, frameR_r]; rfl
  have hcu : (loc.set "_r" (encPtr zs.head?)).get? "curs" = some (.ptr cp) := by
    rw [Env.get?_set_ne _ (by decide), frameR_curs]
  obtain ⟨m', hc, rfl⟩ := callAt_none (P := fun m' => m' = wrP m cp "row" (encPtr zs.head?)) hlk hfr rfl
    (ex_call_to (by rw [frameR_r]; rfl) (Llist.args_own (fun h => frameR_parent _ h)) (rep_first hlkF hown hr d)
      (ex_cons (x_set_pq hcu hw0 (ev_var hr1)) (ex_nil ⟨rfl, rfl⟩)))
  exact ⟨_, hc, ⟨List.suffix_refl _, by rw [encP_eq]; exact rdP_wrP_self hok _⟩, CW.wrP (by simp) m _⟩

/-- **`Next(curs)`**, the rest `x :: r`: the rest is `r`; only `row` is written. -/
theorem rNext_spec (hlk : lookupFun p (fnN t.c k "Next") = .ok (lNextDef t.c k false))
    (hlkN : lookupFun p (t.c.fn "Next") = .ok (nextDef t.c))
    {m : Mem} {cp o : Path} {zs r : List Path} {x : Path} (hr : t.Rep m o zs) (hc : LCur m cp zs (x :: r))
    (d : Nat) :
    ∃ m', callAt p (d + 1) m (fnN t.c k "Next") [.ptr cp] = .ok (m', none) ∧ LCur m' cp zs r ∧ CW cp ["row"] m m' := by
  obtain ⟨hs, hrow⟩ := hc
  have hx : x ∈ zs := hs.subset (List.mem_cons_self ..)
  have hnx := next_of_suffix hs hr.nodup
  have hfr := frame_fnC0 (c := t.c) (k := k) (m := m) (cp := cp) (op := "Next") (r := none)
    (ls := [ptrL "_r" t.c.elem, ptrL "_n" t.c.elem])
    (body := [set (lv "_r") (rc "row"), callTo "_n" (t.c.fn "Next") [rv "_r"], set (cf "row") (rv "_n")]) rfl
    (by simp [ptrL, nul, ConstInit])
  let loc : Env := [("curs", Value.ptr cp)] ++ nlv [ptrL "_r" t.c.elem, ptrL "_n" t.c.elem]
  let l1 := loc.set "_r" (.ptr x)
  let l2 := l1.set "_n" (encPtr r.head?)
  have h1r : l1.get? "_r" = some (.ptr x) := rfl
  have h2n : l2.get? "_n" = some (encPtr r.head?) := by simp [l2, l1, loc, Env.set, Env.get?, nlv, ptrL]
  have h2c : l2.get? "curs" = some (.ptr cp) := by simp [l2, l1, loc, Env.set, Env.get?, nlv, ptrL]
  obtain ⟨m', hc', rfl⟩ := callAt_none (P := fun m' => m' = wrP m cp "row" (encPtr r.head?)) hlk hfr rfl
    (ex_cons (x_set_var rfl (ev_pq rfl hrow))
      (ex_call_to (by rfl) (args1 (ev_var h1r)) ((rep_next hlkN hr hx d).trans (by rw [hnx]))
        (ex_cons (x_set_pq h2c hrow (ev_var h2n)) (ex_nil ⟨rfl, rfl⟩))))
  exact ⟨_, hc', ⟨(List.suffix_cons x r).trans hs, by
    rw [encP_eq]; exact rdP_wrP_self (by rw [hrow]; rfl) _⟩, CW.wrP (by simp) m _⟩

/-- **The tree is kept by the cursor's writes**, when the cursor's fields
are apart from what the tree reads. -/
theorem rkeeps {m m' : Mem} {o cp : Path} {zs : List Path} {fs : List Ident} (hr : t.Rep m o zs)
    (hw : CW cp fs m m') (hsep : ∀ r, repFp t o zs r → ∀ f ∈ fs, (fldPath cp f).overlaps r = false) :
    t.Rep m' o zs :=
  rep_reads o zs m m' (fun r h => hw r (hsep r h)) hr

end curs

end Amcc.Gen.Rbtree

/-! ## `Cascdel` -/

namespace Amcc.Gen.Cascdel

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen Amcc.Gen.RbtreeC

section rbtree
variable {t : Tr} {del : Ident}

/-- **`Cascdel()` of an `Rbtree`** (`llistDef` on the tree): given that
`Delete` of the first row takes it off (`I m (q :: qs)` to `I m' qs`),
every row goes and the tree is empty. -/
theorem rbtree_after {p : Program}
    (hlk : lookupFun p (t.c.fn "Cascdel") = .ok (llistDef t.c del))
    (hlkF : lookupFun p (t.c.fn "First") = .ok (Rbtree.firstDef t.c))
    {o : Path} (hown : OwnerAt t.c o) {d : Nat}
    (I : Mem → List Path → Prop) (hI : ∀ m qs, I m qs → t.Rep m o qs)
    (hD : ∀ m q qs, I m (q :: qs) → ∃ m', callAt p d m del [.ptr q] = .ok (m', none) ∧ I m' qs)
    {m : Mem} {qs : List Path} (h0 : I m qs) (hlen : qs.length < 2 ^ 32) :
    ∃ m', callAt p (d + 1) m (t.c.fn "Cascdel") (argsV t.c o) = .ok (m', none) ∧ I m' [] := by
  have hr := hI m qs h0
  have hfr := frame_fnPV (c := t.c) (m := m) hown (hr.glob hown) (op := "Cascdel") (ps := [])
    (r := none) (ls := [u32L "_k", u32L "_i", ptrL "_r" t.c.elem])
    (body := [set (lv "_k") (t.c.rpf "n"),
      .forN "_i" (.var "_k") (blk [callTo "_r" (t.c.fn "First") t.c.args, call del [rv "_r"]])])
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
  let n := qs.length
  have hnk : (UInt32.ofNat n).toNat = n := by
    rw [UInt32.toNat_ofNat_of_lt' (by rw [show UInt32.size = 2 ^ 32 from rfl]; omega)]
  let J : Nat → CSubset.Store → Prop := fun i σ => ∃ mi l, σ = mi.toStore l ∧
    l.get? "parent" = some (.ptr o) ∧ (l.get? "_r").isSome ∧ I mi (qs.drop i)
  have hk1 : (loc.set "_k" (.u32 (UInt32.ofNat n))).get? "_k" = some (.u32 (UInt32.ofNat n)) := by
    obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hk
    rw [Env.get?_set_self, hv0]; rfl
  refine callAt_none (P := fun m' => I m' []) hlk hfr llistDef_body ?_
  refine s_var hk (ev_pq hpar hr.cnt) ?_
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
    have hF := Rbtree.rep_first hlkF hown (hI _ _ hIi) d
    rw [List.head?_cons] at hF
    refine ex_call_to hrl' (Llist.args_own (fun _ => hpl')) hF ?_
    obtain ⟨m1, hc1, hI1⟩ := hD mi q rest hIi
    have hrq : ((l.set "_i" (.u32 (UInt32.ofNat i))).set "_r" (encPtr (some q))).get? "_r" =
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

end rbtree

end Amcc.Gen.Cascdel
