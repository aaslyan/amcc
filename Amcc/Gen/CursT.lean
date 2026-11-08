import Amcc.Gen.CursL
import Amcc.Gen.ThashRest
import Amcc.Gen.ThashRemove

/-!
# The hash cursor (card `cursors`)

`Thash`'s `curs` (`Curs.thashFuns`), over any key and either uniqueness
(`ThashC.G`). The hash's set `rs` is, in memory, `nb` chains `chs` (`Bks`);
the cursor at `cp` holds the owner, a bucket `i` and a row, and stands for
`TCur`: the rest of the walk is the part of chain `i` from the row on,
followed by the chains after `i`. After `Reset` it is `chs.flatten`, a
permutation of `rs`.

`Scan(i)` finds the first bucket from `i` whose chain is not empty
(`FirstFrom`). Every cursor function reads the hash before it writes the
cursor; the hash's facts after the writes need the cursor apart from what
the hash reads (`TSep`), which the client keeps (`tkeeps`).
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.Curs

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.ThashC
open Amcc.Gen.RbtreeC (encPtr)

theorem gs {e : Env} {x y : Ident} (h : y ≠ x) (v : Value) {w : Option Value} (h' : e.get? y = w) :
    (e.set x v).get? y = w := by rw [Env.get?_set_ne _ h]; exact h'

theorem gself {e : Env} {x : Ident} (v : Value) (h : (e.get? x).isSome) : (e.set x v).get? x = some v := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h; rw [Env.get?_set_self, hw]; rfl

end Amcc.Gen.Curs

namespace Amcc.Gen.ThashC

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen Amcc.Gen.Curs
open Amcc.Gen.RbtreeC (encPtr)

/-- `frame_get`, with the bucket array's local. -/
macro "tf_get" hown:term : tactic => `(tactic| (
  revert $hown; unfold OwnerAt; (try unfold frameOfV);
    cases (FieldCtx.glob _) <;> intro hh <;> (try subst hh) <;>
    simp [Env.get?, bp, nlv, initV, ptrL, u32L, nul, LocalDef.zeroed, Thash.bucketsL]))

namespace G

variable (t : G) {k : String}

/-- **The buckets at `o`**: `nb` chains `chs`, the block holding their heads,
each linked through the rows' `next`; no block when `nb = 0`. -/
def Bks (m : Mem) (o : Path) (nb : Nat) (chs : List (List Path)) : Prop :=
  rdP m o t.bN = some (.u32 (UInt32.ofNat nb)) ∧ chs.length = nb ∧ nb ≤ 2 ^ 30 ∧
    ((nb = 0 ∧ rdP m o t.bE = some .null) ∨
     (∃ b, rdP m o t.bE = some (.ptr ⟨.blk b, []⟩) ∧
       readMem m ⟨.blk b, []⟩ = some (.arr (chs.map (fun ch => encPtr ch.head?))) ∧
       ∀ i (h : i < chs.length), Chain m t.nx chs[i].head? chs[i]))

theorem rep_bks {m : Mem} {o : Path} {rs : List Path} (hr : t.Rep m o rs) :
    ∃ nb chs, t.Bks m o nb chs ∧ chs.flatten.Perm rs := by
  obtain ⟨nb, chs, hbN, -, hcase, hperm, -⟩ := hr
  refine ⟨nb, chs, ⟨hbN, ?_, ?_, ?_⟩, hperm⟩
  · rcases hcase with ⟨rfl, -, rfl⟩ | ⟨-, b, -, ⟨-, h, -⟩, -⟩
    · rfl
    · exact h
  · rcases hcase with ⟨rfl, -, -⟩ | ⟨⟨j, -, hj, rfl⟩, -⟩
    · omega
    · exact Nat.pow_le_pow_right (by decide) hj
  · rcases hcase with ⟨h1, h2, -⟩ | ⟨-, b, hE, ⟨hblk, -, hchs⟩, -⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨b, hE, hblk, fun i h => (hchs i h).1⟩

/-- The first bucket from `i` whose chain is not empty, or `nb`. -/
def FirstFrom (chs : List (List Path)) (nb i j : Nat) : Prop :=
  i ≤ j ∧ j ≤ nb ∧ (∀ s, i ≤ s → s < j → chs[s]? = some []) ∧ (j < nb → ∃ x xs, chs[j]? = some (x :: xs))

/-- What `Scan`'s loop leaves: `_r` the head of the first non-empty bucket
from `i` (index in `_x`), or `NULL` with every bucket from `i` empty. -/
def ScanOut (chs : List (List Path)) (nb i : Nat) (lc : Env) : Prop :=
  (lc.get? "_r" = some .null ∧ ∀ s, i ≤ s → s < nb → chs[s]? = some []) ∨
  (∃ j, FirstFrom chs nb i j ∧ j < nb ∧ lc.get? "_x" = some (.u32 (UInt32.ofNat j)) ∧
    ∃ x xs, chs[j]? = some (x :: xs) ∧ lc.get? "_r" = some (.ptr x))

theorem u32_sub {a b : Nat} (h : b ≤ a) (ha : a < 2 ^ 32) :
    UInt32.ofNat a - UInt32.ofNat b = UInt32.ofNat (a - b) := by
  apply UInt32.toNat.inj
  have h1 : (UInt32.ofNat a).toNat = a := by rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt ha
  have h2 : (UInt32.ofNat b).toNat = b := by rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, h1, h2]; exact h), h1, h2,
    UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

theorem u32_add (a b : Nat) : UInt32.ofNat a + UInt32.ofNat b = UInt32.ofNat (a + b) := by
  apply UInt32.toNat.inj; simp [UInt32.toNat_ofNat', UInt32.toNat_add, Nat.add_mod]

theorem u32_toNat {a : Nat} (h : a < 2 ^ 32) : (UInt32.ofNat a).toNat = a := by
  rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt h

/-- **`Scan(i)`**, `i ≤ nb`: the first bucket from `i` whose chain is not
empty, or `nb`; nothing is written. -/
theorem tScan_spec {p : Program} (hlk : lookupFun p (fnN t.c k "Scan") = .ok (tScanDef t.c k))
    {m : Mem} {o : Path} {nb : Nat} {chs : List (List Path)} (hown : OwnerAt t.c o)
    (hg : ∀ g, t.c.glob = some g → ∃ v, Env.get? m.glb g = some v) (hb : t.Bks m o nb chs)
    {i : Nat} (hi : i ≤ nb) (d : Nat) :
    ∃ j, FirstFrom chs nb i j ∧
      callAt p d m (fnN t.c k "Scan") (argsV t.c o ++ [.u32 (UInt32.ofNat i)]) = .ok (m, some (.u32 (UInt32.ofNat j))) := by
  obtain ⟨hbN, hlen, hnb, hcase⟩ := hb
  have hfr := frame_fnPV (c := t.c) (m := m) hown hg (op := s!"{k}_Scan") (ps := [("i", .scalar .u32)])
    (r := some (.scalar .u32))
    (ls := [ptrL "_r" t.c.elem, u32L "_nb", Thash.bucketsL t.c "_b", u32L "_k", u32L "_j", u32L "_x"])
    (body := [ set (lv "_nb") (t.c.rpf "buckets_n"), set (lv "_b") (t.c.rpf "buckets_elems")
    , set (lv "_k") (sub (rv "_nb") (rv "i"))
    , loopW "_j" (.var "_k") (isNull "_r" t.c.elem)
        [set (lv "_x") (add (rv "i") (rv "_j")), set (lv "_r") (.rd (Thash.slot "_b" "_x"))]
    , when (isNull "_r" t.c.elem) [ret (rv "_nb")]
    , ret (rv "_x") ]) rfl (by simp [ptrL, nul, u32L, Thash.bucketsL, LocalDef.zeroed, ConstInit]) (vs := [.u32 (UInt32.ofNat i)]) rfl
  generalize hloc : frameOfV t.c o [("i", .scalar .u32)] [.u32 (UInt32.ofNat i)]
    [ptrL "_r" t.c.elem, u32L "_nb", Thash.bucketsL t.c "_b", u32L "_k", u32L "_j", u32L "_x"] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; tf_get hown
  have hiv : loc.get? "i" = some (.u32 (UInt32.ofNat i)) := by rw [← hloc]; tf_get hown
  have hr0 : loc.get? "_r" = some .null := by rw [← hloc]; tf_get hown
  have hnb0 : (loc.get? "_nb").isSome := by rw [← hloc]; tf_get hown
  have hb0 : (loc.get? "_b").isSome := by rw [← hloc]; tf_get hown
  have hk0 : (loc.get? "_k").isSome := by rw [← hloc]; tf_get hown
  have hx0 : (loc.get? "_x").isSome := by rw [← hloc]; tf_get hown
  -- the block's value, as a local
  obtain ⟨bv, hbE, hbv⟩ : ∃ bv, rdP m o t.bE = some bv ∧
      (0 < nb → ∃ b, bv = .ptr ⟨.blk b, []⟩ ∧ readMem m ⟨.blk b, []⟩ = some (.arr (chs.map (fun ch => encPtr ch.head?))) ∧
        ∀ i (h : i < chs.length), Chain m t.nx chs[i].head? chs[i]) := by
    rcases hcase with ⟨h0, h1⟩ | ⟨b, h1, h2, h3⟩
    · exact ⟨_, h1, fun h => by omega⟩
    · exact ⟨_, h1, fun _ => ⟨b, rfl, h2, h3⟩⟩
  let l1 := loc.set "_nb" (.u32 (UInt32.ofNat nb))
  let l2 := l1.set "_b" bv
  let l3 := l2.set "_k" (.u32 (UInt32.ofNat (nb - i)))
  have hnb32 : nb < 2 ^ 32 := by omega
  have e3 : ∀ y, y ≠ "_nb" → y ≠ "_b" → y ≠ "_k" → l3.get? y = loc.get? y := fun y h1 h2 h3 =>
    gs h3 _ (gs h2 _ (gs h1 _ rfl))
  have h3nb : l3.get? "_nb" = some (.u32 (UInt32.ofNat nb)) := gs (by decide) _ (gs (by decide) _ (gself _ hnb0))
  have h3b : l3.get? "_b" = some bv := gs (by decide) _ (gself _ (by rw [gs (by decide) _ rfl]; exact hb0))
  have h3k : l3.get? "_k" = some (.u32 (UInt32.ofNat (nb - i))) :=
    gself _ (by rw [gs (by decide) _ (gs (by decide) _ rfl)]; exact hk0)
  -- the loop
  let Fix (lc : Env) : Prop := lc.get? "i" = some (.u32 (UInt32.ofNat i)) ∧
    lc.get? "_nb" = some (.u32 (UInt32.ofNat nb)) ∧ lc.get? "_b" = some bv ∧ (lc.get? "_x").isSome
  let I (j : Nat) (σ : CSubset.Store) : Prop := ∃ lc, σ = m.toStore lc ∧ Fix lc ∧ (lc.get? "_j").isSome ∧
    ((lc.get? "_r" = some .null ∧ ∀ s, i ≤ s → s < i + j → chs[s]? = some []) ∨
     (0 < j ∧ ∃ j', j' + 1 = i + j ∧ FirstFrom chs nb i j' ∧ j' < nb ∧ lc.get? "_x" = some (.u32 (UInt32.ofNat j')) ∧
       ∃ x xs, chs[j']? = some (x :: xs) ∧ lc.get? "_r" = some (.ptr x)))
  let E (σ : CSubset.Store) : Prop := ∃ lc, σ = m.toStore lc ∧ Fix lc ∧ ScanOut chs nb i lc
  have hj0 : (l3.get? "_j").isSome := by rw [e3 _ (by decide) (by decide) (by decide)]; rw [← hloc]; tf_get hown
  have hfix3 : Fix l3 := ⟨by rw [e3 _ (by decide) (by decide) (by decide)]; exact hiv, h3nb, h3b,
    by rw [e3 _ (by decide) (by decide) (by decide)]; exact hx0⟩
  have hloop : ∀ (as : List Stmt) (Q : CSubset.Store → Outcome → Prop),
      (∀ lc, Fix lc → ScanOut chs nb i lc → Ex p (cl p d) as (m.toStore lc) Q) →
      Ex p (cl p d) (loopW "_j" (.var "_k") (isNull "_r" t.c.elem)
        [set (lv "_x") (add (rv "i") (rv "_j")), set (lv "_r") (.rd (Thash.slot "_b" "_x"))] :: as) (m.toStore l3) Q := by
    intro as Q K
    have hkv : evalIndex (m.toStore l3) (.var "_k") = .ok (nb - i) := by
      simp only [evalIndex, Store.getLocal, Mem.toStore, h3k, bind, Except.bind]
      rw [u32_toNat (by omega)]
    refine ex_forW_inv (n := nb - i) hkv I E ?_ ?_
      ⟨l3, rfl, hfix3, hj0, Or.inl ⟨by rw [e3 _ (by decide) (by decide) (by decide)]; exact hr0, fun s h1 h2 => by omega⟩⟩
      (fun σ' ⟨lc, h1, h2, h3⟩ => h1 ▸ K lc h2 h3)
    · rintro j σ hj ⟨lc, rfl, ⟨hfi, hfnb, hfb, hfx⟩, hfj, hcase'⟩
      rw [toStore_setLocal]
      let lj := lc.set "_j" (.u32 (UInt32.ofNat j))
      have hfixj : Fix lj := ⟨gs (by decide) _ hfi, gs (by decide) _ hfnb, gs (by decide) _ hfb,
        by rw [gs (by decide) _ rfl]; exact hfx⟩
      rcases hcase' with ⟨hrn, hempty⟩ | ⟨hjpos, j', hj', hff, hj'nb, hxj, x, xs, hchj, hrx⟩
      · -- the guard holds: read bucket `i + j`
        refine Or.inr ⟨(ev_bin (by decide) (by decide) (ev_var (gs (by decide) _ hrn)) rfl).trans rfl, ?_⟩
        have hij : i + j < nb := by omega
        obtain ⟨b, rfl, hblk, hchs⟩ := hbv (by omega)
        have hil : i + j < chs.length := by omega
        let lx := lj.set "_x" (.u32 (UInt32.ofNat (i + j)))
        have hxv : lx.get? "_x" = some (.u32 (UInt32.ofNat (i + j))) := gself _ hfixj.2.2.2
        obtain ⟨x0, hx0'⟩ := Option.isSome_iff_exists.mp hfixj.2.2.2
        refine ex_cons (x_set_var hx0'
          (ev_bin_ok (by decide) (by decide) (ev_var hfixj.1) (ev_var (gself _ hfj)) (by
            simp only [evalBin, u32_add]; rfl))) ?_
        have hslot : (chs.map (fun ch => encPtr ch.head?))[(UInt32.ofNat (i + j)).toNat]? = some (encPtr chs[i + j].head?) := by
          rw [u32_toNat (by omega), List.getElem?_map, List.getElem?_eq_getElem hil]; rfl
        refine ex_cons (x_set_var (by rw [gs (by decide) _ (gs (by decide) _ hrn)])
          (ev_idx (gs (by decide) _ hfixj.2.2.1) hxv (by rw [← readMem_root]; exact hblk) hslot)) (ex_nil ⟨rfl, ?_⟩)
        refine ⟨_, rfl, ⟨gs (by decide) _ (gs (by decide) _ hfixj.1), gs (by decide) _ (gs (by decide) _ hfixj.2.1),
          gs (by decide) _ (gs (by decide) _ hfixj.2.2.1), by rw [gs (by decide) _ hxv]; rfl⟩,
          by rw [gs (by decide) _ (gs (by decide) _ (gself _ hfj))]; rfl, ?_⟩
        have hgr : (lx.set "_r" (encPtr chs[i + j].head?)).get? "_r" = some (encPtr chs[i + j].head?) :=
          gself _ (by rw [gs (by decide) _ (gs (by decide) _ hrn)]; rfl)
        cases hch : chs[i + j] with
        | nil =>
          refine Or.inl ⟨by rw [hch] at hgr; rw [hgr]; rfl, fun s h1 h2 => ?_⟩
          rcases Nat.lt_or_ge s (i + j) with h | h
          · exact hempty s h1 h
          · have : s = i + j := by omega
            subst this; rw [List.getElem?_eq_getElem hil, hch]
        | cons x xs =>
          refine Or.inr ⟨by omega, i + j, rfl, ⟨by omega, by omega, fun s h1 h2 => hempty s h1 h2,
            fun _ => ⟨x, xs, by rw [List.getElem?_eq_getElem hil, hch]⟩⟩, hij,
            by rw [gs (by decide) _ hxv], x, xs, by rw [List.getElem?_eq_getElem hil, hch], by rw [hch] at hgr; rw [hgr]; rfl⟩
      · -- the guard fails: a row was found
        refine Or.inl ⟨(ev_bin (by decide) (by decide) (ev_var (gs (by decide) _ hrx)) rfl).trans rfl,
          ⟨lj, rfl, hfixj, Or.inr ⟨j', hff, hj'nb, gs (by decide) _ hxj, x, xs, hchj, gs (by decide) _ hrx⟩⟩⟩
    · rintro σ ⟨lc, rfl, ⟨hfi, hfnb, hfb, hfx⟩, hfj, hcase'⟩
      rw [toStore_setLocal]
      have hfixj : Fix (lc.set "_j" (.u32 (UInt32.ofNat (nb - i)))) := ⟨gs (by decide) _ hfi, gs (by decide) _ hfnb,
        gs (by decide) _ hfb, by rw [gs (by decide) _ rfl]; exact hfx⟩
      refine ⟨_, rfl, hfixj, ?_⟩
      rcases hcase' with ⟨hrn, hempty⟩ | ⟨-, j', -, hff, hj'nb, hxj, x, xs, hchj, hrx⟩
      · exact Or.inl ⟨gs (by decide) _ hrn, fun s h1 h2 => hempty s h1 (by omega)⟩
      · exact Or.inr ⟨j', hff, hj'nb, gs (by decide) _ hxj, x, xs, hchj, gs (by decide) _ hrx⟩
  let body : List Stmt := [ set (lv "_nb") (t.c.rpf "buckets_n"), set (lv "_b") (t.c.rpf "buckets_elems")
    , set (lv "_k") (sub (rv "_nb") (rv "i"))
    , loopW "_j" (.var "_k") (isNull "_r" t.c.elem)
        [set (lv "_x") (add (rv "i") (rv "_j")), set (lv "_r") (.rd (Thash.slot "_b" "_x"))]
    , when (isNull "_r" t.c.elem) [ret (rv "_nb")]
    , ret (rv "_x") ]
  suffices H : Ex p (cl p d) body (m.toStore loc) (fun σ o => ∃ v, outV o = some v ∧
      (σ.toMem = m ∧ ∃ j, FirstFrom chs nb i j ∧ v = .u32 (UInt32.ofNat j))) by
    obtain ⟨m', v, hc, rfl, j, hff, rfl⟩ := callAt_some
      (P := fun m' v => m' = m ∧ ∃ j, FirstFrom chs nb i j ∧ v = .u32 (UInt32.ofNat j)) hlk hfr rfl H
    exact ⟨j, hff, hc⟩
  refine s_var hnb0 (ev_pq hpar hbN) ?_
  refine s_var (by rw [gs (by decide) _ rfl]; exact hb0) (ev_pq (gs (by decide) _ hpar) hbE) ?_
  refine s_var (by rw [gs (by decide) _ (gs (by decide) _ rfl)]; exact hk0)
    (ev_bin_ok (by decide) (by decide) (ev_var (gs (by decide) _ (gself _ hnb0)))
      (ev_var (gs (by decide) _ (gs (by decide) _ hiv))) (by simp only [evalBin, u32_sub hi hnb32]; rfl)) ?_
  refine hloop _ _ (fun lc hfix hout => ?_)
  rcases hout with ⟨hrn, hempty⟩ | ⟨j, hff, -, hxj, x, xs, -, hrx⟩
  · refine ex_whenB ((ev_bin (by decide) (by decide) (ev_var hrn) rfl).trans rfl)
      (fun _ => ex_ret (x_ret_some (ev_var hfix.2.1)) ⟨_, rfl, rfl, nb,
        ⟨hi, Nat.le_refl _, fun s h1 h2 => hempty s h1 h2, fun h => absurd h (Nat.lt_irrefl _)⟩, rfl⟩)
      (fun h => nomatch h)
  · refine ex_whenB ((ev_bin (by decide) (by decide) (ev_var hrx) rfl).trans rfl) (fun h => nomatch h)
      (fun _ => ex_ret (x_ret_some (ev_var hxj)) ⟨_, rfl, rfl, j, hff, rfl⟩)

/-! ## The walk -/

/-- The cursor's three fields. -/
abbrev tF : List Ident := ["parent", "bucket", "row"]

/-- **The hash cursor at `cp`, on the hash at `o` holding `rs` in the
chains `chs`, has the rest `rest` to walk**: it holds `o`, a bucket `i` and
the head of `rest`; a non-empty rest is a non-empty suffix of chain `i`
followed by the chains after `i`. -/
def TCur (m : Mem) (cp o : Path) (rs : List Path) (chs : List (List Path)) (rest : List Path) : Prop :=
  ∃ nb i, t.Bks m o nb chs ∧ chs.flatten.Perm rs ∧ rdP m cp "parent" = some (.ptr o) ∧
    rdP m cp "bucket" = some (.u32 (UInt32.ofNat i)) ∧ rdP m cp "row" = some (encPtr rest.head?) ∧ i ≤ nb ∧
    (rest ≠ [] → i < nb ∧ ∃ suf, suf ≠ [] ∧ suf <:+ chs[i]! ∧ rest = suf ++ (chs.drop (i + 1)).flatten)

/-- The cursor's fields are apart from what the hash reads. -/
def TSep (m : Mem) (o : Path) (rs : List Path) (cp : Path) : Prop :=
  ∀ r, t.repFp m o rs r → ∀ f ∈ tF, (fldPath cp f).overlaps r = false

theorem mem_chs {chs : List (List Path)} {rs : List Path} (hp : chs.flatten.Perm rs) {i : Nat} (hi : i < chs.length)
    {x : Path} (hx : x ∈ chs[i]) : x ∈ rs :=
  hp.subset (List.mem_flatten.mpr ⟨_, List.getElem_mem hi, hx⟩)

/-- The buckets are kept by anything that keeps what the hash reads. -/
theorem bks_keep {m m' : Mem} {o : Path} {nb : Nat} {chs : List (List Path)} {rs : List Path}
    (hb : t.Bks m o nb chs) (hp : chs.flatten.Perm rs) (hag : ∀ r, t.repFp m o rs r → readMem m' r = readMem m r) :
    t.Bks m' o nb chs := by
  obtain ⟨hbN, hlen, hnb, hcase⟩ := hb
  have hO : ∀ f, f ∈ t.parFields → rdP m' o f = rdP m o f := fun f hf => hag _ (Or.inl ⟨f, hf, rfl⟩)
  refine ⟨by rw [hO _ (by simp [parFields])]; exact hbN, hlen, hnb, ?_⟩
  rcases hcase with ⟨h1, h2⟩ | ⟨b, hE, hblk, hch⟩
  · exact Or.inl ⟨h1, by rw [hO _ (by simp [parFields])]; exact h2⟩
  · refine Or.inr ⟨b, by rw [hO _ (by simp [parFields])]; exact hE, ?_, fun i h => (hch i h).keep (fun x hx => ?_)⟩
    · rw [hag _ (Or.inr (Or.inr ⟨b, hE, rfl⟩))]; exact hblk
    · exact hag _ (Or.inr (Or.inl ⟨x, _, mem_chs hp h hx, by simp [rowFields], rfl⟩))

/-- **The hash and the cursor's separation are kept by the cursor's writes.** -/
theorem tkeeps {m m' : Mem} {o cp : Path} {rs : List Path} (hr : t.Rep m o rs) (hw : CW cp tF m m')
    (hsep : t.TSep m o rs cp) : t.Rep m' o rs ∧ t.TSep m' o rs cp := by
  have hag : ∀ r, t.repFp m o rs r → readMem m' r = readMem m r := fun r h => hw r (hsep r h)
  refine ⟨t.rep_frame hr hag, fun r h f hf => hsep r ?_ f hf⟩
  rcases h with h | h | ⟨b, hE, rfl⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr ⟨b, ?_, rfl⟩)
    exact (hag _ (Or.inl ⟨t.bE, by simp [parFields], rfl⟩)).symm.trans hE

theorem TCur.keep {m m' : Mem} {cp o : Path} {rs : List Path} {chs : List (List Path)} {rest : List Path}
    (h : t.TCur m cp o rs chs rest) (hag : ∀ r, t.repFp m o rs r → readMem m' r = readMem m r)
    (hc : ∀ f ∈ tF, rdP m' cp f = rdP m cp f) : t.TCur m' cp o rs chs rest := by
  obtain ⟨nb, i, hb, hp, h1, h2, h3, h4, h5⟩ := h
  exact ⟨nb, i, t.bks_keep hb hp hag, hp, (hc _ (by simp)).trans h1, (hc _ (by simp)).trans h2,
    (hc _ (by simp)).trans h3, h4, h5⟩

theorem flat_skip {chs : List (List Path)} {i j : Nat} (hij : i ≤ j) (hj : j ≤ chs.length)
    (he : ∀ s, i ≤ s → s < j → chs[s]? = some []) : (chs.drop i).flatten = (chs.drop j).flatten := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ih (by omega) (by omega) (fun s h1 h2 => he s h1 (by omega))]
    have hjl : i + n < chs.length := by omega
    rw [List.drop_eq_getElem_cons hjl, List.flatten_cons]
    have := he (i + n) (by omega) (by omega)
    rw [List.getElem?_eq_getElem hjl] at this
    rw [Option.some.inj this, List.nil_append]; rfl

theorem flat_at {chs : List (List Path)} {j : Nat} (hj : j < chs.length) :
    (chs.drop j).flatten = chs[j] ++ (chs.drop (j + 1)).flatten := by
  rw [List.drop_eq_getElem_cons hj, List.flatten_cons]

/-- A row of a suffix of a chain links to the next row of the suffix. -/
theorem Chain.suffix_link {m : Mem} {f : Ident} {p : Option Path} {ch s : List Path} {x : Path}
    (hc : Chain m f p ch) (hs : (x :: s) <:+ ch) : rdP m x f = some (encPtr s.head?) := by
  obtain ⟨pre, rfl⟩ := hs
  have hl : pre.length < (pre ++ x :: s).length := by simp
  have := Chain.get hc pre.length hl
  simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero] at this
  rw [this]
  congr 2
  rw [List.getElem?_append_right (by omega), show pre.length + 1 - pre.length = 1 by omega]
  cases s <;> rfl

/-- The head of bucket `j`, read by `tHead` into `x`: `encPtr` of chain `j`'s
head when `j < nb`, else the local as it was. -/
theorem ex_head {p : Program} {cc : Cl} {m : Mem} {o : Path} {nb : Nat} {chs : List (List Path)}
    (hb : t.Bks m o nb chs) {loc : Env} {x : Ident} {j : Nat} {as : List Stmt} {Q : CSubset.Store → Outcome → Prop}
    (hpar : loc.get? "parent" = some (.ptr o)) (hi : loc.get? "_i" = some (.u32 (UInt32.ofNat j))) (hjn : j ≤ nb)
    (hbl : (loc.get? "_b").isSome) (hx : (loc.get? x).isSome) (hxb : x ≠ "_b")
    (K : ∀ loc', (∀ y, y ≠ "_b" → y ≠ x → loc'.get? y = loc.get? y) →
      (j < nb → loc'.get? x = some (encPtr chs[j]!.head?)) → (nb ≤ j → loc'.get? x = loc.get? x) →
      Ex p cc as (m.toStore loc') Q) :
    Ex p cc (tHead t.c x :: as) (m.toStore loc) Q := by
  obtain ⟨hbN, hlen, hnb, hcase⟩ := hb
  have hlt : evalExpr (m.toStore loc) (lt (rv "_i") (t.c.rpf "buckets_n")) = .ok (.bool (decide (j < nb))) := by
    refine ev_bin_ok (by decide) (by decide) (ev_var hi) (ev_pq hpar hbN) ?_
    simp only [evalBin, u32_lt_iff hjn (by omega)]
  refine ex_whenB hlt (fun ht => ?_) (fun hf => K loc (fun _ _ _ => rfl) (fun h => by simp [h] at hf) (fun _ => rfl))
  have hj : j < nb := by simpa using ht
  rcases hcase with ⟨h0, -⟩ | ⟨b, hE, hblk, -⟩
  · omega
  have hjl : j < chs.length := by omega
  let l1 := loc.set "_b" (.ptr ⟨.blk b, []⟩)
  have h1b : l1.get? "_b" = some (.ptr ⟨.blk b, []⟩) := gself _ hbl
  have h1i : l1.get? "_i" = some (.u32 (UInt32.ofNat j)) := gs (by decide) _ hi
  have hslot : (chs.map (fun ch => encPtr ch.head?))[(UInt32.ofNat j).toNat]? = some (encPtr chs[j].head?) := by
    rw [u32_toNat (by omega), List.getElem?_map, List.getElem?_eq_getElem hjl]; rfl
  refine s_var hbl (ev_pq hpar hE) (s_var (by rw [gs hxb _ rfl]; exact hx)
    (ev_idx h1b h1i (by rw [← readMem_root]; exact hblk) hslot) ?_)
  refine K _ (fun y h1 h2 => by rw [gs h2 _ (gs h1 _ rfl)]) (fun _ => by
    rw [gself _ (by rw [gs hxb _ rfl]; exact hx), getElem!_pos chs j hjl]) (fun h => by omega)

/-- `Reset`'s frame, a body that names `parent`: the cursor, the owner, the
locals at their constants. -/
def frameRP (o cp : Path) (ls : List LocalDef) : Env := ("curs", .ptr cp) :: ("parent", .ptr o) :: nlv ls

theorem frame_resetP {m : Mem} {cp o : Path} (hown : OwnerAt t.c o)
    (hg : ∀ g, t.c.glob = some g → ∃ v, Env.get? m.glb g = some v) {ls : List LocalDef} {body : List Stmt}
    (hm : stmtMentions "parent" (blk body) = true) (hls : ∀ ld ∈ ls, ConstInit ld.init) :
    buildFrame m (resetDef t.c k ls body) (.ptr cp :: argsV t.c o) = .ok (frameRP o cp ls) := by
  unfold OwnerAt at hown
  unfold frameRP
  cases hc : t.c.glob with
  | none =>
    simp only [resetDef, buildFrame, FieldCtx.params, FieldCtx.parentL, argsV, hc, hm, if_true, List.nil_append]
    simp only [bindParams, bind, Except.bind]
    refine (foldlM_consts (fun acc ld h => by simp [ev_initV h]) ls _ hls).trans ?_
    simp
  | some g =>
    rw [hc] at hown; subst hown
    obtain ⟨v, hv⟩ := hg g hc
    simp only [resetDef, buildFrame, FieldCtx.params, FieldCtx.parentL, argsV, hc, hm, if_true,
      List.singleton_append, List.foldlM_cons]
    simp only [bindParams, bind, Except.bind]
    rw [ev_addr_glob hv]
    simp only
    refine (foldlM_consts (fun acc ld h => by simp [ev_initV h]) ls _ hls).trans ?_
    simp

theorem args_par {m : Mem} {loc : Env} {o : Path} (hpar : loc.get? "parent" = some (.ptr o)) {e : Expr} {v : Value}
    (he : evalExpr (m.toStore loc) e = .ok v) :
    (t.c.args ++ [e]).mapM (evalExpr (m.toStore loc)) = .ok (argsV t.c o ++ [v]) := by
  unfold FieldCtx.args argsV
  cases t.c.glob with
  | none => exact mapM_evalExpr_cons (ev_var hpar) (mapM_evalExpr_cons he rfl)
  | some _ => exact mapM_evalExpr_cons he rfl

/-- The rest from bucket `j` on, `FirstFrom` the start: empty, or chain `j`
(not empty) and the chains after it. -/
theorem rest_from {chs : List (List Path)} {nb i j : Nat} (hl : chs.length = nb) (hf : FirstFrom chs nb i j) :
    (chs.drop i).flatten = (chs.drop j).flatten ∧ (j = nb → (chs.drop j).flatten = []) ∧
      (j < nb → ∃ x xs, chs[j]! = x :: xs ∧ (chs.drop j).flatten = chs[j]! ++ (chs.drop (j + 1)).flatten) := by
  obtain ⟨h1, h2, h3, h4⟩ := hf
  refine ⟨flat_skip h1 (by omega) h3, fun h => by subst h; rw [← hl, List.drop_length]; rfl, fun h => ?_⟩
  obtain ⟨x, xs, hx⟩ := h4 h
  have hjl : j < chs.length := by omega
  rw [List.getElem?_eq_getElem hjl] at hx
  refine ⟨x, xs, by rw [getElem!_pos chs j hjl]; exact Option.some.inj hx, ?_⟩
  rw [getElem!_pos chs j hjl]; exact flat_at hjl

/-- The cursor's state after a scan found bucket `j` from `i`, the rest
being chain `j` on. -/
theorem tcur_of_scan {m : Mem} {cp o : Path} {rs : List Path} {nb : Nat} {chs : List (List Path)} {i j : Nat}
    (hb : t.Bks m o nb chs) (hp : chs.flatten.Perm rs) (hf : FirstFrom chs nb i j)
    (h1 : rdP m cp "parent" = some (.ptr o)) (h2 : rdP m cp "bucket" = some (.u32 (UInt32.ofNat j)))
    (h3 : rdP m cp "row" = some (if j < nb then encPtr chs[j]!.head? else .null)) :
    t.TCur m cp o rs chs (chs.drop i).flatten := by
  obtain ⟨e1, e2, e3⟩ := rest_from hb.2.1 hf
  refine ⟨nb, j, hb, hp, h1, h2, ?_, hf.2.1, fun hne => ?_⟩
  · rw [h3, e1]
    by_cases hj : j < nb
    · obtain ⟨x, xs, hx, he⟩ := e3 hj; rw [if_pos hj, he, hx]; rfl
    · rw [if_neg hj, e2 (by have := hf.2.1; omega)]; rfl
  · by_cases hj : j < nb
    · obtain ⟨x, xs, hx, he⟩ := e3 hj
      exact ⟨hj, chs[j]!, by rw [hx]; exact List.cons_ne_nil _ _, List.suffix_refl _, by rw [e1, he]⟩
    · exact absurd (by rw [e1, e2 (by have := hf.2.1; omega)]) hne

/-- **`Reset(curs, o)`**: the rest is the hash's chains one after another, a
permutation of its set; only the cursor's fields are written. -/
theorem tReset_spec {p : Program} (hlk : lookupFun p (fnN t.c k "Reset") = .ok (tResetDef t.c k))
    (hlkS : lookupFun p (fnN t.c k "Scan") = .ok (tScanDef t.c k))
    {m : Mem} {cp o : Path} {rs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (hsep : t.TSep m o rs cp)
    (hok : ∀ f ∈ tF, (rdP m cp f).isSome) (d : Nat) :
    ∃ chs, chs.flatten.Perm rs ∧ ∃ m', callAt p (d + 1) m (fnN t.c k "Reset") (.ptr cp :: argsV t.c o) = .ok (m', none) ∧
      t.TCur m' cp o rs chs chs.flatten ∧ CW cp tF m m' := by
  obtain ⟨nb, chs, hb, hp⟩ := t.rep_bks hr
  have hg := t.rep_glob hr hown
  refine ⟨chs, hp, ?_⟩
  obtain ⟨j, hf, hscan⟩ := t.tScan_spec hlkS hown hg hb (Nat.zero_le nb) d
  let ls := [u32L "_i", ptrL "_r" t.c.elem, Thash.bucketsL t.c "_b"]
  have hfr := t.frame_resetP (k := k) (m := m) (cp := cp) hown hg (ls := ls)
    (body := [ callTo "_i" (fnN t.c k "Scan") (t.c.args ++ [u32l 0]), tHead t.c "_r"
    , set (cf "parent") (rv "parent"), set (cf "bucket") (rv "_i"), set (cf "row") (rv "_r") ])
    (by cases h : t.c.glob <;> simp only [FieldCtx.args, h] <;> rfl)
    (by simp [ls, ptrL, nul, u32L, Thash.bucketsL, LocalDef.zeroed, ConstInit])
  let loc := frameRP o cp ls
  have hpar : loc.get? "parent" = some (.ptr o) := rfl
  let l1 := loc.set "_i" (.u32 (UInt32.ofNat j))
  obtain ⟨w1, hw1⟩ := Option.isSome_iff_exists.mp (hok "parent" (by simp))
  obtain ⟨w2, hw2⟩ := Option.isSome_iff_exists.mp (hok "bucket" (by simp))
  obtain ⟨w3, hw3⟩ := Option.isSome_iff_exists.mp (hok "row" (by simp))
  have hjn := hf.2.1
  refine callAt_none (P := fun m' => t.TCur m' cp o rs chs chs.flatten ∧ CW cp tF m m') hlk hfr rfl
    (ex_call_to rfl (t.args_par hpar rfl) hscan
      (t.ex_head hb (gs (by decide) _ hpar) (gself _ rfl) hjn rfl rfl (by decide) (fun loc' hk hlt hge => ?_)))
  have hcu : loc'.get? "curs" = some (.ptr cp) := by rw [hk _ (by decide) (by decide)]; rfl
  have hpa : loc'.get? "parent" = some (.ptr o) := by rw [hk _ (by decide) (by decide)]; rfl
  have hiv : loc'.get? "_i" = some (.u32 (UInt32.ofNat j)) := by rw [hk _ (by decide) (by decide)]; exact gself _ rfl
  let rv0 : Value := if j < nb then encPtr chs[j]!.head? else .null
  have hrv : loc'.get? "_r" = some rv0 := by
    by_cases h : j < nb
    · rw [hlt h]; simp [rv0, h]
    · rw [hge (by omega), gs (by decide) _ rfl]; simp only [rv0, h, if_false]; rfl
  let m1 := wrP m cp "parent" (.ptr o)
  let m2 := wrP m1 cp "bucket" (.u32 (UInt32.ofNat j))
  have hw2' : rdP m1 cp "bucket" = some w2 := by rw [rdP_wrP_fld _ cp (by decide)]; exact hw2
  have hw3' : rdP m2 cp "row" = some w3 := by
    rw [rdP_wrP_fld _ cp (by decide), rdP_wrP_fld _ cp (by decide)]; exact hw3
  refine ex_cons (x_set_pq hcu hw1 (ev_var hpa)) (ex_cons (x_set_pq hcu hw2' (ev_var hiv))
    (ex_cons (x_set_pq hcu hw3' (ev_var hrv)) (ex_nil ⟨rfl, ?_⟩)))
  simp only [Mem.toStore_toMem]
  have hcw : CW cp tF m (wrP m2 cp "row" rv0) :=
    ((CW.wrP (by simp) m _).trans (CW.wrP (by simp) m1 _)).trans (CW.wrP (by simp) m2 _)
  refine ⟨?_, hcw⟩
  have := t.tcur_of_scan (rs := rs) (cp := cp) (i := 0) (t.bks_keep hb hp (fun r h => hcw r (hsep r h))) hp hf
    (by rw [rdP_wrP_fld _ cp (by decide), rdP_wrP_fld _ cp (by decide)]; exact rdP_wrP_self (by rw [hw1]; rfl) _)
    (by rw [rdP_wrP_fld _ cp (by decide)]; exact rdP_wrP_self (by rw [hw2']; rfl) _)
    (rdP_wrP_self (by rw [hw3']; rfl) _)
  rw [List.drop_zero] at this
  exact this

/-- **`ValidQ(curs)`**: whether the rest is non-empty; nothing is written. -/
theorem tValidQ_spec {p : Program} (hlk : lookupFun p (fnN t.c k "ValidQ") = .ok (lValidQDef t.c k))
    {m : Mem} {cp o : Path} {rs : List Path} {chs : List (List Path)} {rest : List Path}
    (hc : t.TCur m cp o rs chs rest) (d : Nat) :
    callAt p d m (fnN t.c k "ValidQ") [.ptr cp] = .ok (m, some (.bool !rest.isEmpty)) := by
  obtain ⟨-, -, -, -, -, -, hrow, -⟩ := hc
  have hfr := frame_fnC0 (c := t.c) (k := k) (m := m) (cp := cp) (op := "ValidQ") (r := some (.scalar .bool))
    (ls := []) (body := [ret (ne (rc "row") t.c.enul)]) rfl (by simp)
  refine callAt_val hlk hfr rfl (ex_ret (x_ret_some ((ev_bin (by decide) (by decide) (ev_pq (frameC_curs cp []) hrow)
    rfl).trans ?_)) ⟨rfl, rfl⟩)
  cases rest <;> rfl

/-- **`Access(curs)`**, the rest `x :: r`: `x`; nothing is written. -/
theorem tAccess_spec {p : Program} (hlk : lookupFun p (fnN t.c k "Access") = .ok (lAccessDef t.c k))
    {m : Mem} {cp o : Path} {rs : List Path} {chs : List (List Path)} {x : Path} {r : List Path}
    (hc : t.TCur m cp o rs chs (x :: r)) (d : Nat) :
    callAt p d m (fnN t.c k "Access") [.ptr cp] = .ok (m, some (.ptr x)) := by
  obtain ⟨-, -, -, -, -, -, hrow, -⟩ := hc
  exact lAccess_spec (v := []) (r := r) hlk hrow d

/-- **`Next(curs)`**, the rest `x :: r`: the rest is `r`; only the bucket
and the row are written. -/
theorem tNext_spec {p : Program} (hlk : lookupFun p (fnN t.c k "Next") = .ok (tNextDef t.c k))
    (hlkS : lookupFun p (fnN t.c k "Scan") = .ok (tScanDef t.c k))
    {m : Mem} {cp o : Path} {rs : List Path} {chs : List (List Path)} {x : Path} {r : List Path}
    (hown : OwnerAt t.c o) (hc : t.TCur m cp o rs chs (x :: r)) (hsep : t.TSep m o rs cp) (d : Nat) :
    ∃ m', callAt p (d + 1) m (fnN t.c k "Next") [.ptr cp] = .ok (m', none) ∧ t.TCur m' cp o rs chs r ∧
      CW cp ["bucket", "row"] m m' := by
  obtain ⟨nb, i, hb, hp, hpar, hbuck, hrow, hile, hne⟩ := hc
  obtain ⟨hin, suf, hsne, hsuf, hrest⟩ := hne (List.cons_ne_nil _ _)
  obtain ⟨y, suf', rfl⟩ : ∃ y suf', suf = y :: suf' := by
    cases suf with
    | nil => exact absurd rfl hsne
    | cons y suf' => exact ⟨y, suf', rfl⟩
  obtain ⟨rfl, hr⟩ := List.cons.inj hrest
  have hg : ∀ g, t.c.glob = some g → ∃ v, Env.get? m.glb g = some v := by
    intro g hg'; have h := hown; unfold OwnerAt at h; rw [hg'] at h; subst h; exact glob_of_rdP hb.1
  have hil : i < chs.length := by rw [hb.2.1]; exact hin
  have hchi : Chain m t.nx chs[i].head? chs[i] := by
    rcases hb.2.2.2 with ⟨h0, -⟩ | ⟨b, -, -, hch⟩
    · omega
    · exact hch i hil
  have hnx : rdP m x t.nx = some (encPtr suf'.head?) :=
    Chain.suffix_link hchi (by rw [← getElem!_pos chs i hil]; exact hsuf)
  let ls := [ptrL "_r" t.c.elem, ptrL "_n" t.c.elem, u32L "_i", u32L "_j", Thash.bucketsL t.c "_b"]
  let body := [ set (lv "_r") (rc "row"), set (lv "_n") (rf "_r" (Thash.nextF t.c)), set (lv "_i") (rc "bucket")
    , when (isNull "_n" t.c.elem)
        [ set (lv "_j") (add (rv "_i") (u32l 1)), callTo "_i" (fnN t.c k "Scan") (t.c.args ++ [rv "_j"]), tHead t.c "_n" ]
    , set (cf "bucket") (rv "_i"), set (cf "row") (rv "_n") ]
  have hfr := frame_fnC (c := t.c) (k := k) (m := m) (cp := cp) (op := "Next") (r := none) (ls := ls) (body := body)
    hown hg hpar (by cases h : t.c.glob <;> simp only [body, FieldCtx.args, h] <;> rfl)
    (by simp [ls, ptrL, nul, u32L, Thash.bucketsL, LocalDef.zeroed, ConstInit])
  let loc : Env := [("curs", Value.ptr cp), ("parent", Value.ptr o)] ++ nlv ls
  let l3 := ((loc.set "_r" (.ptr x)).set "_n" (encPtr suf'.head?)).set "_i" (.u32 (UInt32.ofNat i))
  have h3n : l3.get? "_n" = some (encPtr suf'.head?) := rfl
  have h3i : l3.get? "_i" = some (.u32 (UInt32.ofNat i)) := rfl
  have h3c : l3.get? "curs" = some (.ptr cp) := rfl
  have h3p : l3.get? "parent" = some (.ptr o) := rfl
  obtain ⟨w3, hw3⟩ : ∃ w, rdP m cp "row" = some w := ⟨_, hrow⟩
  -- the two writes, from the bucket and the row found
  have fin : ∀ (lc : Env) (j : Nat) (w : Value), lc.get? "curs" = some (.ptr cp) →
      lc.get? "_i" = some (.u32 (UInt32.ofNat j)) → lc.get? "_n" = some w →
      (t.Bks (wrP (wrP m cp "bucket" (.u32 (UInt32.ofNat j))) cp "row" w) o nb chs →
        rdP (wrP (wrP m cp "bucket" (.u32 (UInt32.ofNat j))) cp "row" w) cp "parent" = some (.ptr o) →
        rdP (wrP (wrP m cp "bucket" (.u32 (UInt32.ofNat j))) cp "row" w) cp "bucket" = some (.u32 (UInt32.ofNat j)) →
        rdP (wrP (wrP m cp "bucket" (.u32 (UInt32.ofNat j))) cp "row" w) cp "row" = some w →
        t.TCur (wrP (wrP m cp "bucket" (.u32 (UInt32.ofNat j))) cp "row" w) cp o rs chs r) →
      Ex p (cl p (d + 1)) [set (cf "bucket") (rv "_i"), set (cf "row") (rv "_n")] (m.toStore lc)
        (fun σ oc => outV oc = none ∧ t.TCur σ.toMem cp o rs chs r ∧ CW cp ["bucket", "row"] m σ.toMem) := by
    intro lc j w hcu hi hn K
    let m1 := wrP m cp "bucket" (.u32 (UInt32.ofNat j))
    have hw3' : rdP m1 cp "row" = some w3 := by rw [rdP_wrP_fld _ cp (by decide)]; exact hw3
    refine ex_cons (x_set_pq hcu hbuck (ev_var hi)) (ex_cons (x_set_pq hcu hw3' (ev_var hn)) (ex_nil ⟨rfl, ?_⟩))
    simp only [Mem.toStore_toMem]
    have hcw : CW cp ["bucket", "row"] m (wrP m1 cp "row" w) := (CW.wrP (by simp) m _).trans (CW.wrP (by simp) m1 _)
    refine ⟨K (t.bks_keep hb hp (fun r h => hcw r (fun f hf => hsep r h f (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp))))
      (by rw [rdP_wrP_fld _ cp (by decide), rdP_wrP_fld _ cp (by decide)]; exact hpar)
      (by rw [rdP_wrP_fld _ cp (by decide)]; exact rdP_wrP_self (by rw [hbuck]; rfl) _)
      (rdP_wrP_self (by rw [hw3']; rfl) _), hcw⟩
  refine callAt_none hlk hfr rfl (ex_cons (x_set_var rfl (ev_pq rfl hrow))
    (ex_cons (x_set_var rfl (ev_pq rfl hnx)) (ex_cons (x_set_var rfl (ev_pq rfl hbuck)) ?_)))
  have hnull : evalExpr (m.toStore l3) (isNull "_n" t.c.elem) = .ok (.bool suf'.isEmpty) := by
    refine (ev_bin (by decide) (by decide) (ev_var h3n) rfl).trans ?_
    cases suf' <;> rfl
  refine ex_whenB hnull (fun ht => ?_) (fun hf => ?_)
  · -- the chain ends here: the next bucket with a row
    have hs0 : suf' = [] := List.isEmpty_iff.mp ht
    subst hs0
    have hi1 : i + 1 ≤ nb := hin
    obtain ⟨j, hff, hscan⟩ := t.tScan_spec hlkS hown hg hb hi1 d
    let l4 := l3.set "_j" (.u32 (UInt32.ofNat (i + 1)))
    have h4j : l4.get? "_j" = some (.u32 (UInt32.ofNat (i + 1))) := rfl
    refine ex_cons (x_set_var rfl (ev_bin_ok (by decide) (by decide) (ev_var h3i) rfl
      (by simp only [evalBin]; rw [show Nat.toUInt32 1 = 1 from rfl, Llist.ListLens.uint32_ofNat_succ]))) ?_
    refine ex_call_to rfl (t.args_par (gs (by decide) _ h3p) (ev_var h4j)) hscan ?_
    refine t.ex_head hb (gs (by decide) _ (gs (by decide) _ h3p)) (gself _ rfl) hff.2.1 rfl rfl (by decide)
      (fun loc' hk hlt hge => ?_)
    refine fin loc' j (if j < nb then encPtr chs[j]!.head? else .null)
      (by rw [hk _ (by decide) (by decide)]; rfl) (by rw [hk _ (by decide) (by decide)]; exact gself _ rfl) ?_
      (fun hb' h1 h2 h3 => ?_)
    · by_cases h : j < nb
      · rw [hlt h]; simp [h]
      · rw [hge (by omega)]; simp only [h, if_false]; rfl
    · have hr' : r = (chs.drop (i + 1)).flatten := hr
      subst hr'
      exact t.tcur_of_scan hb' hp hff h1 h2 h3
  · -- the chain goes on
    obtain ⟨z, s', rfl⟩ : ∃ z s', suf' = z :: s' := by
      cases suf' with
      | nil => cases hf
      | cons z s' => exact ⟨z, s', rfl⟩
    refine fin l3 i (encPtr (some z)) h3c h3i h3n (fun hb' h1 h2 h3 => ⟨nb, i, hb', hp, h1, h2, ?_, hile, fun _ => ?_⟩)
    · rw [h3, hr]; rfl
    · exact ⟨hin, z :: s', List.cons_ne_nil _ _, (List.suffix_cons _ (z :: s')).trans hsuf, hr⟩

end G

end Amcc.Gen.ThashC
