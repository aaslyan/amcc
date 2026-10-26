import Amcc.Gen.OhashRehash

/-!
# The open-addressing `Thash`: `AbsReserve` and `Reserve`

* `absReserve_spec`: `AbsReserve(n)`, `n ≤ 2^29`, `|rs| ≤ n`. It doubles `n`
  (the slots wanted, keeping the load at most one half). With at least `2n`
  slots already nothing changes. Otherwise it asks the allocator for the
  next power of two at least `2n` (at least 4) of empty slots: refused, the
  call traps (as the chained table's); granted, every row of the old array is
  put back at the first empty slot of its probe in the new one
  (`OhashRehash.move_slot`), the old array is freed, and the memory holds the
  same set with the new array. Only the owner's fields and the old array are
  written; the new array is fresh.
* `reserve_spec`: `Reserve(k)` is `AbsReserve(n_ + k)`.

Both take `Oh.SlotZero p`: the program's zero slot is a `NULL` row with hash
`0`, what a fresh array holds (a schema checks it by `rfl`).
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.OhashC

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.RbtreeC (encPtr decKey)
open Amcc.Gen.Rbtree (SepOn)
open Amcc.Gen.ThashC (hashV band_mask allocM freeM readMem_free_ne readMem_alloc_ne allocM_fresh free_fresh)
open Amcc.Gen.Ohash (wrap dist slot HashOK)
open Grow

namespace Grow

/-- The zero slot. -/
def zSlot : Value := .strct [(Ohash.rowF, .null), (Ohash.hcF, .u32 0)]

/-- **A fresh array is an array of slot records.** -/
theorem slots_new (m : Mem) (S : Nat) (r : AllocReq) : Slots (allocM m (Value.arrOf S zSlot) r) m.next S :=
  ⟨List.replicate S zSlot, by rw [ThashC.readMem_alloc_root]; rfl, by simp,
    fun v hv => by rw [List.eq_of_mem_replicate hv]; simp [ElemV, LeafV, slotNames, zSlot]⟩

end Grow

namespace Oh

variable (t : Oh)

/-- The table is kept by a change that keeps block `N` and its rows' stored hashes. -/
theorem tab_keep {M M' : Mem} {N : Nat} {T : List (Option Path)} (h : t.Tab M N T)
    (hN : ∀ s, readMem M' ⟨.blk N, s⟩ = readMem M ⟨.blk N, s⟩)
    (hrow : ∀ j a, slot T j = some a → t.hvN M' a = t.hvN M a) : t.Tab M' N T := by
  intro i hi
  obtain ⟨h1, h2, hc, h3, h4⟩ := h i hi
  refine ⟨by show (readMem M' ⟨.blk N, [.idx i]⟩).isSome; rw [hN]; exact h1, ?_, hc, ?_,
    fun a ha => by rw [hrow i a ha]; exact h4 a ha⟩
  · show readMem M' ⟨.blk N, [.idx i, .fld Ohash.rowF]⟩ = _; rw [hN]; exact h2
  · show readMem M' ⟨.blk N, [.idx i, .fld Ohash.hcF]⟩ = _; rw [hN]; exact h3

theorem Valid.row_par (hv : t.Valid) {f g : Ident} (hf : f ∈ t.rowFields) (hg : g ∈ t.parFields) : f ≠ g := by
  intro e; subst e
  unfold Valid at hv
  rw [List.nodup_append] at hv
  exact hv.2.2 f hf f hg rfl

theorem sE_ne_sN : t.sE ≠ t.sN := Tary.pfN_ne (by decide)
theorem cnt_ne_sE : t.cnt ≠ t.sE := Tary.pfN_ne (by decide)
theorem cnt_ne_sN : t.cnt ≠ t.sN := Tary.pfN_ne (by decide)

/-- `AbsReserve`'s locals. -/
def absLs : List LocalDef :=
  [u32L "_old", u32L "_nb", u32L "_i", u32L "_j", u32L "_m", u32L "_h", u32L "_it", u32L "_bd",
   Ohash.slotsL t.c "_os", Ohash.slotsL t.c "_ns", ptrL "_e" t.c.elem]

/-- The growth: from `_nb = 4` to the frees and writes. -/
def growSS : List Stmt :=
  [ set (lv "_nb") (u32l 4)
  , loopW "_it" (.lit 32) (lt (rv "_nb") (rv "n")) [set (lv "_nb") (add (rv "_nb") (rv "_nb"))]
  , .alloc "_ns" (Ohash.arrTy t.c) (some (.var "_nb"))
  , when (eq (rv "_ns") (.null (Ohash.arrTy t.c))) [.trap trapNoMem]
  , set (lv "_os") (t.c.rpf "slots")
  , set (lv "_m") (sub (rv "_nb") (u32l 1))
  , set (lv "_bd") (add (t.c.rpf "n") (u32l 1))
  , .forN "_i" (.var "_old") (blk t.moveSS)
  , when (lt (u32l 0) (rv "_old")) [.free "_os" (Ohash.arrTy t.c)]
  , set (t.c.pf "slots") (rv "_ns")
  , set (t.c.pf "slots_n") (rv "_nb") ]

def absSS : List Stmt :=
  [ set (lv "n") (add (rv "n") (rv "n"))
  , set (lv "_old") (t.c.rpf "slots_n")
  , when (lt (rv "_old") (rv "n")) t.growSS ]

theorem absReserve_body : (Ohash.absReserveDef t.c).body = Stmt.block t.absSS := rfl

/-- **After the rehash.** The new table `T'` in block `N` (fresh at the
call), the old array freed if there was one, the owner pointed at `N` with
`2^kk` slots: the memory holds the same set. -/
theorem grow_final (hv : t.Valid) {m : Mem} {o : Path} {rs : List Path} {N kk : Nat} (hk2 : 2 ≤ kk) (hk30 : kk ≤ 30)
    (hfresh : m.Fresh) (hN : N = m.next)
    (hcnt : rdP m o t.cnt = some (.u32 (UInt32.ofNat rs.length)))
    (hsN : (rdP m o t.sN).isSome) (hsE : (rdP m o t.sE).isSome)
    (hrow : ∀ r ∈ rs, t.Row m r) (hkeys : rs.Pairwise (fun a b => t.keyN m a ≠ t.keyN m b)) (hsep : SepOn o rs)
    (hlen : rs.length + 2 < 2 ^ 29)
    {M : Mem} {T' : List (Option Path)} (hout : Out N m M) (hnext : M.next = N + 1) (hfr : M.Fresh)
    (hlen' : T'.length = 2 ^ kk) (htab : t.Tab M N T') (hsl : Slots M N (2 ^ kk))
    (hok : HashOK T' rs.length (t.hvN m) rs) (hrows : ∀ j b, slot T' j = some b → b ∈ rs) {MF : Mem}
    (hMF : MF = M ∨ ∃ b, rdP m o t.sE = some (.ptr ⟨.blk b, []⟩) ∧ o.root ≠ .blk b ∧
      (∀ x ∈ rs, x.root ≠ .blk b) ∧ b ≠ N ∧ MF = freeM M b) :
    t.Rep (wrP (wrP MF o t.sE (.ptr ⟨.blk N, []⟩)) o t.sN (.u32 (UInt32.ofNat (2 ^ kk)))) o rs ∧
      rdP (wrP (wrP MF o t.sE (.ptr ⟨.blk N, []⟩)) o t.sN (.u32 (UInt32.ofNat (2 ^ kk)))) o t.sN =
        some (.u32 (UInt32.ofNat (2 ^ kk))) ∧
      rdP (wrP (wrP MF o t.sE (.ptr ⟨.blk N, []⟩)) o t.sN (.u32 (UInt32.ofNat (2 ^ kk)))) o t.sE =
        some (.ptr ⟨.blk N, []⟩) ∧
      PWrites (t.opW m o (· ∈ rs)) m
        (wrP (wrP MF o t.sE (.ptr ⟨.blk N, []⟩)) o t.sN (.u32 (UInt32.ofNat (2 ^ kk)))) ∧
      (wrP (wrP MF o t.sE (.ptr ⟨.blk N, []⟩)) o t.sN (.u32 (UInt32.ofNat (2 ^ kk)))).Fresh := by
  subst hN
  generalize hF : wrP (wrP MF o t.sE (.ptr ⟨.blk m.next, []⟩)) o t.sN (.u32 (UInt32.ofNat (2 ^ kk))) = MF'
  have hrN : ∀ x f, (rdP m x f).isSome → x.root ≠ .blk m.next := fun x f hs => by
    have := Tpool.root_ne_next hfresh (P := fldPath x f) hs; simpa [fldPath] using this
  have hoN : o.root ≠ .blk m.next := hrN o _ hsN
  have hrowN : ∀ x ∈ rs, x.root ≠ .blk m.next := fun x hx => by
    obtain ⟨hin, -⟩ := hrow x hx; exact hrN x _ (by rw [hin]; rfl)
  -- what the free kept
  have hkeepF : ∀ P : Path, (P.root = .blk m.next ∨ P.root = o.root ∨ ∃ x ∈ rs, P.root = x.root) →
      readMem MF P = readMem M P := by
    intro P hP
    rcases hMF with rfl | ⟨b, -, hob, hrb, hbN, rfl⟩
    · rfl
    · refine readMem_free_ne ?_
      rcases hP with e | e | ⟨x, hx, e⟩ <;> rw [e]
      · intro e'; cases e'; exact hbN rfl
      · exact hob
      · exact hrb x hx
  have hsox : ∀ x, (x = o ∨ x ∈ rs) → Sep o x := fun x hx => hsep o x (Or.inl rfl) hx
  -- reads of the final memory
  have hfinal : ∀ x f, (x = o ∨ x ∈ rs) → (x = o → f ≠ t.sE ∧ f ≠ t.sN) → (rdP m x f).isSome →
      rdP MF' x f = rdP m x f := by
    intro x f hx hxo hs
    rw [← hF]
    simp only [rdP]
    rw [readMem_wrP_of (ThashC.fld_nov (hsox x hx) (fun e => (hxo e.symm).2.symm)),
      readMem_wrP_of (ThashC.fld_nov (hsox x hx) (fun e => (hxo e.symm).1.symm)),
      hkeepF _ (by rcases hx with rfl | hx
                   · exact Or.inr (Or.inl rfl)
                   · exact Or.inr (Or.inr ⟨x, hx, rfl⟩))]
    exact hout (fldPath x f) (by simpa [fldPath] using hrN x f hs)
  have hsNF : rdP MF' o t.sN = some (.u32 (UInt32.ofNat (2 ^ kk))) := by
    rw [← hF]
    refine rdP_wrP_self ?_ _
    rw [rdP_wrP_fld _ _ (t.sE_ne_sN).symm, show rdP MF o t.sN = readMem MF (fldPath o t.sN) from rfl,
      hkeepF (fldPath o _) (Or.inr (Or.inl rfl)), hout _ (by simpa [fldPath] using hoN)]
    exact hsN
  have hsEF : rdP MF' o t.sE = some (.ptr ⟨.blk m.next, []⟩) := by
    rw [← hF, rdP_wrP_fld _ _ t.sE_ne_sN]
    refine rdP_wrP_self ?_ _
    rw [show rdP MF o t.sE = readMem MF (fldPath o t.sE) from rfl,
      hkeepF (fldPath o _) (Or.inr (Or.inl rfl)), hout _ (by simpa [fldPath] using hoN)]
    exact hsE
  -- block `N`, as after the rehash
  have hblk : ∀ s, readMem MF' ⟨.blk m.next, s⟩ = readMem M ⟨.blk m.next, s⟩ := fun s => by
    rw [← hF, readMem_wrP_of (by simp [Path.overlaps, fldPath, hoN]),
      readMem_wrP_of (by simp [Path.overlaps, fldPath, hoN]), hkeepF _ (Or.inl rfl)]
  have hrowF : ∀ x ∈ rs, ∀ f ∈ t.rowFields, rdP MF' x f = rdP m x f := fun x hx f hf => by
    obtain ⟨hin, kv, hk, -, hh⟩ := hrow x hx
    refine hfinal x f (Or.inr hx) (fun e => ⟨Valid.row_par t hv hf (by simp [parFields]),
      Valid.row_par t hv hf (by simp [parFields])⟩) ?_
    simp only [rowFields, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · rw [hk]; rfl
    · rw [hh]; rfl
    · rw [hin]; rfl
  have hhv : ∀ x ∈ rs, t.hvN MF' x = t.hvN m x := fun x hx => by
    unfold hvN; rw [hrowF x hx t.hv (by simp [rowFields])]
  have hhvM : ∀ x ∈ rs, t.hvN M x = t.hvN m x := fun x hx => t.hvN_out hout (hrowN x hx)
  have hkey : ∀ x ∈ rs, t.keyN MF' x = t.keyN m x := fun x hx => by
    unfold keyN; rw [hrowF x hx t.key (by simp [rowFields])]
  refine ⟨⟨2 ^ kk, T', hsNF, ?_, Or.inr ⟨⟨kk, hk2, hk30, rfl⟩, m.next, hsEF, hlen',
      t.tab_keep htab hblk (fun j a ha => by rw [hhv a (hrows j a ha), hhvM a (hrows j a ha)]),
      hsl.keep (hblk []), hoN, hrowN, hok.congr (fun a ha => hhv a ha)⟩, fun r hr => ?_,
      hkeys.imp_of_mem (fun {a b} ha hb hne => by rw [hkey a ha, hkey b hb]; exact hne), hsep, hlen⟩,
    hsNF, hsEF, ?_, ?_⟩
  · rw [hfinal o t.cnt (Or.inl rfl) (fun _ => ⟨t.cnt_ne_sE, t.cnt_ne_sN⟩) (by rw [hcnt]; rfl)]; exact hcnt
  · obtain ⟨hin, kv, hk, hd, hh⟩ := hrow r hr
    exact ⟨by rw [hrowF r hr t.inl (by simp [rowFields])]; exact hin, kv,
      by rw [hrowF r hr t.key (by simp [rowFields])]; exact hk, hd,
      by rw [hrowF r hr t.hv (by simp [rowFields])]; exact hh⟩
  · -- the footprint: nothing readable before changed up to the free and the owner's two writes
    have h0 : PWrites (t.opW m o (· ∈ rs)) m M :=
      ⟨by rw [hnext]; omega, fun r _ hs => hout r (Tpool.root_ne_next hfresh hs)⟩
    have h1 : PWrites (t.opW m o (· ∈ rs)) m MF := by
      rcases hMF with rfl | ⟨b, hb, -, -, -, rfl⟩
      · exact h0
      · exact ThashC.PWrites.free h0 (Or.inr (Or.inr ⟨b, hb, rfl⟩))
    rw [← hF]
    exact (h1.wrP (Or.inl ⟨t.sE, by simp [parFields], rfl⟩) _).wrP (Or.inl ⟨t.sN, by simp [parFields], rfl⟩) _
  · rw [← hF]
    have : MF.Fresh := by
      rcases hMF with rfl | ⟨b, -, -, -, -, rfl⟩
      · exact hfr
      · exact free_fresh hfr b
    exact ThashC.wrP_fresh (ThashC.wrP_fresh this _ _ _) _ _ _

end Oh

end Amcc.Gen.OhashC
