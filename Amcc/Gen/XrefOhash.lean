import Amcc.Gen.XrefIx
import Amcc.Gen.OhashProof

/-!
# The open-addressing hash as an xref index

The open `Thash`'s `IxSpec` (`Amcc/Gen/XrefProof.lean`), from its call
specifications (`Amcc/Gen/OhashProof.lean`), as the chained table's
(`Xref.thashIx`): the view is the set of rows; a ready row has its flag
clear, its stored hash readable and its key decodable; no row of the set may
have its key (the index is unique). Its block (`aux`) is the slot array the
owner points at, an array of slot records (`auxF` = the slot's two names,
`Ohash.rowF` and `Ohash.hcF`): the first index whose block holds records
rather than pointers. That none of the index's own names is a slot name
(`SlotApart`) is decided per schema.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.Xref

open CSubset Amcc.Logic Amcc.Gen Amcc.Gen.OhashC
open Amcc.Gen.RbtreeC (encPtr decKey)
open Amcc.Gen.Rbtree (SepOn)

section ohash

variable (t : Oh)

/-- A row of the set, as `Rep` says it. -/
theorem ohash_row {m : Mem} {o : Path} {rs : List Path} (hr : t.Rep m o rs) {x : Path} (hx : x ∈ rs) :
    t.Row m x := by
  obtain ⟨_, _, _, _, _, hrow, -⟩ := hr
  exact hrow x hx

/-- What an open hash's representation reads by name can be read. -/
theorem ohash_readable {m : Mem} {o : Path} {rs : List Path} (hr : t.Rep m o rs) :
    ∀ r, (NameFp (· = o) t.parFields r ∨ NameFp (· ∈ rs) t.rowFields r) → (readMem m r).isSome := by
  rintro r (⟨x, f, rfl, hf, rfl⟩ | ⟨x, f, hx, hf, rfl⟩)
  · obtain ⟨S, T, hsN, hcnt, hcase, -⟩ := hr
    simp only [Oh.parFields, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · rcases hcase with ⟨-, h, -⟩ | ⟨-, b, h, -⟩ <;> exact isSome_of_rdP h
    · exact isSome_of_rdP hsN
    · exact isSome_of_rdP hcnt
  · obtain ⟨hin, kv, hk, -, hh⟩ := ohash_row t hr hx
    simp only [Oh.rowFields, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact isSome_of_rdP hk
    · exact isSome_of_rdP hh
    · exact isSome_of_rdP hin

theorem ohash_opW {m : Mem} {o : Path} {S : Path → Prop} {w : Path} (h : t.opW m o S w) :
    NameFp (· = o) t.parFields w ∨ NameFp S t.wFields w ∨ t.blkW m o w := by
  rcases h with ⟨f, hf, rfl⟩ | ⟨a, f, ha, hf, rfl⟩ | h
  · exact Or.inl ⟨o, f, rfl, hf, rfl⟩
  · exact Or.inr (Or.inl ⟨a, f, ha, hf, rfl⟩)
  · exact Or.inr (Or.inr h)

/-- A ready row is not in the set. -/
theorem ohash_not_mem {m : Mem} {o : Path} {rs : List Path} (hr : t.Rep m o rs) {q : Path}
    (hq : rdP m q t.inl = some (.bool false)) : q ∉ rs := fun h => by
  rw [(ohash_row t hr h).1] at hq; cases hq

/-- A path inside a block reads as the block's root does below it. -/
theorem readMem_below (m : Mem) (b : Nat) (s : List PathStep) :
    readMem m ⟨.blk b, s⟩ = (readMem m ⟨.blk b, []⟩).bind (fun v => v.getPath s) := by
  simp only [readMem, Root.isRo, Bool.false_eq_true, ↓reduceIte, Store.readPath]
  cases (m.toStore []).rootVal (.blk b) <;> simp [Value.getPath]

/-- **An open unique hash as an index.** -/
def ohashIx (p : Program) (hv : t.Valid) (hsa : t.SlotApart) (hz : t.SlotZero p)
    (hlkI : lookupFun p (t.c.fn "InsertMaybe") = .ok (Ohash.insertMaybeDef t.c t.key))
    (hlkH : lookupFun p (t.c.fn "Hash") = .ok (Thash.hashDef t.c t.kt))
    (hlkR : lookupFun p (t.c.fn "Reserve") = .ok (Ohash.reserveDef t.c))
    (hlkA : lookupFun p (t.c.fn "AbsReserve") = .ok (Ohash.absReserveDef t.c))
    (hlkF : lookupFun p (t.c.fn "Find") = .ok (Ohash.findDef t.c t.key t.kt))
    (hlkD : lookupFun p (t.c.fn "Remove") = .ok (Ohash.removeDef t.c)) : IxSpec p t.c where
  V := List Path
  Rep := t.Rep
  mem v q := q ∈ v
  ins v q := q :: v
  del v q := v.erase q
  rows v x := x ∈ v
  on := t.parFields
  wn := t.wFields
  rn := t.rowFields
  aux := t.blkW
  auxF := slotNames
  Ready m _ _ q := t.Ready m q
  Fit m _ v q := ∀ r ∈ v, t.keyN m r ≠ t.keyN m q
  Ok o v q := SepOn o (q :: v) ∧ v.length + 3 < 2 ^ 29
  insOp := "InsertMaybe"
  insRet := some (.bool true)
  kIns := 2
  kRem := 0
  kFind := 1
  insert := by
    intro m o v q d hf hown hr hrdy hfit ⟨hsep, hcap⟩
    rcases t.insertMaybe_spec hv hlkI hlkH hlkR hlkA hz hown hr hf (ohash_not_mem t hr hrdy.1) hrdy hsep hcap d with
      ⟨kt, -, hc, -, -⟩ | ⟨m', w, hc, hiff, htrue, -, hpw, hblk, -⟩
    · exact Or.inr ⟨kt, hc⟩
    · have hw : w = true := hiff.mpr hfit
      subst hw
      refine Or.inl ⟨m', hc, htrue rfl, List.mem_cons_self .., hpw.mono (fun w h => ohash_opW t h), fun w hw' => ?_⟩
      obtain ⟨b, hb, rfl⟩ := hw'
      rcases hblk b hb with h | h
      · exact Or.inl h
      · exact Or.inr ⟨b, h, rfl⟩
  remove := by
    intro m o v q d hown hr hq
    obtain ⟨m', hc, hr', hfl, hpw, hsE, -, hhv, hkey⟩ := t.remove_spec hv hlkD hown hr hq (d + 0)
    obtain ⟨-, kv, hk, hdk, hh⟩ := ohash_row t hr hq
    have hready : t.Ready m' q := ⟨hfl, by rw [hhv, hh]; rfl, kv, by rw [hkey]; exact hk, hdk⟩
    exact ⟨m', hc, hr', hready, hfl, hpw.mono (fun w h => ohash_opW t h),
      fun w ⟨b, hb, e⟩ => ⟨b, by rw [← hsE]; exact hb, e⟩⟩
  repReads := by
    intro m m' o v hr hag
    refine t.rep_frame hr (fun r hrfp => ?_)
    rcases hrfp with ⟨f, hf, rfl⟩ | ⟨x, f, hx, hf, rfl⟩ | ⟨b, hb, s, rfl⟩
    · exact hag _ (Or.inl ⟨o, f, rfl, hf, rfl⟩)
    · exact hag _ (Or.inr (Or.inl ⟨x, f, hx, hf, rfl⟩))
    · rw [readMem_below, readMem_below m, hag _ (Or.inr (Or.inr ⟨b, hb, rfl⟩))]
  readyReads := by
    intro m m' o v q _ ⟨h1, h2, kv, h4, h5⟩ hag
    have hR : ∀ f ∈ t.rowFields, rdP m' q f = rdP m q f := fun f hf => hag _ (Or.inl ⟨q, f, rfl, hf, rfl⟩)
    exact ⟨by rw [hR _ (by simp [Oh.rowFields])]; exact h1, by rw [hR _ (by simp [Oh.rowFields])]; exact h2,
      kv, by rw [hR _ (by simp [Oh.rowFields])]; exact h4, h5⟩
  fitReads := by
    intro m m' o v q _ _ hfit hag r hr
    have hk : ∀ x, (x = q ∨ x ∈ v) → t.keyN m' x = t.keyN m x := fun x hx => by
      unfold Oh.keyN
      rcases hx with rfl | hx
      · simp only [rdP]; rw [hag _ (Or.inl ⟨x, t.key, rfl, by simp [Oh.rowFields], rfl⟩)]
      · simp only [rdP]; rw [hag _ (Or.inr (Or.inr (Or.inl ⟨x, t.key, hx, by simp [Oh.rowFields], rfl⟩)))]
    rw [hk r (Or.inr hr), hk q (Or.inl rfl)]; exact hfit r hr
  auxReads := by
    intro m m' o hag w
    have h : rdP m' o t.sE = rdP m o t.sE := hag _ ⟨o, t.sE, rfl, by simp [Oh.parFields], rfl⟩
    exact ⟨fun ⟨b, hb, e⟩ => ⟨b, by rw [← h]; exact hb, e⟩, fun ⟨b, hb, e⟩ => ⟨b, by rw [h]; exact hb, e⟩⟩
  auxPtr := by
    intro m o v hr w ⟨b, hb, e⟩
    subst e
    obtain ⟨S, T, -, -, hcase, -⟩ := hr
    rcases hcase with ⟨-, h, -⟩ | ⟨-, b', h, -, -, ⟨vs, hvs, -, hel⟩, -⟩
    · rw [h] at hb; cases hb
    · rw [h] at hb; cases hb
      exact ⟨b, vs, rfl, hvs, hel⟩
  auxOwn := by
    intro f hf
    refine hsa f ?_
    simp only [Oh.wFields, Oh.rowFields, Oh.parFields, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hf ⊢
    rcases hf with h | h | h <;> simp_all
  repReadable := fun hr r h => ohash_readable t hr r h
  readyReadable := by
    rintro m o v q ⟨h1, h2, kv, h4, -⟩ r ⟨x, f, rfl, hf, rfl⟩
    simp only [Oh.rowFields, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact isSome_of_rdP h4
    · exact h2
    · exact isSome_of_rdP h1
  memFlag := by
    intro m o v q hr hq
    exact (ohash_row t hr hq).1
  readyFlag h := h.1
  memRows h := h
  insRows h := List.mem_cons.mp h
  delRows h := List.mem_of_mem_erase h
  inW := by simp [Oh.wFields, Ohash.inF]
  wnR f h := by
    simp only [Oh.wFields, Oh.rowFields, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    rcases h with h | h <;> simp [h]
  uniqKey := some t.key
  find := by
    rintro m o v q key d hk hown hr ⟨h1, -, kv, hkv, hdec⟩
    cases hk
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hdec
    have hkq : t.keyN m q = some k := by unfold Oh.keyN; rw [hkv]; exact hk
    have hqv := ohash_not_mem t hr h1
    refine ⟨kv, _, fun _ hrow => ev_pq hrow hkv, t.find_spec hlkF hlkH hown hr hk d, ?_, ?_⟩
    · constructor
      · intro h r hr' e
        rw [hkq] at e
        cases hfd : v.find? (fun a => t.keyN m a == some k) with
        | none =>
          have := List.find?_eq_none.mp hfd r hr'
          simp [e] at this
        | some r0 =>
          rw [hfd] at h
          rcases h with h | h
          · cases h
          · cases h; exact hqv (List.mem_of_find?_eq_some hfd)
      · intro hfit
        left
        rw [ThashC.find_none (fun r hr' e => hfit r hr' (e.trans hkq.symm))]
        rfl
    · cases v.find? (fun a => t.keyN m a == some k) with
      | none => exact Or.inl rfl
      | some r0 => exact Or.inr ⟨r0, rfl⟩
  fitTriv := fun h => nomatch h

end ohash

end Amcc.Gen.Xref
