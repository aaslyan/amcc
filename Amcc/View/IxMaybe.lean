import Amcc.View.Triple
import Amcc.View.Alloc

/-!
# Reserving room in an index (`Thash`, `Ohash`, `Bheap`), or a refusal, on the database

`AbsReserveMaybe(n)` is the non-trapping absolute reserve for the three growing
index kinds (`ThashC.G.absReserveMaybe_spec`, `OhashC.Oh.absReserveMaybe_spec`,
`BheapC.Bh.absReserveMaybe_spec`), analogous to `Amcc/View/AryMaybe.lean` for
`Tary`. On the database (`V.AbsF`, `V.Abs`):

* `false`: the allocator refused; **the database is unchanged** (`s`), and the
  index had capacity strictly less than `n`;
* `true`: the index's elements are unchanged, its capacity is at least `n` and
  did not shrink, and every other pool, value field, array, and index in the
  database is untouched.

Paired with reserved insert (`insertMaybe_reserved` / `insert_reserved`), this
lets a view-level client reserve before inserting so that an insert into room
neither traps nor calls the allocator.
-/

namespace Amcc.View

open CSubset Amcc.Logic Amcc.Gen Amcc.Exec
open Amcc.Gen.Tpool (rowP)

variable {p : Program} {V : VSch p} {m : Mem} {s : State V.np V.ni} {F : Fin V.np → Obj → List Nat}

private theorem abs_refuse (hA : V.AbsF m s F) (req : AllocReq) :
    V.AbsF { m with ah := .refuse req :: m.ah } s F :=
  abs_nowrite hA ⟨Nat.le_refl _, fun r _ _ => Tpool.readMem_refuse _ r⟩ (fun x hx => hA.fresh x hx)

/-! ## Chained `Thash` (unique and non-unique, scalar and string key) -/

/-- **`Thash.AbsReserveMaybe(n)`, on `V.AbsF`**: returns `false` with the
database unchanged (when `s.cap k o < n`), or `true` with the same elements and
capacity `≥ max n (s.cap k o)`. Never traps. -/
theorem thash_absReserveMaybe (hN : V.NamesOk) (hA : V.AbsF m s F) {k : Fin V.ni} {t : ThashC.G}
    (hc : V.ixc k = t.c) (hv : t.Valid)
    (hrep : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → t.Rep m o v)
    (hrepBack : ∀ key m o v, t.Rep m o v → ((V.ix k).S key).Rep m o ((V.ix k).tv key v))
    (hroom : ∀ m o, (V.ix k).room m o = match rdP m o t.bN with | some (.u32 nb) => nb.toNat | _ => 0)
    (haux : ∀ m o w, (V.ix k).aux m o w ↔ t.blkW m o w)
    (hon : (V.ix k).on = t.parFields) (hwn : (V.ix k).wn = t.wFields)
    {o : Obj} (ho : V.Owner s k o)
    (hlk : lookupFun p (t.c.fn "AbsReserveMaybe") = .ok (Thash.absReserveMaybeDef t.c))
    (n : UInt32) (hn : n.toNat ≤ 2 ^ 30) (d : Nat) :
    (∃ m', callAt p d m (t.c.fn "AbsReserveMaybe") (argsV t.c o.path ++ [.u32 n]) = .ok (m', some (.bool false)) ∧
      s.cap k o < n.toNat ∧ V.AbsF m' s F) ∨
    ∃ m' cap' blk', callAt p d m (t.c.fn "AbsReserveMaybe") (argsV t.c o.path ++ [.u32 n]) = .ok (m', some (.bool true)) ∧
      n.toNat ≤ cap' ∧ s.cap k o ≤ cap' ∧ V.AbsF m' (s.setIxCB k o (s.ix k o) cap' blk') F := by
  have hown : OwnerAt t.c o.path := hc ▸ V.ownerAt hN ho
  have hRep0 := hA.rep k o ho
  have hRepT : t.Rep m o.path ((s.ix k o).map rowP) := hrep _ _ _ _ hRep0
  have hcap0 : s.cap k o = match rdP m o.path t.bN with | some (.u32 nb) => nb.toNat | _ => 0 := by
    rw [← hA.room k o ho, hroom]
  obtain ⟨nb0, _, hbN0, -⟩ := id hRepT
  rcases t.absReserveMaybe_spec hv hlk hown hRepT hA.fresh n hn d with
    ⟨nb', hcCall, -, hlt⟩ | ⟨m', hcCall, hRep', ⟨nb', hbN', hge, hle30, hmono⟩, hpw', hfr', haux', -⟩
  · refine Or.inl ⟨_, hcCall, ?_, abs_refuse hA _⟩
    simp only [hcap0, hbN0]; exact hlt _ hbN0
  · have hof' : (UInt32.ofNat nb').toNat = nb' := by
      rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have hroom' : (V.ix k).room m' o.path = nb' := by
      simp only [hroom m' o.path, hbN', hof']
    refine Or.inr ⟨m', nb', (V.ix k).blk m' o.path, hcCall, hge, ?_, ?_⟩
    · simp only [hcap0, hbN0]; exact hmono _ hbN0
    · refine op_frameB (R := fun r => r ∈ s.ix k o) hN hA ho
        (fun r hr => hA.live k o r hr) (fun r o' hr hr' => hA.uniq k o' o r hr' hr) (fun r hr => hr)
        (fun r hr f hf => (V.spec s k).repReadable hRep0 _ (Or.inr ⟨rowP r, f,
          ((V.ix k).rows_tv _ _ _).mpr (List.mem_map_of_mem hr), by rw [(V.ix k).rn_eq]; exact hf, rfl⟩))
        (hpw'.mono (fun w hw => ?_)) hfr' (hrepBack _ _ _ _ hRep') (fun w hw => ?_)
        (fun r hr => hA.live k o r hr) (fun r hr o' hne hr' => hne (hA.uniq k o' o r hr' hr))
        (fun r hr hn' => absurd hr hn') hroom' rfl
      · rcases hw with ⟨f, hf, rfl⟩ | ⟨a, f, ha, hf, rfl⟩ | hbw
        · exact Or.inl ⟨o.path, f, rfl, by rw [hon]; exact hf, rfl⟩
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
          exact Or.inr (Or.inl ⟨rowP r, f, ⟨r, hr, rfl⟩, by rw [hwn]; exact hf, rfl⟩)
        · exact Or.inr (Or.inr ((haux m o.path w).mpr hbw))
      · obtain ⟨b', hb', rfl⟩ := (haux m' o.path w).mp hw
        rcases haux' b' hb' with h1 | h2
        · exact Or.inl ((haux m o.path _).mpr h1)
        · exact Or.inr ⟨b', h2, rfl⟩

/-- **`Thash.AbsReserveMaybe(n)` lifted to `V.Abs`.** -/
theorem thash_absReserveMaybe_callAt (hN : V.NamesOk) (hA : V.Abs m s) {k : Fin V.ni} {t : ThashC.G}
    (hc : V.ixc k = t.c) (hv : t.Valid)
    (hrep : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → t.Rep m o v)
    (hrepBack : ∀ key m o v, t.Rep m o v → ((V.ix k).S key).Rep m o ((V.ix k).tv key v))
    (hroom : ∀ m o, (V.ix k).room m o = match rdP m o t.bN with | some (.u32 nb) => nb.toNat | _ => 0)
    (haux : ∀ m o w, (V.ix k).aux m o w ↔ t.blkW m o w)
    (hon : (V.ix k).on = t.parFields) (hwn : (V.ix k).wn = t.wFields)
    {o : Obj} (ho : V.Owner s k o)
    (hlk : lookupFun p (t.c.fn "AbsReserveMaybe") = .ok (Thash.absReserveMaybeDef t.c))
    (n : UInt32) (hn : n.toNat ≤ 2 ^ 30) (d : Nat) :
    (∃ m', callAt p d m (t.c.fn "AbsReserveMaybe") (argsV t.c o.path ++ [.u32 n]) = .ok (m', some (.bool false)) ∧
      s.cap k o < n.toNat ∧ V.Abs m' s) ∨
    ∃ m' cap' blk', callAt p d m (t.c.fn "AbsReserveMaybe") (argsV t.c o.path ++ [.u32 n]) = .ok (m', some (.bool true)) ∧
      n.toNat ≤ cap' ∧ s.cap k o ≤ cap' ∧ V.Abs m' (s.setIxCB k o (s.ix k o) cap' blk') := by
  obtain ⟨F, hAF⟩ := hA
  rcases thash_absReserveMaybe hN hAF hc hv hrep hrepBack hroom haux hon hwn ho hlk n hn d with
    ⟨m', hc', hlt, h'⟩ | ⟨m', cap', blk', hc', h1, h2, h'⟩
  · exact Or.inl ⟨m', hc', hlt, F, h'⟩
  · exact Or.inr ⟨m', cap', blk', hc', h1, h2, F, h'⟩

/-! ## Open-addressing `Thash` (`Ohash`) -/

/-- **`Ohash.AbsReserveMaybe(n)`, on `V.AbsF`**: returns `false` with the
database unchanged (when `s.cap k o < n`), or `true` with the same elements and
capacity `≥ max n (s.cap k o)`. Never traps. -/
theorem ohash_absReserveMaybe (hN : V.NamesOk) (hA : V.AbsF m s F) {k : Fin V.ni} {t : OhashC.Oh}
    (hc : V.ixc k = t.c) (hv : t.Valid) (hz : t.SlotZero p)
    (hrep : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → t.Rep m o v)
    (hrepBack : ∀ key m o v, t.Rep m o v → ((V.ix k).S key).Rep m o ((V.ix k).tv key v))
    (hroom : ∀ m o, (V.ix k).room m o = match rdP m o t.sN with | some (.u32 S) => S.toNat / 2 | _ => 0)
    (haux : ∀ m o w, (V.ix k).aux m o w ↔ t.blkW m o w)
    (hon : (V.ix k).on = t.parFields) (hwn : (V.ix k).wn = t.wFields)
    {o : Obj} (ho : V.Owner s k o)
    (hlk : lookupFun p (t.c.fn "AbsReserveMaybe") = .ok (Ohash.absReserveMaybeDef t.c))
    (n : UInt32) (hn : n.toNat ≤ 2 ^ 29) (d : Nat) :
    (∃ m', callAt p d m (t.c.fn "AbsReserveMaybe") (argsV t.c o.path ++ [.u32 n]) = .ok (m', some (.bool false)) ∧
      s.cap k o < n.toNat ∧ V.AbsF m' s F) ∨
    ∃ m' cap' blk', callAt p d m (t.c.fn "AbsReserveMaybe") (argsV t.c o.path ++ [.u32 n]) = .ok (m', some (.bool true)) ∧
      n.toNat ≤ cap' ∧ s.cap k o ≤ cap' ∧ V.AbsF m' (s.setIxCB k o (s.ix k o) cap' blk') F := by
  have hown : OwnerAt t.c o.path := hc ▸ V.ownerAt hN ho
  have hRep0 := hA.rep k o ho
  have hRepO : t.Rep m o.path ((s.ix k o).map rowP) := hrep _ _ _ _ hRep0
  have hcap0 : s.cap k o = match rdP m o.path t.sN with | some (.u32 S) => S.toNat / 2 | _ => 0 := by
    rw [← hA.room k o ho, hroom]
  obtain ⟨S0, _, hsN0, -⟩ := id hRepO
  rcases t.absReserveMaybe_spec hv hlk hz hown hRepO hA.fresh n hn d with
    ⟨nb', hcCall, -, hlt⟩ | ⟨m', hcCall, hRep', ⟨S', hsN', hge, hle30, hmono⟩, hpw', hfr', haux', -⟩
  · refine Or.inl ⟨_, hcCall, ?_, abs_refuse hA _⟩
    have hlt0 := hlt _ hsN0
    simp only [hcap0, hsN0]
    exact Nat.div_lt_of_lt_mul (by omega)
  · have hof' : (UInt32.ofNat S').toNat = S' := by
      rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have hroom' : (V.ix k).room m' o.path = S' / 2 := by
      simp only [hroom m' o.path, hsN', hof']
    refine Or.inr ⟨m', S' / 2, (V.ix k).blk m' o.path, hcCall, by omega, ?_, ?_⟩
    · have hm0 := hmono _ hsN0
      simp only [hcap0, hsN0]
      exact Nat.div_le_div_right hm0
    · refine op_frameB (R := fun r => r ∈ s.ix k o) hN hA ho
        (fun r hr => hA.live k o r hr) (fun r o' hr hr' => hA.uniq k o' o r hr' hr) (fun r hr => hr)
        (fun r hr f hf => (V.spec s k).repReadable hRep0 _ (Or.inr ⟨rowP r, f,
          ((V.ix k).rows_tv _ _ _).mpr (List.mem_map_of_mem hr), by rw [(V.ix k).rn_eq]; exact hf, rfl⟩))
        (hpw'.mono (fun w hw => ?_)) hfr' (hrepBack _ _ _ _ hRep') (fun w hw => ?_)
        (fun r hr => hA.live k o r hr) (fun r hr o' hne hr' => hne (hA.uniq k o' o r hr' hr))
        (fun r hr hn' => absurd hr hn') hroom' rfl
      · rcases hw with ⟨f, hf, rfl⟩ | ⟨a, f, ha, hf, rfl⟩ | hbw
        · exact Or.inl ⟨o.path, f, rfl, by rw [hon]; exact hf, rfl⟩
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
          exact Or.inr (Or.inl ⟨rowP r, f, ⟨r, hr, rfl⟩, by rw [hwn]; exact hf, rfl⟩)
        · exact Or.inr (Or.inr ((haux m o.path w).mpr hbw))
      · obtain ⟨b', hb', rfl⟩ := (haux m' o.path w).mp hw
        rcases haux' b' hb' with h1 | h2
        · exact Or.inl ((haux m o.path _).mpr h1)
        · exact Or.inr ⟨b', h2, rfl⟩

/-- **`Ohash.AbsReserveMaybe(n)` lifted to `V.Abs`.** -/
theorem ohash_absReserveMaybe_callAt (hN : V.NamesOk) (hA : V.Abs m s) {k : Fin V.ni} {t : OhashC.Oh}
    (hc : V.ixc k = t.c) (hv : t.Valid) (hz : t.SlotZero p)
    (hrep : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → t.Rep m o v)
    (hrepBack : ∀ key m o v, t.Rep m o v → ((V.ix k).S key).Rep m o ((V.ix k).tv key v))
    (hroom : ∀ m o, (V.ix k).room m o = match rdP m o t.sN with | some (.u32 S) => S.toNat / 2 | _ => 0)
    (haux : ∀ m o w, (V.ix k).aux m o w ↔ t.blkW m o w)
    (hon : (V.ix k).on = t.parFields) (hwn : (V.ix k).wn = t.wFields)
    {o : Obj} (ho : V.Owner s k o)
    (hlk : lookupFun p (t.c.fn "AbsReserveMaybe") = .ok (Ohash.absReserveMaybeDef t.c))
    (n : UInt32) (hn : n.toNat ≤ 2 ^ 29) (d : Nat) :
    (∃ m', callAt p d m (t.c.fn "AbsReserveMaybe") (argsV t.c o.path ++ [.u32 n]) = .ok (m', some (.bool false)) ∧
      s.cap k o < n.toNat ∧ V.Abs m' s) ∨
    ∃ m' cap' blk', callAt p d m (t.c.fn "AbsReserveMaybe") (argsV t.c o.path ++ [.u32 n]) = .ok (m', some (.bool true)) ∧
      n.toNat ≤ cap' ∧ s.cap k o ≤ cap' ∧ V.Abs m' (s.setIxCB k o (s.ix k o) cap' blk') := by
  obtain ⟨F, hAF⟩ := hA
  rcases ohash_absReserveMaybe hN hAF hc hv hz hrep hrepBack hroom haux hon hwn ho hlk n hn d with
    ⟨m', hc', hlt, h'⟩ | ⟨m', cap', blk', hc', h1, h2, h'⟩
  · exact Or.inl ⟨m', hc', hlt, F, h'⟩
  · exact Or.inr ⟨m', cap', blk', hc', h1, h2, F, h'⟩

/-! ## Binary heap (`Bheap`) -/

/-- **`Bheap.AbsReserveMaybe(n)`, on `V.AbsF`**: returns `false` with the
database unchanged (when `s.cap k o < n`), or `true` with the same elements and
capacity `≥ max n (s.cap k o)`. Never traps. -/
theorem bheap_absReserveMaybe (hN : V.NamesOk) (hA : V.AbsF m s F) {k : Fin V.ni} {t : BheapC.Bh}
    (hc : V.ixc k = t.c) (hv : t.Valid)
    (hrep : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → t.Rep m o v)
    (hrepBack : ∀ key m o v, t.Rep m o v → ((V.ix k).S key).Rep m o ((V.ix k).tv key v))
    (hroom : ∀ m o, (V.ix k).room m o = match rdP m o t.mX with | some (.u32 mx) => mx.toNat | _ => 0)
    (haux : ∀ m o w, (V.ix k).aux m o w ↔ t.blkW m o w)
    (hon : (V.ix k).on = t.parFields) (hwn : (V.ix k).wn = t.wFields)
    {o : Obj} (ho : V.Owner s k o)
    (hlk : lookupFun p (t.c.fn "AbsReserveMaybe") = .ok (Bheap.absReserveMaybeDef t.c))
    (n : UInt32) (hn : n.toNat ≤ 2 ^ 29) (d : Nat) :
    (∃ m', callAt p d m (t.c.fn "AbsReserveMaybe") (argsV t.c o.path ++ [.u32 n]) = .ok (m', some (.bool false)) ∧
      s.cap k o < n.toNat ∧ V.AbsF m' s F) ∨
    ∃ m' cap' blk', callAt p d m (t.c.fn "AbsReserveMaybe") (argsV t.c o.path ++ [.u32 n]) = .ok (m', some (.bool true)) ∧
      n.toNat ≤ cap' ∧ s.cap k o ≤ cap' ∧ V.AbsF m' (s.setIxCB k o (s.ix k o) cap' blk') F := by
  have hown : OwnerAt t.c o.path := hc ▸ V.ownerAt hN ho
  have hRep0 := hA.rep k o ho
  have hRepB : t.Rep m o.path ((s.ix k o).map rowP) := hrep _ _ _ _ hRep0
  have hcap0 : s.cap k o = match rdP m o.path t.mX with | some (.u32 mx) => mx.toNat | _ => 0 := by
    rw [← hA.room k o ho, hroom]
  obtain ⟨_, mx0, _, hmX0, -⟩ := id hRepB
  rcases t.absReserveMaybe_spec hv hlk hown hRepB hA.fresh n hn d with
    ⟨nm, hcCall, -, hlt⟩ | ⟨m', hcCall, hRep', ⟨mx', hmX', hge, hle30, hmono⟩, hpw', hfr', haux', -⟩
  · refine Or.inl ⟨_, hcCall, ?_, abs_refuse hA _⟩
    simp only [hcap0, hmX0]; exact hlt _ hmX0
  · have hof' : (UInt32.ofNat mx').toNat = mx' := by
      rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have hroom' : (V.ix k).room m' o.path = mx' := by
      simp only [hroom m' o.path, hmX', hof']
    refine Or.inr ⟨m', mx', (V.ix k).blk m' o.path, hcCall, hge, ?_, ?_⟩
    · simp only [hcap0, hmX0]; exact hmono _ hmX0
    · refine op_frameB (R := fun r => r ∈ s.ix k o) hN hA ho
        (fun r hr => hA.live k o r hr) (fun r o' hr hr' => hA.uniq k o' o r hr' hr) (fun r hr => hr)
        (fun r hr f hf => (V.spec s k).repReadable hRep0 _ (Or.inr ⟨rowP r, f,
          ((V.ix k).rows_tv _ _ _).mpr (List.mem_map_of_mem hr), by rw [(V.ix k).rn_eq]; exact hf, rfl⟩))
        (hpw'.mono (fun w hw => ?_)) hfr' (hrepBack _ _ _ _ hRep') (fun w hw => ?_)
        (fun r hr => hA.live k o r hr) (fun r hr o' hne hr' => hne (hA.uniq k o' o r hr' hr))
        (fun r hr hn' => absurd hr hn') hroom' rfl
      · rcases hw with ⟨f, hf, rfl⟩ | ⟨a, f, ha, hf, rfl⟩ | hbw
        · exact Or.inl ⟨o.path, f, rfl, by rw [hon]; exact hf, rfl⟩
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
          exact Or.inr (Or.inl ⟨rowP r, f, ⟨r, hr, rfl⟩, by rw [hwn]; exact hf, rfl⟩)
        · exact Or.inr (Or.inr ((haux m o.path w).mpr hbw))
      · obtain ⟨b', hb', rfl⟩ := (haux m' o.path w).mp hw
        rcases haux' b' hb' with h1 | h2
        · exact Or.inl ((haux m o.path _).mpr h1)
        · exact Or.inr ⟨b', h2, rfl⟩

/-- **`Bheap.AbsReserveMaybe(n)` lifted to `V.Abs`.** -/
theorem bheap_absReserveMaybe_callAt (hN : V.NamesOk) (hA : V.Abs m s) {k : Fin V.ni} {t : BheapC.Bh}
    (hc : V.ixc k = t.c) (hv : t.Valid)
    (hrep : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → t.Rep m o v)
    (hrepBack : ∀ key m o v, t.Rep m o v → ((V.ix k).S key).Rep m o ((V.ix k).tv key v))
    (hroom : ∀ m o, (V.ix k).room m o = match rdP m o t.mX with | some (.u32 mx) => mx.toNat | _ => 0)
    (haux : ∀ m o w, (V.ix k).aux m o w ↔ t.blkW m o w)
    (hon : (V.ix k).on = t.parFields) (hwn : (V.ix k).wn = t.wFields)
    {o : Obj} (ho : V.Owner s k o)
    (hlk : lookupFun p (t.c.fn "AbsReserveMaybe") = .ok (Bheap.absReserveMaybeDef t.c))
    (n : UInt32) (hn : n.toNat ≤ 2 ^ 29) (d : Nat) :
    (∃ m', callAt p d m (t.c.fn "AbsReserveMaybe") (argsV t.c o.path ++ [.u32 n]) = .ok (m', some (.bool false)) ∧
      s.cap k o < n.toNat ∧ V.Abs m' s) ∨
    ∃ m' cap' blk', callAt p d m (t.c.fn "AbsReserveMaybe") (argsV t.c o.path ++ [.u32 n]) = .ok (m', some (.bool true)) ∧
      n.toNat ≤ cap' ∧ s.cap k o ≤ cap' ∧ V.Abs m' (s.setIxCB k o (s.ix k o) cap' blk') := by
  obtain ⟨F, hAF⟩ := hA
  rcases bheap_absReserveMaybe hN hAF hc hv hrep hrepBack hroom haux hon hwn ho hlk n hn d with
    ⟨m', hc', hlt, h'⟩ | ⟨m', cap', blk', hc', h1, h2, h'⟩
  · exact Or.inl ⟨m', hc', hlt, F, h'⟩
  · exact Or.inr ⟨m', cap', blk', hc', h1, h2, F, h'⟩

/-! ## Releasing empty index buffers (`Release`) -/

/-- **`Thash.Release()`, on `V.AbsF`**: precondition `s.ix k o = []`; frees the
bucket array if allocated, resets `cap := 0`, `iblk := none`, preserves `al`/`next`,
and records `.free ob` on `ah` iff `s.iblk k o = some ob`. Never traps or allocates. -/
theorem thash_release (hN : V.NamesOk) (hA : V.AbsF m s F) {k : Fin V.ni} {t : ThashC.G}
    (hc : V.ixc k = t.c) (hv : t.Valid)
    (hrep : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → t.Rep m o v)
    (hrepBack : ∀ key m o v, t.Rep m o v → ((V.ix k).S key).Rep m o ((V.ix k).tv key v))
    (hroom : ∀ m o, (V.ix k).room m o = match rdP m o t.bN with | some (.u32 nb) => nb.toNat | _ => 0)
    (hblk : ∀ m o, (V.ix k).blk m o = match rdP m o t.bE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none)
    (haux : ∀ m o w, (V.ix k).aux m o w ↔ t.blkW m o w)
    (hon : (V.ix k).on = t.parFields) (hwn : (V.ix k).wn = t.wFields)
    {o : Obj} (ho : V.Owner s k o) (hempty : s.ix k o = [])
    (hlk : lookupFun p (t.c.fn "Release") = .ok (Thash.releaseDef t.c)) (d : Nat) :
    ∃ m', callAt p d m (t.c.fn "Release") (argsV t.c o.path) = .ok (m', none) ∧
      V.AbsF m' (s.setIxCB k o [] 0 none) F ∧
      m'.al = m.al ∧ m'.next = m.next ∧
      m'.ah = (s.iblk k o).elim m.ah (fun ob => .free ob :: m.ah) := by
  have hown : OwnerAt t.c o.path := hc ▸ V.ownerAt hN ho
  have hRep0 := hA.rep k o ho
  have hRepT : t.Rep m o.path [] := by simpa [hempty] using hrep _ _ _ _ hRep0
  have hblk0 : (match rdP m o.path t.bE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none) = s.iblk k o := by
    rw [← hblk m o.path]; exact hA.iblk k o ho
  obtain ⟨_, _, _, _, hcase0, -⟩ := id hRepT
  obtain ⟨m', hcCall, hRep', hbE', hbN', -, hpw', hfr', hal', hnx', hah'⟩ :=
    t.release_spec hv hlk hown hRepT hA.fresh d
  have hroom' : (V.ix k).room m' o.path = 0 := by
    rw [hroom m' o.path, hbN']; rfl
  have hblk' : (V.ix k).blk m' o.path = none := by
    rw [hblk m' o.path, hbE']
  have hAF' : V.AbsF m' (s.setIxCB k o [] 0 none) F := by
    refine op_frameB (R := fun _ => False) hN hA ho
      (fun _ h => False.elim h) (fun _ _ h => False.elim h) (fun r hr => by rw [hempty] at hr; cases hr)
      (fun _ h => False.elim h)
      (hpw'.mono (fun w hw => ?_)) hfr' (hrepBack _ _ _ [] hRep') (fun w hw => ?_)
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hroom' hblk'
    · rcases hw with ⟨f, hf, rfl⟩ | ⟨_, _, ha, -⟩ | hbw
      · exact Or.inl ⟨o.path, f, rfl, by rw [hon]; exact hf, rfl⟩
      · cases ha
      · exact Or.inr (Or.inr ((haux m o.path w).mpr hbw))
    · obtain ⟨b', hb', -⟩ := (haux m' o.path w).mp hw
      rw [hbE'] at hb'; cases hb'
  have hah'' : m'.ah = (s.iblk k o).elim m.ah (fun ob => .free ob :: m.ah) := by
    rcases hcase0 with ⟨_, hbE0, -⟩ | ⟨_, b0, hbE0, -⟩ <;> (simp only [hbE0] at hblk0 hah'; rw [← hblk0]; exact hah')
  exact ⟨m', hcCall, hAF', hal', hnx', hah''⟩

/-- **`Thash.Release()` lifted to `V.Abs`.** -/
theorem thash_release_callAt (hN : V.NamesOk) (hA : V.Abs m s) {k : Fin V.ni} {t : ThashC.G}
    (hc : V.ixc k = t.c) (hv : t.Valid)
    (hrep : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → t.Rep m o v)
    (hrepBack : ∀ key m o v, t.Rep m o v → ((V.ix k).S key).Rep m o ((V.ix k).tv key v))
    (hroom : ∀ m o, (V.ix k).room m o = match rdP m o t.bN with | some (.u32 nb) => nb.toNat | _ => 0)
    (hblk : ∀ m o, (V.ix k).blk m o = match rdP m o t.bE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none)
    (haux : ∀ m o w, (V.ix k).aux m o w ↔ t.blkW m o w)
    (hon : (V.ix k).on = t.parFields) (hwn : (V.ix k).wn = t.wFields)
    {o : Obj} (ho : V.Owner s k o) (hempty : s.ix k o = [])
    (hlk : lookupFun p (t.c.fn "Release") = .ok (Thash.releaseDef t.c)) (d : Nat) :
    ∃ m', callAt p d m (t.c.fn "Release") (argsV t.c o.path) = .ok (m', none) ∧
      V.Abs m' (s.setIxCB k o [] 0 none) ∧
      m'.al = m.al ∧ m'.next = m.next ∧
      m'.ah = (s.iblk k o).elim m.ah (fun ob => .free ob :: m.ah) := by
  obtain ⟨F, hAF⟩ := hA
  obtain ⟨m', hc', hAF', hal', hnx', hah'⟩ :=
    thash_release hN hAF hc hv hrep hrepBack hroom hblk haux hon hwn ho hempty hlk d
  exact ⟨m', hc', ⟨F, hAF'⟩, hal', hnx', hah'⟩

/-- **`Ohash.Release()`, on `V.AbsF`**: precondition `s.ix k o = []`; frees the
slot array if allocated, resets `cap := 0`, `iblk := none`, preserves `al`/`next`,
and records `.free ob` on `ah` iff `s.iblk k o = some ob`. Never traps or allocates. -/
theorem ohash_release (hN : V.NamesOk) (hA : V.AbsF m s F) {k : Fin V.ni} {t : OhashC.Oh}
    (hc : V.ixc k = t.c) (hv : t.Valid)
    (hrep : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → t.Rep m o v)
    (hrepBack : ∀ key m o v, t.Rep m o v → ((V.ix k).S key).Rep m o ((V.ix k).tv key v))
    (hroom : ∀ m o, (V.ix k).room m o = match rdP m o t.sN with | some (.u32 S) => S.toNat / 2 | _ => 0)
    (hblk : ∀ m o, (V.ix k).blk m o = match rdP m o t.sE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none)
    (haux : ∀ m o w, (V.ix k).aux m o w ↔ t.blkW m o w)
    (hon : (V.ix k).on = t.parFields) (hwn : (V.ix k).wn = t.wFields)
    {o : Obj} (ho : V.Owner s k o) (hempty : s.ix k o = [])
    (hlk : lookupFun p (t.c.fn "Release") = .ok (Ohash.releaseDef t.c)) (d : Nat) :
    ∃ m', callAt p d m (t.c.fn "Release") (argsV t.c o.path) = .ok (m', none) ∧
      V.AbsF m' (s.setIxCB k o [] 0 none) F ∧
      m'.al = m.al ∧ m'.next = m.next ∧
      m'.ah = (s.iblk k o).elim m.ah (fun ob => .free ob :: m.ah) := by
  have hown : OwnerAt t.c o.path := hc ▸ V.ownerAt hN ho
  have hRep0 := hA.rep k o ho
  have hRepO : t.Rep m o.path [] := by simpa [hempty] using hrep _ _ _ _ hRep0
  have hblk0 : (match rdP m o.path t.sE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none) = s.iblk k o := by
    rw [← hblk m o.path]; exact hA.iblk k o ho
  obtain ⟨_, _, _, _, hcase0, -⟩ := id hRepO
  obtain ⟨m', hcCall, hRep', hsE', hsN', -, hpw', hfr', hal', hnx', hah'⟩ :=
    t.release_spec hv hlk hown hRepO hA.fresh d
  have hroom' : (V.ix k).room m' o.path = 0 := by
    rw [hroom m' o.path, hsN']; rfl
  have hblk' : (V.ix k).blk m' o.path = none := by
    rw [hblk m' o.path, hsE']
  have hAF' : V.AbsF m' (s.setIxCB k o [] 0 none) F := by
    refine op_frameB (R := fun _ => False) hN hA ho
      (fun _ h => False.elim h) (fun _ _ h => False.elim h) (fun r hr => by rw [hempty] at hr; cases hr)
      (fun _ h => False.elim h)
      (hpw'.mono (fun w hw => ?_)) hfr' (hrepBack _ _ _ [] hRep') (fun w hw => ?_)
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hroom' hblk'
    · rcases hw with ⟨f, hf, rfl⟩ | ⟨_, _, ha, -⟩ | hbw
      · exact Or.inl ⟨o.path, f, rfl, by rw [hon]; exact hf, rfl⟩
      · cases ha
      · exact Or.inr (Or.inr ((haux m o.path w).mpr hbw))
    · obtain ⟨b', hb', -⟩ := (haux m' o.path w).mp hw
      rw [hsE'] at hb'; cases hb'
  have hah'' : m'.ah = (s.iblk k o).elim m.ah (fun ob => .free ob :: m.ah) := by
    rcases hcase0 with ⟨_, hsE0, -⟩ | ⟨_, b0, hsE0, -⟩ <;> (simp only [hsE0] at hblk0 hah'; rw [← hblk0]; exact hah')
  exact ⟨m', hcCall, hAF', hal', hnx', hah''⟩

/-- **`Ohash.Release()` lifted to `V.Abs`.** -/
theorem ohash_release_callAt (hN : V.NamesOk) (hA : V.Abs m s) {k : Fin V.ni} {t : OhashC.Oh}
    (hc : V.ixc k = t.c) (hv : t.Valid)
    (hrep : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → t.Rep m o v)
    (hrepBack : ∀ key m o v, t.Rep m o v → ((V.ix k).S key).Rep m o ((V.ix k).tv key v))
    (hroom : ∀ m o, (V.ix k).room m o = match rdP m o t.sN with | some (.u32 S) => S.toNat / 2 | _ => 0)
    (hblk : ∀ m o, (V.ix k).blk m o = match rdP m o t.sE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none)
    (haux : ∀ m o w, (V.ix k).aux m o w ↔ t.blkW m o w)
    (hon : (V.ix k).on = t.parFields) (hwn : (V.ix k).wn = t.wFields)
    {o : Obj} (ho : V.Owner s k o) (hempty : s.ix k o = [])
    (hlk : lookupFun p (t.c.fn "Release") = .ok (Ohash.releaseDef t.c)) (d : Nat) :
    ∃ m', callAt p d m (t.c.fn "Release") (argsV t.c o.path) = .ok (m', none) ∧
      V.Abs m' (s.setIxCB k o [] 0 none) ∧
      m'.al = m.al ∧ m'.next = m.next ∧
      m'.ah = (s.iblk k o).elim m.ah (fun ob => .free ob :: m.ah) := by
  obtain ⟨F, hAF⟩ := hA
  obtain ⟨m', hc', hAF', hal', hnx', hah'⟩ :=
    ohash_release hN hAF hc hv hrep hrepBack hroom hblk haux hon hwn ho hempty hlk d
  exact ⟨m', hc', ⟨F, hAF'⟩, hal', hnx', hah'⟩

/-- **`Bheap.Release()`, on `V.AbsF`**: precondition `s.ix k o = []`; frees the
backing pointer array if allocated, resets `cap := 0`, `iblk := none`, preserves
`al`/`next`, and records `.free ob` on `ah` iff `s.iblk k o = some ob`. Never traps or allocates. -/
theorem bheap_release (hN : V.NamesOk) (hA : V.AbsF m s F) {k : Fin V.ni} {t : BheapC.Bh}
    (hc : V.ixc k = t.c) (hv : t.Valid)
    (hrep : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → t.Rep m o v)
    (hrepBack : ∀ key m o v, t.Rep m o v → ((V.ix k).S key).Rep m o ((V.ix k).tv key v))
    (hroom : ∀ m o, (V.ix k).room m o = match rdP m o t.mX with | some (.u32 mx) => mx.toNat | _ => 0)
    (hblk : ∀ m o, (V.ix k).blk m o = match rdP m o t.eE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none)
    (haux : ∀ m o w, (V.ix k).aux m o w ↔ t.blkW m o w)
    (hon : (V.ix k).on = t.parFields) (hwn : (V.ix k).wn = t.wFields)
    {o : Obj} (ho : V.Owner s k o) (hempty : s.ix k o = [])
    (hlk : lookupFun p (t.c.fn "Release") = .ok (Bheap.releaseDef t.c)) (d : Nat) :
    ∃ m', callAt p d m (t.c.fn "Release") (argsV t.c o.path) = .ok (m', none) ∧
      V.AbsF m' (s.setIxCB k o [] 0 none) F ∧
      m'.al = m.al ∧ m'.next = m.next ∧
      m'.ah = (s.iblk k o).elim m.ah (fun ob => .free ob :: m.ah) := by
  have hown : OwnerAt t.c o.path := hc ▸ V.ownerAt hN ho
  have hRep0 := hA.rep k o ho
  have hRepB : t.Rep m o.path [] := by simpa [hempty] using hrep _ _ _ _ hRep0
  have hblk0 : (match rdP m o.path t.eE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none) = s.iblk k o := by
    rw [← hblk m o.path]; exact hA.iblk k o ho
  obtain ⟨_, _, _, _, hcase0, -⟩ := id hRepB
  obtain ⟨m', hcCall, hRep', heE', hmX', -, hpw', hfr', hal', hnx', hah'⟩ :=
    t.release_spec hv hlk hown hRepB hA.fresh d
  have hroom' : (V.ix k).room m' o.path = 0 := by
    rw [hroom m' o.path, hmX']; rfl
  have hblk' : (V.ix k).blk m' o.path = none := by
    rw [hblk m' o.path, heE']
  have hAF' : V.AbsF m' (s.setIxCB k o [] 0 none) F := by
    refine op_frameB (R := fun _ => False) hN hA ho
      (fun _ h => False.elim h) (fun _ _ h => False.elim h) (fun r hr => by rw [hempty] at hr; cases hr)
      (fun _ h => False.elim h)
      (hpw'.mono (fun w hw => ?_)) hfr' (hrepBack _ _ _ [] hRep') (fun w hw => ?_)
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hroom' hblk'
    · rcases hw with ⟨f, hf, rfl⟩ | ⟨_, _, ha, -⟩ | hbw
      · exact Or.inl ⟨o.path, f, rfl, by rw [hon]; exact hf, rfl⟩
      · cases ha
      · exact Or.inr (Or.inr ((haux m o.path w).mpr hbw))
    · obtain ⟨b', hb', -⟩ := (haux m' o.path w).mp hw
      rw [heE'] at hb'; cases hb'
  have hah'' : m'.ah = (s.iblk k o).elim m.ah (fun ob => .free ob :: m.ah) := by
    rcases hcase0 with ⟨_, heE0⟩ | ⟨_, b0, heE0, -⟩ <;> (simp only [heE0] at hblk0 hah'; rw [← hblk0]; exact hah')
  exact ⟨m', hcCall, hAF', hal', hnx', hah''⟩

/-- **`Bheap.Release()` lifted to `V.Abs`.** -/
theorem bheap_release_callAt (hN : V.NamesOk) (hA : V.Abs m s) {k : Fin V.ni} {t : BheapC.Bh}
    (hc : V.ixc k = t.c) (hv : t.Valid)
    (hrep : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → t.Rep m o v)
    (hrepBack : ∀ key m o v, t.Rep m o v → ((V.ix k).S key).Rep m o ((V.ix k).tv key v))
    (hroom : ∀ m o, (V.ix k).room m o = match rdP m o t.mX with | some (.u32 mx) => mx.toNat | _ => 0)
    (hblk : ∀ m o, (V.ix k).blk m o = match rdP m o t.eE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none)
    (haux : ∀ m o w, (V.ix k).aux m o w ↔ t.blkW m o w)
    (hon : (V.ix k).on = t.parFields) (hwn : (V.ix k).wn = t.wFields)
    {o : Obj} (ho : V.Owner s k o) (hempty : s.ix k o = [])
    (hlk : lookupFun p (t.c.fn "Release") = .ok (Bheap.releaseDef t.c)) (d : Nat) :
    ∃ m', callAt p d m (t.c.fn "Release") (argsV t.c o.path) = .ok (m', none) ∧
      V.Abs m' (s.setIxCB k o [] 0 none) ∧
      m'.al = m.al ∧ m'.next = m.next ∧
      m'.ah = (s.iblk k o).elim m.ah (fun ob => .free ob :: m.ah) := by
  obtain ⟨F, hAF⟩ := hA
  obtain ⟨m', hc', hAF', hal', hnx', hah'⟩ :=
    bheap_release hN hAF hc hv hrep hrepBack hroom hblk haux hon hwn ho hempty hlk d
  exact ⟨m', hc', ⟨F, hAF'⟩, hal', hnx', hah'⟩

end Amcc.View
