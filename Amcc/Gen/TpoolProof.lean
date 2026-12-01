import Amcc.Gen.Seq
import Amcc.Gen.Calls
import Amcc.Gen.ZeroProof
import Amcc.Logic.Fresh

/-!
# `Tpool`: the generated functions meet the pool's laws, for every field

A `Tpool` field (`Amcc/Gen/Seq.lean`) keeps a free list of rows on its owner
(`<f>_free`, threaded through the rows' `$xfname_next`) and asks the
program's allocator for a new row when the list is empty. Its rows are heap
blocks (`rowP b`). This module proves, for every field and any allocator:

* **`PoolRep c structs m o F L`**: the free list `F` (block identities) is
  threaded from the owner's head through the rows' `next`; each free row can
  be cleared (`Clearable`: every path the clearing writes is there); the free
  rows and the live rows `L` (the rows the client holds, a ghost list) are
  distinct blocks below the counter, none the owner's own block.
* `AllocMaybe` (`allocMaybe_pop`, `allocMaybe_new`, `allocMaybe_refused`):
  off the free list, the head, cleared; on an empty list a new block when
  the allocator grants, a fresh identity; `NULL` when it refuses, the memory
  unchanged but for the refusal recorded. The row returned is never a live
  one (**fact 7**). Which allocator runs decides only when it refuses: for
  the verified allocator (`Amcc.Alloc.ofValloc`), only when the region source
  runs dry (`Amcc.Alloc.refuse_pool`, cited).
* `Alloc` (`alloc_ok`, `alloc_trap`): `AllocMaybe`, trapping on `NULL`.
* `Delete` (`delete_spec`, and `delete_after` for a row type with xrefs,
  from whatever its `Unxref` call did): the row goes back on the free list.

Ported from nothing: the exchange's pools (`Store/C/Pool.lean`) were a
different design (rows provisioned up front, with live flags); its ghost
lists `live`/`free` are the idea kept.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.Tpool

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen

/-! ## The pool on memory -/

/-- Row `b`: heap block `b`. -/
def rowP (b : Nat) : Path := ⟨.blk b, []⟩

/-- A row pointer. -/
def encR : Option Nat → Value
  | none => .null
  | some b => .ptr (rowP b)

/-- The free list `F`, threaded from `p` through the rows' field `nf`. -/
def FreeSeg (m : Mem) (nf : Ident) : Option Nat → List Nat → Prop
  | p, [] => p = none
  | p, b :: F => p = some b ∧ ∃ v, rdP m (rowP b) nf = some (encR v) ∧ FreeSeg m nf v F

/-- The writes that clear an element row. -/
def Zw (structs : List StructDef) (e : Ident) : List (List PathStep × Expr × Value) :=
  zw structs (2 * structs.length + 2) (.strct e)

variable (c : FieldCtx) (structs : List StructDef)

/-- Row `b` can be cleared: every path the clearing writes is there. -/
def Clearable (m : Mem) (b : Nat) : Prop :=
  ∀ w ∈ Zw structs c.elem, (readMem m (pathApp (rowP b) w.1)).isSome

/-- Row `b` is cleared: every path the clearing writes holds its zero. -/
def Cleared (m : Mem) (b : Nat) : Prop :=
  ∀ w ∈ Zw structs c.elem, readMem m (pathApp (rowP b) w.1) = some w.2.2

/-- **The pool at owner `o`**: free list `F`, live rows `L`. -/
structure PoolRep (m : Mem) (o : Path) (F L : List Nat) : Prop where
  head : rdP m o (freeF c) = some (encR F.head?)
  seg : FreeSeg m (nextF c) F.head? F
  clear : ∀ b ∈ F, Clearable c structs m b
  nodup : (F ++ L).Nodup
  lt : ∀ b ∈ F ++ L, b < m.next
  sep : ∀ b ∈ F ++ L, o.root ≠ .blk b
  fresh : m.Fresh

/-- A read is a given scalar or `NULL` (what a clearing write leaves). -/
def zeqB : Option Value → Value → Bool
  | some (.u8 a), .u8 b => a == b
  | some (.u32 a), .u32 b => a == b
  | some (.u64 a), .u64 b => a == b
  | some (.bool a), .bool b => a == b
  | some .null, .null => true
  | _, _ => false

theorem zeqB_eq : ∀ {o : Option Value} {v : Value}, zeqB o v = true → o = some v
  | some (.u8 a), .u8 b, h | some (.u32 a), .u32 b, h | some (.u64 a), .u64 b, h
  | some (.bool a), .bool b, h => by simp [zeqB] at h; rw [h]
  | some .null, .null, _ => rfl
  | none, _, h | some (.u8 _), .u32 _, h | some (.u8 _), .u64 _, h | some (.u8 _), .bool _, h
  | some (.u8 _), .null, h | some (.u8 _), .ptr _, h | some (.u8 _), .strct _, h | some (.u8 _), .arr _, h
  | some (.u32 _), .u8 _, h | some (.u32 _), .u64 _, h | some (.u32 _), .bool _, h | some (.u32 _), .null, h
  | some (.u32 _), .ptr _, h | some (.u32 _), .strct _, h | some (.u32 _), .arr _, h
  | some (.u64 _), .u8 _, h | some (.u64 _), .u32 _, h | some (.u64 _), .bool _, h | some (.u64 _), .null, h
  | some (.u64 _), .ptr _, h | some (.u64 _), .strct _, h | some (.u64 _), .arr _, h
  | some (.bool _), .u8 _, h | some (.bool _), .u32 _, h | some (.bool _), .u64 _, h | some (.bool _), .null, h
  | some (.bool _), .ptr _, h | some (.bool _), .strct _, h | some (.bool _), .arr _, h
  | some .null, .u8 _, h | some .null, .u32 _, h | some .null, .u64 _, h | some .null, .bool _, h
  | some .null, .ptr _, h | some .null, .strct _, h | some .null, .arr _, h
  | some (.ptr _), _, h | some (.strct _), _, h | some (.arr _), _, h => by simp [zeqB] at h

instance : DecidableRel (fun a b : List PathStep × Expr × Value => Disj a.1 b.1) := fun _ _ => inferInstance

/-- **A usable element**: the clearing writes are pairwise disjoint, and the
element's zero (what a new block holds) agrees with them. Decidable, so a
schema checks it by `decide`. -/
def ZOk (p : Program) : Prop :=
  (Zw structs c.elem).Pairwise (fun a b => Disj a.1 b.1) ∧
  match zeroOfTy (zeroTable p.structs) (.strct c.elem) with
  | some z => ∀ w ∈ Zw structs c.elem, zeqB (z.getPath w.1) w.2.2 = true
  | none => False

instance (p : Program) : Decidable (ZOk c structs p) := by unfold ZOk; split <;> exact inferInstance

variable {c structs}

/-! ## Memory facts -/

theorem FreeSeg.frame {m m' : Mem} {nf : Ident} :
    ∀ {p : Option Nat} {F : List Nat}, FreeSeg m nf p F →
      (∀ b ∈ F, rdP m' (rowP b) nf = rdP m (rowP b) nf) → FreeSeg m' nf p F
  | _, [], h, _ => h
  | _, b :: F, ⟨h1, v, h2, h3⟩, hag => ⟨h1, v, by rw [hag b (by simp)]; exact h2,
      FreeSeg.frame h3 (fun b' hb' => hag b' (by simp [hb']))⟩

theorem rowP_overlaps {P : Path} {b : Nat} {q : List PathStep} (h : P.root ≠ .blk b) :
    P.overlaps (pathApp (rowP b) q) = false := by
  simp [Path.overlaps, pathApp, rowP, Ne.symm h, h]

theorem overlaps_rowP_ne {b b' : Nat} {q q' : List PathStep} (h : b ≠ b') :
    (pathApp (rowP b) q).overlaps (pathApp (rowP b') q') = false := by
  simp [Path.overlaps, pathApp, rowP, h]

theorem fldPath_rowP (b : Nat) (f : Ident) : fldPath (rowP b) f = pathApp (rowP b) [.fld f] := rfl

/-- Reading a memory where a block was added at the counter: unchanged off it. -/
theorem readMem_add {m : Mem} {v : Value} {P : Path} (h : P.root ≠ .blk m.next) (hp : List AllocEv) :
    readMem ({ m with hp := (m.next, v) :: m.hp, next := m.next + 1, ah := hp } : Mem) P = readMem m P := by
  simp only [readMem, Store.readPath, Mem.toStore]
  cases hr : P.root with
  | glob g => rfl
  | ro g => rfl
  | blk b =>
    have : m.next ≠ b := fun e => h (by rw [hr, e])
    simp [Root.isRo, Store.rootVal, Heap.get?, this]

/-- The new block at the counter reads its value. -/
theorem readMem_new {m : Mem} {v : Value} (hp : List AllocEv) (q : List PathStep) :
    readMem ({ m with hp := (m.next, v) :: m.hp, next := m.next + 1, ah := hp } : Mem) ⟨.blk m.next, q⟩ =
      v.getPath q := by
  simp [readMem, Root.isRo, Store.readPath, Mem.toStore, Store.rootVal, Heap.get?]

theorem readMem_refuse {m : Mem} (hp : List AllocEv) (P : Path) :
    readMem ({ m with ah := hp } : Mem) P = readMem m P := by
  simp [readMem, Store.readPath, Mem.toStore, Store.rootVal]

/-! ## `AllocMaybe` -/

theorem allocMaybe_frame {m : Mem} {o : Path} (hown : OwnerAt c o)
    (hg : ∀ g, c.glob = some g → ∃ v, Env.get? m.glb g = some v) :
    buildFrame m (allocMaybeDef c structs) (argsV c o) = .ok (frameOf c o [] [] [ptrL "_r" c.elem]) := by
  have h := frame_fnP (ps := []) (vs := []) (ls := [ptrL "_r" c.elem]) (op := "AllocMaybe") (r := some c.eT)
    (body := [ set (lv "_r") (c.rpf "free")
             , ifte (notNull "_r" c.elem)
                ([ set (c.pf "free") (rf "_r" (nextF c)) ] ++ zeroAt structs (.deref "_r") (.strct c.elem))
                [ .alloc "_r" (.strct c.elem) none ]
             , ret (rv "_r") ])
    hown hg rfl (by simp [ptrL, nul]) rfl
  rwa [List.append_nil] at h

theorem PoolRep.glob {m : Mem} {o : Path} {F L : List Nat} (hown : OwnerAt c o) (hr : PoolRep c structs m o F L) :
    ∀ g, c.glob = some g → ∃ v, Env.get? m.glb g = some v := by
  intro g hg
  have h := hown
  unfold OwnerAt at h; rw [hg] at h; subst h
  exact glob_of_rdP hr.head

theorem mem_mid {b b' : Nat} {F L : List Nat} (h : b' ∈ F ++ b :: L) : b' ∈ b :: F ++ L :=
  List.perm_middle.subset h

theorem FreeSeg.readable {m : Mem} {nf : Ident} : ∀ {p : Option Nat} {F : List Nat}, FreeSeg m nf p F →
    ∀ b ∈ F, (rdP m (rowP b) nf).isSome
  | _, [], _, b, hb => by cases hb
  | _, a :: F, ⟨_, v, hv, hs⟩, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · simp [hv]
    · exact FreeSeg.readable hs b hb

theorem FreeSeg.head_eq {m : Mem} {nf : Ident} : ∀ {p : Option Nat} {F : List Nat}, FreeSeg m nf p F → p = F.head?
  | _, [], h => h
  | _, _ :: _, ⟨h, _⟩ => h

theorem ev_ne_null_encR {m : Mem} {loc : Env} {x : Ident} {v : Option Nat} {t : Ty}
    (hx : loc.get? x = some (encR v)) :
    evalExpr (m.toStore loc) (.bin .ne (.rd (.var x)) (.null t)) = .ok (.bool v.isSome) := by
  rw [ev_ne_null hx t]; cases v <;> rfl

/-- The statements of `AllocMaybe`'s free-list branch, as the clearing writes. -/
theorem zeroAt_row (structs : List StructDef) (e : Ident) :
    zeroAt structs (.deref "_r") (.strct e) =
      (Zw structs e).map (fun w => set (lvChain "_r" ([] ++ w.1)) w.2.1) :=
  zeroAtF_chain structs "_r" (2 * structs.length + 2) (.strct e) []

theorem allocMaybe_body : (allocMaybeDef c structs).body = Stmt.block
    [ set (lv "_r") (c.rpf "free")
    , ifte (notNull "_r" c.elem)
        ([ set (c.pf "free") (rf "_r" (nextF c)) ] ++ zeroAt structs (.deref "_r") (.strct c.elem))
        [ .alloc "_r" (.strct c.elem) none ]
    , ret (rv "_r") ] := rfl

/-- **`AllocMaybe`, off the free list.** The head of the free list comes off
it, cleared, and joins the live rows; it was not live. Only the owner's head
and the row's cleared paths are written. -/
theorem allocMaybe_pop {p : Program} (hlk : lookupFun p (c.fn "AllocMaybe") = .ok (allocMaybeDef c structs))
    (hz : ZOk c structs p) {m : Mem} {o : Path} {b : Nat} {F L : List Nat} (hown : OwnerAt c o)
    (hr : PoolRep c structs m o (b :: F) L) (d : Nat) :
    ∃ m', callAt p d m (c.fn "AllocMaybe") (argsV c o) = .ok (m', some (encR (some b))) ∧ b ∉ L ∧
      PoolRep c structs m' o F (b :: L) ∧ Cleared c structs m' b ∧
      PWrites (fun r => r = fldPath o (freeF c) ∨ ∃ w ∈ Zw structs c.elem, r = pathApp (rowP b) w.1) m m' ∧
      m'.next = m.next := by
  have hfr := allocMaybe_frame (structs := structs) hown (hr.glob hown)
  generalize hloc : frameOf c o [] [] [ptrL "_r" c.elem] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have hr0 : loc.get? "_r" = some .null := by rw [← hloc]; frame_get hown
  obtain ⟨v, hv, hseg⟩ := hr.seg.2
  have hvF : v = F.head? := hseg.head_eq
  have hsep : o.root ≠ .blk b := hr.sep b (by simp)
  have hnd := hr.nodup
  simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or] at hnd
  have hbL : b ∉ L := hnd.1.2
  have hbF : b ∉ F := hnd.1.1
  have hcl := hr.clear b (by simp)
  let loc1 := loc.set "_r" (encR (some b))
  have hr1 : loc1.get? "_r" = some (.ptr (rowP b)) := by simp only [loc1]; rw [Env.get?_set_self, hr0]; rfl
  have hpar1 : loc1.get? "parent" = some (.ptr o) := by
    simp only [loc1]; rw [Env.get?_set_ne _ (by decide), hpar]
  let m1 := wrP m o (freeF c) (encR v)
  have hsepw : ∀ q, (fldPath o (freeF c)).overlaps (pathApp (rowP b) q) = false := fun q =>
    rowP_overlaps (by simpa [fldPath] using hsep)
  have hcl1 : ∀ w ∈ Zw structs c.elem, (readMem m1 (pathApp (rowP b) ([] ++ w.1))).isSome := fun w hw => by
    simp only [m1, wrP_eq_wrAt, List.nil_append]
    rw [readMem_wrAt_of (hsepw w.1)]
    exact hcl w hw
  -- what holds after the writes
  have post : ∀ m', (∀ w ∈ Zw structs c.elem, readMem m' (pathApp (rowP b) ([] ++ w.1)) = some w.2.2) →
      PWrites (fun r => ∃ w ∈ Zw structs c.elem, r = pathApp (rowP b) ([] ++ w.1)) m1 m' → (m1.Fresh → m'.Fresh) →
      m'.next = m1.next →
      PoolRep c structs m' o F (b :: L) ∧ Cleared c structs m' b ∧
      PWrites (fun r => r = fldPath o (freeF c) ∨ ∃ w ∈ Zw structs c.elem, r = pathApp (rowP b) w.1) m m' ∧
      m'.next = m.next := by
    intro m' hvals hpw hfr' hnx
    suffices H : PoolRep c structs m' o F (b :: L) ∧ Cleared c structs m' b ∧
        PWrites (fun r => r = fldPath o (freeF c) ∨ ∃ w ∈ Zw structs c.elem, r = pathApp (rowP b) w.1) m m' from
      ⟨H.1, H.2.1, H.2.2, by rw [hnx]; exact wrP_next _ _ _ _⟩
    have hW : ∀ r, r.root ≠ .blk b → (readMem m1 r).isSome → readMem m' r = readMem m1 r := fun r hrr hrs =>
      hpw.2 r (fun w ⟨w', _, e⟩ => by rw [e, overlaps_symm]; exact rowP_overlaps hrr) hrs
    have hm1 : ∀ r, (fldPath o (freeF c)).overlaps r = false → readMem m1 r = readMem m r := fun r h =>
      readMem_wrP_of h
    have hhead : rdP m' o (freeF c) = some (encR F.head?) := by
      have h1 : rdP m1 o (freeF c) = some (encR v) := rdP_wrP_self (by simp [hr.head]) _
      have := hW (fldPath o (freeF c)) (by simpa [fldPath] using hsep) (by simp [rdP] at h1; simp [h1])
      simp only [rdP] at h1 ⊢; rw [this, h1, hvF]
    have hrowF : ∀ b' ∈ F, ∀ q, (readMem m (pathApp (rowP b') q)).isSome →
        readMem m' (pathApp (rowP b') q) = readMem m (pathApp (rowP b') q) := by
      intro b' hb' q hq
      have hne : b' ≠ b := fun e => hbF (e ▸ hb')
      have hs' : o.root ≠ .blk b' := hr.sep b' (by simp [hb'])
      have e1 : readMem m1 (pathApp (rowP b') q) = readMem m (pathApp (rowP b') q) :=
        hm1 _ (rowP_overlaps (by simpa [fldPath] using hs'))
      rw [hW _ (by simp [pathApp, rowP, hne]) (by rw [e1]; exact hq), e1]
    refine ⟨⟨hhead, ?_, fun b' hb' w hw => ?_, ?_, ?_, ?_, ?_⟩, fun w hw => by simpa using hvals w hw, ?_⟩
    · rw [← hvF]
      refine hseg.frame (fun b' hb' => ?_)
      have hrd := hseg.readable b' hb'
      simp only [rdP, fldPath_rowP] at hrd ⊢
      exact hrowF b' hb' _ hrd
    · rw [hrowF b' hb' w.1 (hr.clear b' (by simp [hb']) w hw)]; exact hr.clear b' (by simp [hb']) w hw
    · have := hr.nodup
      simp only [List.cons_append] at this
      exact List.perm_middle.nodup_iff.mpr this
    · intro b' hb'
      have h1 : m.next ≤ m'.next := by have := hpw.1; simp only [m1, wrP_next] at this; exact this
      have := hr.lt b' (mem_mid hb')
      omega
    · intro b' hb'; exact hr.sep b' (mem_mid hb')
    · exact hfr' (by simp only [m1, wrP_eq_wrAt]; exact wrAt_fresh hr.fresh _ _)
    · have h0 : PWrites (fun r => r = fldPath o (freeF c) ∨ ∃ w ∈ Zw structs c.elem, r = pathApp (rowP b) w.1) m m1 := by
        simp only [m1]; exact (PWrites.refl _ m).wrP (Or.inl rfl) _
      exact h0.trans (hpw.mono (fun r ⟨w, hw, e⟩ => Or.inr ⟨w, hw, by simpa using e⟩))
  obtain ⟨m', w', hcall, rfl, hpost⟩ := callAt_some
    (P := fun m' w' => w' = encR (some b) ∧ PoolRep c structs m' o F (b :: L) ∧ Cleared c structs m' b ∧
      PWrites (fun r => r = fldPath o (freeF c) ∨ ∃ w ∈ Zw structs c.elem, r = pathApp (rowP b) w.1) m m' ∧
      m'.next = m.next)
    hlk hfr allocMaybe_body (by
      refine s_var (by simp [hr0]) (ev_pq hpar hr.head) ?_
      refine ex_if (ev_ne_null_encR (by rw [Env.get?_set_self, hr0]; rfl)) ?_
      simp only [Option.isSome_some, if_true, List.cons_append, List.append_assoc, List.singleton_append]
      refine ex_cons (x_set_pq hpar1 hr.head (ev_pq hr1 hv)) ?_
      rw [zeroAt_row]
      refine ex_writes hr1 [] _ m1 hz.1 hcl1 (fun w hw σ => zw_eval structs _ _ w hw σ) (fun m' hvals hpw hfr' hnx => ?_)
      exact ex_ret (x_ret_some (ev_var hr1)) ⟨_, rfl, rfl, post m' hvals hpw hfr' hnx⟩)
  exact ⟨m', hcall, hbL, hpost⟩

private theorem zw_strct_head (structs : List StructDef) (n : Nat) (e : Ident) :
    ∀ w ∈ zw structs n (.strct e), ∃ g rest, w.1 = .fld g :: rest := by
  cases n with
  | zero => intro w hw; simp [zw] at hw
  | succ n' =>
    intro w hw
    simp only [zw] at hw
    split at hw
    · simp only [List.mem_flatMap, List.mem_map] at hw
      obtain ⟨⟨g, _⟩, -, ⟨q, _, _⟩, -, rfl⟩ := hw
      exact ⟨g, q, rfl⟩
    · simp at hw

/-- Companion to `allocMaybe_pop`: clearing a popped row preserves the length of any inline array
field `f` that `Zw` does not assign as a whole field (`[.fld f]`). -/
theorem allocMaybe_pop_arrLen {p : Program} (hlk : lookupFun p (c.fn "AllocMaybe") = .ok (allocMaybeDef c structs))
    (hz : ZOk c structs p) {m m' : Mem} {o : Path} {b : Nat} {F L : List Nat} (hown : OwnerAt c o)
    (hr : PoolRep c structs m o (b :: F) L) (d : Nat)
    (hcall : callAt p d m (c.fn "AllocMaybe") (argsV c o) = .ok (m', some (encR (some b))))
    {f : Ident} {vs : List Value} (hf : rdP m (rowP b) f = some (.arr vs))
    (hne : ∀ w ∈ Zw structs c.elem, w.1 ≠ [.fld f]) :
    ∃ vs', rdP m' (rowP b) f = some (.arr vs') ∧ vs'.length = vs.length := by
  have hfr := allocMaybe_frame (structs := structs) hown (hr.glob hown)
  generalize hloc : frameOf c o [] [] [ptrL "_r" c.elem] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have hr0 : loc.get? "_r" = some .null := by rw [← hloc]; frame_get hown
  obtain ⟨v, hv, _⟩ := hr.seg.2
  have hsep : o.root ≠ .blk b := hr.sep b (by simp)
  have hcl := hr.clear b (by simp)
  let loc1 := loc.set "_r" (encR (some b))
  have hr1 : loc1.get? "_r" = some (.ptr (rowP b)) := by simp only [loc1]; rw [Env.get?_set_self, hr0]; rfl
  have hpar1 : loc1.get? "parent" = some (.ptr o) := by
    simp only [loc1]; rw [Env.get?_set_ne _ (by decide), hpar]
  let m1 := wrP m o (freeF c) (encR v)
  have hsepw : ∀ q, (fldPath o (freeF c)).overlaps (pathApp (rowP b) q) = false := fun q =>
    rowP_overlaps (by simpa [fldPath] using hsep)
  have hcl1 : ∀ w ∈ Zw structs c.elem, (readMem m1 (pathApp (rowP b) w.1)).isSome := fun w hw => by
    simp only [m1, wrP_eq_wrAt]; rw [readMem_wrAt_of (hsepw w.1)]; exact hcl w hw
  have hf1 : rdP m1 (rowP b) f = some (.arr vs) := by
    simp only [m1, rdP, wrP_eq_wrAt]
    rw [readMem_wrAt_of (by simpa [pathApp, rowP, fldPath] using hsepw [.fld f])]
    exact hf
  obtain ⟨m2, w2, hc2, hres2⟩ := callAt_some
    (P := fun m2 _ => ∃ vs', rdP m2 (rowP b) f = some (.arr vs') ∧ vs'.length = vs.length)
    hlk hfr allocMaybe_body (by
      refine s_var (by simp [hr0]) (ev_pq hpar hr.head) ?_
      refine ex_if (ev_ne_null_encR (by rw [Env.get?_set_self, hr0]; rfl)) ?_
      simp only [List.cons_append]
      refine ex_cons (x_set_pq hpar1 hr.head (ev_pq hr1 hv)) ?_
      rw [zeroAt_row]
      have hmap : (Zw structs c.elem).map (fun w => set (lvChain "_r" ([] ++ w.1)) w.2.1) =
          (Zw structs c.elem).map (fun w => set (lvChain "_r" w.1) w.2.1) := by simp
      rw [hmap]
      refine ex_writes_arrLen hr1 (Zw structs c.elem) m1 hz.1 hcl1
        (zw_strct_head structs _ c.elem) (fun w hw σ => zw_eval structs _ _ w hw σ)
        (fun m2 hlen => ex_ret (x_ret_some (ev_var hr1)) ⟨_, rfl, hlen f vs hf1 hne⟩))
  rw [hcall] at hc2; cases hc2
  exact hres2

/-- A readable path of a fresh memory is in a block below the counter. -/
theorem root_ne_next {m : Mem} (hf : m.Fresh) {P : Path} (h : (readMem m P).isSome) : P.root ≠ .blk m.next := by
  intro e
  simp only [readMem, Store.readPath, Mem.toStore, e, Store.rootVal] at h
  rw [hf m.next (Nat.le_refl _)] at h
  simp at h

theorem PoolRep.owner_ne_next {m : Mem} {o : Path} {F L : List Nat} (hr : PoolRep c structs m o F L) :
    o.root ≠ .blk m.next := by
  have h : (readMem m (fldPath o (freeF c))).isSome := by
    have := hr.head; simp only [rdP] at this; simp [this]
  exact root_ne_next (P := fldPath o (freeF c)) hr.fresh h

/-- The zero row the element's type gives. -/
theorem ZOk.zero {p : Program} (hz : ZOk c structs p) :
    ∃ z, zeroOfTy (zeroTable p.structs) (.strct c.elem) = some z ∧
      ∀ w ∈ Zw structs c.elem, z.getPath w.1 = some w.2.2 := by
  obtain ⟨-, h2⟩ := hz
  revert h2
  cases hz0 : zeroOfTy (zeroTable p.structs) (.strct c.elem) with
  | none => intro h; exact h.elim
  | some z => intro h; exact ⟨z, rfl, fun w hw => zeqB_eq (h w hw)⟩

/-- The memory after a granted row request. -/
def addRow (m : Mem) (z : Value) (e : Ident) : Mem :=
  { m with hp := (m.next, z) :: m.hp, next := m.next + 1, ah := .alloc ⟨.strct e, none⟩ m.next :: m.ah }

/-- The memory after a refused row request. -/
def refuseRow (m : Mem) (e : Ident) : Mem := { m with ah := .refuse ⟨.strct e, none⟩ :: m.ah }

theorem readMem_addRow {m : Mem} {z : Value} {e : Ident} {P : Path} (h : P.root ≠ .blk m.next) :
    readMem (addRow m z e) P = readMem m P := readMem_add h _

theorem readMem_addRow_new (m : Mem) (z : Value) (e : Ident) (q : List PathStep) :
    readMem (addRow m z e) ⟨.blk m.next, q⟩ = z.getPath q := readMem_new _ q

theorem readMem_refuseRow (m : Mem) (e : Ident) (P : Path) : readMem (refuseRow m e) P = readMem m P :=
  readMem_refuse _ P

theorem addRow_fresh {m : Mem} (hf : m.Fresh) (z : Value) (e : Ident) : (addRow m z e).Fresh := by
  intro x hx
  have hne : m.next ≠ x := by simp only [addRow] at hx; omega
  simp only [addRow, Heap.get?, hne, if_false]
  exact hf x (by simp only [addRow] at hx; omega)

/-- `AllocMaybe` on an empty free list: the head is `NULL`, so it asks the
allocator. -/
theorem allocMaybe_empty {p : Program} (hlk : lookupFun p (c.fn "AllocMaybe") = .ok (allocMaybeDef c structs))
    {m : Mem} {o : Path} {L : List Nat} (hown : OwnerAt c o) (hr : PoolRep c structs m o [] L)
    {z : Value} (hz0 : zeroOfTy (zeroTable p.structs) (.strct c.elem) = some z) (d : Nat) :
    callAt p d m (c.fn "AllocMaybe") (argsV c o) =
      if m.al.grant m.ah ⟨.strct c.elem, none⟩ then .ok (addRow m z c.elem, some (encR (some m.next)))
      else .ok (refuseRow m c.elem, some (encR none)) := by
  have hfr := allocMaybe_frame (structs := structs) hown (hr.glob hown)
  generalize hloc : frameOf c o [] [] [ptrL "_r" c.elem] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have hr0 : loc.get? "_r" = some .null := by rw [← hloc]; frame_get hown
  have hr1 : (loc.set "_r" (encR ([] : List Nat).head?)).get? "_r" = some (encR none) := by
    rw [Env.get?_set_self, hr0]; rfl
  have hreq : allocReq p (m.toStore (loc.set "_r" (encR ([] : List Nat).head?))) (.strct c.elem) none =
      .ok (⟨.strct c.elem, none⟩, z) := by simp [allocReq, hz0]
  cases hg : m.al.grant m.ah ⟨.strct c.elem, none⟩
  · obtain ⟨m', w', hcall, rfl, rfl⟩ := callAt_some (P := fun m' w' => m' = refuseRow m c.elem ∧ w' = encR none)
      hlk hfr allocMaybe_body (by
        refine s_var (by simp [hr0]) (ev_pq hpar hr.head) ?_
        refine ex_if (ev_ne_null_encR hr1) ?_
        simp only [Option.isSome_none, Bool.false_eq_true, if_false, List.cons_append, List.nil_append]
        refine ex_cons (x_alloc_none hr1 hreq hg) ?_
        exact ex_ret (x_ret_some (ev_var (Env.get?_set_self _ _ _ ▸ by rw [hr1]; rfl))) ⟨_, rfl, rfl, rfl⟩)
    simpa using hcall
  · obtain ⟨m', w', hcall, rfl, rfl⟩ := callAt_some
      (P := fun m' w' => m' = addRow m z c.elem ∧ w' = encR (some m.next))
      hlk hfr allocMaybe_body (by
        refine s_var (by simp [hr0]) (ev_pq hpar hr.head) ?_
        refine ex_if (ev_ne_null_encR hr1) ?_
        simp only [Option.isSome_none, Bool.false_eq_true, if_false, List.cons_append, List.nil_append]
        refine ex_cons (x_alloc_some hr1 hreq hg) ?_
        exact ex_ret (x_ret_some (ev_var (Env.get?_set_self _ _ _ ▸ by rw [hr1]; rfl))) ⟨_, rfl, rfl, rfl⟩)
    simpa using hcall

/-- **`AllocMaybe`, a new row.** With the free list empty and the allocator
granting, a new block at the counter, holding the element's zero: fresh, so
not live; nothing readable before is written. -/
theorem allocMaybe_new {p : Program} (hlk : lookupFun p (c.fn "AllocMaybe") = .ok (allocMaybeDef c structs))
    (hz : ZOk c structs p) {m : Mem} {o : Path} {L : List Nat} (hown : OwnerAt c o)
    (hr : PoolRep c structs m o [] L) (hg : m.al.grant m.ah ⟨.strct c.elem, none⟩ = true) (d : Nat) :
    ∃ m', callAt p d m (c.fn "AllocMaybe") (argsV c o) = .ok (m', some (encR (some m.next))) ∧
      m.next ∉ L ∧ PoolRep c structs m' o [] (m.next :: L) ∧ Cleared c structs m' m.next ∧
      PWrites (fun _ => False) m m' ∧ m'.ah = .alloc ⟨.strct c.elem, none⟩ m.next :: m.ah := by
  obtain ⟨z, hz0, hzw⟩ := hz.zero
  have hnL : m.next ∉ L := fun h => by have := hr.lt m.next (by simp [h]); omega
  have hoN := hr.owner_ne_next
  have hkeep : ∀ r, (readMem m r).isSome → readMem (addRow m z c.elem) r = readMem m r :=
    fun r hr' => readMem_addRow (root_ne_next hr.fresh hr')
  refine ⟨addRow m z c.elem, by rw [allocMaybe_empty hlk hown hr hz0 d, hg]; rfl, hnL,
    ⟨?_, rfl, by simp, ?_, ?_, ?_, addRow_fresh hr.fresh z c.elem⟩, fun w hw => ?_,
    ⟨by simp [addRow], fun r _ hr' => hkeep r hr'⟩, rfl⟩
  · have := hr.head
    simp only [rdP] at this ⊢
    rw [hkeep _ (by simp [this]), this]
  · simp only [List.nil_append, List.nodup_cons]
    exact ⟨hnL, by simpa using hr.nodup⟩
  · intro b hb
    simp only [List.nil_append, List.mem_cons] at hb
    rcases hb with rfl | hb
    · simp [addRow]
    · have := hr.lt b (by simp [hb]); simp [addRow]; omega
  · intro b hb
    simp only [List.nil_append, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact hoN
    · exact hr.sep b (by simp [hb])
  · simp only [pathApp, rowP, List.nil_append]
    rw [readMem_addRow_new, hzw w hw]

/-- Companion to `allocMaybe_new`: on a fresh allocation, the new block holds `zeroOfTy`. -/
theorem allocMaybe_new_zeroVal {p : Program} (hlk : lookupFun p (c.fn "AllocMaybe") = .ok (allocMaybeDef c structs))
    (hz : ZOk c structs p) {m m' : Mem} {o : Path} {L : List Nat} (hown : OwnerAt c o)
    (hr : PoolRep c structs m o [] L) (hg : m.al.grant m.ah ⟨.strct c.elem, none⟩ = true) (d : Nat)
    (hcall : callAt p d m (c.fn "AllocMaybe") (argsV c o) = .ok (m', some (encR (some m.next)))) :
    ∃ z, zeroOfTy (zeroTable p.structs) (.strct c.elem) = some z ∧ m'.hp.get? m.next = some z := by
  obtain ⟨z, hz0, -⟩ := hz.zero
  have h1 := allocMaybe_empty hlk hown hr hz0 d
  rw [hg] at h1; simp only [if_true] at h1
  rw [hcall] at h1; cases h1
  exact ⟨z, hz0, by simp [addRow, Heap.get?]⟩

/-- **`AllocMaybe`, refused.** With the free list empty and the allocator
refusing, `NULL`; the memory is unchanged but for the refusal recorded. -/
theorem allocMaybe_refused {p : Program} (hlk : lookupFun p (c.fn "AllocMaybe") = .ok (allocMaybeDef c structs))
    (hz : ZOk c structs p) {m : Mem} {o : Path} {L : List Nat} (hown : OwnerAt c o)
    (hr : PoolRep c structs m o [] L) (hg : m.al.grant m.ah ⟨.strct c.elem, none⟩ = false) (d : Nat) :
    callAt p d m (c.fn "AllocMaybe") (argsV c o) = .ok (refuseRow m c.elem, some .null) ∧
      PoolRep c structs (refuseRow m c.elem) o [] L := by
  obtain ⟨z, hz0, -⟩ := hz.zero
  refine ⟨by rw [allocMaybe_empty hlk hown hr hz0 d, hg]; rfl, ⟨?_, rfl, by simp, hr.nodup, hr.lt, hr.sep, hr.fresh⟩⟩
  have := hr.head
  simp only [rdP] at this ⊢
  rw [readMem_refuseRow, this]

/-! ## `Alloc` -/

theorem args_eval0 {m : Mem} {loc : Env} {o : Path} (hown : OwnerAt c o) (hpar : loc.get? "parent" = some (.ptr o)) :
    c.args.mapM (evalExpr (m.toStore loc)) = .ok (argsV c o) := by
  have := args_eval (c := c) (m := m) hown hpar (x := "parent") hpar
  unfold FieldCtx.args argsV at this ⊢
  cases c.glob with
  | none => exact mapM_evalExpr_cons (ev_var hpar) rfl
  | some _ => rfl

/-- `Alloc`'s frame: under the root the body does not use `parent`, so there
is none. -/
theorem alloc_frame {m : Mem} {o : Path} (hown : OwnerAt c o)
    (hg : ∀ g, c.glob = some g → ∃ v, Env.get? m.glb g = some v) :
    ∃ loc, buildFrame m (allocDef c) (argsV c o) = .ok loc ∧ loc.get? "_r" = some .null ∧
      (c.glob = none → loc.get? "parent" = some (.ptr o)) := by
  cases hc : c.glob with
  | none =>
    have h := frame_fnP (ps := []) (vs := []) (ls := [ptrL "_r" c.elem]) (op := "Alloc") (r := some c.eT)
      (body := [ callTo "_r" (c.fn "AllocMaybe") c.args, when (isNull "_r" c.elem) [.trap trapNoMem]
               , ret (rv "_r") ]) hown hg
      (by simp [FieldCtx.args, hc, blk, Stmt.block, stmtMentions, exprMentions, lvalMentions, callTo, when, ret, rv])
      (by simp [ptrL, nul]) rfl
    rw [List.append_nil] at h
    refine ⟨_, h, ?_, fun _ => ?_⟩ <;> simp [frameOf, hc, Env.get?, bp, nl, ptrL]
  | some g =>
    refine ⟨[("_r", .null)], ?_, rfl, fun h => by cases h⟩
    simp [buildFrame, allocDef, FieldCtx.fnP, FieldCtx.params, FieldCtx.parentL, FieldCtx.args, hc, argsV,
      blk, Stmt.block, stmtMentions, exprMentions, lvalMentions, callTo, when, ret, rv, isNull, eq, nul, ptrL,
      bindParams, List.foldlM, evalExpr]
    rfl

theorem alloc_body : (allocDef c).body = Stmt.block
    [ callTo "_r" (c.fn "AllocMaybe") c.args, when (isNull "_r" c.elem) [.trap trapNoMem], ret (rv "_r") ] := rfl

/-- The owner's arguments, in `Alloc`'s frame. -/
theorem alloc_args {m : Mem} {o : Path} (hown : OwnerAt c o) {loc : Env}
    (hp : c.glob = none → loc.get? "parent" = some (.ptr o)) :
    c.args.mapM (evalExpr (m.toStore loc)) = .ok (argsV c o) := by
  unfold FieldCtx.args argsV
  cases hc : c.glob with
  | none => exact mapM_evalExpr_cons (ev_var (hp hc)) rfl
  | some _ => rfl

/-- **`Alloc`**: what `AllocMaybe` returns, when it returns a row. -/
theorem alloc_ok {p : Program} (hlk : lookupFun p (c.fn "Alloc") = .ok (allocDef c)) {m m' : Mem} {o : Path}
    (hown : OwnerAt c o) (hg : ∀ g, c.glob = some g → ∃ v, Env.get? m.glb g = some v) {b : Nat} {d : Nat}
    (hm : callAt p d m (c.fn "AllocMaybe") (argsV c o) = .ok (m', some (encR (some b)))) :
    callAt p (d + 1) m (c.fn "Alloc") (argsV c o) = .ok (m', some (encR (some b))) := by
  obtain ⟨loc, hfr, hr0, hp⟩ := alloc_frame hown hg
  have hr1 : (loc.set "_r" (encR (some b))).get? "_r" = some (encR (some b)) := by
    rw [Env.get?_set_self, hr0]; rfl
  obtain ⟨m'', w, hcall, rfl, rfl⟩ := callAt_some (P := fun m'' w => m'' = m' ∧ w = encR (some b))
    hlk hfr alloc_body (by
      refine ex_call_to (d := d) (by simp [hr0]) (alloc_args hown hp) hm ?_
      refine ex_when (ev_eq_null hr1 _ |>.trans rfl) ?_
      exact ex_ret (x_ret_some (ev_var hr1)) ⟨_, rfl, rfl, rfl⟩)
  exact hcall

/-- **`Alloc` traps** when `AllocMaybe` returns `NULL` (`amc`'s `Alloc` exits). -/
theorem alloc_trap {p : Program} (hlk : lookupFun p (c.fn "Alloc") = .ok (allocDef c)) {m m' : Mem} {o : Path}
    (hown : OwnerAt c o) (hg : ∀ g, c.glob = some g → ∃ v, Env.get? m.glb g = some v) {d : Nat}
    (hm : callAt p d m (c.fn "AllocMaybe") (argsV c o) = .ok (m', some .null)) :
    callAt p (d + 1) m (c.fn "Alloc") (argsV c o) = .error (.trap trapNoMem) := by
  obtain ⟨loc, hfr, hr0, hp⟩ := alloc_frame hown hg
  have h1 := x_call_some (p := p) (d := d) hr0 (alloc_args hown hp) hm
  have hr1 : (loc.set "_r" .null).get? "_r" = some .null := by rw [Env.get?_set_self, hr0]; rfl
  have h2 : execAt p (execStmt p d) (Stmt.when (.bin .eq (.rd (.var "_r")) (.null (.strct c.elem)))
      (Stmt.block [.trap trapNoMem])) (m'.toStore (loc.set "_r" .null)) = .error (.trap trapNoMem) := by
    rw [x_when_true (ev_eq_null hr1 _ |>.trans rfl)]; rfl
  simp only [callAt, hlk, hfr, bind, Except.bind, execStmt, alloc_body, callTo, when, isNull, eq, nul, ret, rv, blk]
  rw [x_block_cons h1, execAt_block_cons']
  simp only [execAt, h2, bind, Except.bind]

/-! ## `Delete` -/

/-- The element has the free-list link among the fields it clears. Decidable. -/
def NextIn (c : FieldCtx) (structs : List StructDef) : Prop := ∃ w ∈ Zw structs c.elem, w.1 = [.fld (nextF c)]

instance (c : FieldCtx) (structs : List StructDef) : Decidable (NextIn c structs) :=
  decidable_of_iff ((Zw structs c.elem).any (fun w => w.1 == [.fld (nextF c)]) = true) (by simp [NextIn])

theorem pw_disj {l : List (List PathStep × Expr × Value)} (h : l.Pairwise (fun a b => Disj a.1 b.1)) :
    ∀ {a b}, a ∈ l → b ∈ l → a.1 ≠ b.1 → Disj a.1 b.1 := by
  induction l with
  | nil => intro a b ha; cases ha
  | cons x l ih =>
    intro a b ha hb hne
    rw [List.pairwise_cons] at h
    simp only [List.mem_cons] at ha hb
    rcases ha with ha | ha
    · rcases hb with hb | hb
      · exact absurd (by rw [ha, hb]) hne
      · rw [ha]; exact h.1 b hb
    · rcases hb with hb | hb
      · rw [hb]; exact (h.1 a ha).symm
      · exact ih h.2 ha hb hne

/-- Writing a row's free-list link keeps it clearable. -/
theorem Clearable.wrNext {m : Mem} {b : Nat} {p : Program} (hz : ZOk c structs p) (hn : NextIn c structs)
    (hcl : Clearable c structs m b) (v : Value) : Clearable c structs (wrP m (rowP b) (nextF c) v) b := by
  obtain ⟨w0, hw0, he⟩ := hn
  intro w hw
  rw [wrP_eq_wrAt, fldPath_rowP]
  by_cases e : w.1 = [.fld (nextF c)]
  · rw [e, readMem_wrAt_self (by have := hcl w0 hw0; rwa [he] at this)]; rfl
  · have hd := pw_disj hz.1 hw0 hw (by rw [he]; exact Ne.symm e)
    rw [he] at hd
    have : (pathApp (rowP b) [.fld (nextF c)]).overlaps (pathApp (rowP b) w.1) = false := by
      have := overlaps_pathApp (P := rowP b) (fs := []) hd
      simpa using this
    rw [readMem_wrAt_of this]; exact hcl w hw

/-- The two statements that put row `b` back: `row->next = parent->free;
parent->free = row;`, from a memory holding the pool with `b` live. -/
theorem ex_push {prog : Program} {cl : Cl} {Q : CSubset.Store → Outcome → Prop} {as : List Stmt} {p : Program}
    (hz : ZOk c structs p) (hn : NextIn c structs) {m1 : Mem} {loc : Env} {o : Path} {b : Nat} {F L : List Nat}
    {x : Ident} (hpar : loc.get? "parent" = some (.ptr o)) (hrow : loc.get? x = some (.ptr (rowP b)))
    (hr : PoolRep c structs m1 o F L) (hb : b ∈ L) (hcl : Clearable c structs m1 b)
    (k : ∀ m2, PoolRep c structs m2 o (b :: F) (L.erase b) →
      PWrites (fun r => r = fldPath (rowP b) (nextF c) ∨ r = fldPath o (freeF c)) m1 m2 → m2.next = m1.next →
      Ex prog cl as (m2.toStore loc) Q) :
    Ex prog cl ([set (fx x (nextF c)) (c.rpf "free"), set (c.pf "free") (rv x)] ++ as) (m1.toStore loc) Q := by
  obtain ⟨w0, hw0, he⟩ := hn
  have hnx : (rdP m1 (rowP b) (nextF c)).isSome := by
    have := hcl w0 hw0; rw [he] at this; simpa [rdP, fldPath_rowP] using this
  obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hnx
  have hsep : o.root ≠ .blk b := hr.sep b (by simp [hb])
  have hbF : b ∉ F := by
    have := hr.nodup; rw [List.nodup_append] at this; exact fun h => this.2.2 b h b hb rfl
  let m15 := wrP m1 (rowP b) (nextF c) (encR F.head?)
  have hdisj : (fldPath (rowP b) (nextF c)).overlaps (fldPath o (freeF c)) = false := by
    simp [Path.overlaps, fldPath, rowP, Ne.symm hsep]
  have hh15 : rdP m15 o (freeF c) = some (encR F.head?) := by
    simp only [m15, rdP]; rw [readMem_wrP_of hdisj]; exact hr.head
  refine ex_cons (x_set_pq hrow hv0 (ev_pq hpar hr.head)) ?_
  refine ex_cons (x_set_pq hpar hh15 (ev_var hrow)) ?_
  let m2 := wrP m15 o (freeF c) (.ptr (rowP b))
  have hkeep2 : ∀ r, (fldPath o (freeF c)).overlaps r = false → readMem m2 r = readMem m15 r := fun r h =>
    readMem_wrP_of h
  have hkeep1 : ∀ r, (fldPath (rowP b) (nextF c)).overlaps r = false → readMem m15 r = readMem m1 r := fun r h =>
    readMem_wrP_of h
  have hrowb' : ∀ b' ∈ F, ∀ q, readMem m2 (pathApp (rowP b') q) = readMem m1 (pathApp (rowP b') q) := by
    intro b' hb' q
    have hne : b ≠ b' := fun e => hbF (e ▸ hb')
    have hs' : o.root ≠ .blk b' := hr.sep b' (by simp [hb'])
    rw [hkeep2 _ (rowP_overlaps (by simpa [fldPath] using hs')),
      hkeep1 _ (by simp [Path.overlaps, fldPath, pathApp, rowP, hne])]
  refine k m2 ⟨?_, ⟨rfl, F.head?, ?_, ?_⟩, fun b' hb' => ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_
  · exact rdP_wrP_self (by simp [hh15]) _
  · simp only [m2, rdP]
    rw [hkeep2 _ (by simp [Path.overlaps, fldPath, rowP, hsep])]
    exact rdP_wrP_self (by simp [hv0]) _
  · refine hr.seg.frame (fun b' hb' => ?_)
    simp only [rdP, fldPath_rowP]; exact hrowb' b' hb' _
  · rcases List.mem_cons.mp hb' with rfl | hb'
    · intro w hw
      have h1 := Clearable.wrNext (b := b') hz ⟨w0, hw0, he⟩ hcl (encR F.head?) w hw
      by_cases e : w.1 = [.fld (nextF c)]
      · rw [e] at h1 ⊢
        simp only [m2]
        rw [hkeep2 _ (by simp [Path.overlaps, fldPath, pathApp, rowP, hsep])]
        exact h1
      · simp only [m2]
        rw [hkeep2 _ (rowP_overlaps (by simpa [fldPath] using hsep))]
        exact h1
    · intro w hw; rw [hrowb' b' hb']; exact hr.clear b' hb' w hw
  · have hnd := hr.nodup
    rw [List.nodup_append] at hnd
    rw [List.cons_append, List.nodup_cons, List.nodup_append]
    have hbE : b ∉ L.erase b := List.Nodup.not_mem_erase hnd.2.1
    refine ⟨by simp only [List.mem_append, not_or]; exact ⟨hbF, hbE⟩, hnd.1, hnd.2.1.erase b,
      fun x hx y hy => hnd.2.2 x hx y (List.mem_of_mem_erase hy)⟩
  · intro b' hb'
    have h1 : m1.next ≤ m2.next := by simp [m2, m15, wrP_next]
    simp only [List.cons_append, List.mem_cons, List.mem_append] at hb'
    rcases hb' with rfl | hb' | hb'
    · exact Nat.lt_of_lt_of_le (hr.lt _ (by simp [hb])) h1
    · exact Nat.lt_of_lt_of_le (hr.lt _ (by simp [hb'])) h1
    · exact Nat.lt_of_lt_of_le (hr.lt _ (by simp [List.mem_of_mem_erase hb'])) h1
  · intro b' hb'
    simp only [List.cons_append, List.mem_cons, List.mem_append] at hb'
    rcases hb' with rfl | hb' | hb'
    · exact hsep
    · exact hr.sep _ (by simp [hb'])
    · exact hr.sep _ (by simp [List.mem_of_mem_erase hb'])
  · simp only [m2, m15, wrP_eq_wrAt]; exact wrAt_fresh (wrAt_fresh hr.fresh _ _) _ _
  · exact ((PWrites.refl _ m1).wrP (Or.inl rfl) _).wrP (Or.inr rfl) _
  · simp [m2, m15, wrP_next]

theorem delete_frame {m : Mem} {o : Path} {b : Nat} (u : Option Ident) (hown : OwnerAt c o)
    (hg : ∀ g, c.glob = some g → ∃ v, Env.get? m.glb g = some v) :
    buildFrame m (deleteDef c u) (argsV c o ++ [.ptr (rowP b)]) =
      .ok (frameOf c o [("row", c.eT)] [.ptr (rowP b)] []) := by
  have h := frame_fnP (ps := [("row", c.eT)]) (vs := [.ptr (rowP b)]) (ls := []) (op := "Delete") (r := none)
    (body := (match u with | some u => [call u [rv "row"]] | none => []) ++
      [ set (fx "row" (nextF c)) (c.rpf "free"), set (c.pf "free") (rv "row") ])
    hown hg (by cases u <;> simp [blk, Stmt.block, stmtMentions, exprMentions, lvalMentions, set, fx, call, rv,
      FieldCtx.rpf, FieldCtx.pf]) (by simp) rfl
  exact h

/-- **`Delete(row)`**, for a row type with no xrefs: the row goes back on the
free list and is no longer live. Only its link and the owner's head are
written. -/
theorem delete_spec {p : Program} (hlk : lookupFun p (c.fn "Delete") = .ok (deleteDef c none))
    (hz : ZOk c structs p) (hn : NextIn c structs) {m : Mem} {o : Path} {b : Nat} {F L : List Nat}
    (hown : OwnerAt c o) (hr : PoolRep c structs m o F L) (hb : b ∈ L) (hcl : Clearable c structs m b) (d : Nat) :
    ∃ m', callAt p d m (c.fn "Delete") (argsV c o ++ [.ptr (rowP b)]) = .ok (m', none) ∧
      PoolRep c structs m' o (b :: F) (L.erase b) ∧
      PWrites (fun r => r = fldPath (rowP b) (nextF c) ∨ r = fldPath o (freeF c)) m m' := by
  have hfr := delete_frame (b := b) none hown (hr.glob hown)
  generalize hloc : frameOf c o [("row", c.eT)] [.ptr (rowP b)] [] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have hrow : loc.get? "row" = some (.ptr (rowP b)) := by rw [← hloc]; frame_get hown
  exact callAt_none hlk hfr rfl (by
    simpa using ex_push (as := []) hz hn hpar hrow hr hb hcl (fun m2 h1 h2 _ => ex_nil ⟨rfl, h1, h2⟩))

/-- **`Delete(row)`**, for a row type with xrefs: from whatever its `Unxref`
call leaves (`m1`, where the pool still holds and the row is still live and
clearable — what `xref`'s theorem provides), the row goes back on the free
list. -/
theorem delete_after {p : Program} {u : Ident} (hlk : lookupFun p (c.fn "Delete") = .ok (deleteDef c (some u)))
    (hz : ZOk c structs p) (hn : NextIn c structs) {m m1 : Mem} {o : Path} {b : Nat} {F L : List Nat}
    (hown : OwnerAt c o) (hg : ∀ g, c.glob = some g → ∃ v, Env.get? m.glb g = some v) {d : Nat}
    (hu : callAt p d m u [.ptr (rowP b)] = .ok (m1, none))
    (hr : PoolRep c structs m1 o F L) (hb : b ∈ L) (hcl : Clearable c structs m1 b) :
    ∃ m', callAt p (d + 1) m (c.fn "Delete") (argsV c o ++ [.ptr (rowP b)]) = .ok (m', none) ∧
      PoolRep c structs m' o (b :: F) (L.erase b) ∧
      PWrites (fun r => r = fldPath (rowP b) (nextF c) ∨ r = fldPath o (freeF c)) m1 m' := by
  have hfr := delete_frame (b := b) (some u) hown hg
  generalize hloc : frameOf c o [("row", c.eT)] [.ptr (rowP b)] [] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have hrow : loc.get? "row" = some (.ptr (rowP b)) := by rw [← hloc]; frame_get hown
  exact callAt_none hlk hfr rfl (by
    refine ex_call (d := d) (args1 (ev_var hrow)) hu ?_
    simpa using ex_push (as := []) hz hn hpar hrow hr hb hcl (fun m2 h1 h2 _ => ex_nil ⟨rfl, h1, h2⟩))

/-! ## `Reserve` -/

/-- A block added at the counter joins the live rows. -/
theorem PoolRep.add {m : Mem} {o : Path} {F L : List Nat} (hr : PoolRep c structs m o F L) (z : Value) (e : Ident) :
    PoolRep c structs (addRow m z e) o F (m.next :: L) := by
  have hkeep : ∀ r, (readMem m r).isSome → readMem (addRow m z e) r = readMem m r :=
    fun r hr' => readMem_addRow (root_ne_next hr.fresh hr')
  have hnot : m.next ∉ F ++ L := fun h => by have := hr.lt _ h; omega
  refine ⟨?_, hr.seg.frame (fun b hb => ?_), fun b hb w hw => ?_, ?_, ?_, ?_, addRow_fresh hr.fresh z e⟩
  · have := hr.head; simp only [rdP] at this ⊢; rw [hkeep _ (by simp [this]), this]
  · have := hr.seg.readable b hb; simp only [rdP] at this ⊢; exact hkeep _ this
  · rw [hkeep _ (hr.clear b hb w hw)]; exact hr.clear b hb w hw
  · exact List.perm_middle.nodup_iff.mpr (List.nodup_cons.mpr ⟨hnot, hr.nodup⟩)
  · intro b hb
    rcases List.mem_cons.mp (List.perm_middle.subset hb) with rfl | hb
    · simp [addRow]
    · have := hr.lt b hb; simp [addRow]; omega
  · intro b hb
    rcases List.mem_cons.mp (List.perm_middle.subset hb) with rfl | hb
    · exact hr.owner_ne_next
    · exact hr.sep b hb

/-- The block added at the counter holds the element's zero, so it is
clearable. -/
theorem clearable_addRow {p : Program} (hz : ZOk c structs p) (m : Mem) {z : Value}
    (hz0 : zeroOfTy (zeroTable p.structs) (.strct c.elem) = some z) :
    Clearable c structs (addRow m z c.elem) m.next := by
  obtain ⟨z', hz', hzw⟩ := hz.zero
  rw [hz0] at hz'; cases hz'
  intro w hw
  simp only [pathApp, rowP, List.nil_append]
  rw [readMem_addRow_new, hzw w hw]; rfl

/-- The rows `Reserve` adds after `k` grants, the last first. -/
def newRows (m : Mem) (k : Nat) : List Nat := (List.range k).reverse.map (m.next + ·)

theorem newRows_succ (m : Mem) (k : Nat) : newRows m (k + 1) = (m.next + k) :: newRows m k := by
  simp [newRows, List.range_succ]

theorem reserve_body : (reserveDef c).body = Stmt.block
    [ loopW "_i" (.var "n") (lnot (rv "_stop"))
      [ .alloc "_r" (.strct c.elem) none
      , ifte (isNull "_r" c.elem) [set (lv "_stop") (bl true)]
          [ set (fx "_r" (nextF c)) (c.rpf "free"), set (c.pf "free") (rv "_r")
          , set (lv "_k") (add (rv "_k") (u32l 1)) ] ]
    , ret (rv "_k") ] := rfl

/-- `Reserve`'s frame. -/
theorem reserve_frame {m : Mem} {o : Path} (hown : OwnerAt c o)
    (hg : ∀ g, c.glob = some g → ∃ v, Env.get? m.glb g = some v) (n : UInt32) :
    buildFrame m (reserveDef c) (argsV c o ++ [.u32 n]) =
      .ok (frameOfV c o [("n", .scalar .u32)] [.u32 n] [ptrL "_r" c.elem, u32L "_i", u32L "_k", boolL "_stop"]) :=
  frame_fnPV hown hg (by simp [blk, Stmt.block, stmtMentions, exprMentions, lvalMentions, loopW, ifte, set, fx,
      FieldCtx.rpf, FieldCtx.pf, lv, rv, isNull, nul, eq, lnot, bl, add, u32l])
    (by simp [ConstInit, ptrL, u32L, boolL, nul, LocalDef.zeroed]) rfl

theorem PoolRep.refuse {m : Mem} {o : Path} {F L : List Nat} (hr : PoolRep c structs m o F L) (e : Ident) :
    PoolRep c structs (refuseRow m e) o F L := by
  refine ⟨?_, hr.seg.frame (fun b _ => ?_), fun b hb w hw => ?_, hr.nodup, hr.lt, hr.sep, hr.fresh⟩
  · have := hr.head; simp only [rdP] at this ⊢; rw [readMem_refuseRow, this]
  · simp only [rdP]; rw [readMem_refuseRow]
  · rw [readMem_refuseRow]; exact hr.clear b hb w hw

/-- What `Reserve` may write: the owner's head, and blocks it adds. -/
def ReserveW (c : FieldCtx) (o : Path) (m : Mem) : Path → Prop := fun r =>
  r = fldPath o (freeF c) ∨ ∃ b, m.next ≤ b ∧ r.root = .blk b

/-- **`Reserve(n)`.** It puts `k ≤ n` new rows on the free list, the last
added first, and returns `k`; fewer than `n` only because the allocator
refused (the last thing it was asked). The rows were fresh blocks; only the
owner's head and those blocks are written. -/
theorem reserve_spec {p : Program} (hlk : lookupFun p (c.fn "Reserve") = .ok (reserveDef c))
    (hz : ZOk c structs p) (hn : NextIn c structs) {m : Mem} {o : Path} {F L : List Nat}
    (hown : OwnerAt c o) (hr : PoolRep c structs m o F L) (n : UInt32) (d : Nat) :
    ∃ m' k, callAt p d m (c.fn "Reserve") (argsV c o ++ [.u32 n]) = .ok (m', some (.u32 (UInt32.ofNat k))) ∧
      k ≤ n.toNat ∧ PoolRep c structs m' o (newRows m k ++ F) L ∧
      (k < n.toNat → ∃ r rest, m'.ah = .refuse r :: rest) ∧ PWrites (ReserveW c o m) m m' := by
  obtain ⟨z, hz0, -⟩ := hz.zero
  have hfr := reserve_frame (m := m) hown (hr.glob hown) n
  generalize hloc : frameOfV c o [("n", .scalar .u32)] [.u32 n] [ptrL "_r" c.elem, u32L "_i", u32L "_k", boolL "_stop"] = loc0 at hfr
  have hpar0 : loc0.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have hn0 : loc0.get? "n" = some (.u32 n) := by rw [← hloc]; frame_get hown
  have hr0 : loc0.get? "_r" = some .null := by rw [← hloc]; frame_get hown
  have hi0 : loc0.get? "_i" = some (.u32 0) := by rw [← hloc]; frame_get hown
  have hk0 : loc0.get? "_k" = some (.u32 0) := by rw [← hloc]; frame_get hown
  have hs0 : loc0.get? "_stop" = some (.bool false) := by rw [← hloc]; frame_get hown
  -- the locals the loop keeps
  let Locs (loc : Env) (k : Nat) (st : Bool) : Prop :=
    loc.get? "parent" = some (.ptr o) ∧ loc.get? "_k" = some (.u32 (UInt32.ofNat k)) ∧
      loc.get? "_stop" = some (.bool st) ∧ (loc.get? "_r").isSome ∧ (loc.get? "_i").isSome
  let St (mi : Mem) (k : Nat) (st : Bool) : Prop :=
    PoolRep c structs mi o (newRows m k ++ F) L ∧ mi.next = m.next + k ∧ PWrites (ReserveW c o m) m mi ∧
      (st = true → ∃ r rest, mi.ah = .refuse r :: rest)
  let I (i : Nat) (σ : CSubset.Store) : Prop :=
    ∃ k st mi loc, σ = mi.toStore loc ∧ Locs loc k st ∧ St mi k st ∧ (if st then k + 1 = i else k = i)
  let E (σ : CSubset.Store) : Prop :=
    ∃ k mi loc, σ = mi.toStore loc ∧ loc.get? "_k" = some (.u32 (UInt32.ofNat k)) ∧ k ≤ n.toNat ∧
      PoolRep c structs mi o (newRows m k ++ F) L ∧ PWrites (ReserveW c o m) m mi ∧
      (k < n.toNat → ∃ r rest, mi.ah = .refuse r :: rest)
  have hLi : ∀ loc k st (w : Value), Locs loc k st → Locs (loc.set "_i" w) k st := by
    intro loc k st w ⟨h1, h2, h3, h4, h5⟩
    exact ⟨by rw [Env.get?_set_ne _ (by decide), h1], by rw [Env.get?_set_ne _ (by decide), h2],
      by rw [Env.get?_set_ne _ (by decide), h3], by rw [Env.get?_set_ne _ (by decide)]; exact h4,
      by rw [Env.isSome_get?_set]; exact h5⟩
  have hfinal : ∀ σ', E σ' → Ex p (cl p d) [ret (rv "_k")] σ'
      (fun σ out => ∃ v, outV out = some v ∧
        (fun m' w => ∃ k, w = .u32 (UInt32.ofNat k) ∧ k ≤ n.toNat ∧ PoolRep c structs m' o (newRows m k ++ F) L ∧
          (k < n.toNat → ∃ r rest, m'.ah = .refuse r :: rest) ∧ PWrites (ReserveW c o m) m m') σ.toMem v) := by
    rintro σ' ⟨k, mi, loc, rfl, hk, hkn, hp, hw, hrf⟩
    exact ex_ret (x_ret_some (ev_var hk)) ⟨_, rfl, k, rfl, hkn, hp, hrf, hw⟩
  obtain ⟨m', w, hcall, k, rfl, hkn, hp', hrf, hw'⟩ := callAt_some (d := d)
      (P := fun m' w => ∃ k, w = .u32 (UInt32.ofNat k) ∧ k ≤ n.toNat ∧ PoolRep c structs m' o (newRows m k ++ F) L ∧
          (k < n.toNat → ∃ r rest, m'.ah = .refuse r :: rest) ∧ PWrites (ReserveW c o m) m m')
      hlk hfr reserve_body (by
    refine ex_forW_inv (n := n.toNat) (by simp [evalIndex, Store.getLocal, Mem.toStore, hn0]) I E ?_ ?_ ?_ hfinal
    · -- one iteration
      rintro i σ hi ⟨k, st, mi, loc, rfl, hL, ⟨hP, hnx, hW, hR⟩, hki⟩
      rw [toStore_setLocal]
      have hL1 := hLi loc k st (.u32 (UInt32.ofNat i)) hL
      obtain ⟨hpar1, hk1, hs1, hr1, hi1⟩ := hL1
      have hg : evalExpr (mi.toStore (loc.set "_i" (.u32 (UInt32.ofNat i)))) (lnot (rv "_stop")) = .ok (.bool (!st)) :=
        ev_lnot (ev_var hs1)
      cases st with
      | true =>
        simp only [if_true] at hki
        refine Or.inl ⟨hg, k, mi, _, rfl, hk1, by omega, hP, hW, fun _ => hR rfl⟩
      | false =>
        simp only [Bool.false_eq_true, if_false] at hki
        subst hki
        refine Or.inr ⟨hg, ?_⟩
        obtain ⟨rv0, hrv0⟩ := Option.isSome_iff_exists.mp hr1
        have hreq : allocReq p (mi.toStore (loc.set "_i" (.u32 (UInt32.ofNat k)))) (.strct c.elem) none =
            .ok (⟨.strct c.elem, none⟩, z) := by simp [allocReq, hz0]
        let loc1 := loc.set "_i" (.u32 (UInt32.ofNat k))
        cases hgr : mi.al.grant mi.ah ⟨.strct c.elem, none⟩
        · -- refused: `_stop = true`
          refine ex_cons (x_alloc_none hrv0 hreq hgr) ?_
          have hrn : (loc1.set "_r" .null).get? "_r" = some .null := by rw [Env.get?_set_self, hrv0]; rfl
          refine ex_if (ev_eq_null hrn _ |>.trans rfl) ?_
          simp only [if_true, List.nil_append]
          refine s_var (by rw [Env.isSome_get?_set]; simp [Env.get?_set_ne _ (show "_stop" ≠ "_r" by decide), hs1])
            (ev_lit_bool true) ?_
          refine ex_nil ⟨rfl, k, true, refuseRow mi c.elem, _, rfl, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨hP.refuse _, hnx, ?_, fun _ => ⟨_, _, rfl⟩⟩, by simp⟩
          · rw [Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide)]; exact hpar1
          · rw [Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide)]; exact hk1
          · rw [Env.get?_set_self, Env.get?_set_ne _ (by decide), hs1]; rfl
          · rw [Env.get?_set_ne _ (by decide), hrn]; rfl
          · rw [Env.isSome_get?_set, Env.isSome_get?_set]; exact hi1
          · exact ⟨hW.1, fun r hr' hrs => by rw [readMem_refuseRow]; exact hW.2 r hr' hrs⟩
        · -- granted: the new row goes on the free list
          refine ex_cons (x_alloc_some hrv0 hreq hgr) ?_
          have hrn : (loc1.set "_r" (.ptr ⟨.blk mi.next, []⟩)).get? "_r" = some (.ptr (rowP mi.next)) := by
            rw [Env.get?_set_self, hrv0]; rfl
          refine ex_if (ev_eq_null hrn _ |>.trans rfl) ?_
          simp only [Bool.false_eq_true, if_false, List.cons_append, List.nil_append]
          have hpar2 : (loc1.set "_r" (.ptr ⟨.blk mi.next, []⟩)).get? "parent" = some (.ptr o) := by
            rw [Env.get?_set_ne _ (by decide)]; exact hpar1
          have hP1 := hP.add z c.elem
          refine ex_push (as := [set (lv "_k") (add (rv "_k") (u32l 1))]) hz hn hpar2 hrn hP1 (by simp)
            (clearable_addRow hz mi hz0) (fun m3 hP3 hW3 hN3 => ?_)
          have hk2 : (loc1.set "_r" (.ptr ⟨.blk mi.next, []⟩)).get? "_k" = some (.u32 (UInt32.ofNat k)) := by
            rw [Env.get?_set_ne _ (by decide)]; exact hk1
          refine s_var (by rw [hk2]; rfl) (ev_bin_ok (by decide) (by decide) (ev_var hk2) (ev_lit_u32 1) rfl) ?_
          have hnext3 : m3.next = m.next + (k + 1) := by rw [hN3]; simp [addRow, hnx]; omega
          refine ex_nil ⟨rfl, k + 1, false, m3, _, rfl, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, hnext3, ?_, fun h => by cases h⟩, rfl⟩
          · rw [Env.get?_set_ne _ (by decide)]; exact hpar2
          · rw [Env.get?_set_self, hk2]; simp [UInt32.ofNat_add]
          · rw [Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide)]; exact hs1
          · rw [Env.get?_set_ne _ (by decide), hrn]; rfl
          · rw [Env.isSome_get?_set, Env.isSome_get?_set]; exact hi1
          · rw [newRows_succ, ← hnx]
            simpa [List.erase_cons_head] using hP3
          · refine hW.trans (PWrites.trans ⟨by simp [addRow], fun r _ hrs => readMem_addRow (root_ne_next hP.fresh hrs)⟩
              (hW3.mono fun r hr' => ?_))
            rcases hr' with rfl | rfl
            · exact Or.inr ⟨mi.next, by omega, rfl⟩
            · exact Or.inl rfl
    · -- out of iterations
      rintro σ ⟨k, st, mi, loc, rfl, hL, ⟨hP, hnx, hW, hR⟩, hki⟩
      rw [toStore_setLocal]
      refine ⟨k, mi, _, rfl, by rw [Env.get?_set_ne _ (by decide)]; exact hL.2.1, ?_, hP, hW, ?_⟩
      · cases st <;> simp at hki <;> omega
      · intro hlt; cases st with
        | true => exact hR rfl
        | false => simp at hki; omega
    · exact ⟨0, false, m, loc0, rfl, ⟨hpar0, by simpa using hk0, hs0, by simp [hr0], by simp [hi0]⟩,
        ⟨by simpa [newRows] using hr, by simp, PWrites.refl _ m, fun h => by cases h⟩, rfl⟩)
  exact ⟨m', k, hcall, hkn, hp', hrf, hw'⟩

end Amcc.Gen.Tpool
