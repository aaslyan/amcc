import Amcc.View.Ary
import Amcc.View.ReadOnly

/-!
# Algebraic laws and turnkey `callAt` rules on the database view

Every schema's model operations reduce to four primitives on `Amcc.View.State`:
* `s.setVal y g v`: writing field `g` of object `y`;
* `s.setIx k o l`: updating index `k`'s row list at owner `o` (via `insN` or `erase`);
* `V.alloc s t b`: taking row `b` from pool `t` (with zeroed fields);
* `V.dealloc s t b`: returning row `b` to pool `t`.

This module proves, once for every schema:
1. **Value codecs (`decU8`, `decU32`, `decU64`, `decBool`, `decPtr`)** and pointer-encoding
   normalizations so every read theorem produces `Tpool.encR (opt : Option Nat)`;
2. **State lens and frame laws** (`setVal`, `setIx`, `alloc`, `dealloc`);
3. **The index law catalog per index kind**:
   * keyed lookup (`findByKey`) for `Ohash`, `Thash`, and `Rbtree`;
   * queue / doubly-linked list laws (`Llist`: `xs ++ [b]`, `erase`, `head?`, `nextAfter`);
   * ordered tree laws (`Rbtree`: `insertBy`, sorted order, `findByKey`, `head?`);
4. **Turnkey `callAt` theorems** on `V.Abs m s` that `<Stem>View.lean` stamps out by name
   for every generated C function.
-/

namespace Amcc.View

open CSubset Amcc.Logic Amcc.Gen Amcc.Exec Amcc.Containers
open Amcc.Gen.Tpool (rowP encR)

/-! ## 1. Value codecs and pointer-encoding normalizations -/

/-- Decode a `u8` C value (`0` on non-`u8`). -/
def decU8 : Value → UInt8
  | .u8 x => x
  | _ => 0

/-- Decode a `u32` C value (`0` on non-`u32`). -/
def decU32 : Value → UInt32
  | .u32 x => x
  | _ => 0

/-- Decode a `u64` C value (`UInt64.ofNat (natOfV v)` on non-`u64`, so `(decU64 v).toNat = natOfV v` unconditionally). -/
def decU64 : Value → UInt64
  | .u64 x => x
  | v => UInt64.ofNat (natOfV v)

/-- Decode a `bool` C value (`false` on non-`bool`). -/
def decBool : Value → Bool
  | .bool x => x
  | _ => false

/-- Decode a row pointer (`some b` on `.ptr (rowP b)`, `none` otherwise). -/
def decPtr : Value → Option Nat
  | .ptr ⟨.blk b, []⟩ => some b
  | _ => none

@[simp] theorem decU8_u8 (x : UInt8) : decU8 (.u8 x) = x := rfl
@[simp] theorem decU32_u32 (x : UInt32) : decU32 (.u32 x) = x := rfl
@[simp] theorem decU64_u64 (x : UInt64) : decU64 (.u64 x) = x := rfl
@[simp] theorem decBool_bool (x : Bool) : decBool (.bool x) = x := rfl
@[simp] theorem decPtr_null : decPtr .null = none := rfl
@[simp] theorem decPtr_rowP (b : Nat) : decPtr (.ptr (rowP b)) = some b := rfl

@[simp] theorem decPtr_encR (x : Option Nat) : decPtr (encR x) = x := by
  cases x <;> rfl

@[simp] theorem toNat_decU64 (v : Value) : (decU64 v).toNat = natOfV v := by
  cases v with
  | u8 x =>
    have h := x.toNat_lt
    simp only [decU64, natOfV, UInt64.toNat_ofNat']
    omega
  | u32 x =>
    have h := x.toNat_lt
    simp only [decU64, natOfV, UInt64.toNat_ofNat']
    omega
  | u64 x => rfl
  | bool b => cases b <;> rfl
  | null | ptr _ | arr _ | strct _ | span _ _ _ => rfl

theorem u64_beq_toNat (a b : UInt64) : (a == b) = (a.toNat == b.toNat) := by
  by_cases h : a = b
  · subst h; simp
  · have h' : a.toNat ≠ b.toNat := mt UInt64.toNat_inj.mp h
    simp [beq_false_of_ne h, beq_false_of_ne h']

theorem natOfV_beq_u64 (v : Value) (k : UInt64) :
    (natOfV v == k.toNat) = (decU64 v == k) := by
  rw [← toNat_decU64, ← u64_beq_toNat]

theorem natOfV_eq_u64_iff (v : Value) (k : UInt64) :
    natOfV v = k.toNat ↔ decU64 v = k := by
  rw [← toNat_decU64, UInt64.toNat_inj]

theorem natOfV_le_u64_iff (v w : Value) :
    natOfV v ≤ natOfV w ↔ decU64 v ≤ decU64 w := by
  rw [← toNat_decU64 v, ← toNat_decU64 w, UInt64.le_iff_toNat_le]

theorem decKey_u64_beq {v : Value} (h : (RbtreeC.decKey .u64 (some v)).isSome = true) (k : UInt64) :
    (RbtreeC.decKey .u64 (some v) == some k.toNat) = (decU64 v == k) := by
  cases v <;> simp [RbtreeC.decKey, decU64] at h ⊢
  rename_i a
  exact (u64_beq_toNat a k).symm

theorem decKey_u64_ne_of_decU64_ne {vr vb : Value}
    (hr : (RbtreeC.decKey .u64 (some vr)).isSome = true)
    (hne : decU64 vr ≠ decU64 vb) :
    RbtreeC.decKey .u64 (some vr) ≠ RbtreeC.decKey .u64 (some vb) := by
  cases vr <;> cases vb <;> simp [RbtreeC.decKey, decU64] at hr hne ⊢
  exact mt UInt64.toNat_inj.mp hne

@[simp] theorem encP_map_rowP (x : Option Nat) : Llist.encP (x.map rowP) = encR x := by
  cases x <;> rfl

@[simp] theorem encPtr_map_rowP (x : Option Nat) : RbtreeC.encPtr (x.map rowP) = encR x := by
  cases x <;> rfl

@[simp] theorem head?_map_rowP (xs : List Nat) : (xs.map rowP).head? = xs.head?.map rowP := by
  cases xs <;> rfl

@[simp] theorem getLast?_map_rowP (xs : List Nat) : (xs.map rowP).getLast? = xs.getLast?.map rowP :=
  List.getLast?_map

theorem nextAfter_map_rowP : ∀ (xs : List Nat) (b : Nat),
    nextAfter (xs.map rowP) (rowP b) = (nextAfter xs b).map rowP
  | [], _ => rfl
  | a :: xs, b => by
    by_cases h : a = b
    · subst h
      simp [nextAfter]
    · have hP : rowP a ≠ rowP b := fun e => h (rowP_inj e)
      simp [nextAfter, h, hP, nextAfter_map_rowP xs b]

theorem prevB_map_rowP : ∀ (prev : Option Nat) (xs : List Nat) (b : Nat),
    prevB (prev.map rowP) (xs.map rowP) (rowP b) = (prevB prev xs b).map rowP
  | _, [], _ => rfl
  | prev, a :: xs, b => by
    by_cases h : a = b
    · subst h
      simp [prevB]
    · have hP : rowP a ≠ rowP b := fun e => h (rowP_inj e)
      simpa [prevB, h, hP] using prevB_map_rowP (some a) xs b

theorem find?_map_rowP (P : Path → Bool) : ∀ (xs : List Nat),
    (xs.map rowP).find? P = (xs.find? (fun b => P (rowP b))).map rowP
  | [] => rfl
  | a :: xs => by
    simp only [List.map_cons, List.find?_cons]
    cases P (rowP a)
    · exact find?_map_rowP P xs
    · rfl

theorem filter_map_rowP (P : Path → Bool) : ∀ (xs : List Nat),
    (xs.map rowP).filter P = (xs.filter (fun b => P (rowP b))).map rowP
  | [] => rfl
  | a :: xs => by
    simp only [List.map_cons, List.filter_cons]
    cases P (rowP a)
    · exact filter_map_rowP P xs
    · exact congrArg (rowP a :: ·) (filter_map_rowP P xs)

/-! ## 2. State lens and frame laws (`setVal`, `setIx`, `alloc`, `dealloc`) -/

section state_frames

variable {np ni : Nat} (s : State np ni)

@[simp] theorem State.setVal_free (y : Obj) (g : Ident) (v : Value) :
    (s.setVal y g v).free = s.free := rfl

@[simp] theorem State.setVal_cap (y : Obj) (g : Ident) (v : Value) :
    (s.setVal y g v).cap = s.cap := rfl

theorem State.setVal_other {y y' : Obj} {g g' : Ident} (h : y' ≠ y ∨ g' ≠ g) (v : Value) :
    (s.setVal y g v).val y' g' = s.val y' g' := by
  simp only [State.setVal]
  rw [if_neg]
  rintro ⟨rfl, rfl⟩
  rcases h with h | h <;> exact h rfl

@[simp] theorem State.setVal_other_obj {y y' : Obj} (h : y' ≠ y) (g g' : Ident) (v : Value) :
    (s.setVal y g v).val y' g' = s.val y' g' :=
  s.setVal_other (Or.inl h) v

@[simp] theorem State.setVal_other_fld (y y' : Obj) {g g' : Ident} (h : g' ≠ g) (v : Value) :
    (s.setVal y g v).val y' g' = s.val y' g' :=
  s.setVal_other (Or.inr h) v

@[simp] theorem State.setVal_row_ne {b b' : Nat} (h : b' ≠ b) (g g' : Ident) (v : Value) :
    (s.setVal (.row b) g v).val (.row b') g' = s.val (.row b') g' :=
  s.setVal_other_obj (fun e => h (by cases e; rfl)) g g' v

@[simp] theorem State.setVal_idem (y : Obj) (g : Ident) (v w : Value) :
    (s.setVal y g v).setVal y g w = s.setVal y g w := by
  cases s
  simp only [State.setVal, mk.injEq, true_and, and_true]
  funext y' g'
  by_cases h : y' = y ∧ g' = g <;> simp [h]

@[simp] theorem State.setIx_free (k : Fin ni) (o : Obj) (l : List Nat) :
    (s.setIx k o l).free = s.free := rfl

@[simp] theorem State.setIx_cap (k : Fin ni) (o : Obj) (l : List Nat) :
    (s.setIx k o l).cap = s.cap := by
  funext k' o'
  simp only [State.setIx, State.setIxC]
  split
  · next h => obtain ⟨rfl, rfl⟩ := h; rfl
  · rfl

@[simp] theorem State.setIx_other_ix {k k' : Fin ni} (h : k' ≠ k) (o o' : Obj) (l : List Nat) :
    (s.setIx k o l).ix k' o' = s.ix k' o' :=
  s.setIx_other l (fun ⟨e, _⟩ => h e)

@[simp] theorem State.setIx_other_own (k : Fin ni) {o o' : Obj} (h : o' ≠ o) (l : List Nat) :
    (s.setIx k o l).ix k o' = s.ix k o' :=
  s.setIx_other l (fun ⟨_, e⟩ => h e)

@[simp] theorem State.setIx_row_ne (k : Fin ni) {ob ob' : Nat} (h : ob' ≠ ob) (l : List Nat) :
    (s.setIx k (.row ob) l).ix k (.row ob') = s.ix k (.row ob') :=
  s.setIx_other_own k (fun e => h (by cases e; rfl)) l

theorem State.setVal_same (y : Obj) (g g' : Ident) (v : Value) :
    (s.setVal y g v).val y g' = cond (g' == g) v (s.val y g') := by
  by_cases hg : g' = g
  · subst hg; simp [State.setVal]
  · have hb : (g' == g) = false := beq_false_of_ne hg
    simp [State.setVal, hg, hb]

theorem State.setVal_any (y y' : Obj) (g g' : Ident) (v : Value) :
    (s.setVal y g v).val y' g' =
      cond (g' == g) (if y' = y then v else s.val y' g') (s.val y' g') := by
  by_cases hg : g' = g
  · subst hg
    by_cases hy : y' = y <;> simp [State.setVal, hy]
  · have hb : (g' == g) = false := beq_false_of_ne hg
    simp [State.setVal, hg, hb]

theorem State.setIx_any (k k' : Fin ni) (o o' : Obj) (l : List Nat) :
    (s.setIx k o l).ix k' o' =
      cond (k' == k) (if o' = o then l else s.ix k' o') (s.ix k' o') := by
  by_cases hk : k' = k
  · subst hk
    by_cases ho : o' = o <;> simp [State.setIx, State.setIxC, ho]
  · have hb : (k' == k) = false := beq_false_of_ne hk
    simp [State.setIx, State.setIxC, hk, hb]

end state_frames

namespace VSch

variable {p : Program} (V : VSch p) {s : State V.np V.ni}

@[simp] theorem allocAt_live_self (t : Fin V.np) (po : Obj) (b : Nat) :
    (V.allocAt s t po b).live t po = b :: s.live t po := by
  simp [VSch.allocAt]

@[simp] theorem allocAt_live_other {t t' : Fin V.np} {po po' : Obj} (h : ¬ (t' = t ∧ po' = po)) (b : Nat) :
    (V.allocAt s t po b).live t' po' = s.live t' po' := by
  simp [VSch.allocAt, h]

@[simp] theorem allocAt_free_self (t : Fin V.np) (po : Obj) (b : Nat) :
    (V.allocAt s t po b).free t po = (s.free t po).tail := by
  simp [VSch.allocAt]

@[simp] theorem allocAt_free_other {t t' : Fin V.np} {po po' : Obj} (h : ¬ (t' = t ∧ po' = po)) (b : Nat) :
    (V.allocAt s t po b).free t' po' = s.free t' po' := by
  simp [VSch.allocAt, h]

@[simp] theorem alloc_live_self (t : Fin V.np) (b : Nat) :
    (V.alloc s t b).live t (.glob V.g) = b :: s.live t (.glob V.g) := by
  simp [VSch.alloc, VSch.allocAt]

@[simp] theorem alloc_live_other {t t' : Fin V.np} (h : t' ≠ t) (b : Nat) (o : Obj) :
    (V.alloc s t b).live t' o = s.live t' o := by
  simp [VSch.alloc, VSch.allocAt, h]

@[simp] theorem alloc_free_self (t : Fin V.np) (b : Nat) :
    (V.alloc s t b).free t (.glob V.g) = (s.free t (.glob V.g)).tail := by
  simp [VSch.alloc, VSch.allocAt]

@[simp] theorem alloc_free_other {t t' : Fin V.np} (h : t' ≠ t) (b : Nat) (o : Obj) :
    (V.alloc s t b).free t' o = s.free t' o := by
  simp [VSch.alloc, VSch.allocAt, h]

@[simp] theorem alloc_ix (t : Fin V.np) (b : Nat) :
    (V.alloc s t b).ix = s.ix := rfl

@[simp] theorem allocAt_ix (t : Fin V.np) (po : Obj) (b : Nat) :
    (V.allocAt s t po b).ix = s.ix := rfl

@[simp] theorem allocAt_val_row_self (t : Fin V.np) (po : Obj) (b : Nat) (f : Ident) :
    (V.allocAt s t po b).val (.row b) f = V.zeroAt t [.fld f] := by
  simp [VSch.allocAt]

@[simp] theorem allocAt_val_row_other (t : Fin V.np) (po : Obj) {b b' : Nat} (h : b' ≠ b) (f : Ident) :
    (V.allocAt s t po b).val (.row b') f = s.val (.row b') f := by
  simp [VSch.allocAt, h]

@[simp] theorem alloc_val_row_self (t : Fin V.np) (b : Nat) (f : Ident) :
    (V.alloc s t b).val (.row b) f = V.zeroAt t [.fld f] := by
  simp [VSch.alloc, VSch.allocAt]

@[simp] theorem alloc_val_row_other (t : Fin V.np) {b b' : Nat} (h : b' ≠ b) (f : Ident) :
    (V.alloc s t b).val (.row b') f = s.val (.row b') f := by
  simp [VSch.alloc, VSch.allocAt, h]

@[simp] theorem alloc_val_glob (t : Fin V.np) (b : Nat) (g f : Ident) :
    (V.alloc s t b).val (.glob g) f = s.val (.glob g) f := rfl

@[simp] theorem deallocAt_live_self (t : Fin V.np) (po : Obj) (b : Nat) :
    (V.deallocAt s t po b).live t po = (s.live t po).erase b := by
  simp [VSch.deallocAt]

@[simp] theorem deallocAt_live_other {t t' : Fin V.np} {po po' : Obj} (h : ¬ (t' = t ∧ po' = po)) (b : Nat) :
    (V.deallocAt s t po b).live t' po' = s.live t' po' := by
  simp [VSch.deallocAt, h]

@[simp] theorem deallocAt_free_self (t : Fin V.np) (po : Obj) (b : Nat) :
    (V.deallocAt s t po b).free t po = b :: s.free t po := by
  simp [VSch.deallocAt]

@[simp] theorem deallocAt_free_other {t t' : Fin V.np} {po po' : Obj} (h : ¬ (t' = t ∧ po' = po)) (b : Nat) :
    (V.deallocAt s t po b).free t' po' = s.free t' po' := by
  simp [VSch.deallocAt, h]

@[simp] theorem dealloc_live_self (t : Fin V.np) (b : Nat) :
    (V.dealloc s t b).live t (.glob V.g) = (s.live t (.glob V.g)).erase b := by
  simp [VSch.dealloc, VSch.deallocAt]

@[simp] theorem dealloc_live_other {t t' : Fin V.np} (h : t' ≠ t) (b : Nat) (o : Obj) :
    (V.dealloc s t b).live t' o = s.live t' o := by
  simp [VSch.dealloc, VSch.deallocAt, h]

@[simp] theorem dealloc_free_self (t : Fin V.np) (b : Nat) :
    (V.dealloc s t b).free t (.glob V.g) = b :: s.free t (.glob V.g) := by
  simp [VSch.dealloc, VSch.deallocAt]

@[simp] theorem dealloc_free_other {t t' : Fin V.np} (h : t' ≠ t) (b : Nat) (o : Obj) :
    (V.dealloc s t b).free t' o = s.free t' o := by
  simp [VSch.dealloc, VSch.deallocAt, h]

@[simp] theorem deallocAt_ix (t : Fin V.np) (po : Obj) (b : Nat) :
    (V.deallocAt s t po b).ix = s.ix := rfl

@[simp] theorem deallocAt_val (t : Fin V.np) (po : Obj) (b : Nat) :
    (V.deallocAt s t po b).val = s.val := rfl

@[simp] theorem dealloc_ix (t : Fin V.np) (b : Nat) :
    (V.dealloc s t b).ix = s.ix := rfl

@[simp] theorem dealloc_val (t : Fin V.np) (b : Nat) :
    (V.dealloc s t b).val = s.val := rfl

end VSch

/-! ## 3. Universal index law catalog -/

/-- **Keyed lookup on a row list**: the first row in `xs` whose key is `kk`. -/
def findByKey (key : Nat → Nat) (xs : List Nat) (kk : Nat) : Option Nat :=
  xs.find? (fun b => key b == kk)

@[simp] theorem findByKey_nil (key : Nat → Nat) (kk : Nat) :
    findByKey key [] kk = none := rfl

theorem findByKey_cons_same {key : Nat → Nat} {b : Nat} {xs : List Nat} {kk : Nat}
    (h : key b = kk) : findByKey key (b :: xs) kk = some b := by
  simp [findByKey, h]

theorem findByKey_cons_other {key : Nat → Nat} {b : Nat} {xs : List Nat} {kk : Nat}
    (h : key b ≠ kk) : findByKey key (b :: xs) kk = findByKey key xs kk := by
  have hb : (key b == kk) = false := beq_false_of_ne h
  simp [findByKey, hb]

theorem find?_erase_of_false {α : Type} [BEq α] [LawfulBEq α] {P : α → Bool} {b : α}
    (hb : P b = false) : ∀ (xs : List α), (xs.erase b).find? P = xs.find? P
  | [] => rfl
  | a :: xs => by
    by_cases h : a == b
    · have hab : a = b := eq_of_beq h
      subst hab
      simp [hb]
    · simp only [List.erase_cons, h, Bool.false_eq_true, ↓reduceIte, List.find?_cons]
      cases P a
      · exact find?_erase_of_false hb xs
      · rfl

theorem findByKey_erase_other {key : Nat → Nat} {b : Nat} {xs : List Nat} {kk : Nat}
    (h : key b ≠ kk) : findByKey key (xs.erase b) kk = findByKey key xs kk :=
  find?_erase_of_false (P := fun r => key r == kk) (beq_false_of_ne h) xs

theorem findByKey_mem {key : Nat → Nat} {xs : List Nat} {kk b : Nat}
    (h : findByKey key xs kk = some b) : b ∈ xs ∧ key b = kk := by
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  exact ⟨hm, of_decide_eq_true hp⟩

theorem findByKey_none_iff {key : Nat → Nat} {xs : List Nat} {kk : Nat} :
    findByKey key xs kk = none ↔ ∀ b ∈ xs, key b ≠ kk := by
  unfold findByKey
  rw [List.find?_eq_none]
  constructor
  · intro h b hb e
    exact h b hb (beq_iff_eq.mpr e)
  · intro h b hb e
    exact h b hb (beq_iff_eq.mp e)

theorem findByKey_erase_same {key : Nat → Nat} {xs : List Nat} {b kk : Nat}
    (huniq : ∀ r ∈ xs, key r = kk → r = b) (hn : b ∉ xs.erase b) :
    findByKey key (xs.erase b) kk = none := by
  rw [findByKey_none_iff]
  intro r hr hk
  have hrb := huniq r (List.mem_of_mem_erase hr) hk
  subst hrb
  exact hn hr

theorem findByKey_erase_same_nodup {key : Nat → Nat} {xs : List Nat} {b kk : Nat}
    (hnd : xs.Nodup) (huniq : ∀ r ∈ xs, key r = kk → r = b) :
    findByKey key (xs.erase b) kk = none :=
  findByKey_erase_same huniq (List.Nodup.not_mem_erase hnd)

theorem findByKey_congr {key₁ key₂ : Nat → Nat} {xs : List Nat} {kk : Nat}
    (h : ∀ b ∈ xs, key₁ b = key₂ b) : findByKey key₁ xs kk = findByKey key₂ xs kk :=
  find?_congr (fun b hb => by rw [h b hb])

/-! ### Queue / Doubly-linked list (`Llist`) laws -/

@[simp] theorem llist_head?_insert_nil (b : Nat) :
    (([ ] : List Nat) ++ [b]).head? = some b := rfl

@[simp] theorem llist_head?_insert_cons (a : Nat) (xs : List Nat) (b : Nat) :
    ((a :: xs) ++ [b]).head? = some a := rfl

theorem llist_head?_insert_of_ne_nil {xs : List Nat} (h : xs ≠ []) (b : Nat) :
    (xs ++ [b]).head? = xs.head? := by
  cases xs with
  | nil => contradiction
  | cons a rest => rfl

@[simp] theorem llist_head?_erase_head (b : Nat) (xs : List Nat) :
    ((b :: xs).erase b).head? = xs.head? := by
  simp

theorem llist_head?_erase_other {a b : Nat} (h : a ≠ b) (xs : List Nat) :
    ((a :: xs).erase b).head? = some a := by
  have hb : (a == b) = false := beq_false_of_ne h
  simp [hb]

@[simp] theorem nextAfter_cons_self (b : Nat) (xs : List Nat) :
    nextAfter (b :: xs) b = xs.head? := by
  simp [nextAfter]

theorem nextAfter_cons_other {a b : Nat} (h : a ≠ b) (xs : List Nat) :
    nextAfter (a :: xs) b = nextAfter xs b := by
  simp [nextAfter, h]

theorem nextAfter_append_singleton_last {xs : List Nat} {b : Nat} (hb : b ∉ xs) :
    nextAfter (xs ++ [b]) b = none := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    have hab : a ≠ b := fun e => hb (by simp [e])
    have hbr : b ∉ rest := fun h => hb (by simp [h])
    rw [List.cons_append, nextAfter_cons_other hab, ih hbr]

/-! ### Ordered tree (`Rbtree`) laws -/

section rbtree_laws
open Amcc.Gen.Rbtree.Side (insertBy ahead mem_insertBy insertBy_sorted length_insertBy insertBy_congr)

theorem sorted_erase {α : Type} {R : α → α → Prop} [BEq α] {xs : List α} (b : α)
    (h : xs.Pairwise R) : (xs.erase b).Pairwise R :=
  h.sublist List.erase_sublist

theorem findByKey_insertBy_other {key : Nat → Nat} {ws : Bool} {b kk : Nat} (h : key b ≠ kk) :
    ∀ (xs : List Nat), findByKey key (insertBy key ws b xs) kk = findByKey key xs kk
  | [] => by simp [insertBy, findByKey_cons_other h]
  | a :: xs => by
    simp only [insertBy]
    split
    · exact findByKey_cons_other h
    · unfold findByKey
      simp only [List.find?_cons]
      cases key a == kk
      · exact findByKey_insertBy_other h xs
      · rfl

theorem findByKey_insertBy_same {key : Nat → Nat} {ws : Bool} {b kk : Nat} (hb : key b = kk) :
    ∀ {xs : List Nat}, (∀ r ∈ xs, key r ≠ kk) →
      findByKey key (insertBy key ws b xs) kk = some b
  | [], _ => by simp [insertBy, findByKey_cons_same hb]
  | a :: xs, hno => by
    simp only [insertBy]
    split
    · exact findByKey_cons_same hb
    · rw [findByKey_cons_other (hno a (List.mem_cons_self ..))]
      exact findByKey_insertBy_same hb (fun r hr => hno r (List.mem_cons_of_mem a hr))

theorem head?_insertBy_lt {key : Nat → Nat} {b : Nat} :
    ∀ {xs : List Nat}, (∀ r ∈ xs, key b < key r) →
      (insertBy key true b xs).head? = some b
  | [], _ => rfl
  | a :: xs, hlt => by
    have ha : ahead true (key b) (key a) = true := by
      simp [ahead, hlt a (List.mem_cons_self ..)]
    simp [insertBy, ha]

theorem head?_insertBy_ge {key : Nat → Nat} {a b : Nat} (xs : List Nat) (h : key a ≤ key b) :
    (insertBy key true b (a :: xs)).head? = some a := by
  have ha : ahead true (key b) (key a) = false := by
    simp [ahead]; omega
  simp [insertBy, ha]

end rbtree_laws

/-! ## 4. Turnkey `callAt` rules on `V.Abs` -/

section turnkey_calls

variable {p : Program} {V : VSch p} {s : State V.np V.ni}

/-- Turn a deterministic `VRead` into a direct `callAt` equation. -/
theorem vread_callAt {d : Nat} {f : Ident} {vs : List Value} {w0 : Value}
    (hr : V.VRead d s f vs (· = w0)) {m : Mem} (hA : V.Abs m s) :
    callAt p d m f vs = .ok (m, some w0) := by
  obtain ⟨w, hc, rfl⟩ := hr m hA
  exact hc

/-- `Llist` `<Owner>_<fld>_First` as a direct `callAt` equation returning `encR (s.ix k o).head?`. -/
theorem nodup_of_map_rowP : ∀ {xs : List Nat}, (xs.map rowP).Nodup → xs.Nodup
  | [], _ => .nil
  | a :: xs, h => by
    obtain ⟨ha, hxs⟩ := List.nodup_cons.mp h
    exact List.nodup_cons.mpr ⟨fun hm => ha (List.mem_map_of_mem hm), nodup_of_map_rowP hxs⟩

/-- Every index list in `s` is duplicate-free when `V.Abs m s` holds (for any index kind). -/
theorem abs_ix_nodup {m : Mem} (hA : V.Abs m s) {k : Fin V.ni} {o : Obj} : (s.ix k o).Nodup := by
  obtain ⟨_, hAF⟩ := hA
  by_cases ho : V.Owner s k o
  · exact nodup_of_map_rowP ((V.ix k).rep_nodup (V.key s k) m o.path _ (hAF.rep k o ho))
  · rw [hAF.empty k o ho]; exact List.nodup_nil

/-- After removing `b ∈ s.ix k o` from any index `k`, `b` is in no owner's list for `k`. -/
theorem ix_not_mem_after_rem {m : Mem} (hA : V.Abs m s) {k : Fin V.ni} {o : Obj} {b : Nat}
    (hb : b ∈ s.ix k o) :
    ∀ o', b ∉ (s.setIx k o ((s.ix k o).erase b)).ix k o' := by
  have hnd := abs_ix_nodup hA (k := k) (o := o)
  obtain ⟨_, hAF⟩ := hA
  intro o'
  by_cases he : o' = o
  · subst he
    simp only [State.setIx_self]
    exact List.Nodup.not_mem_erase hnd
  · rw [State.setIx_other_own s k he]
    exact fun hm => he (hAF.uniq k o' o b hm hb)

theorem llist_ix_nodup {k : Fin V.ni} {o : Obj} (ho : V.Owner s k o)
    (hR : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → Llist.Rep (V.ixc k) m o v)
    {m : Mem} (hA : V.Abs m s) : (s.ix k o).Nodup := by
  obtain ⟨_, hAF⟩ := hA
  obtain ⟨_, hc, _, _⟩ := hR _ _ _ _ (hAF.rep k o ho)
  exact nodup_of_map_rowP hc.nodup

theorem llist_first_callAt (hN : V.NamesOk) {k : Fin V.ni} {o : Obj} (ho : V.Owner s k o) (d : Nat)
    (hR : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → Llist.Rep (V.ixc k) m o v)
    (hlk : lookupFun p ((V.ixc k).fn "First") = .ok (Llist.firstDef (V.ixc k)))
    {m : Mem} (hA : V.Abs m s) :
    callAt p d m ((V.ixc k).fn "First") (argsV (V.ixc k) o.path) =
      .ok (m, some (encR (s.ix k o).head?)) := by
  have hr := vread_callAt (llist_first hN ho d hR hlk) hA
  simpa [head?_map_rowP, encP_map_rowP] using hr

/-- `Llist` `<Owner>_<fld>_Next` as a direct `callAt` equation returning `encR (nextAfter (s.ix k o) b)`. -/
theorem llist_next_callAt (hN : V.NamesOk) {k : Fin V.ni} {o : Obj} (ho : V.Owner s k o) (d : Nat)
    (hR : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → Llist.Rep (V.ixc k) m o v)
    (hlk : lookupFun p ((V.ixc k).fn "Next") = .ok (Llist.nextDef (V.ixc k)))
    {b : Nat} (hb : b ∈ s.ix k o) {m : Mem} (hA : V.Abs m s) :
    callAt p d m ((V.ixc k).fn "Next") [.ptr (rowP b)] =
      .ok (m, some (encR (nextAfter (s.ix k o) b))) := by
  have hr := vread_callAt (llist_next hN ho d hR hlk hb) hA
  simpa [nextAfter_map_rowP, encP_map_rowP] using hr

/-- `Rbtree` `<Owner>_<fld>_First` as a direct `callAt` equation returning `encR (s.ix k o).head?`. -/
theorem rbtree_first_callAt (hN : V.NamesOk) {k : Fin V.ni} {o : Obj} (ho : V.Owner s k o) (d : Nat)
    {t : RbtreeC.Tr} (hc : V.ixc k = t.c)
    (hR : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → Xref.RRep t key m o v)
    (hlk : lookupFun p (t.c.fn "First") = .ok (Rbtree.firstDef t.c))
    {m : Mem} (hA : V.Abs m s) :
    callAt p d m (t.c.fn "First") (argsV t.c o.path) =
      .ok (m, some (encR (s.ix k o).head?)) := by
  have hr := vread_callAt (rbtree_first hN ho d hc hR hlk) hA
  simpa [head?_map_rowP, encPtr_map_rowP] using hr

/-- `Rbtree` `<Owner>_<fld>_Last` as a direct `callAt` equation returning `encR (s.ix k o).getLast?`. -/
theorem rbtree_last_callAt (hN : V.NamesOk) {k : Fin V.ni} {o : Obj} (ho : V.Owner s k o) (d : Nat)
    {t : RbtreeC.Tr} (hc : V.ixc k = t.c)
    (hR : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → Xref.RRep t key m o v)
    (hlk : lookupFun p (t.c.fn "Last") = .ok (Rbtree.lastDef t.c))
    {m : Mem} (hA : V.Abs m s) :
    callAt p d m (t.c.fn "Last") (argsV t.c o.path) =
      .ok (m, some (encR (s.ix k o).getLast?)) := by
  have hr := vread_callAt (rbtree_last hN ho d hc hR hlk) hA
  simpa [getLast?_map_rowP, encPtr_map_rowP] using hr

/-- `Bheap` `<Owner>_<fld>_First`, lifted to `V.Abs`: `NULL` when empty, else a minimum-key row. -/
theorem bheap_first_callAt (hN : V.NamesOk) {k : Fin V.ni} {o : Obj} (ho : V.Owner s k o) (d : Nat)
    {t : BheapC.Bh} (hc : V.ixc k = t.c)
    (hR : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → t.Rep m o v)
    (hkv : t.key ∈ V.rowVals (V.elem k))
    (hlk : lookupFun p (t.c.fn "First") = .ok (Bheap.firstDef t.c))
    {m : Mem} (hA : V.Abs m s) :
    ∃ w, callAt p d m (t.c.fn "First") (argsV t.c o.path) = .ok (m, some w) ∧
      ((s.ix k o = [] ∧ w = .null) ∨
       ∃ b ∈ s.ix k o, w = .ptr (rowP b) ∧ ∀ r ∈ s.ix k o, V.bhKey t s b ≤ V.bhKey t s r) :=
  bheap_first hN ho d hc hR hkv hlk m hA

/-- `Bheap` `<Owner>_<fld>_First` on an empty heap returns `NULL`. -/
theorem bheap_first_empty_callAt (hN : V.NamesOk) {k : Fin V.ni} {o : Obj} (ho : V.Owner s k o) (d : Nat)
    {t : BheapC.Bh} (hc : V.ixc k = t.c)
    (hR : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → t.Rep m o v)
    (hkv : t.key ∈ V.rowVals (V.elem k))
    (hlk : lookupFun p (t.c.fn "First") = .ok (Bheap.firstDef t.c))
    (hemp : s.ix k o = []) {m : Mem} (hA : V.Abs m s) :
    callAt p d m (t.c.fn "First") (argsV t.c o.path) = .ok (m, some .null) := by
  obtain ⟨w, hcall, hw⟩ := bheap_first_callAt hN ho d hc hR hkv hlk hA
  rcases hw with ⟨_, rfl⟩ | ⟨b, hb, _⟩
  · exact hcall
  · rw [hemp] at hb; cases hb

/-- `Bheap` `<Owner>_<fld>_First` on a non-empty heap returns a minimum-key row pointer. -/
theorem bheap_first_nonempty_callAt (hN : V.NamesOk) {k : Fin V.ni} {o : Obj} (ho : V.Owner s k o) (d : Nat)
    {t : BheapC.Bh} (hc : V.ixc k = t.c)
    (hR : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → t.Rep m o v)
    (hkv : t.key ∈ V.rowVals (V.elem k))
    (hlk : lookupFun p (t.c.fn "First") = .ok (Bheap.firstDef t.c))
    (hne : s.ix k o ≠ []) {m : Mem} (hA : V.Abs m s) :
    ∃ b ∈ s.ix k o, callAt p d m (t.c.fn "First") (argsV t.c o.path) = .ok (m, some (encR (some b))) ∧
      ∀ r ∈ s.ix k o, V.bhKey t s b ≤ V.bhKey t s r := by
  obtain ⟨w, hcall, hw⟩ := bheap_first_callAt hN ho d hc hR hkv hlk hA
  rcases hw with ⟨he, _⟩ | ⟨b, hb, rfl, hmin⟩
  · exact absurd he hne
  · exact ⟨b, hb, hcall, hmin⟩

/-- `Rbtree` `<Owner>_<fld>_Next` as a direct `callAt` equation returning `encR (nextAfter (s.ix k o) b)`. -/
theorem rbtree_next_callAt (hN : V.NamesOk) {k : Fin V.ni} {o : Obj} (ho : V.Owner s k o) (d : Nat)
    {t : RbtreeC.Tr} (hc : V.ixc k = t.c)
    (hR : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → Xref.RRep t key m o v)
    (hlk : lookupFun p (t.c.fn "Next") = .ok (Rbtree.nextDef t.c))
    {b : Nat} (hb : b ∈ s.ix k o) {m : Mem} (hA : V.Abs m s) :
    callAt p d m (t.c.fn "Next") [.ptr (rowP b)] =
      .ok (m, some (encR (nextAfter (s.ix k o) b))) := by
  have hr := vread_callAt (rbtree_next hN ho d hc hR hlk hb) hA
  simpa [nextAfter_map_rowP, encPtr_map_rowP] using hr

/-- `Rbtree` `<Owner>_<fld>_Prev` as a direct `callAt` equation returning `encR (prevB none (s.ix k o) b)`. -/
theorem rbtree_prev_callAt (hN : V.NamesOk) {k : Fin V.ni} {o : Obj} (ho : V.Owner s k o) (d : Nat)
    {t : RbtreeC.Tr} (hc : V.ixc k = t.c)
    (hR : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → Xref.RRep t key m o v)
    (hlk : lookupFun p (t.c.fn "Prev") = .ok (Rbtree.prevDef t.c))
    {b : Nat} (hb : b ∈ s.ix k o) {m : Mem} (hA : V.Abs m s) :
    callAt p d m (t.c.fn "Prev") [.ptr (rowP b)] =
      .ok (m, some (encR (prevB none (s.ix k o) b))) := by
  have hr := vread_callAt (rbtree_prev hN ho d hc hR hlk hb) hA
  simpa [show prevB none ((s.ix k o).map rowP) (rowP b) = (prevB none (s.ix k o) b).map rowP from
    prevB_map_rowP none (s.ix k o) b, encPtr_map_rowP] using hr

/-- `Rbtree` `<Owner>_<fld>_N` as a direct `callAt` equation returning `.u32 (UInt32.ofNat (s.ix k o).length)`. -/
theorem rbtree_n_callAt (hN : V.NamesOk) {k : Fin V.ni} {o : Obj} (ho : V.Owner s k o) (d : Nat)
    {t : RbtreeC.Tr} (hc : V.ixc k = t.c)
    (hR : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → Xref.RRep t key m o v)
    (hlk : lookupFun p (t.c.fn "N") = .ok (Rbtree.nDef t.c))
    {m : Mem} (hA : V.Abs m s) :
    callAt p d m (t.c.fn "N") (argsV t.c o.path) =
      .ok (m, some (.u32 (UInt32.ofNat (s.ix k o).length))) :=
  vread_callAt (rbtree_n hN ho d hc hR hlk) hA

/-- `Rbtree` `<Owner>_<fld>_Find(key)` as a direct `callAt` equation returning `encR (findByKey ...)`. -/
theorem rbtree_find_callAt (hN : V.NamesOk) {k : Fin V.ni} {o : Obj} (ho : V.Owner s k o) (d : Nat)
    {t : RbtreeC.Tr} (hc : V.ixc k = t.c)
    (hR : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → Xref.RRep t key m o v)
    (hv : t.Valid) (hok : RbtreeC.TreeNamesOk p t)
    (hlk : lookupFun p (t.c.fn "Find") = .ok (Rbtree.findDef t.c t.key t.kt))
    {kv : Value} {kk : Nat} (hk : RbtreeC.decKey t.kt (some kv) = some kk)
    {m : Mem} (hA : V.Abs m s) :
    callAt p (d + 1) m (t.c.fn "Find") (argsV t.c o.path ++ [kv]) =
      .ok (m, some (encR (findByKey (fun b => V.key s k (rowP b)) (s.ix k o) kk))) := by
  have hr := vread_callAt (rbtree_find hN ho d hc hR hv hok hlk hk) hA
  simpa [find?_map_rowP, encPtr_map_rowP, findByKey] using hr

/-- `Rbtree` `<Owner>_<fld>_FirstGe(key)` as a direct `callAt` equation returning the first row
whose key is at least `kk` (`NULL` if none). -/
theorem rbtree_firstGe_callAt (hN : V.NamesOk) {k : Fin V.ni} {o : Obj} (ho : V.Owner s k o) (d : Nat)
    {t : RbtreeC.Tr} (hc : V.ixc k = t.c)
    (hR : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → Xref.RRep t key m o v)
    (hv : t.Valid) (hok : RbtreeC.TreeNamesOk p t)
    (hlk : lookupFun p (t.c.fn "FirstGe") = .ok (Rbtree.firstGeDef t.c t.kt))
    {kv : Value} {kk : Nat} (hk : RbtreeC.decKey t.kt (some kv) = some kk)
    {m : Mem} (hA : V.Abs m s) :
    callAt p (d + 1) m (t.c.fn "FirstGe") (argsV t.c o.path ++ [kv]) =
      .ok (m, some (encR ((s.ix k o).find? (fun b => decide (kk ≤ V.key s k (rowP b)))))) := by
  have hr := vread_callAt (rbtree_firstGe hN ho d hc hR hv hok hlk hk) hA
  simpa [find?_map_rowP, encPtr_map_rowP] using hr

/-- `Rbtree` `<Owner>_<fld>_LastLt(key)` as a direct `callAt` equation returning the last row
whose key is below `kk` (`NULL` if none). -/
theorem rbtree_lastLt_callAt (hN : V.NamesOk) {k : Fin V.ni} {o : Obj} (ho : V.Owner s k o) (d : Nat)
    {t : RbtreeC.Tr} (hc : V.ixc k = t.c)
    (hR : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → Xref.RRep t key m o v)
    (hv : t.Valid) (hok : RbtreeC.TreeNamesOk p t)
    (hlk : lookupFun p (t.c.fn "LastLt") = .ok (Rbtree.lastLtDef t.c t.kt))
    {kv : Value} {kk : Nat} (hk : RbtreeC.decKey t.kt (some kv) = some kk)
    {m : Mem} (hA : V.Abs m s) :
    callAt p (d + 1) m (t.c.fn "LastLt") (argsV t.c o.path ++ [kv]) =
      .ok (m, some (encR (((s.ix k o).filter (fun b => decide (V.key s k (rowP b) < kk))).getLast?))) := by
  have hr := vread_callAt (rbtree_lastLt hN ho d hc hR hv hok hlk hk) hA
  simpa [filter_map_rowP, getLast?_map_rowP, encPtr_map_rowP] using hr

/-- `Ohash` `<Owner>_<fld>_Find(key)` as a direct `callAt` equation. -/
theorem ohash_find_callAt (hN : V.NamesOk) {k : Fin V.ni} {o : Obj} (ho : V.Owner s k o) (d : Nat)
    {t : OhashC.Oh} (hc : V.ixc k = t.c)
    (hR : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → t.Rep m o v)
    (hkv : t.key ∈ V.rowVals (V.elem k))
    (hlk : lookupFun p (t.c.fn "Find") = .ok (Ohash.findDef t.c t.key t.kt))
    (hlkH : lookupFun p (t.c.fn "Hash") = .ok (Thash.hashDef t.c t.kt))
    {kv : Value} {kk : Nat} (hk : RbtreeC.decKey t.kt (some kv) = some kk)
    {m : Mem} (hA : V.Abs m s) :
    callAt p (d + 1) m (t.c.fn "Find") (argsV t.c o.path ++ [kv]) =
      .ok (m, some (encR ((s.ix k o).find? (fun b => RbtreeC.decKey t.kt (some (s.val (.row b) t.key)) == some kk)))) := by
  have hr := vread_callAt (ohash_find hN ho d hc hR hkv hlk hlkH hk) hA
  simpa [find?_map_rowP, encPtr_map_rowP] using hr

/-- Chained `Thash` `Find(key)` on `VRead`. -/
theorem thash_find (hN : V.NamesOk) {k : Fin V.ni} {o : Obj} (ho : V.Owner s k o) (d : Nat)
    {t : ThashC.Th} (hc : V.ixc k = t.c)
    (hR : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → t.Rep m o v)
    (hkv : t.key ∈ V.rowVals (V.elem k))
    (hlk : lookupFun p (t.c.fn "Find") = .ok (Thash.findDef t.c t.key t.kt))
    (hlkH : lookupFun p (t.c.fn "Hash") = .ok (Thash.hashDef t.c t.kt))
    {kv : Value} {kk : Nat} (hk : RbtreeC.decKey t.kt (some kv) = some kk) :
    V.VRead (d + 1) s (t.c.fn "Find") (argsV t.c o.path ++ [kv])
      (· = RbtreeC.encPtr (((s.ix k o).map rowP).find?
        (fun r => RbtreeC.decKey t.kt (some (s.val (Obj.ofPath r) t.key)) == some kk))) := by
  intro m ⟨_, hA⟩
  refine ⟨_, t.find_spec hlk hlkH (hc ▸ V.ownerAt hN ho) (hR _ _ _ _ (hA.rep k o ho)) hk d, ?_⟩
  congr 1
  refine find?_congr (fun r hr => ?_)
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
  have hv : rdP m (rowP b) t.key = some (s.val (.row b) t.key) :=
    field_read hA (y := .row b) ⟨V.elem k, hA.live k o b hb, hkv⟩
  simp only [ThashC.Th.keyN, Obj.ofPath_rowP, hv]

/-- Chained `Thash` `<Owner>_<fld>_Find(key)` as a direct `callAt` equation. -/
theorem thash_find_callAt (hN : V.NamesOk) {k : Fin V.ni} {o : Obj} (ho : V.Owner s k o) (d : Nat)
    {t : ThashC.Th} (hc : V.ixc k = t.c)
    (hR : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → t.Rep m o v)
    (hkv : t.key ∈ V.rowVals (V.elem k))
    (hlk : lookupFun p (t.c.fn "Find") = .ok (Thash.findDef t.c t.key t.kt))
    (hlkH : lookupFun p (t.c.fn "Hash") = .ok (Thash.hashDef t.c t.kt))
    {kv : Value} {kk : Nat} (hk : RbtreeC.decKey t.kt (some kv) = some kk)
    {m : Mem} (hA : V.Abs m s) :
    callAt p (d + 1) m (t.c.fn "Find") (argsV t.c o.path ++ [kv]) =
      .ok (m, some (encR ((s.ix k o).find? (fun b => RbtreeC.decKey t.kt (some (s.val (.row b) t.key)) == some kk)))) := by
  have hr := vread_callAt (thash_find hN ho d hc hR hkv hlk hlkH hk) hA
  simpa [find?_map_rowP, encPtr_map_rowP] using hr

/-- `Remove` from any index, lifted to `V.Abs`. -/
theorem ix_remove_callAt (hN : V.NamesOk) {m : Mem} (hA : V.Abs m s) {k : Fin V.ni} {o : Obj} {b : Nat}
    (ho : V.Owner s k o) (hb : b ∈ s.ix k o) (d : Nat) :
    ∃ m', callAt p (d + (V.ix k).kRem) m ((V.ixc k).fn "Remove")
        (argsV (V.ixc k) o.path ++ [.ptr (rowP b)]) = .ok (m', none) ∧
      V.Abs m' (s.setIx k o ((s.ix k o).erase b)) := by
  obtain ⟨F, hAF⟩ := hA
  obtain ⟨m', hc, hAF'⟩ := ix_remove hN hAF ho hb d
  exact ⟨m', hc, F, hAF'⟩

/-- `Insert` into a non-growing index (`Llist` or `Rbtree`), with its exact per-kind length bound,
lifted to `V.Abs`. For `Llist`, `okBound` is `True`; for `Rbtree`, `n + 2 < 2^32`. -/
theorem ix_insert_const_exact_callAt (hN : V.NamesOk) {m : Mem} (hA : V.Abs m s) {k : Fin V.ni} {o : Obj} {b : Nat}
    (ho : V.Owner s k o) (hb : b ∈ V.allLive s (V.elem k)) (hout : ∀ o', b ∉ s.ix k o')
    (hfit : (V.spec s k).Fit m o.path (V.viewOf s k o) (rowP b))
    (hng : (V.ix k).noGrow = true)
    (hlen : (V.ix k).okBound (s.ix k o).length) (d : Nat) :
    ∃ m', callAt p (d + (V.ix k).kIns) m ((V.ixc k).fn (V.spec s k).insOp)
        (argsV (V.ixc k) o.path ++ [.ptr (rowP b)]) = .ok (m', (V.spec s k).insRet) ∧
      V.Abs m' (s.setIx k o ((V.ix k).insN (V.key s k) (s.ix k o) b)) := by
  obtain ⟨F, hAF⟩ := hA
  obtain ⟨m', hc, hAF'⟩ := ix_insert_exact hN hAF ho hb hout hfit hlen (Or.inr (Or.inl hng)) d
  exact ⟨m', hc, F, hAF'⟩

/-- `Insert` into a constant-room, trivial-fit index (`Llist` or `Rbtree`), lifted to `V.Abs`. -/
theorem ix_insert_const_callAt (hN : V.NamesOk) {m : Mem} (hA : V.Abs m s) {k : Fin V.ni} {o : Obj} {b : Nat}
    (ho : V.Owner s k o) (hb : b ∈ V.allLive s (V.elem k)) (hout : ∀ o', b ∉ s.ix k o')
    (hfit : (V.spec s k).Fit m o.path (V.viewOf s k o) (rowP b))
    (hrc : (V.ix k).roomC = some (2 ^ 29))
    (hlen : (s.ix k o).length + 3 < 2 ^ 29) (d : Nat) :
    ∃ m', callAt p (d + (V.ix k).kIns) m ((V.ixc k).fn (V.spec s k).insOp)
        (argsV (V.ixc k) o.path ++ [.ptr (rowP b)]) = .ok (m', (V.spec s k).insRet) ∧
      V.Abs m' (s.setIx k o ((V.ix k).insN (V.key s k) (s.ix k o) b)) :=
  let ⟨F, hAF⟩ := hA
  let ⟨m', hc, hAF'⟩ := ix_insert hN hAF ho hb hout hfit hlen (Or.inr ⟨2 ^ 29, hrc, by omega⟩) d
  ⟨m', hc, F, hAF'⟩

/-- `Insert` / `InsertMaybe` into a reserved index (`Ohash`, `Thash`, `Bheap`), with its exact
per-kind length bound, lifted to `V.Abs`. -/
theorem ix_insert_cap_exact_callAt (hN : V.NamesOk) {m : Mem} (hA : V.Abs m s) {k : Fin V.ni} {o : Obj} {b : Nat}
    (ho : V.Owner s k o) (hb : b ∈ V.allLive s (V.elem k)) (hout : ∀ o', b ∉ s.ix k o')
    (hfit : (V.spec s k).Fit m o.path (V.viewOf s k o) (rowP b))
    (hlen : (V.ix k).okBound (s.ix k o).length)
    (hroom : (s.ix k o).length + 1 ≤ s.cap k o) (d : Nat) :
    ∃ m', callAt p (d + (V.ix k).kIns) m ((V.ixc k).fn (V.spec s k).insOp)
        (argsV (V.ixc k) o.path ++ [.ptr (rowP b)]) = .ok (m', (V.spec s k).insRet) ∧
      V.Abs m' (s.setIx k o ((V.ix k).insN (V.key s k) (s.ix k o) b)) := by
  obtain ⟨F, hAF⟩ := hA
  obtain ⟨m', hc, hAF'⟩ := ix_insert_exact hN hAF ho hb hout hfit hlen (Or.inl hroom) d
  exact ⟨m', hc, F, hAF'⟩

/-- `Insert` / `InsertMaybe` into a reserved index (`Ohash`, `Thash`, `Bheap`), lifted to `V.Abs`. -/
theorem ix_insert_cap_callAt (hN : V.NamesOk) {m : Mem} (hA : V.Abs m s) {k : Fin V.ni} {o : Obj} {b : Nat}
    (ho : V.Owner s k o) (hb : b ∈ V.allLive s (V.elem k)) (hout : ∀ o', b ∉ s.ix k o')
    (hfit : (V.spec s k).Fit m o.path (V.viewOf s k o) (rowP b))
    (hlen : (s.ix k o).length + 3 < 2 ^ 29)
    (hroom : (s.ix k o).length + 1 ≤ s.cap k o) (d : Nat) :
    ∃ m', callAt p (d + (V.ix k).kIns) m ((V.ixc k).fn (V.spec s k).insOp)
        (argsV (V.ixc k) o.path ++ [.ptr (rowP b)]) = .ok (m', (V.spec s k).insRet) ∧
      V.Abs m' (s.setIx k o ((V.ix k).insN (V.key s k) (s.ix k o) b)) :=
  ix_insert_cap_exact_callAt hN hA ho hb hout hfit ((V.ix k).okBound_of_lt29 _ hlen) hroom d

/-- `<Pool>_AllocMaybe(owner)` on a pool with a non-empty free list at `po`, lifted to `V.Abs`. -/
theorem pool_allocMaybeAt_head_callAt (hN : V.NamesOk) (hZ : V.ZeroOk) {m : Mem} (hA : V.Abs m s)
    {t : Fin V.np} {po : Obj} {b : Nat} {rest : List Nat}
    (hpo : V.OwnerK s (V.poolOwn t) po) (hf : s.free t po = b :: rest)
    (hlkM : lookupFun p ((V.pool t).fn "AllocMaybe") = .ok (Tpool.allocMaybeDef (V.pool t) V.structs))
    (hz : Tpool.ZOk (V.pool t) V.structs p) (d : Nat) :
    ∃ m', callAt p d m ((V.pool t).fn "AllocMaybe") (argsV (V.pool t) po.path) = .ok (m', some (encR (some b))) ∧
      (∀ t', b ∉ V.allLive s t') ∧ V.Abs m' (V.allocAt s t po b) := by
  obtain ⟨F, hAF⟩ := hA
  have hown : OwnerAt (V.pool t) po.path := VSch.ownerAt_pool hZ hpo
  obtain ⟨m', hc, hbl, -, hA'⟩ := pool_allocAt hN hZ hAF hpo hf hlkM hz hown d
  exact ⟨m', hc, hbl, hA'⟩

/-- `<Pool>_AllocMaybe()` on a root-owned pool with a non-empty free list, lifted to `V.Abs`. -/
theorem pool_allocMaybe_head_callAt (hN : V.NamesOk) (hZ : V.ZeroOk) {m : Mem} (hA : V.Abs m s)
    {t : Fin V.np} {b : Nat} {rest : List Nat} (hf : s.free t (.glob V.g) = b :: rest)
    (hlkM : lookupFun p ((V.pool t).fn "AllocMaybe") = .ok (Tpool.allocMaybeDef (V.pool t) V.structs))
    (hz : Tpool.ZOk (V.pool t) V.structs p) (d : Nat) (hroot : V.poolOwn t = .root := by rfl) :
    ∃ m', callAt p d m ((V.pool t).fn "AllocMaybe") [] = .ok (m', some (encR (some b))) ∧
      (∀ t', b ∉ V.allLive s t') ∧ V.Abs m' (V.alloc s t b) := by
  have hargs : argsV (V.pool t) V.gP = [] := by unfold argsV; rw [hZ.root hroot]
  obtain ⟨m', hc, hbl, hA'⟩ := pool_allocMaybeAt_head_callAt hN hZ hA (po := .glob V.g)
    (by simp [VSch.OwnerK, hroot]) hf hlkM hz d
  rw [Obj.path_glob, ← VSch.gP, hargs] at hc
  exact ⟨m', hc, hbl, hA'⟩

/-- `<Pool>_AllocMaybe(owner)` on a pool with an empty free list at `po`, lifted to `V.Abs`. -/
theorem pool_allocMaybeAt_empty_callAt (hN : V.NamesOk) (hZ : V.ZeroOk) {m : Mem} (hA : V.Abs m s)
    {t : Fin V.np} {po : Obj} (hpo : V.OwnerK s (V.poolOwn t) po) (hf : s.free t po = [])
    (hlkM : lookupFun p ((V.pool t).fn "AllocMaybe") = .ok (Tpool.allocMaybeDef (V.pool t) V.structs))
    (hz : Tpool.ZOk (V.pool t) V.structs p) (d : Nat) :
    (∃ b m', callAt p d m ((V.pool t).fn "AllocMaybe") (argsV (V.pool t) po.path) = .ok (m', some (encR (some b))) ∧
      (∀ t', b ∉ V.allLive s t') ∧ V.Abs m' (V.allocAt s t po b)) ∨
    (∃ m', callAt p d m ((V.pool t).fn "AllocMaybe") (argsV (V.pool t) po.path) = .ok (m', some .null) ∧
      V.Abs m' s) := by
  obtain ⟨F, hAF⟩ := hA
  have hown : OwnerAt (V.pool t) po.path := VSch.ownerAt_pool hZ hpo
  rcases pool_allocAt_new hN hZ hAF hpo hf hlkM hz hown d with
    ⟨b, m', hc, hbl, -, -, hA'⟩ | ⟨m', hc, hA', -⟩
  · exact Or.inl ⟨b, m', hc, hbl, hA'⟩
  · exact Or.inr ⟨m', hc, hA'⟩

/-- `<Pool>_AllocMaybe()` on a root-owned pool with an empty free list, lifted to `V.Abs`. -/
theorem pool_allocMaybe_empty_callAt (hN : V.NamesOk) (hZ : V.ZeroOk) {m : Mem} (hA : V.Abs m s)
    {t : Fin V.np} (hf : s.free t (.glob V.g) = [])
    (hlkM : lookupFun p ((V.pool t).fn "AllocMaybe") = .ok (Tpool.allocMaybeDef (V.pool t) V.structs))
    (hz : Tpool.ZOk (V.pool t) V.structs p) (d : Nat) (hroot : V.poolOwn t = .root := by rfl) :
    (∃ b m', callAt p d m ((V.pool t).fn "AllocMaybe") [] = .ok (m', some (encR (some b))) ∧
      (∀ t', b ∉ V.allLive s t') ∧ V.Abs m' (V.alloc s t b)) ∨
    (∃ m', callAt p d m ((V.pool t).fn "AllocMaybe") [] = .ok (m', some .null) ∧
      V.Abs m' s) := by
  have hargs : argsV (V.pool t) V.gP = [] := by unfold argsV; rw [hZ.root hroot]
  rcases pool_allocMaybeAt_empty_callAt hN hZ hA (po := .glob V.g) (by simp [VSch.OwnerK, hroot]) hf hlkM hz d with
    ⟨b, m', hc, hbl, hA'⟩ | ⟨m', hc, hA'⟩
  · rw [Obj.path_glob, ← VSch.gP, hargs] at hc; exact Or.inl ⟨b, m', hc, hbl, hA'⟩
  · rw [Obj.path_glob, ← VSch.gP, hargs] at hc; exact Or.inr ⟨m', hc, hA'⟩

/-- `<Pool>_AllocMaybe()` for any free-list state on a root-owned pool, lifted to `V.Abs`. -/
theorem pool_allocMaybe_callAt (hN : V.NamesOk) (hZ : V.ZeroOk) {m : Mem} (hA : V.Abs m s)
    {t : Fin V.np}
    (hlkM : lookupFun p ((V.pool t).fn "AllocMaybe") = .ok (Tpool.allocMaybeDef (V.pool t) V.structs))
    (hz : Tpool.ZOk (V.pool t) V.structs p) (d : Nat) (hroot : V.poolOwn t = .root := by rfl) :
    (∃ b m', callAt p d m ((V.pool t).fn "AllocMaybe") [] = .ok (m', some (encR (some b))) ∧
      (∀ t', b ∉ V.allLive s t') ∧ V.Abs m' (V.alloc s t b)) ∨
    (∃ m', callAt p d m ((V.pool t).fn "AllocMaybe") [] = .ok (m', some .null) ∧
      V.Abs m' s) := by
  cases hf : s.free t (.glob V.g) with
  | nil => exact pool_allocMaybe_empty_callAt hN hZ hA hf hlkM hz d hroot
  | cons b rest =>
    obtain ⟨m', hc, hbl, hA'⟩ := pool_allocMaybe_head_callAt hN hZ hA hf hlkM hz d hroot
    exact Or.inl ⟨b, m', hc, hbl, hA'⟩

/-- `<Pool>_Alloc()` on a root-owned pool with a non-empty free list, lifted to `V.Abs`. -/
theorem pool_alloc_callAt (hN : V.NamesOk) (hZ : V.ZeroOk) {m : Mem} (hA : V.Abs m s)
    {t : Fin V.np} {b : Nat} {rest : List Nat} (hf : s.free t (.glob V.g) = b :: rest)
    (hlkM : lookupFun p ((V.pool t).fn "AllocMaybe") = .ok (Tpool.allocMaybeDef (V.pool t) V.structs))
    (hlkA : lookupFun p ((V.pool t).fn "Alloc") = .ok (Tpool.allocDef (V.pool t)))
    (hz : Tpool.ZOk (V.pool t) V.structs p) (d : Nat) (hroot : V.poolOwn t = .root := by rfl) :
    ∃ m', callAt p (d + 1) m ((V.pool t).fn "Alloc") [] = .ok (m', some (encR (some b))) ∧
      (∀ t', b ∉ V.allLive s t') ∧ V.Abs m' (V.alloc s t b) := by
  obtain ⟨F, hAF⟩ := hA
  have hown : OwnerAt (V.pool t) V.gP := by unfold OwnerAt; rw [hZ.root hroot]; rfl
  have hargs : argsV (V.pool t) V.gP = [] := by unfold argsV; rw [hZ.root hroot]
  obtain ⟨m', hc, hbl, -, hA'⟩ := pool_alloc hN hZ hAF hroot hf hlkM hz hown d
  have hcA := Tpool.alloc_ok hlkA hown ((hAF.pool t (.glob V.g) (by simp [VSch.OwnerK, hroot])).glob hown) hc
  rw [hargs] at hcA
  exact ⟨m', hcA, hbl, hA'⟩

/-- `<Pool>_Delete(owner, row)` on a live row at `po` outside all indexes and owning empty indexes/pools, lifted to `V.Abs`. -/
theorem pool_deleteAt_callAt (hN : V.NamesOk) (hZ : V.ZeroOk) {m : Mem} (hA : V.Abs m s)
    {t : Fin V.np} {po : Obj} (hpo : V.OwnerK s (V.poolOwn t) po) (hflat : V.flatB t = true)
    (hn : Tpool.NextIn (V.pool t) V.structs) (hz : Tpool.ZOk (V.pool t) V.structs p)
    {b : Nat} (hb : b ∈ s.live t po) (hout : ∀ k o, b ∉ s.ix k o)
    (hown0 : ∀ k o, OfRow b o → s.ix k o = [])
    (hownP0 : ∀ t' o, OfRow b o → s.live t' o = [] ∧ s.free t' o = [])
    {elem : Ident} {xs : List XrefIx} (hlkU : lookupFun p s!"{elem}_Unxref" = .ok (unxrefDef elem xs))
    (hlkD : lookupFun p ((V.pool t).fn "Delete") = .ok (Tpool.deleteDef (V.pool t) (some s!"{elem}_Unxref")))
    (hxs : ∀ x ∈ xs, ∃ k, V.ixc k = x.ix.ctx ∧ V.elem k = t)
    (hvs : ∀ x ∈ xs, ∀ v, x.via = some v → v ∈ V.rowVals t) (d : Nat) :
    ∃ m', callAt p (d + 1) m ((V.pool t).fn "Delete") (argsV (V.pool t) po.path ++ [.ptr (rowP b)]) = .ok (m', none) ∧
      V.Abs m' (V.deallocAt s t po b) := by
  obtain ⟨F, hAF⟩ := hA
  exact pool_deleteAt hN hZ hAF hpo hflat hn hz hb hout hown0 hownP0 hlkU hlkD hxs hvs d

/-- `<Pool>_Delete(row)` on a live row of a root-owned pool outside all indexes, lifted to `V.Abs`. -/
theorem pool_delete_callAt (hN : V.NamesOk) (hZ : V.ZeroOk) {m : Mem} (hA : V.Abs m s)
    {t : Fin V.np} (hflat : V.flatB t = true)
    (hn : Tpool.NextIn (V.pool t) V.structs) (hz : Tpool.ZOk (V.pool t) V.structs p)
    {b : Nat} (hb : b ∈ s.live t (.glob V.g)) (hout : ∀ k o, b ∉ s.ix k o)
    (hown0 : ∀ k o, OfRow b o → s.ix k o = [])
    (hownP0 : ∀ t' o, OfRow b o → s.live t' o = [] ∧ s.free t' o = [])
    {elem : Ident} {xs : List XrefIx} (hlkU : lookupFun p s!"{elem}_Unxref" = .ok (unxrefDef elem xs))
    (hlkD : lookupFun p ((V.pool t).fn "Delete") = .ok (Tpool.deleteDef (V.pool t) (some s!"{elem}_Unxref")))
    (hxs : ∀ x ∈ xs, ∃ k, V.ixc k = x.ix.ctx ∧ V.elem k = t)
    (hvs : ∀ x ∈ xs, ∀ v, x.via = some v → v ∈ V.rowVals t) (d : Nat)
    (hroot : V.poolOwn t = .root := by rfl) :
    ∃ m', callAt p (d + 1) m ((V.pool t).fn "Delete") [.ptr (rowP b)] = .ok (m', none) ∧
      V.Abs m' (V.dealloc s t b) := by
  obtain ⟨F, hAF⟩ := hA
  obtain ⟨m', hc, hA'⟩ := pool_delete hN hZ hAF hroot hflat hn hz hb hout hown0 hownP0 hlkU hlkD hxs hvs d
  have hargs : argsV (V.pool t) V.gP = [] := by unfold argsV; rw [hZ.root hroot]
  rw [hargs, List.nil_append] at hc
  exact ⟨m', hc, hA'⟩

/-- Pure key-uniqueness implies `Ohash` `Fit` on memory holding `s`. -/
theorem ohash_fit {k : Fin V.ni} {o : Obj} {b : Nat} {t : OhashC.Oh}
    (hb : b ∈ V.allLive s (V.elem k)) (hkv : t.key ∈ V.rowVals (V.elem k))
    (huniq : ∀ r ∈ s.ix k o,
      RbtreeC.decKey t.kt (some (s.val (.row r) t.key)) ≠ RbtreeC.decKey t.kt (some (s.val (.row b) t.key)))
    {m : Mem} (hA : V.Abs m s) :
    ∀ q ∈ (s.ix k o).map rowP, t.keyN m q ≠ t.keyN m (rowP b) := by
  obtain ⟨F, hAF⟩ := hA
  intro q hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  have hvr : rdP m (rowP r) t.key = some (s.val (.row r) t.key) :=
    field_read hAF (y := .row r) ⟨V.elem k, hAF.live k o r hr, hkv⟩
  have hvb : rdP m (rowP b) t.key = some (s.val (.row b) t.key) :=
    field_read hAF (y := .row b) ⟨V.elem k, hb, hkv⟩
  simp only [OhashC.Oh.keyN, hvr, hvb]
  exact huniq r hr

/-- Pure key-uniqueness implies `Thash` `Fit` on memory holding `s`. -/
theorem thash_fit {k : Fin V.ni} {o : Obj} {b : Nat} {t : ThashC.Th}
    (hb : b ∈ V.allLive s (V.elem k)) (hkv : t.key ∈ V.rowVals (V.elem k))
    (huniq : ∀ r ∈ s.ix k o,
      RbtreeC.decKey t.kt (some (s.val (.row r) t.key)) ≠ RbtreeC.decKey t.kt (some (s.val (.row b) t.key)))
    {m : Mem} (hA : V.Abs m s) :
    ∀ q ∈ (s.ix k o).map rowP, t.keyN m q ≠ t.keyN m (rowP b) := by
  obtain ⟨F, hAF⟩ := hA
  intro q hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  have hvr : rdP m (rowP r) t.key = some (s.val (.row r) t.key) :=
    field_read hAF (y := .row r) ⟨V.elem k, hAF.live k o r hr, hkv⟩
  have hvb : rdP m (rowP b) t.key = some (s.val (.row b) t.key) :=
    field_read hAF (y := .row b) ⟨V.elem k, hb, hkv⟩
  simp only [ThashC.Th.keyN, hvr, hvb]
  exact huniq r hr

/-- `Rbtree` `Find` typed directly over `UInt64` keys and `decU64`. -/
theorem rbtree_find_u64_callAt (hN : V.NamesOk) {k : Fin V.ni} {o : Obj} (ho : V.Owner s k o) (d : Nat)
    {t : RbtreeC.Tr} (hc : V.ixc k = t.c) (hkt : t.kt = .u64)
    (hkey : ∀ b, V.key s k (rowP b) = (decU64 (s.val (.row b) t.key)).toNat)
    (hR : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → Xref.RRep t key m o v)
    (hv : t.Valid) (hok : RbtreeC.TreeNamesOk p t)
    (hlk : lookupFun p (t.c.fn "Find") = .ok (Rbtree.findDef t.c t.key t.kt))
    (k0 : UInt64) {m : Mem} (hA : V.Abs m s) :
    callAt p (d + 1) m (t.c.fn "Find") (argsV t.c o.path ++ [.u64 k0]) =
      .ok (m, some (encR ((s.ix k o).find? (fun b => decU64 (s.val (.row b) t.key) == k0)))) := by
  have hk : RbtreeC.decKey t.kt (some (.u64 k0)) = some k0.toNat := by simp [hkt, RbtreeC.decKey]
  have hr := rbtree_find_callAt hN ho d hc hR hv hok hlk hk hA
  rw [hr]; congr 2; apply congrArg (fun x => some (encR x))
  unfold findByKey
  refine find?_congr (fun b _ => ?_)
  dsimp only
  rw [hkey b, ← u64_beq_toNat]

/-- `Rbtree` `FirstGe` typed directly over `UInt64` keys and `decU64`. -/
theorem rbtree_firstGe_u64_callAt (hN : V.NamesOk) {k : Fin V.ni} {o : Obj} (ho : V.Owner s k o) (d : Nat)
    {t : RbtreeC.Tr} (hc : V.ixc k = t.c) (hkt : t.kt = .u64)
    (hkey : ∀ b, V.key s k (rowP b) = (decU64 (s.val (.row b) t.key)).toNat)
    (hR : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → Xref.RRep t key m o v)
    (hv : t.Valid) (hok : RbtreeC.TreeNamesOk p t)
    (hlk : lookupFun p (t.c.fn "FirstGe") = .ok (Rbtree.firstGeDef t.c t.kt))
    (k0 : UInt64) {m : Mem} (hA : V.Abs m s) :
    callAt p (d + 1) m (t.c.fn "FirstGe") (argsV t.c o.path ++ [.u64 k0]) =
      .ok (m, some (encR ((s.ix k o).find? (fun b => decide (k0 ≤ decU64 (s.val (.row b) t.key)))))) := by
  have hk : RbtreeC.decKey t.kt (some (.u64 k0)) = some k0.toNat := by simp [hkt, RbtreeC.decKey]
  have hr := rbtree_firstGe_callAt hN ho d hc hR hv hok hlk hk hA
  rw [hr]; congr 2; apply congrArg (fun x => some (encR x))
  refine find?_congr (fun b _ => ?_)
  dsimp only
  rw [hkey b]
  exact decide_eq_decide.mpr UInt64.le_iff_toNat_le.symm

/-- `Rbtree` `LastLt` typed directly over `UInt64` keys and `decU64`. -/
theorem rbtree_lastLt_u64_callAt (hN : V.NamesOk) {k : Fin V.ni} {o : Obj} (ho : V.Owner s k o) (d : Nat)
    {t : RbtreeC.Tr} (hc : V.ixc k = t.c) (hkt : t.kt = .u64)
    (hkey : ∀ b, V.key s k (rowP b) = (decU64 (s.val (.row b) t.key)).toNat)
    (hR : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → Xref.RRep t key m o v)
    (hv : t.Valid) (hok : RbtreeC.TreeNamesOk p t)
    (hlk : lookupFun p (t.c.fn "LastLt") = .ok (Rbtree.lastLtDef t.c t.kt))
    (k0 : UInt64) {m : Mem} (hA : V.Abs m s) :
    callAt p (d + 1) m (t.c.fn "LastLt") (argsV t.c o.path ++ [.u64 k0]) =
      .ok (m, some (encR (((s.ix k o).filter (fun b => decide (decU64 (s.val (.row b) t.key) < k0))).getLast?))) := by
  have hk : RbtreeC.decKey t.kt (some (.u64 k0)) = some k0.toNat := by simp [hkt, RbtreeC.decKey]
  have hr := rbtree_lastLt_callAt hN ho d hc hR hv hok hlk hk hA
  rw [hr]; congr 2; apply congrArg (fun x : List Nat => some (encR x.getLast?))
  refine filter_congr (fun b _ => ?_)
  dsimp only
  rw [hkey b]
  exact decide_eq_decide.mpr UInt64.lt_iff_toNat_lt.symm

/-- `Ohash` `Find` typed directly over `UInt64` keys and `decU64`. -/
theorem ohash_find_u64_callAt (hN : V.NamesOk) {k : Fin V.ni} {o : Obj} (ho : V.Owner s k o) (d : Nat)
    {t : OhashC.Oh} (hc : V.ixc k = t.c) (hkt : t.kt = .u64)
    (hR : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → t.Rep m o v)
    (hkv : t.key ∈ V.rowVals (V.elem k))
    (hlk : lookupFun p (t.c.fn "Find") = .ok (Ohash.findDef t.c t.key t.kt))
    (hlkH : lookupFun p (t.c.fn "Hash") = .ok (Thash.hashDef t.c t.kt))
    (k0 : UInt64) {m : Mem} (hA : V.Abs m s) :
    callAt p (d + 1) m (t.c.fn "Find") (argsV t.c o.path ++ [.u64 k0]) =
      .ok (m, some (encR ((s.ix k o).find? (fun b => decU64 (s.val (.row b) t.key) == k0)))) := by
  have hk : RbtreeC.decKey t.kt (some (.u64 k0)) = some k0.toNat := by simp [hkt, RbtreeC.decKey]
  have hr := ohash_find_callAt hN ho d hc hR hkv hlk hlkH hk hA
  rw [hr]; congr 2; apply congrArg (fun x => some (encR x))
  obtain ⟨F, hAF⟩ := hA
  have hrep := hR _ _ _ _ (hAF.rep k o ho)
  refine find?_congr (fun b hb => ?_)
  obtain ⟨kv, hrd, hdk, -⟩ := t.rep_key hrep (List.mem_map_of_mem hb)
  have hv : rdP m (rowP b) t.key = some (s.val (.row b) t.key) :=
    field_read hAF (y := .row b) ⟨V.elem k, hAF.live k o b hb, hkv⟩
  rw [hv] at hrd; cases hrd
  rw [hkt] at hdk ⊢
  exact decKey_u64_beq hdk k0

/-- Chained `Thash` `Find` typed directly over `UInt64` keys and `decU64`. -/
theorem thash_find_u64_callAt (hN : V.NamesOk) {k : Fin V.ni} {o : Obj} (ho : V.Owner s k o) (d : Nat)
    {t : ThashC.Th} (hc : V.ixc k = t.c) (hkt : t.kt = .u64)
    (hR : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → t.Rep m o v)
    (hkv : t.key ∈ V.rowVals (V.elem k))
    (hlk : lookupFun p (t.c.fn "Find") = .ok (Thash.findDef t.c t.key t.kt))
    (hlkH : lookupFun p (t.c.fn "Hash") = .ok (Thash.hashDef t.c t.kt))
    (k0 : UInt64) {m : Mem} (hA : V.Abs m s) :
    callAt p (d + 1) m (t.c.fn "Find") (argsV t.c o.path ++ [.u64 k0]) =
      .ok (m, some (encR ((s.ix k o).find? (fun b => decU64 (s.val (.row b) t.key) == k0)))) := by
  have hk : RbtreeC.decKey t.kt (some (.u64 k0)) = some k0.toNat := by simp [hkt, RbtreeC.decKey]
  have hr := thash_find_callAt hN ho d hc hR hkv hlk hlkH hk hA
  rw [hr]; congr 2; apply congrArg (fun x => some (encR x))
  obtain ⟨F, hAF⟩ := hA
  have hrep := hR _ _ _ _ (hAF.rep k o ho)
  refine find?_congr (fun b hb => ?_)
  obtain ⟨kv, hrd, hdk⟩ := t.rep_key hrep _ (List.mem_map_of_mem hb)
  have hv : rdP m (rowP b) t.key = some (s.val (.row b) t.key) :=
    field_read hAF (y := .row b) ⟨V.elem k, hAF.live k o b hb, hkv⟩
  rw [hv] at hrd; cases hrd
  rw [hkt] at hdk ⊢
  exact decKey_u64_beq hdk k0

/-- Typed `UInt64` key-uniqueness implies `Ohash` `Fit` on memory holding `s`. -/
theorem ohash_fit_u64 {k : Fin V.ni} {o : Obj} {b : Nat} {t : OhashC.Oh}
    (ho : V.Owner s k o) (hkt : t.kt = .u64)
    (hR : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → t.Rep m o v)
    (hb : b ∈ V.allLive s (V.elem k)) (hkv : t.key ∈ V.rowVals (V.elem k))
    (huniq : ∀ r ∈ s.ix k o, decU64 (s.val (.row r) t.key) ≠ decU64 (s.val (.row b) t.key))
    {m : Mem} (hA : V.Abs m s) :
    ∀ q ∈ (s.ix k o).map rowP, t.keyN m q ≠ t.keyN m (rowP b) := by
  refine ohash_fit hb hkv (fun r hr => ?_) hA
  obtain ⟨F, hAF⟩ := hA
  have hrep := hR _ _ _ _ (hAF.rep k o ho)
  obtain ⟨kv, hrd, hdk, -⟩ := t.rep_key hrep (List.mem_map_of_mem hr)
  have hv : rdP m (rowP r) t.key = some (s.val (.row r) t.key) :=
    field_read hAF (y := .row r) ⟨V.elem k, hAF.live k o r hr, hkv⟩
  rw [hv] at hrd; cases hrd
  rw [hkt] at hdk ⊢
  exact decKey_u64_ne_of_decU64_ne hdk (huniq r hr)

/-- Typed `UInt64` key-uniqueness implies `Thash` `Fit` on memory holding `s`. -/
theorem thash_fit_u64 {k : Fin V.ni} {o : Obj} {b : Nat} {t : ThashC.Th}
    (ho : V.Owner s k o) (hkt : t.kt = .u64)
    (hR : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → t.Rep m o v)
    (hb : b ∈ V.allLive s (V.elem k)) (hkv : t.key ∈ V.rowVals (V.elem k))
    (huniq : ∀ r ∈ s.ix k o, decU64 (s.val (.row r) t.key) ≠ decU64 (s.val (.row b) t.key))
    {m : Mem} (hA : V.Abs m s) :
    ∀ q ∈ (s.ix k o).map rowP, t.keyN m q ≠ t.keyN m (rowP b) := by
  refine thash_fit hb hkv (fun r hr => ?_) hA
  obtain ⟨F, hAF⟩ := hA
  have hrep := hR _ _ _ _ (hAF.rep k o ho)
  obtain ⟨kv, hrd, hdk⟩ := t.rep_key hrep _ (List.mem_map_of_mem hr)
  have hv : rdP m (rowP r) t.key = some (s.val (.row r) t.key) :=
    field_read hAF (y := .row r) ⟨V.elem k, hAF.live k o r hr, hkv⟩
  rw [hv] at hrd; cases hrd
  rw [hkt] at hdk ⊢
  exact decKey_u64_ne_of_decU64_ne hdk (huniq r hr)

theorem find?_insertBy_u64_other (key : Nat → UInt64) {b : Nat} {k : UInt64} (hb : key b ≠ k) :
    ∀ (l : List Nat), (Rbtree.Side.insertBy (fun r => (key r).toNat) true b l).find? (fun r => key r == k) =
      l.find? (fun r => key r == k) := by
  intro l
  have h1 : ∀ xs : List Nat, xs.find? (fun r => key r == k) = findByKey (fun r => (key r).toNat) xs k.toNat := by
    intro xs; unfold findByKey; refine find?_congr (fun r _ => u64_beq_toNat (key r) k)
  rw [h1, h1]
  exact findByKey_insertBy_other (mt UInt64.toNat_inj.mp hb) l

theorem find?_insertBy_u64_same (key : Nat → UInt64) {b : Nat} {k : UInt64} (hb : key b = k) :
    ∀ {l : List Nat}, (∀ r ∈ l, key r ≠ k) →
      (Rbtree.Side.insertBy (fun r => (key r).toNat) true b l).find? (fun r => key r == k) = some b := by
  intro l hno
  have h1 : ∀ xs : List Nat, xs.find? (fun r => key r == k) = findByKey (fun r => (key r).toNat) xs k.toNat := by
    intro xs; unfold findByKey; refine find?_congr (fun r _ => u64_beq_toNat (key r) k)
  rw [h1]
  exact findByKey_insertBy_same (congrArg UInt64.toNat hb) (fun r hr => mt UInt64.toNat_inj.mp (hno r hr))

theorem pairwise_u64_le_iff_toNat (key : Nat → UInt64) :
    ∀ (xs : List Nat), xs.Pairwise (fun a c => key a ≤ key c) ↔
      xs.Pairwise (fun a c => (key a).toNat ≤ (key c).toNat)
  | [] => by simp
  | a :: xs => by
    rw [List.pairwise_cons, List.pairwise_cons, pairwise_u64_le_iff_toNat key xs]
    simp only [UInt64.le_iff_toNat_le]

theorem insertBy_u64_sorted (key : Nat → UInt64) (b : Nat) {l : List Nat}
    (h : l.Pairwise (fun a c => key a ≤ key c)) :
    (Rbtree.Side.insertBy (fun r => (key r).toNat) true b l).Pairwise (fun a c => key a ≤ key c) := by
  rw [pairwise_u64_le_iff_toNat] at h ⊢
  exact Rbtree.Side.insertBy_sorted b l h

theorem nextAfter_append_cons {α : Type} [DecidableEq α] :
    ∀ (xs : List α) {b : α} (ys : List α), b ∉ xs → nextAfter (xs ++ b :: ys) b = ys.head?
  | [], _, _, _ => by simp [nextAfter]
  | a :: xs, b, ys, h => by
    have hne : a ≠ b := fun e => h (by simp [e])
    have hxs : b ∉ xs := fun hm => h (by simp [hm])
    simp [nextAfter, hne, nextAfter_append_cons xs ys hxs]

theorem drop_head?_of_lt {α : Type} {cs : List α} {i : Nat} (hi : i < cs.length) :
    (cs.drop i).head? = some cs[i] := by
  rw [List.drop_eq_getElem_cons hi]; rfl

theorem nextAfter_getElem_of_nodup {α : Type} [DecidableEq α] {cs : List α} (hnd : cs.Nodup)
    {i : Nat} (hi : i < cs.length) :
    nextAfter cs cs[i] = (cs.drop (i + 1)).head? := by
  have hsplit : cs = cs.take i ++ cs[i] :: cs.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have hnd' : (cs.take i ++ cs[i] :: cs.drop (i + 1)).Nodup := hsplit ▸ hnd
  have hnot : cs[i] ∉ cs.take i := fun hm =>
    (List.nodup_append.mp hnd').2.2 cs[i] hm cs[i] (List.mem_cons_self ..) rfl
  have h1 := nextAfter_append_cons (cs.take i) (cs.drop (i + 1)) hnot
  rwa [← hsplit] at h1

/-- Every member of an index in `s` is live in its element pool when `V.Abs m s` holds. -/
theorem abs_live_of_mem_ix {m : Mem} (hA : V.Abs m s) {k : Fin V.ni} {o : Obj} {b : Nat}
    (hb : b ∈ s.ix k o) : b ∈ V.allLive s (V.elem k) := by
  obtain ⟨_, hAF⟩ := hA
  exact hAF.live k o b hb

/-- Step a `VEx` block across any pure/read `callAt` spec. -/
theorem vex_call_read {q : Program} (hE : ExtOf p q) {d : Nat} {loc : Env} {as : List Stmt}
    {Q : State V.np V.ni → Env → Outcome → Prop} {T : Nat → Prop}
    {x f : Ident} {args : List Expr} {vs : List Value} {w : Value}
    (hx : (loc.get? x).isSome) (hargs : V.VArgs s loc args vs)
    (hc : ∀ m, V.Abs m s → callAt p d m f vs = .ok (m, some w))
    (hk : V.VEx q (Exec.cl q (d + 1)) as s (loc.set x w) Q T) :
    V.VEx q (Exec.cl q (d + 1)) (.call (some x) f args :: as) s loc Q T := by
  intro m hA
  obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hx
  exact vex_step (x_call_some hv0 (hargs m hA) (callAt_extOf hE (hc m hA))) ⟨rfl, rfl⟩ hA hk

/-- Step a `VExR` read-only block across any pure/read `callAt` spec. -/
theorem vexr_call_read {q : Program} (hE : ExtOf p q) {d : Nat} {loc : Env} {as : List Stmt}
    {Q : Env → Outcome → Prop}
    {x f : Ident} {args : List Expr} {vs : List Value} {w : Value}
    (hx : (loc.get? x).isSome) (hargs : V.VArgs s loc args vs)
    (hc : ∀ m, V.Abs m s → callAt p d m f vs = .ok (m, some w))
    (hk : V.VExR q (Exec.cl q (d + 1)) as s (loc.set x w) Q) :
    V.VExR q (Exec.cl q (d + 1)) (.call (some x) f args :: as) s loc Q := by
  intro m hA
  obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hx
  exact Exec.ex_cons (x_call_some hv0 (hargs m hA) (callAt_extOf hE (hc m hA))) (hk m hA)

/-- Step a `VEx` block across any void mutator `callAt` spec. -/
theorem vex_call_none {q : Program} (hE : ExtOf p q) {d : Nat} {loc : Env} {as : List Stmt}
    {Q : State V.np V.ni → Env → Outcome → Prop} {T : Nat → Prop}
    {f : Ident} {args : List Expr} {vs : List Value} {s' : State V.np V.ni}
    (hargs : V.VArgs s loc args vs)
    (hc : ∀ m, V.Abs m s → ∃ m', callAt p d m f vs = .ok (m', none) ∧ V.Abs m' s')
    (hk : V.VEx q (Exec.cl q (d + 1)) as s' loc Q T) :
    V.VEx q (Exec.cl q (d + 1)) (.call none f args :: as) s loc Q T := by
  intro m hA
  obtain ⟨m', hcall, hA'⟩ := hc m hA
  exact vex_step (x_call_none (hargs m hA) (callAt_extOf hE hcall)) (callAt_io V.hf hcall) hA' hk

/-- Step a `VEx` block across any value-returning mutator `callAt` spec (`Alloc`, `InsertMaybe`). -/
theorem vex_call_some {q : Program} (hE : ExtOf p q) {d : Nat} {loc : Env} {as : List Stmt}
    {Q : State V.np V.ni → Env → Outcome → Prop} {T : Nat → Prop}
    {x f : Ident} {args : List Expr} {vs : List Value} {w : Value} {s' : State V.np V.ni}
    (hx : (loc.get? x).isSome) (hargs : V.VArgs s loc args vs)
    (hc : ∀ m, V.Abs m s → ∃ m', callAt p d m f vs = .ok (m', some w) ∧ V.Abs m' s')
    (hk : V.VEx q (Exec.cl q (d + 1)) as s' (loc.set x w) Q T) :
    V.VEx q (Exec.cl q (d + 1)) (.call (some x) f args :: as) s loc Q T := by
  intro m hA
  obtain ⟨m', hcall, hA'⟩ := hc m hA
  obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hx
  exact vex_step (x_call_some hv0 (hargs m hA) (callAt_extOf hE hcall)) (callAt_io V.hf hcall) hA' hk

end turnkey_calls

/-! ## `unique:N` `Thash` lookup laws (card `thash-g-ixspec`)

`Find` on a hash with `unique:N` answers some row with the key, or `NULL`
exactly when none has it (`thash_find_nu`): the relation `FindNU`. -/

section findNU

variable {K : Type} [DecidableEq K]

/-- What `Find(k)` may answer over the rows `v`, keys `key`. -/
def FindNU (key : Nat → K) (v : List Nat) (k : K) (x : Option Nat) : Prop :=
  (x = none ↔ ∀ b ∈ v, key b ≠ k) ∧ ∀ b, x = some b → b ∈ v ∧ key b = k

theorem findNU_none_iff {key : Nat → K} {v : List Nat} {k : K} {x : Option Nat} (h : FindNU key v k x) :
    x = none ↔ ∀ b ∈ v, key b ≠ k := h.1

/-- After inserting a row with key `k`, `Find(k)` answers a row. -/
theorem findNU_ins_same {key : Nat → K} {v : List Nat} {q : Nat} {k : K} {x : Option Nat}
    (hq : key q = k) (h : FindNU key (q :: v) k x) : x ≠ none :=
  fun e => h.1.mp e q (List.mem_cons_self ..) hq

/-- Inserting a row with another key leaves whether `k` is found, and any row
found was already in. -/
theorem findNU_ins_other {key : Nat → K} {v : List Nat} {q : Nat} {k : K} {x : Option Nat}
    (hq : key q ≠ k) (h : FindNU key (q :: v) k x) : FindNU key v k x := by
  refine ⟨⟨fun e b hb => h.1.mp e b (List.mem_cons_of_mem _ hb), fun hn => h.1.mpr (fun b hb => ?_)⟩,
    fun b e => ?_⟩
  · rcases List.mem_cons.mp hb with rfl | hb
    · exact hq
    · exact hn b hb
  · obtain ⟨hb, hk⟩ := h.2 b e
    rcases List.mem_cons.mp hb with rfl | hb
    · exact absurd hk hq
    · exact ⟨hb, hk⟩

/-- The number of rows with key `k` rises by one when one with key `k` goes in. -/
theorem count_ins (key : Nat → K) (v : List Nat) (q : Nat) (k : K) :
    (q :: v).countP (fun b => decide (key b = k)) =
      v.countP (fun b => decide (key b = k)) + if key q = k then 1 else 0 := by
  by_cases h : key q = k <;> simp [List.countP_cons, h]

/-- … and falls by one when one with key `k` comes out. -/
theorem count_erase (key : Nat → K) {v : List Nat} {q : Nat} {k : K} (hq : q ∈ v) (hk : key q = k) :
    (v.erase q).countP (fun b => decide (key b = k)) + 1 = v.countP (fun b => decide (key b = k)) := by
  rw [(List.perm_cons_erase hq).countP_eq, List.countP_cons]
  simp [hk]

end findNU

/-! ## 5. `XrefMaybe`, `Unxref`, and indexed `Delete` at the `V.Abs` level -/

section view_xref

variable {p : Program} {V : VSch p}

/-- One index entry participating in a `V.Abs`-level `XrefMaybe` or `Unxref` call
on a row of element pool `t`. -/
structure VXref (V : VSch p) (t : Fin V.np) where
  x : XrefIx
  k : Fin V.ni
  o : Obj
  b : Bool
  pv : Option Obj
  hctx : V.ixc k = x.ix.ctx
  helem : V.elem k = t

/-- Pure database state after inserting row `b` into every index in `es` with `e.b = true`. -/
def VSch.xrefIns (V : VSch p) {t : Fin V.np} (s : State V.np V.ni) (b : Nat) :
    List (VXref V t) → State V.np V.ni
  | [] => s
  | e :: rest =>
    let s1 := if e.b then s.setIx e.k e.o ((V.ix e.k).insN (V.key s e.k) (s.ix e.k e.o) b) else s
    V.xrefIns s1 b rest

/-- Pure database state after removing row `b` from every index in `es` with `e.b = true`. -/
def VSch.unxrefRem (V : VSch p) {t : Fin V.np} (s : State V.np V.ni) (b : Nat) :
    List (VXref V t) → State V.np V.ni
  | [] => s
  | e :: rest =>
    let s1 := if e.b then s.setIx e.k e.o ((s.ix e.k e.o).erase b) else s
    V.unxrefRem s1 b rest

/-- Clear a list of `via` pointer fields on row `b` to `NULL`. -/
def State.clearVias {np ni : Nat} (s : State np ni) (b : Nat) : List Ident → State np ni
  | [] => s
  | v :: vs => (s.setVal (.row b) v .null).clearVias b vs

@[simp] theorem VSch.xrefIns_nil (V : VSch p) {t : Fin V.np} (s : State V.np V.ni) (b : Nat) :
    V.xrefIns (t := t) s b [] = s := rfl

@[simp] theorem VSch.unxrefRem_nil (V : VSch p) {t : Fin V.np} (s : State V.np V.ni) (b : Nat) :
    V.unxrefRem (t := t) s b [] = s := rfl

@[simp] theorem State.clearVias_nil {np ni : Nat} (s : State np ni) (b : Nat) :
    s.clearVias b [] = s := rfl

@[simp] theorem VSch.xrefIns_live (V : VSch p) {t : Fin V.np} (s : State V.np V.ni) (b : Nat) :
    ∀ (es : List (VXref V t)), (V.xrefIns s b es).live = s.live
  | [] => rfl
  | e :: rest => by
    simp only [VSch.xrefIns, V.xrefIns_live]
    cases e.b <;> simp

@[simp] theorem VSch.xrefIns_val (V : VSch p) {t : Fin V.np} (s : State V.np V.ni) (b : Nat) :
    ∀ (es : List (VXref V t)), (V.xrefIns s b es).val = s.val
  | [] => rfl
  | e :: rest => by
    simp only [VSch.xrefIns, V.xrefIns_val]
    cases e.b <;> simp

@[simp] theorem VSch.unxrefRem_live (V : VSch p) {t : Fin V.np} (s : State V.np V.ni) (b : Nat) :
    ∀ (es : List (VXref V t)), (V.unxrefRem s b es).live = s.live
  | [] => rfl
  | e :: rest => by
    simp only [VSch.unxrefRem, V.unxrefRem_live]
    cases e.b <;> simp

@[simp] theorem VSch.unxrefRem_free (V : VSch p) {t : Fin V.np} (s : State V.np V.ni) (b : Nat) :
    ∀ (es : List (VXref V t)), (V.unxrefRem s b es).free = s.free
  | [] => rfl
  | e :: rest => by
    simp only [VSch.unxrefRem, V.unxrefRem_free]
    cases e.b <;> simp

@[simp] theorem VSch.unxrefRem_val (V : VSch p) {t : Fin V.np} (s : State V.np V.ni) (b : Nat) :
    ∀ (es : List (VXref V t)), (V.unxrefRem s b es).val = s.val
  | [] => rfl
  | e :: rest => by
    simp only [VSch.unxrefRem, V.unxrefRem_val]
    cases e.b <;> simp

@[simp] theorem State.clearVias_live {np ni : Nat} (s : State np ni) (b : Nat) :
    ∀ (vs : List Ident), (s.clearVias b vs).live = s.live
  | [] => rfl
  | v :: vs => by simp only [State.clearVias, State.clearVias_live, State.setVal_live]

@[simp] theorem State.clearVias_free {np ni : Nat} (s : State np ni) (b : Nat) :
    ∀ (vs : List Ident), (s.clearVias b vs).free = s.free
  | [] => rfl
  | v :: vs => by simp only [State.clearVias, State.clearVias_free, State.setVal_free]

@[simp] theorem State.clearVias_ix {np ni : Nat} (s : State np ni) (b : Nat) :
    ∀ (vs : List Ident), (s.clearVias b vs).ix = s.ix
  | [] => rfl
  | v :: vs => by simp only [State.clearVias, State.clearVias_ix, State.setVal_ix]

theorem VSch.unxrefRem_ix_other (V : VSch p) {t : Fin V.np} (s : State V.np V.ni) (b : Nat) {k : Fin V.ni} (o : Obj) :
    ∀ (es : List (VXref V t)), (∀ e ∈ es, e.k ≠ k) → (V.unxrefRem s b es).ix k o = s.ix k o
  | [], _ => rfl
  | e :: rest, hne => by
    simp only [VSch.unxrefRem]
    rw [V.unxrefRem_ix_other _ b o rest (fun e' he' => hne e' (by simp [he']))]
    cases e.b
    · rfl
    · simp only [↓reduceIte]
      exact State.setIx_other_ix s (hne e (by simp)).symm e.o o _

theorem VSch.unxrefRem_not_mem (V : VSch p) {t : Fin V.np} {s : State V.np V.ni} {b : Nat} {k : Fin V.ni} :
    ∀ (es : List (VXref V t)), (∀ o', b ∉ s.ix k o') → ∀ o', b ∉ (V.unxrefRem s b es).ix k o'
  | [], hout, o' => hout o'
  | e :: rest, hout, o' => by
    simp only [VSch.unxrefRem]
    refine V.unxrefRem_not_mem rest (fun o'' => ?_) o'
    cases e.b
    · exact hout o''
    · simp only [↓reduceIte]
      by_cases hk : k = e.k
      · subst hk
        by_cases ho : o'' = e.o
        · subst ho; simp only [State.setIx_self]; exact fun hm => hout e.o (List.mem_of_mem_erase hm)
        · rw [State.setIx_other_own s e.k ho]; exact hout o''
      · rw [State.setIx_other_ix s hk]; exact hout o''

private theorem vxref_nodup_tail_ne {α : Type} {r : α × Nat} {rs : List (α × Nat)}
    (h : ((r :: rs).map (·.2)).Nodup) : ∀ r' ∈ rs, r.2 ≠ r'.2 := by
  intro r' hr' e
  rw [List.map_cons, List.nodup_cons] at h
  exact h.1 (e ▸ List.mem_map_of_mem hr')

/-- Step through `XrefMaybe`'s condition assignments (`_c<i> = x.cond`) on `m` (unchanged). -/
private theorem ex_vxref_conds {cc : Cl} {Q : CSubset.Store → Outcome → Prop} {as : List Stmt}
    {m : Mem} {b : Nat} {t : Fin V.np} :
    ∀ (rs : List (VXref V t × Nat)) (loc : Env),
      (rs.map (·.2)).Nodup → loc.get? "row" = some (.ptr (rowP b)) →
      (∀ r ∈ rs, Xref.condV m (rowP b) r.1.x.cond = some r.1.b) →
      (∀ r ∈ rs, (loc.get? (xk r.2 "c")).isSome) →
      (∀ loc', (∀ y, (∀ r ∈ rs, y ≠ xk r.2 "c") → loc'.get? y = loc.get? y) →
        (∀ r ∈ rs, loc'.get? (xk r.2 "c") = some (.bool r.1.b)) →
        Ex p cc as (m.toStore loc') Q) →
      Ex p cc (rs.map (fun r => set (lv (xk r.2 "c")) r.1.x.cond) ++ as) (m.toStore loc) Q
  | [], loc, _, _, _, _, k => k loc (fun _ _ => rfl) (fun _ h => by cases h)
  | r :: rs, loc, hnd, hrow, hc, hls, k => by
    simp only [List.map_cons, List.cons_append]
    obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp (hls r (by simp))
    refine ex_cons (x_set_var hv0 (Xref.ev_condV hrow _ (hc r (by simp)))) ?_
    have hnd' : (rs.map (·.2)).Nodup := (List.nodup_cons.mp (by simpa using hnd)).2
    have hrow' : (loc.set (xk r.2 "c") (.bool r.1.b)).get? "row" = some (.ptr (rowP b)) := by
      rw [Env.get?_set_ne _ (Xref.xc_ne_row r.2).symm]; exact hrow
    refine ex_vxref_conds rs _ hnd' hrow' (fun r' hr' => hc r' (by simp [hr']))
      (fun r' hr' => get?_set_isSome (hls r' (by simp [hr']))) (fun loc' hfr' hc' => k loc' ?_ ?_)
    · intro y hy
      rw [hfr' y (fun r' hr' => hy r' (by simp [hr'])), Env.get?_set_ne _ (hy r (by simp))]
    · intro r' hr'
      rcases List.mem_cons.mp hr' with rfl | hr'
      · rw [hfr' _ (fun r'' hr'' => by
          intro e; exact vxref_nodup_tail_ne hnd r'' hr'' (Xref.xk_inj (by decide) (by decide) e).1)]
        rw [Env.get?_set_self, hv0]; rfl
      · exact hc' r' hr'

/-- Step through `XrefMaybe`'s `via` reads and null-guard early returns on `m` (unchanged). -/
private theorem ex_vxref_vias {cc : Cl} {Q : CSubset.Store → Outcome → Prop} {as : List Stmt}
    {m : Mem} {b : Nat} {t : Fin V.np} :
    ∀ (rs : List (VXref V t × Nat)) (loc : Env),
      (rs.map (·.2)).Nodup → loc.get? "row" = some (.ptr (rowP b)) →
      (∀ r ∈ rs, loc.get? (xk r.2 "c") = some (.bool r.1.b)) →
      (∀ r ∈ rs, r.1.x.ix.ctx.glob = none →
        ∃ v, r.1.x.via = some v ∧ rdP m (rowP b) v = some (RbtreeC.encPtr (r.1.pv.map Obj.path))) →
      (∀ r ∈ rs, r.1.x.ix.ctx.glob = none → (loc.get? (xk r.2 "p")).isSome) →
      (∀ r ∈ rs, r.1.b = true → r.1.x.ix.ctx.glob = none → r.1.pv = some r.1.o) →
      (∀ loc', (∀ y, (∀ r ∈ rs, y ≠ xk r.2 "p") → loc'.get? y = loc.get? y) →
        (∀ r ∈ rs, r.1.b = true → r.1.x.ix.ctx.glob = none → loc'.get? (xk r.2 "p") = some (.ptr r.1.o.path)) →
        Ex p cc as (m.toStore loc') Q) →
      Ex p cc (rs.flatMap (fun r => match r.1.x.ix.ctx.glob, r.1.x.via with
        | none, some v =>
          [ set (lv (xk r.2 "p")) (rf "row" v)
          , when (land (rv (xk r.2 "c")) (isNull (xk r.2 "p") r.1.x.ix.ctx.owner)) [ret (bl false)] ]
        | _, _ => []) ++ as) (m.toStore loc) Q
  | [], loc, _, _, _, _, _, _, k => k loc (fun _ _ => rfl) (fun _ h => by cases h)
  | r :: rs, loc, hnd, hrow, hc, hvia, hls, hlive, k => by
    have hnd' : (rs.map (·.2)).Nodup := (List.nodup_cons.mp (by simpa using hnd)).2
    simp only [List.flatMap_cons, List.append_assoc]
    cases hg : r.1.x.ix.ctx.glob with
    | some g =>
      simp only [List.nil_append]
      exact ex_vxref_vias rs loc hnd' hrow (fun r' hr' => hc r' (by simp [hr']))
        (fun r' hr' => hvia r' (by simp [hr'])) (fun r' hr' => hls r' (by simp [hr']))
        (fun r' hr' => hlive r' (by simp [hr']))
        (fun loc' hfr' hp' => k loc' (fun y hy => hfr' y (fun r' hr' => hy r' (by simp [hr'])))
          (fun r' hr' hb hg' => by
            rcases List.mem_cons.mp hr' with rfl | hr'
            · rw [hg] at hg'; cases hg'
            · exact hp' r' hr' hb hg'))
    | none =>
      obtain ⟨v, hv, hrd⟩ := hvia r (by simp) hg
      simp only [hv, List.cons_append, List.nil_append]
      obtain ⟨p0, hp0⟩ := Option.isSome_iff_exists.mp (hls r (by simp) hg)
      refine ex_cons (x_set_var hp0 (ev_pq hrow hrd)) ?_
      have hrow1 : (loc.set (xk r.2 "p") (RbtreeC.encPtr (r.1.pv.map Obj.path))).get? "row" =
          some (.ptr (rowP b)) := by
        rw [Env.get?_set_ne _ (Xref.xp_ne_row r.2).symm]; exact hrow
      have hc1 : ∀ r' ∈ r :: rs, (loc.set (xk r.2 "p") (RbtreeC.encPtr (r.1.pv.map Obj.path))).get?
          (xk r'.2 "c") = some (.bool r'.1.b) := fun r' hr' => by
        rw [Env.get?_set_ne _ (Xref.xc_ne_xp r'.2 r.2)]; exact hc r' hr'
      have hp1 : (loc.set (xk r.2 "p") (RbtreeC.encPtr (r.1.pv.map Obj.path))).get? (xk r.2 "p") =
          some (RbtreeC.encPtr (r.1.pv.map Obj.path)) := by
        rw [Env.get?_set_self, hp0]; rfl
      have hguard : evalExpr (m.toStore (loc.set (xk r.2 "p") (RbtreeC.encPtr (r.1.pv.map Obj.path))))
          (land (rv (xk r.2 "c")) (isNull (xk r.2 "p") r.1.x.ix.ctx.owner)) = .ok (.bool false) := by
        cases hrb : r.1.b with
        | false =>
          have hcf := hc1 r (by simp); rw [hrb] at hcf
          exact ev_land_false (ev_var hcf)
        | true =>
          have hcf := hc1 r (by simp); rw [hrb] at hcf
          have hpv := hlive r (by simp) hrb hg
          have hp1' : (loc.set (xk r.2 "p") (RbtreeC.encPtr (r.1.pv.map Obj.path))).get? (xk r.2 "p") =
              some (.ptr r.1.o.path) := by simpa [hpv, RbtreeC.encPtr] using hp1
          exact ev_land_true (ev_var hcf)
            (ev_bin_ok (by decide) (by decide) (ev_var hp1') rfl rfl)
      refine ex_when hguard ?_
      simp only [Bool.false_eq_true, if_false, List.nil_append]
      refine ex_vxref_vias rs _ hnd' hrow1 (fun r' hr' => hc1 r' (by simp [hr']))
        (fun r' hr' => hvia r' (by simp [hr']))
        (fun r' hr' hg' => get?_set_isSome (hls r' (by simp [hr']) hg'))
        (fun r' hr' => hlive r' (by simp [hr']))
        (fun loc' hfr' hp' => k loc' ?_ ?_)
      · intro y hy
        rw [hfr' y (fun r' hr' => hy r' (by simp [hr'])), Env.get?_set_ne _ (hy r (by simp))]
      · intro r' hr' hb hg'
        rcases List.mem_cons.mp hr' with h_eq | hr'
        · subst h_eq
          rw [hfr' _ (fun r'' hr'' => by
            intro e; exact vxref_nodup_tail_ne hnd r'' hr'' (Xref.xk_inj (by decide) (by decide) e).1)]
          rw [hp1, hlive r' (by simp) hb hg']; rfl
        · exact hp' r' hr' hb hg'

/-- Step through `XrefMaybe`'s uniqueness checks (`Find` / `Get`) when every checked index fits,
leaving memory `m` unchanged. -/
private theorem ex_vxref_uniqs {D : Nat} {Q : CSubset.Store → Outcome → Prop} {as : List Stmt}
    {m : Mem} {s : State V.np V.ni} {F : Fin V.np → Obj → List Nat} {b : Nat} {t : Fin V.np}
    (elem : Ident) (hN : V.NamesOk) (hA : V.AbsF m s F) (hb : b ∈ V.allLive s t) :
    ∀ (rs : List (VXref V t × Nat)) (loc : Env),
      (rs.map (·.2)).Nodup → loc.get? "row" = some (.ptr (rowP b)) →
      (∀ r ∈ rs, loc.get? (xk r.2 "c") = some (.bool r.1.b)) →
      (∀ r ∈ rs, r.1.b = true → r.1.x.ix.ctx.glob = none → loc.get? (xk r.2 "p") = some (.ptr r.1.o.path)) →
      (∀ r ∈ rs, r.1.x.fitCall?.isSome → (loc.get? (xk r.2 "f")).isSome) →
      (∀ r ∈ rs, r.1.b = true → V.Owner s r.1.k r.1.o ∧ (∀ o', b ∉ s.ix r.1.k o') ∧
        (V.spec s r.1.k).Fit m r.1.o.path (V.viewOf s r.1.k r.1.o) (rowP b) ∧
        (V.spec s r.1.k).kFind ≤ D ∧
        r.1.x.uniq = (V.spec s r.1.k).uniqKey ∧
        r.1.x.uniqStr = (V.spec s r.1.k).uniqStr ∧
        (r.1.x.ix.field.reftype == .Ptr) = (V.spec s r.1.k).getChk) →
      (∀ loc', (∀ y, (∀ r ∈ rs, y ≠ xk r.2 "f") → loc'.get? y = loc.get? y) →
        Ex p (cl p (D + 1)) as (m.toStore loc') Q) →
      Ex p (cl p (D + 1)) (rs.flatMap (fun r => match r.1.x.fitCall? with
        | some (op, args) =>
          [ when (rv (xk r.2 "c"))
            [ callTo (xk r.2 "f") (r.1.x.ix.ctx.fn op) (parArgs r.1.x r.2 ++ args)
            , when (land (notNull (xk r.2 "f") elem) (ne (rv (xk r.2 "f")) (rv "row"))) [ret (bl false)] ] ]
        | none => []) ++ as) (m.toStore loc) Q
  | [], loc, _, _, _, _, _, _, k => k loc (fun _ _ => rfl)
  | r :: rs, loc, hnd, hrow, hc, hp, hls, hok, k => by
    have hnd' : (rs.map (·.2)).Nodup := (List.nodup_cons.mp (by simpa using hnd)).2
    simp only [List.flatMap_cons, List.append_assoc]
    cases hfc : r.1.x.fitCall? with
    | none =>
      simp only [List.nil_append]
      exact ex_vxref_uniqs elem hN hA hb rs loc hnd' hrow
        (fun r' hr' => hc r' (by simp [hr'])) (fun r' hr' => hp r' (by simp [hr']))
        (fun r' hr' => hls r' (by simp [hr'])) (fun r' hr' => hok r' (by simp [hr']))
        (fun loc' hfr' => k loc' (fun y hy => hfr' y (fun r' hr' => hy r' (by simp [hr']))))
    | some oa =>
      obtain ⟨op, args⟩ := oa
      simp only [List.cons_append, List.nil_append]
      refine ex_when (ev_var (hc r (by simp))) ?_
      cases hrb : r.1.b with
      | false =>
        simp only [Bool.false_eq_true, if_false, List.nil_append]
        exact ex_vxref_uniqs elem hN hA hb rs loc hnd' hrow
          (fun r' hr' => hc r' (by simp [hr'])) (fun r' hr' => hp r' (by simp [hr']))
          (fun r' hr' => hls r' (by simp [hr'])) (fun r' hr' => hok r' (by simp [hr']))
          (fun loc' hfr' => k loc' (fun y hy => hfr' y (fun r' hr' => hy r' (by simp [hr']))))
      | true =>
        simp only [if_true, List.cons_append, List.nil_append]
        obtain ⟨ho, hout, hfit, hdep, huniq, hustr, hptr⟩ := hok r (by simp) hrb
        have hownV : OwnerAt (V.ixc r.1.k) r.1.o.path := V.ownerAt hN ho
        have hown : OwnerAt r.1.x.ix.ctx r.1.o.path := by rw [← r.1.hctx]; exact hownV
        have hrep := hA.rep r.1.k r.1.o ho
        have hb_e : b ∈ V.allLive s (V.elem r.1.k) := by rw [r.1.helem]; exact hb
        have hrdy : (V.spec s r.1.k).Ready m r.1.o.path (V.viewOf s r.1.k r.1.o) (rowP b) :=
          ((V.ix r.1.k).ready_tv _ _ _ _ _).mpr (hA.ready r.1.k b hb_e hout)
        obtain ⟨f0, hf0⟩ := Option.isSome_iff_exists.mp (hls r (by simp) (by rw [hfc]; rfl))
        have hcall_res : ∃ vs w, (parArgs r.1.x r.2 ++ args).mapM (evalExpr (m.toStore loc)) = .ok vs ∧
            callAt p D m (r.1.x.ix.ctx.fn op) vs = .ok (m, some w) ∧ (w = .null ∨ w = .ptr (rowP b)) := by
          unfold XrefIx.fitCall? at hfc
          cases hu : r.1.x.uniq with
          | some key =>
            rw [hu] at hfc; cases hfc
            have hkey : (V.spec s r.1.k).uniqKey = some key := huniq.symm.trans hu
            obtain ⟨kv, w, hev, hcall, hiff, _⟩ := (V.spec s r.1.k).find (D - (V.spec s r.1.k).kFind)
              hkey hownV hrep hrdy
            rw [Nat.sub_add_cancel hdep, r.1.hctx] at hcall
            rw [← hustr] at hev
            exact ⟨_, w, Xref.parArgs_eval_e hown (hp r (by simp) hrb) (hev loc hrow), hcall, hiff.mpr hfit⟩
          | none =>
            rw [hu] at hfc
            cases hp' : (r.1.x.ix.field.reftype == .Ptr) with
            | false => rw [hp'] at hfc; cases hfc
            | true =>
              rw [hp'] at hfc; cases hfc
              have hgc : (V.spec s r.1.k).getChk = true := hptr.symm.trans hp'
              obtain ⟨w, hcall, hiff, _⟩ := (V.spec s r.1.k).get (D - (V.spec s r.1.k).kFind)
                hgc hownV hrep hrdy
              rw [Nat.sub_add_cancel hdep, r.1.hctx] at hcall
              have hargs : (parArgs r.1.x r.2 ++ []).mapM (evalExpr (m.toStore loc)) =
                  .ok (argsV r.1.x.ix.ctx r.1.o.path) := by
                simpa using Xref.parArgs_eval_nil (m := m) (hp r (by simp) hrb)
              exact ⟨_, w, hargs, hcall, hiff.mpr hfit⟩
        obtain ⟨vs, w, hvs, hcall, hw⟩ := hcall_res
        refine ex_cons (x_call_some hf0 hvs hcall) ?_
        have hfr1 : ∀ y, y ≠ xk r.2 "f" → (loc.set (xk r.2 "f") w).get? y = loc.get? y :=
          fun y hy => Env.get?_set_ne _ hy _
        have hrow1 : (loc.set (xk r.2 "f") w).get? "row" = some (.ptr (rowP b)) := by
          rw [hfr1 _ (Xref.xf_ne_row r.2).symm]; exact hrow
        have hf1 : (loc.set (xk r.2 "f") w).get? (xk r.2 "f") = some w := by
          rw [Env.get?_set_self, hf0]; rfl
        have hguard : evalExpr (m.toStore (loc.set (xk r.2 "f") w))
            (land (notNull (xk r.2 "f") elem) (ne (rv (xk r.2 "f")) (rv "row"))) = .ok (.bool false) := by
          rcases hw with rfl | rfl
          · exact ev_land_false (ev_bin_ok (by decide) (by decide) (ev_var hf1) rfl rfl)
          · exact ev_land_true (ev_bin_ok (by decide) (by decide) (ev_var hf1) rfl rfl)
              (ev_bin_ok (by decide) (by decide) (ev_var hf1) (ev_var hrow1) (by simp [evalBin]))
        refine ex_when hguard ?_
        simp only [Bool.false_eq_true, if_false, List.nil_append]
        refine ex_vxref_uniqs elem hN hA hb rs _ hnd' hrow1
          (fun r' hr' => by rw [hfr1 _ (Xref.xf_ne_c r.2 r'.2).symm]; exact hc r' (by simp [hr']))
          (fun r' hr' hb' hg' => by rw [hfr1 _ (Xref.xf_ne_p r.2 r'.2).symm]; exact hp r' (by simp [hr']) hb' hg')
          (fun r' hr' hu' => get?_set_isSome (hls r' (by simp [hr']) hu'))
          (fun r' hr' => hok r' (by simp [hr']))
          (fun loc' hfr' => k loc' (fun y hy => by
            rw [hfr' y (fun r' hr' => hy r' (by simp [hr'])), hfr1 y (hy r (by simp))]))

/-- Step through `XrefMaybe`'s inserts on `V.AbsF`, using `ix_insert_exact` for each index. -/
private theorem ex_vxref_ins {D : Nat} {Q : CSubset.Store → Outcome → Prop} {as : List Stmt}
    {b : Nat} {t : Fin V.np} (hN : V.NamesOk) :
    ∀ (rs : List (VXref V t × Nat)) (m : Mem) (s : State V.np V.ni) (F : Fin V.np → Obj → List Nat) (loc : Env),
      V.AbsF m s F → b ∈ V.allLive s t →
      (rs.map (fun r => r.1.k)).Nodup →
      loc.get? "row" = some (.ptr (rowP b)) →
      loc.get? "_ok" = some (.bool true) →
      (∀ r ∈ rs, loc.get? (xk r.2 "c") = some (.bool r.1.b)) →
      (∀ r ∈ rs, r.1.b = true → r.1.x.ix.ctx.glob = none → loc.get? (xk r.2 "p") = some (.ptr r.1.o.path)) →
      (∀ r ∈ rs, (V.spec s r.1.k).insRet.isSome → (loc.get? "_t").isSome) →
      (∀ r ∈ rs, insertOp r.1.x.ix.field.reftype = some ((V.spec s r.1.k).insOp, (V.spec s r.1.k).insRet.isSome) ∧
        ((V.spec s r.1.k).insRet = none ∨ (V.spec s r.1.k).insRet = some (.bool true))) →
      (∀ r ∈ rs, r.1.b = true → V.Owner s r.1.k r.1.o ∧ (∀ o', b ∉ s.ix r.1.k o') ∧
        (∀ m' s', V.Abs m' s' → s'.live = s.live → s'.val = s.val → s'.ix r.1.k r.1.o = s.ix r.1.k r.1.o →
          (V.spec s' r.1.k).Fit m' r.1.o.path (V.viewOf s' r.1.k r.1.o) (rowP b)) ∧
        (V.ix r.1.k).okBound (s.ix r.1.k r.1.o).length ∧
        ((s.ix r.1.k r.1.o).length + 1 ≤ s.cap r.1.k r.1.o ∨ (V.ix r.1.k).noGrow = true ∨
          ∃ c, (V.ix r.1.k).roomC = some c ∧ (s.ix r.1.k r.1.o).length + 1 ≤ c) ∧
        (V.ix r.1.k).kIns ≤ D) →
      (∀ m' loc', V.AbsF m' (V.xrefIns s b (rs.map (·.1))) F →
        loc'.get? "_ok" = some (.bool true) →
        Ex p (cl p (D + 1)) as (m'.toStore loc') Q) →
      Ex p (cl p (D + 1)) (rs.flatMap (fun r => Xref.insStmt r.1.x r.2) ++ as) (m.toStore loc) Q
  | [], m, s, F, loc, hA, _, _, _, hok, _, _, _, _, _, k => k m loc hA hok
  | r :: rs, m, s, F, loc, hA, hb, hnd, hrow, hok, hc, hp, ht, hop, hins, k => by
    obtain ⟨hk_not, hnd'⟩ := List.nodup_cons.mp hnd
    have hkne : ∀ r' ∈ rs, r'.1.k ≠ r.1.k := fun r' hr' e =>
      hk_not (by simpa [e] using List.mem_map_of_mem (f := fun r => r.1.k) hr')
    simp only [List.flatMap_cons, List.append_assoc]
    obtain ⟨hopr, hretr⟩ := hop r (by simp)
    rw [Xref.insStmt_eq hopr]
    cases hrb : r.1.b with
    | false =>
      have hcf := hc r (by simp); rw [hrb] at hcf
      cases (V.spec s r.1.k).insRet.isSome <;>
        (simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append];
         refine ex_when (ev_var hcf) ?_;
         simp only [Bool.false_eq_true, if_false, List.nil_append];
         exact ex_vxref_ins hN rs m s F loc hA hb hnd' hrow hok
           (fun r' hr' => hc r' (by simp [hr'])) (fun r' hr' => hp r' (by simp [hr']))
           (fun r' hr' => ht r' (by simp [hr'])) (fun r' hr' => hop r' (by simp [hr']))
           (fun r' hr' => hins r' (by simp [hr'])) (by simpa [VSch.xrefIns, hrb] using k))
    | true =>
      have hct := hc r (by simp); rw [hrb] at hct
      obtain ⟨ho, hout, hfit, hlen, hroom, hdep⟩ := hins r (by simp) hrb
      have hb_e : b ∈ V.allLive s (V.elem r.1.k) := by rw [r.1.helem]; exact hb
      obtain ⟨m1, hcall, hA1⟩ := ix_insert_exact hN hA ho hb_e hout
        (hfit m s ⟨F, hA⟩ rfl rfl rfl) hlen hroom (D - (V.ix r.1.k).kIns)
      have hfn : (V.ixc r.1.k).fn (V.spec s r.1.k).insOp = r.1.x.ix.ctx.fn (V.spec s r.1.k).insOp :=
        congrArg (fun c => FieldCtx.fn c (V.spec s r.1.k).insOp) r.1.hctx
      have harg' : argsV (V.ixc r.1.k) r.1.o.path = argsV r.1.x.ix.ctx r.1.o.path :=
        congrArg (fun c => argsV c r.1.o.path) r.1.hctx
      rw [Nat.sub_add_cancel hdep, hfn, harg'] at hcall
      have hown : OwnerAt r.1.x.ix.ctx r.1.o.path := by rw [← r.1.hctx]; exact V.ownerAt hN ho
      have hargs := Xref.parArgs_eval (m := m) hown (hp r (by simp) hrb) hrow
      let s1 := s.setIx r.1.k r.1.o ((V.ix r.1.k).insN (V.key s r.1.k) (s.ix r.1.k r.1.o) b)
      have hkeep_ins : ∀ r' ∈ rs, r'.1.b = true → V.Owner s1 r'.1.k r'.1.o ∧ (∀ o', b ∉ s1.ix r'.1.k o') ∧
          (∀ m' s', V.Abs m' s' → s'.live = s1.live → s'.val = s1.val → s'.ix r'.1.k r'.1.o = s1.ix r'.1.k r'.1.o →
            (V.spec s' r'.1.k).Fit m' r'.1.o.path (V.viewOf s' r'.1.k r'.1.o) (rowP b)) ∧
          (V.ix r'.1.k).okBound (s1.ix r'.1.k r'.1.o).length ∧
          ((s1.ix r'.1.k r'.1.o).length + 1 ≤ s1.cap r'.1.k r'.1.o ∨ (V.ix r'.1.k).noGrow = true ∨
            ∃ c, (V.ix r'.1.k).roomC = some c ∧ (s1.ix r'.1.k r'.1.o).length + 1 ≤ c) ∧
          (V.ix r'.1.k).kIns ≤ D := by
        intro r' hr' hrb'
        obtain ⟨ho', hout', hfit', hlen', hroom', hdep'⟩ := hins r' (by simp [hr']) hrb'
        have hne := hkne r' hr'
        have hix' : ∀ o', s1.ix r'.1.k o' = s.ix r'.1.k o' := fun o' => State.setIx_other_ix s hne r.1.o o' _
        have hcap' : s1.cap r'.1.k r'.1.o = s.cap r'.1.k r'.1.o := by simp [s1]
        refine ⟨ho', fun o' => by rw [hix']; exact hout' o',
          fun m' s' hA' hl' hv' hi' => hfit' m' s' hA' hl' hv' (hi'.trans (hix' r'.1.o)),
          by rw [hix']; exact hlen', by rw [hix', hcap']; exact hroom', hdep'⟩
      rcases hretr with hret0 | hretT
      · simp only [hret0, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
        rw [hret0] at hcall
        refine ex_when (ev_var hct) ?_
        simp only [if_true, List.cons_append, List.nil_append]
        refine ex_cons (x_call_none hargs hcall) ?_
        exact ex_vxref_ins hN rs m1 s1 F loc hA1 hb hnd' hrow hok
          (fun r' hr' => hc r' (by simp [hr'])) (fun r' hr' => hp r' (by simp [hr']))
          (fun r' hr' => ht r' (by simp [hr'])) (fun r' hr' => hop r' (by simp [hr']))
          hkeep_ins (by simpa [VSch.xrefIns, hrb, s1] using k)
      · simp only [hretT, Option.isSome_some, ↓reduceIte, List.cons_append, List.nil_append]
        rw [hretT] at hcall
        obtain ⟨t0, ht0⟩ := Option.isSome_iff_exists.mp (ht r (by simp) (by rw [hretT]; rfl))
        refine ex_when (ev_var hct) ?_
        simp only [if_true, List.cons_append, List.nil_append]
        refine ex_cons (x_call_some ht0 hargs hcall) ?_
        have ht1 : (loc.set "_t" (.bool true)).get? "_t" = some (.bool true) := by rw [Env.get?_set_self, ht0]; rfl
        have hok1 : (loc.set "_t" (.bool true)).get? "_ok" = some (.bool true) := by
          rw [Env.get?_set_ne _ (by decide)]; exact hok
        refine ex_cons (x_set_var hok1 (ev_land_true (ev_var hok1) (ev_var ht1))) ?_
        have hok2 : ((loc.set "_t" (.bool true)).set "_ok" (.bool true)).get? "_ok" = some (.bool true) := by
          rw [Env.get?_set_self, hok1]; rfl
        have hrow2 : ((loc.set "_t" (.bool true)).set "_ok" (.bool true)).get? "row" = some (.ptr (rowP b)) := by
          rw [Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide)]; exact hrow
        refine ex_vxref_ins hN rs m1 s1 F _ hA1 hb hnd' hrow2 hok2
          (fun r' hr' => by
            rw [Env.get?_set_ne _ (Xref.xc_ne_ok r'.2), Env.get?_set_ne _ (Xref.xc_ne_t r'.2)]
            exact hc r' (by simp [hr']))
          (fun r' hr' hb' hg' => by
            rw [Env.get?_set_ne _ (Xref.xp_ne_ok r'.2), Env.get?_set_ne _ (Xref.xp_ne_t r'.2)]
            exact hp r' (by simp [hr']) hb' hg')
          (fun r' hr' _ => by
            rw [Env.get?_set_ne _ (by decide), ht1]; rfl)
          (fun r' hr' => hop r' (by simp [hr']))
          hkeep_ins (by simpa [VSch.xrefIns, hrb, s1] using k)

/-- **`<Elem>_XrefMaybe(row)` lifted to `V.Abs` (success case, returning `true`).**
Inserts live row `b` of pool `t` into every index in `es` whose condition holds (`e.b = true`),
using each index kind's exact length bound `(V.ix e.k).okBound`. -/
theorem xrefMaybe_callAt (hN : V.NamesOk) {m : Mem} {s : State V.np V.ni} (hA : V.Abs m s)
    {elem : Ident} {t : Fin V.np} {es : List (VXref V t)} {b D : Nat}
    (hb : b ∈ V.allLive s t)
    (hlk : lookupFun p s!"{elem}_XrefMaybe" = .ok (xrefMaybeDef elem (es.map (·.x))))
    (hnd : (es.map (·.k)).Nodup)
    (hcond : ∀ e ∈ es, Xref.condV m (rowP b) e.x.cond = some e.b)
    (hvia : ∀ e ∈ es, e.x.ix.ctx.glob = none →
      ∃ v, e.x.via = some v ∧ v ∈ V.rowVals t ∧ s.val (.row b) v = RbtreeC.encPtr (e.pv.map Obj.path))
    (hlive : ∀ e ∈ es, e.b = true → e.x.ix.ctx.glob = none → e.pv = some e.o)
    (hop : ∀ e ∈ es, insertOp e.x.ix.field.reftype = some ((V.spec s e.k).insOp, (V.spec s e.k).insRet.isSome) ∧
      ((V.spec s e.k).insRet = none ∨ (V.spec s e.k).insRet = some (.bool true)))
    (hmeta : ∀ e ∈ es, e.b = true → V.Owner s e.k e.o ∧ (∀ o', b ∉ s.ix e.k o') ∧
      (∀ m' s', V.Abs m' s' → s'.live = s.live → s'.val = s.val → s'.ix e.k e.o = s.ix e.k e.o →
        (V.spec s' e.k).Fit m' e.o.path (V.viewOf s' e.k e.o) (rowP b)) ∧
      (V.ix e.k).okBound (s.ix e.k e.o).length ∧
      ((s.ix e.k e.o).length + 1 ≤ s.cap e.k e.o ∨ (V.ix e.k).noGrow = true ∨
        ∃ c, (V.ix e.k).roomC = some c ∧ (s.ix e.k e.o).length + 1 ≤ c) ∧
      (V.ix e.k).kIns ≤ D ∧ (V.spec s e.k).kFind ≤ D ∧
      e.x.uniq = (V.spec s e.k).uniqKey ∧ e.x.uniqStr = (V.spec s e.k).uniqStr ∧
      (e.x.ix.field.reftype == .Ptr) = (V.spec s e.k).getChk) :
    ∃ m', callAt p (D + 1) m s!"{elem}_XrefMaybe" [.ptr (rowP b)] = .ok (m', some (.bool true)) ∧
      V.Abs m' (V.xrefIns s b es) := by
  obtain ⟨F, hAF⟩ := hA
  have hfr := Xref.xrefMaybe_frame (m := m) (q := rowP b) elem (es.map (·.x))
  have hbody : (xrefMaybeDef elem (es.map (·.x))).body = blk (
      [set (lv "_ok") (bl true)] ++
      es.zipIdx.map (fun r => set (lv (xk r.2 "c")) r.1.x.cond) ++
      es.zipIdx.flatMap (fun r => match r.1.x.ix.ctx.glob, r.1.x.via with
        | none, some v =>
          [ set (lv (xk r.2 "p")) (rf "row" v)
          , when (land (rv (xk r.2 "c")) (isNull (xk r.2 "p") r.1.x.ix.ctx.owner)) [ret (bl false)] ]
        | _, _ => []) ++
      es.zipIdx.flatMap (fun r => match r.1.x.fitCall? with
        | some (op, args) =>
          [ when (rv (xk r.2 "c"))
            [ callTo (xk r.2 "f") (r.1.x.ix.ctx.fn op) (parArgs r.1.x r.2 ++ args)
            , when (land (notNull (xk r.2 "f") elem) (ne (rv (xk r.2 "f")) (rv "row"))) [ret (bl false)] ] ]
        | none => []) ++
      es.zipIdx.flatMap (fun r => Xref.insStmt r.1.x r.2) ++
      [ret (rv "_ok")]) := by
    simp only [xrefMaybeDef, List.zipIdx_map, List.map_map, List.flatMap_map]
    rfl
  have hfst : es.zipIdx.map (·.1) = es := List.zipIdx_map_fst 0 es
  have hmem : ∀ r ∈ es.zipIdx, r.1 ∈ es := fun r hr => hfst ▸ List.mem_map_of_mem hr
  have hnd2 : (es.zipIdx.map (·.2)).Nodup := by simp [List.nodup_range']
  have hzx : ∀ r ∈ es.zipIdx, (r.1.x, r.2) ∈ (es.map (·.x)).zipIdx := fun r hr => by
    rw [List.zipIdx_map]; exact List.mem_map_of_mem (f := Prod.map (·.x) id) hr
  obtain ⟨nok, nc, np, nt, nf⟩ := Xref.xrefMaybe_names elem (es.map (·.x))
  generalize hL : (xrefMaybeDef elem (es.map (·.x))).locals = ls at nok nc np nt nf hfr
  have hget : ∀ y, y ∈ ls.map (·.name) → (Env.get? ([("row", Value.ptr (rowP b))] ++ nlv ls) y).isSome :=
    fun y hy => Xref.get?_append_isSome _ _ (Xref.nlv_isSome ls hy)
  obtain ⟨m', w, hc, rfl, hAF'⟩ := callAt_some (d := D + 1)
    (P := fun m' w => w = .bool true ∧ V.AbsF m' (V.xrefIns s b es) F) hlk hfr hbody (by
      simp only [List.append_assoc, List.singleton_append]
      obtain ⟨ok0, hok0⟩ := Option.isSome_iff_exists.mp (hget _ nok)
      refine ex_cons (x_set_var hok0 (rfl : evalExpr _ (bl true) = .ok (.bool true))) ?_
      generalize hl1 : Env.set (("row", Value.ptr (rowP b)) :: nlv ls) "_ok" (.bool true) = loc1
      have h1 : ∀ y, y ≠ "_ok" → loc1.get? y = Env.get? ([("row", Value.ptr (rowP b))] ++ nlv ls) y :=
        fun y hy => by rw [← hl1, Env.get?_set_ne _ hy]; rfl
      have hrow1 : loc1.get? "row" = some (.ptr (rowP b)) := by rw [h1 _ (by decide)]; rfl
      have hok1 : loc1.get? "_ok" = some (.bool true) := by
        rw [← hl1, Env.get?_set_self]; simpa using congrArg (Option.map (fun _ => Value.bool true)) hok0
      refine ex_vxref_conds es.zipIdx loc1 hnd2 hrow1 (fun r hr => hcond r.1 (hmem r hr))
        (fun r hr => by rw [h1 _ (Xref.xc_ne_ok r.2)]; exact hget _ (nc _ _ (hzx r hr))) ?_
      intro loc2 hfr2 hc2
      have hrow2 : loc2.get? "row" = some (.ptr (rowP b)) := by
        rw [hfr2 _ (fun r _ => (Xref.xc_ne_row r.2).symm)]; exact hrow1
      refine ex_vxref_vias es.zipIdx loc2 hnd2 hrow2 hc2
        (fun r hr hg => by
          obtain ⟨v, hv, hrv, hval⟩ := hvia r.1 (hmem r hr) hg
          exact ⟨v, hv, by simpa [Obj.path, hval] using field_read hAF (y := .row b) ⟨t, hb, hrv⟩⟩)
        (fun r hr hg => by
          rw [hfr2 _ (fun r' _ => (Xref.xc_ne_xp r'.2 r.2).symm), h1 _ (Xref.xp_ne_ok r.2)]
          exact hget _ (np _ _ (hzx r hr) hg))
        (fun r hr => hlive r.1 (hmem r hr)) ?_
      intro loc3 hfr3 hp3
      have hrow3 : loc3.get? "row" = some (.ptr (rowP b)) := by
        rw [hfr3 _ (fun r _ => (Xref.xp_ne_row r.2).symm)]; exact hrow2
      have hc3 : ∀ r ∈ es.zipIdx, loc3.get? (xk r.2 "c") = some (.bool r.1.b) := fun r hr => by
        rw [hfr3 _ (fun r' _ => Xref.xc_ne_xp r.2 r'.2)]; exact hc2 r hr
      have hkeep3 : ∀ y, y ≠ "_ok" → (∀ k, y ≠ xk k "c") → (∀ k, y ≠ xk k "p") →
          loc3.get? y = Env.get? ([("row", Value.ptr (rowP b))] ++ nlv ls) y := fun y h0 hc' hp' => by
        rw [hfr3 y (fun r _ => hp' r.2), hfr2 y (fun r _ => hc' r.2), h1 y h0]
      refine ex_vxref_uniqs elem hN hAF hb es.zipIdx loc3 hnd2 hrow3 hc3 hp3
        (fun r hr hu => by
          rw [hkeep3 _ (Xref.xf_ne_ok r.2) (fun k => Xref.xf_ne_c r.2 k) (fun k => Xref.xf_ne_p r.2 k)]
          exact hget _ (nf _ _ (hzx r hr) hu))
        (fun r hr hrb => by
          have hm := hmeta r.1 (hmem r hr) hrb
          exact ⟨hm.1, hm.2.1, hm.2.2.1 m s ⟨F, hAF⟩ rfl rfl rfl,
            hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2⟩) ?_
      intro loc4 hfr4
      have hkeep4 : ∀ y, (∀ k, y ≠ xk k "f") → loc4.get? y = loc3.get? y := fun y hy => hfr4 y (fun r _ => hy r.2)
      have hrow4 : loc4.get? "row" = some (.ptr (rowP b)) := by
        rw [hkeep4 _ (fun k => (Xref.xf_ne_row k).symm)]; exact hrow3
      have hok4 : loc4.get? "_ok" = some (.bool true) := by
        rw [hkeep4 _ (fun k => (Xref.xf_ne_ok k).symm), hfr3 _ (fun r _ => (Xref.xp_ne_ok r.2).symm),
          hfr2 _ (fun r _ => (Xref.xc_ne_ok r.2).symm)]; exact hok1
      have hndk : (es.zipIdx.map (fun r => r.1.k)).Nodup := by
        have : es.zipIdx.map (fun r => r.1.k) = (es.zipIdx.map (·.1)).map (·.k) := (List.map_map ..).symm
        rw [this, hfst]; exact hnd
      refine ex_vxref_ins hN es.zipIdx m s F loc4 hAF hb hndk hrow4 hok4
        (fun r hr => by rw [hkeep4 _ (fun k => (Xref.xf_ne_c k r.2).symm)]; exact hc3 r hr)
        (fun r hr hrb hg => by rw [hkeep4 _ (fun k => (Xref.xf_ne_p k r.2).symm)]; exact hp3 r hr hrb hg)
        (fun r hr hrt => by
          rw [hkeep4 _ (fun k => (Xref.xf_ne_t k).symm),
            hkeep3 _ (by decide) (fun k => (Xref.xc_ne_t k).symm) (fun k => (Xref.xp_ne_t k).symm)]
          have hrt' : r.1.x.ix.field.reftype = .Thash ∨ r.1.x.ix.field.reftype = .Ptr := by
            have h1' := (hop r.1 (hmem r hr)).1
            rw [hrt] at h1'
            revert h1'; cases r.1.x.ix.field.reftype <;> simp [insertOp]
          exact hget _ (nt r.1.x (List.mem_map_of_mem (hmem r hr)) hrt'))
        (fun r hr => hop r.1 (hmem r hr))
        (fun r hr hrb => by
          have hm := hmeta r.1 (hmem r hr) hrb
          exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1⟩) ?_
      intro m' loc' hA' hok'
      rw [hfst] at hA'
      exact ex_ret (x_ret_some (ev_var hok')) ⟨.bool true, rfl, rfl, hA'⟩)
  exact ⟨m', hc, F, hAF'⟩

/-- Step through `Unxref`'s removals on `V.AbsF`, calling `ix_remove` for each index `b` is in
and skipping each index `b` is not in. -/
private theorem ex_vunxref_rems {D : Nat} {Q : CSubset.Store → Outcome → Prop} {as : List Stmt}
    {b : Nat} {t : Fin V.np} (hN : V.NamesOk) :
    ∀ (rs : List (VXref V t × Nat)) (m : Mem) (s : State V.np V.ni) (F : Fin V.np → Obj → List Nat) (loc : Env),
      V.AbsF m s F → b ∈ V.allLive s t →
      (rs.map (fun r => r.1.k)).Nodup →
      loc.get? "row" = some (.ptr (rowP b)) →
      (∀ r ∈ rs, r.1.x.ix.ctx.glob = none → (loc.get? (xk r.2 "p")).isSome) →
      (∀ r ∈ rs, r.1.x.ix.ctx.glob = none →
        ∃ v, r.1.x.via = some v ∧ v ∈ V.rowVals t ∧ s.val (.row b) v = RbtreeC.encPtr (r.1.pv.map Obj.path)) →
      (∀ r ∈ rs, r.1.b = true → V.Owner s r.1.k r.1.o ∧ b ∈ s.ix r.1.k r.1.o ∧
        (r.1.x.ix.ctx.glob = none → r.1.pv = some r.1.o) ∧ (V.ix r.1.k).kRem ≤ D) →
      (∀ r ∈ rs, r.1.b = false → ∀ o', b ∉ s.ix r.1.k o') →
      (∀ m' loc', V.AbsF m' (V.unxrefRem s b (rs.map (·.1))) F →
        loc'.get? "row" = some (.ptr (rowP b)) →
        Ex p (cl p (D + 1)) as (m'.toStore loc') Q) →
      Ex p (cl p (D + 1)) (rs.flatMap (fun r => Xref.remStmt r.1.x r.2) ++ as) (m.toStore loc) Q
  | [], m, s, F, loc, hA, _, _, hrow, _, _, _, _, k => k m loc hA hrow
  | r :: rs, m, s, F, loc, hA, hb, hnd, hrow, hls, hvia, hin, hout, k => by
    obtain ⟨hk_not, hnd'⟩ := List.nodup_cons.mp hnd
    have hkne : ∀ r' ∈ rs, r'.1.k ≠ r.1.k := fun r' hr' e =>
      hk_not (by simpa [e] using List.mem_map_of_mem (f := fun r => r.1.k) hr')
    simp only [List.flatMap_cons, List.append_assoc]
    have hflag : rdP m (rowP b) (r.1.x.ix.ctx.xfN "in") = some (.bool r.1.b) := by
      cases hrb : r.1.b with
      | true =>
        obtain ⟨ho, hmem, _, _⟩ := hin r (by simp) hrb
        have hfl := (V.spec s r.1.k).memFlag (hA.rep r.1.k r.1.o ho)
          (((V.ix r.1.k).mem_tv _ _ _).mpr (mem_map_rowP.mpr hmem))
        rwa [r.1.hctx] at hfl
      | false =>
        have hno := hout r (by simp) hrb
        have hb_e : b ∈ V.allLive s (V.elem r.1.k) := by rw [r.1.helem]; exact hb
        have hfl := (V.spec s r.1.k).readyFlag
          (((V.ix r.1.k).ready_tv _ _ (rowP b) [] _).mpr (hA.ready r.1.k b hb_e hno))
        rwa [r.1.hctx] at hfl
    have hdo : ∀ loc1, loc1.get? "row" = some (.ptr (rowP b)) →
        (r.1.x.ix.ctx.glob = none → loc1.get? (xk r.2 "p") = some (.ptr r.1.o.path)) →
        (∀ r' ∈ rs, r'.1.x.ix.ctx.glob = none → (loc1.get? (xk r'.2 "p")).isSome) →
        r.1.b = true →
        Ex p (cl p (D + 1)) (call (r.1.x.ix.ctx.fn "Remove") (parArgs r.1.x r.2 ++ [rv "row"]) ::
            (rs.flatMap (fun r' => Xref.remStmt r'.1.x r'.2) ++ as)) (m.toStore loc1) Q := by
      intro loc1 hrow1 hp1 hls1 hrb
      obtain ⟨ho, hmem, _, hdep⟩ := hin r (by simp) hrb
      obtain ⟨m1, hcall, hA1⟩ := ix_remove hN hA ho hmem (D - (V.ix r.1.k).kRem)
      rw [Nat.sub_add_cancel hdep, r.1.hctx] at hcall
      have hown : OwnerAt r.1.x.ix.ctx r.1.o.path := by rw [← r.1.hctx]; exact V.ownerAt hN ho
      refine ex_cons (x_call_none (Xref.parArgs_eval hown hp1 hrow1) hcall) ?_
      let s1 := s.setIx r.1.k r.1.o ((s.ix r.1.k r.1.o).erase b)
      have hix1 : ∀ r' ∈ rs, ∀ o', s1.ix r'.1.k o' = s.ix r'.1.k o' := fun r' hr' o' =>
        State.setIx_other_ix s (hkne r' hr') r.1.o o' _
      exact ex_vunxref_rems hN rs m1 s1 F loc1 hA1 hb hnd' hrow1 hls1
        (fun r' hr' => hvia r' (by simp [hr']))
        (fun r' hr' hrb' => by
          obtain ⟨ho', hm', hpv', hd'⟩ := hin r' (by simp [hr']) hrb'
          exact ⟨ho', by rw [hix1 r' hr']; exact hm', hpv', hd'⟩)
        (fun r' hr' hrb' o' => by rw [hix1 r' hr']; exact hout r' (by simp [hr']) hrb' o')
        (by simpa [VSch.unxrefRem, hrb, s1] using k)
    have hskip : ∀ loc1, loc1.get? "row" = some (.ptr (rowP b)) →
        (∀ r' ∈ rs, r'.1.x.ix.ctx.glob = none → (loc1.get? (xk r'.2 "p")).isSome) →
        r.1.b = false →
        Ex p (cl p (D + 1)) (rs.flatMap (fun r' => Xref.remStmt r'.1.x r'.2) ++ as) (m.toStore loc1) Q :=
      fun loc1 hrow1 hls1 hrb =>
        ex_vunxref_rems hN rs m s F loc1 hA hb hnd' hrow1 hls1
          (fun r' hr' => hvia r' (by simp [hr']))
          (fun r' hr' => hin r' (by simp [hr']))
          (fun r' hr' => hout r' (by simp [hr']))
          (by simpa [VSch.unxrefRem, hrb] using k)
    unfold Xref.remStmt
    split
    · rename_i g hg
      refine ex_when (ev_pq hrow hflag) ?_
      cases hrb : r.1.b with
      | false => simpa using hskip loc hrow (fun r' hr' => hls r' (by simp [hr'])) hrb
      | true =>
        simpa using hdo loc hrow (fun h => by rw [hg] at h; cases h)
          (fun r' hr' => hls r' (by simp [hr'])) hrb
    · rename_i v hg hv
      obtain ⟨v', hv', hrv, hval⟩ := hvia r (by simp) hg
      rw [hv] at hv'; cases hv'
      obtain ⟨p0, hp0⟩ := Option.isSome_iff_exists.mp (hls r (by simp) hg)
      have hrd : rdP m (rowP b) v = some (RbtreeC.encPtr (r.1.pv.map Obj.path)) := by
        simpa [Obj.path, hval] using field_read hA (y := .row b) ⟨t, hb, hrv⟩
      simp only [List.cons_append, List.nil_append]
      refine ex_cons (x_set_var hp0 (ev_pq hrow hrd)) ?_
      have hrow1 : (loc.set (xk r.2 "p") (RbtreeC.encPtr (r.1.pv.map Obj.path))).get? "row" =
          some (.ptr (rowP b)) := by
        rw [Env.get?_set_ne _ (Xref.xp_ne_row r.2).symm]; exact hrow
      have hp1 : (loc.set (xk r.2 "p") (RbtreeC.encPtr (r.1.pv.map Obj.path))).get? (xk r.2 "p") =
          some (RbtreeC.encPtr (r.1.pv.map Obj.path)) := by
        rw [Env.get?_set_self, hp0]; rfl
      have hls1 : ∀ r' ∈ rs, r'.1.x.ix.ctx.glob = none →
          ((loc.set (xk r.2 "p") (RbtreeC.encPtr (r.1.pv.map Obj.path))).get? (xk r'.2 "p")).isSome :=
        fun r' hr' hg' => get?_set_isSome (hls r' (by simp [hr']) hg')
      cases hrb : r.1.b with
      | false =>
        refine ex_when (ev_land_false (ev_pq hrow1 (hrb ▸ hflag))) ?_
        simpa using hskip _ hrow1 hls1 hrb
      | true =>
        have hpv : r.1.pv = some r.1.o := (hin r (by simp) hrb).2.2.1 hg
        have hp1' : (loc.set (xk r.2 "p") (RbtreeC.encPtr (r.1.pv.map Obj.path))).get? (xk r.2 "p") =
            some (.ptr r.1.o.path) := by simpa [hpv, RbtreeC.encPtr] using hp1
        refine ex_when (ev_land_true (ev_pq hrow1 (hrb ▸ hflag))
          (ev_bin_ok (by decide) (by decide) (ev_var hp1') rfl rfl)) ?_
        simpa using hdo _ hrow1 (fun _ => hp1') hls1 hrb
    · rename_i hg hn
      obtain ⟨v, hv, -⟩ := hvia r (by simp) hg
      rw [hn] at hv; cases hv

/-- Step through `Unxref`'s `via`-clearing assignments (`row->v = NULL`) on `V.AbsF`. -/
private theorem ex_vunxref_clr {cc : Cl} {Q : CSubset.Store → Outcome → Prop} {as : List Stmt}
    {b : Nat} {t : Fin V.np} (hN : V.NamesOk) {loc : Env} (hrow : loc.get? "row" = some (.ptr (rowP b))) :
    ∀ (vs : List (Ident × Ident)) (m : Mem) (s : State V.np V.ni) (F : Fin V.np → Obj → List Nat),
      V.AbsF m s F → b ∈ V.allLive s t →
      (∀ w ∈ vs, w.1 ∈ V.rowVals t ∧ V.FieldFree w.1) →
      (∀ m', V.AbsF m' (s.clearVias b (vs.map Prod.fst)) F → Ex p cc as (m'.toStore loc) Q) →
      Ex p cc (vs.map (fun w => set (fx "row" w.1) (nul w.2)) ++ as) (m.toStore loc) Q
  | [], m, s, F, hA, _, _, k => k m hA
  | w :: vs, m, s, F, hA, hb, hvs, k => by
    simp only [List.map_cons, List.cons_append]
    obtain ⟨hrv, hff⟩ := hvs w (by simp)
    have hy : V.ValAt s (.row b) w.1 := ⟨t, hb, hrv⟩
    refine ex_cons (x_set_pq hrow (field_read hA hy) (rfl : evalExpr _ (nul w.2) = .ok .null)) ?_
    exact ex_vunxref_clr hN hrow vs (wrP m (rowP b) w.1 .null) (s.setVal (.row b) w.1 .null) F
      (field_write hN hA hy hff .null) hb (fun w' hw' => hvs w' (by simp [hw'])) k

/-- **`<Elem>_Unxref(row)` lifted to `V.Abs` for a row that may be indexed in any subset of `es`.**
Removes `b` from each index in `es` where `e.b = true` and clears every `via` pointer to `NULL`. -/
theorem unxref_callAt (hN : V.NamesOk) {m : Mem} {s : State V.np V.ni} (hA : V.Abs m s)
    {elem : Ident} {t : Fin V.np} {es : List (VXref V t)} {b D : Nat}
    (hb : b ∈ V.allLive s t)
    (hlk : lookupFun p s!"{elem}_Unxref" = .ok (unxrefDef elem (es.map (·.x))))
    (hnd : (es.map (·.k)).Nodup)
    (hvia : ∀ e ∈ es, e.x.ix.ctx.glob = none →
      ∃ v, e.x.via = some v ∧ v ∈ V.rowVals t ∧ s.val (.row b) v = RbtreeC.encPtr (e.pv.map Obj.path))
    (hviaF : ∀ e ∈ es, ∀ v, e.x.via = some v → v ∈ V.rowVals t ∧ V.FieldFree v)
    (hin : ∀ e ∈ es, e.b = true → V.Owner s e.k e.o ∧ b ∈ s.ix e.k e.o ∧
      (e.x.ix.ctx.glob = none → e.pv = some e.o) ∧ (V.ix e.k).kRem ≤ D)
    (hout : ∀ e ∈ es, e.b = false → ∀ o', b ∉ s.ix e.k o') :
    ∃ m', callAt p (D + 1) m s!"{elem}_Unxref" [.ptr (rowP b)] = .ok (m', none) ∧
      V.Abs m' ((V.unxrefRem s b es.reverse).clearVias b ((Xref.viasOf (es.map (·.x))).map Prod.fst)) := by
  obtain ⟨F, hAF⟩ := hA
  have hfr := Xref.unxref_frame (m := m) (q := rowP b) elem (es.map (·.x))
  have hbody : (unxrefDef elem (es.map (·.x))).body = blk (
      es.zipIdx.reverse.flatMap (fun r => Xref.remStmt r.1.x r.2) ++
      (Xref.viasOf (es.map (·.x))).map (fun w => set (fx "row" w.1) (nul w.2))) := by
    simp only [unxrefDef, List.zipIdx_map, ← List.map_reverse, List.flatMap_map]
    rfl
  have hfst : es.zipIdx.reverse.map (·.1) = es.reverse := by rw [List.map_reverse, List.zipIdx_map_fst]
  have hmem : ∀ r ∈ es.zipIdx.reverse, r.1 ∈ es := fun r hr =>
    List.mem_reverse.mp (hfst ▸ List.mem_map_of_mem hr)
  have hzx : ∀ r ∈ es.zipIdx.reverse, (r.1.x, r.2) ∈ (es.map (·.x)).zipIdx := fun r hr => by
    rw [List.zipIdx_map]; exact List.mem_map_of_mem (f := Prod.map (·.x) id) (List.mem_reverse.mp hr)
  have np := Xref.unxref_names elem (es.map (·.x))
  generalize hL : (unxrefDef elem (es.map (·.x))).locals = ls at np hfr
  have hndk : (es.zipIdx.reverse.map (fun r => r.1.k)).Nodup := by
    have : es.zipIdx.reverse.map (fun r => r.1.k) = (es.zipIdx.reverse.map (·.1)).map (·.k) := (List.map_map ..).symm
    rw [this, hfst, List.map_reverse]; exact (List.reverse_perm _).nodup_iff.mpr hnd
  obtain ⟨m', hc, hAF'⟩ := callAt_none (d := D + 1)
    (P := fun m' => V.AbsF m' ((V.unxrefRem s b es.reverse).clearVias b
      ((Xref.viasOf (es.map (·.x))).map Prod.fst)) F) hlk hfr hbody (by
      have hrow0 : Env.get? ([("row", Value.ptr (rowP b))] ++ nlv ls) "row" = some (.ptr (rowP b)) := rfl
      rw [← List.append_nil ((Xref.viasOf (es.map (·.x))).map (fun w => set (fx "row" w.1) (nul w.2)))]
      refine ex_vunxref_rems hN es.zipIdx.reverse m s F _ hAF hb hndk hrow0
        (fun r hr hg => Xref.get?_append_isSome _ _ (Xref.nlv_isSome ls (np _ _ (hzx r hr) hg)))
        (fun r hr => hvia r.1 (hmem r hr))
        (fun r hr => hin r.1 (hmem r hr))
        (fun r hr => hout r.1 (hmem r hr)) ?_
      intro m1 loc1 hA1 hrow1
      rw [hfst] at hA1
      refine ex_vunxref_clr (t := t) hN hrow1 (Xref.viasOf (es.map (·.x))) m1 (V.unxrefRem s b es.reverse) F hA1
        (by
          have hl : (V.unxrefRem s b es.reverse).live = s.live := V.unxrefRem_live s b es.reverse
          simpa [VSch.allLive, hl] using hb) (fun w hw => ?_) ?_
      · obtain ⟨x, hx, hv⟩ := Xref.of_mem_viasOf hw
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
        exact hviaF e he w.1 hv
      · intro m' hA'
        exact ex_nil ⟨rfl, by simpa using hA'⟩)
  exact ⟨m', hc, F, hAF'⟩

/-- **`<Pool>_Delete(row)` lifted to `V.Abs` for a row of a root-owned pool that is still indexed.**
Runs `<Elem>_Unxref(row)` (removing `b` from every index in `es` it belongs to and clearing its
`via` pointers) and returns `b` to pool `t`. -/
theorem pool_delete_indexed_callAt (hN : V.NamesOk) (hZ : V.ZeroOk) {m : Mem} {s : State V.np V.ni}
    (hA : V.Abs m s) {elem : Ident} {t : Fin V.np} {es : List (VXref V t)} {b D : Nat}
    (hflat : V.flatB t = true)
    (hn : Tpool.NextIn (V.pool t) V.structs) (hz : Tpool.ZOk (V.pool t) V.structs p)
    (hb : b ∈ s.live t (.glob V.g))
    (hlkU : lookupFun p s!"{elem}_Unxref" = .ok (unxrefDef elem (es.map (·.x))))
    (hlkD : lookupFun p ((V.pool t).fn "Delete") = .ok (Tpool.deleteDef (V.pool t) (some s!"{elem}_Unxref")))
    (hnd : (es.map (·.k)).Nodup)
    (hvia : ∀ e ∈ es, e.x.ix.ctx.glob = none →
      ∃ v, e.x.via = some v ∧ v ∈ V.rowVals t ∧ s.val (.row b) v = RbtreeC.encPtr (e.pv.map Obj.path))
    (hviaF : ∀ e ∈ es, ∀ v, e.x.via = some v → v ∈ V.rowVals t ∧ V.FieldFree v)
    (hin : ∀ e ∈ es, e.b = true → V.Owner s e.k e.o ∧ b ∈ s.ix e.k e.o ∧
      (e.x.ix.ctx.glob = none → e.pv = some e.o) ∧ (V.ix e.k).kRem ≤ D)
    (hout : ∀ e ∈ es, e.b = false → ∀ o', b ∉ s.ix e.k o')
    (hout_other : ∀ k : Fin V.ni, (∀ e ∈ es, e.k ≠ k) → ∀ o', b ∉ s.ix k o')
    (hown0 : ∀ k o, OfRow b o → s.ix k o = [])
    (hownP0 : ∀ t' o, OfRow b o → s.live t' o = [] ∧ s.free t' o = [])
    (hroot : V.poolOwn t = .root := by rfl) :
    let s1 := (V.unxrefRem s b es.reverse).clearVias b ((Xref.viasOf (es.map (·.x))).map Prod.fst)
    ∃ m', callAt p (D + 2) m ((V.pool t).fn "Delete") [.ptr (rowP b)] = .ok (m', none) ∧
      V.Abs m' (V.dealloc s1 t b) := by
  -- First prove every index in `es` no longer holds `b` after `V.unxrefRem s b es.reverse`
  have hrem_out : ∀ k o', b ∉ (V.unxrefRem s b es.reverse).ix k o' := by
    intro k o'
    by_cases hk : ∃ e ∈ es, e.k = k
    · obtain ⟨e, he, rfl⟩ := hk
      cases hrb : e.b with
      | false =>
        exact V.unxrefRem_not_mem es.reverse (hout e he hrb) o'
      | true =>
        have hmem_rev : e ∈ es.reverse := List.mem_reverse.mpr he
        obtain ⟨l1, l2, hsplit⟩ := List.append_of_mem hmem_rev
        have hnd_rev : (es.reverse.map (·.k)).Nodup := by
          rw [List.map_reverse]; exact (List.reverse_perm _).nodup_iff.mpr hnd
        rw [hsplit] at hnd_rev ⊢
        have hne1 : ∀ e' ∈ l1, e'.k ≠ e.k := fun e' he' eq => by
          have h1 := (List.nodup_append.mp (by simpa using hnd_rev)).2.2 e'.k
            (List.mem_map_of_mem he') e.k (by simp)
          exact h1 eq
        have hfold : ∀ (l1 l2 : List (VXref V t)) (s0 : State V.np V.ni),
            V.unxrefRem s0 b (l1 ++ l2) = V.unxrefRem (V.unxrefRem s0 b l1) b l2 := by
          intro l1
          induction l1 with
          | nil => intro _ _; rfl
          | cons a rest ih => intro l2 s0; simp only [List.cons_append, VSch.unxrefRem]; exact ih l2 _
        rw [hfold l1 (e :: l2) s]
        simp only [VSch.unxrefRem, hrb, ↓reduceIte]
        refine V.unxrefRem_not_mem l2 (fun o'' => ?_) o'
        have hsame : ∀ o0, (V.unxrefRem s b l1).ix e.k o0 = s.ix e.k o0 :=
          fun o0 => V.unxrefRem_ix_other s b o0 l1 hne1
        have hmem_eb : b ∈ s.ix e.k e.o := (hin e he hrb).2.1
        have hnd_ix : (s.ix e.k e.o).Nodup := abs_ix_nodup hA (k := e.k) (o := e.o)
        obtain ⟨_, hAF0⟩ := hA
        by_cases heo : o'' = e.o
        · subst heo
          simp only [State.setIx_self, hsame e.o]
          exact List.Nodup.not_mem_erase hnd_ix
        · rw [State.setIx_other_own _ e.k heo, hsame o'']
          exact fun hm => heo (hAF0.uniq e.k o'' e.o b hm hmem_eb)
    · have hall_ne : ∀ e ∈ es.reverse, e.k ≠ k := fun e he eq => hk ⟨e, List.mem_reverse.mp he, eq⟩
      rw [V.unxrefRem_ix_other s b o' es.reverse hall_ne]
      exact hout_other k (fun e he eq => hk ⟨e, he, eq⟩) o'
  -- Also `hown0` carries over to `s1` (erasing from `[]` stays `[]`)
  have hown0_rem : ∀ (es' : List (VXref V t)) (s' : State V.np V.ni),
      (∀ k o, OfRow b o → s'.ix k o = []) → ∀ k o, OfRow b o → (V.unxrefRem s' b es').ix k o = [] := by
    intro es'
    induction es' with
    | nil => intro s' h; exact h
    | cons e rest ih =>
      intro s' h
      simp only [VSch.unxrefRem]
      refine ih _ (fun k o hof => ?_)
      cases e.b
      · exact h k o hof
      · simp only [↓reduceIte]
        by_cases hk : k = e.k
        · subst hk
          by_cases ho : o = e.o
          · subst ho; simp [h e.k e.o hof]
          · rw [State.setIx_other_own s' e.k ho]; exact h e.k o hof
        · rw [State.setIx_other_ix s' hk]; exact h k o hof
  obtain ⟨_, hAF0⟩ := hA
  have hpo0 : V.OwnerK s (V.poolOwn t) (.glob V.g) := by simp [VSch.OwnerK, hroot]
  have hbAll : b ∈ V.allLive s t := by rw [V.allLive_root s hroot]; exact hb
  have hown : OwnerAt (V.pool t) V.gP := by unfold OwnerAt; rw [hZ.root hroot]; rfl
  have hargs : argsV (V.pool t) V.gP = [] := by unfold argsV; rw [hZ.root hroot]
  obtain ⟨m1, hu, F1, hAF1⟩ := unxref_callAt hN ⟨_, hAF0⟩ hbAll hlkU hnd hvia hviaF hin hout
  let s1 := (V.unxrefRem s b es.reverse).clearVias b ((Xref.viasOf (es.map (·.x))).map Prod.fst)
  have hpo1 : V.OwnerK s1 (V.poolOwn t) (.glob V.g) := by simp [VSch.OwnerK, hroot]
  have hs1L : s1.live = s.live := by simp [s1]
  have hs1F : s1.free = s.free := by simp [s1]
  have hb1 : b ∈ s1.live t (.glob V.g) := by rw [hs1L]; exact hb
  have hb1All : b ∈ V.allLive s1 t := by rw [V.allLive_root s1 hroot]; exact hb1
  have hcl1 : Tpool.Clearable (V.pool t) V.structs m1 b := hAF1.clear t hflat b hb1All
  obtain ⟨m', hc, hpool', hpw2⟩ := Tpool.delete_after hlkD hz hn hown ((hAF0.pool t (.glob V.g) hpo0).glob hown)
    hu (hAF1.pool t (.glob V.g) hpo1) hb1 hcl1
  rw [hargs, List.nil_append] at hc
  have hf' : m'.Fresh := (callAt_fresh hc).2 hAF0.fresh
  have hout1 : ∀ k o', b ∉ s1.ix k o' := by
    intro k o'; simpa [s1] using hrem_out k o'
  have hown1 : ∀ k o, OfRow b o → s1.ix k o = [] := by
    intro k o hof; simpa [s1] using hown0_rem es.reverse s hown0 k o hof
  have hownP1 : ∀ t' o, OfRow b o → s1.live t' o = [] ∧ s1.free t' o = [] := by
    intro t' o hof; rw [hs1L, hs1F]; exact hownP0 t' o hof
  refine ⟨m', hc, _, dealloc_frame hN hZ hAF1 hpo1 hflat hn hb1 hout1 hown1 hownP1 hpw2 (fun w hw => ?_)
    (fun f N hsf w hw => by
      have hsd := hN.strDisj t f N hsf f (Or.inl rfl)
      rcases hw with rfl | rfl
      · have hnx : Tpool.nextF (V.pool t) ≠ f := (hsd.2.2.2.2.1 t).2.symm
        simp [fldPath, Tpool.rowP, Path.overlaps, List.isPrefixOf, hnx, hnx.symm]
      · exact overlaps_of_root_ne (by simp [VSch.gP, fldPath, Tpool.rowP]))
    hf' hpool'⟩
  rcases hw with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

end view_xref

/-! ## 6. Reusable typed-field well-formedness (`V.Typed` and `V.RowPtrField`)

`V.Abs m s` tracks raw `CSubset.Value` entries in `s.val` without constraining
their scalar/pointer tags. `V.Typed s` packages the declared CSubset field types
from `V.structs` and `p.globals` across all live rows, root fields, and inline
array elements, with preservation lemmas across `alloc`, `dealloc`, `setIx`, and
`setVal`. -/

section view_typed

/-- A `CSubset.Value` matches the tag of a declared `CSubset.Ty`. -/
def ValHasTy : Ty → Value → Prop
  | .scalar .u8,   v => ∃ x : UInt8,  v = .u8 x
  | .scalar .u32,  v => ∃ x : UInt32, v = .u32 x
  | .scalar .u64,  v => ∃ x : UInt64, v = .u64 x
  | .scalar .bool, v => ∃ x : Bool,   v = .bool x
  | .ptr _,        v => v = .null ∨ ∃ r : Path, v = .ptr r
  | _,             _ => True

/-- Decidable check for `ValHasTy`. -/
def valHasTyB : Ty → Value → Bool
  | .scalar .u8,   .u8 _   => true
  | .scalar .u32,  .u32 _  => true
  | .scalar .u64,  .u64 _  => true
  | .scalar .bool, .bool _ => true
  | .ptr _,        .null   => true
  | .ptr _,        .ptr _  => true
  | .strct _,      _       => true
  | .arr _ _,      _       => true
  | .span,         _       => true
  | _,             _       => false

theorem valHasTyB_sound {ty : Ty} {v : Value} (h : valHasTyB ty v = true) : ValHasTy ty v := by
  cases ty with
  | scalar st =>
    cases st <;> cases v <;> simp [valHasTyB] at h <;> exact ⟨_, rfl⟩
  | ptr _ =>
    cases v <;> simp [valHasTyB] at h
    · exact Or.inl rfl
    · exact Or.inr ⟨_, rfl⟩
  | strct _ | arr _ _ | span => trivial

theorem ValHasTy.eq_u8 {v : Value} (h : ValHasTy (.scalar .u8) v) : v = .u8 (decU8 v) := by
  obtain ⟨x, rfl⟩ := h; rfl

theorem ValHasTy.eq_u32 {v : Value} (h : ValHasTy (.scalar .u32) v) : v = .u32 (decU32 v) := by
  obtain ⟨x, rfl⟩ := h; rfl

theorem ValHasTy.eq_u64 {v : Value} (h : ValHasTy (.scalar .u64) v) : v = .u64 (decU64 v) := by
  obtain ⟨x, rfl⟩ := h; rfl

theorem ValHasTy.eq_bool {v : Value} (h : ValHasTy (.scalar .bool) v) : v = .bool (decBool v) := by
  obtain ⟨x, rfl⟩ := h; rfl

namespace VSch

variable {p : Program} (V : VSch p)

/-- Declared CSubset type of field `f` in struct `sname` from `V.structs`. -/
def structFieldTy (sname f : Ident) : Option Ty :=
  match V.structs.find? (fun sd => sd.name == sname) with
  | some sd => (sd.fields.find? (fun fv => fv.1 == f)).map Prod.snd
  | none => none

/-- Declared CSubset type of field `f` on the root global `V.g`. -/
def rootFieldTy (f : Ident) : Option Ty :=
  match p.globals.find? (fun gd => gd.name == V.g) with
  | some gd =>
    match gd.ty with
    | .strct sname => V.structFieldTy sname f
    | _ => none
  | none => none

/-- Declared CSubset type of field `g` on an element of inline array `a` of struct `sname`. -/
def inlFieldTy (sname a g : Ident) : Option Ty :=
  match V.structFieldTy sname a with
  | some (.arr (.strct ename) _) => V.structFieldTy ename g
  | _ => none

/-- **Schema-wide value-field typing invariant**: every live row's value fields,
every root value field, and every inline element's value fields hold values
matching their declared CSubset types. -/
structure Typed (s : State V.np V.ni) : Prop where
  row : ∀ t, ∀ b ∈ V.allLive s t, ∀ f ∈ V.rowVals t, ∀ ty,
    V.structFieldTy (V.pool t).elem f = some ty → ValHasTy ty (s.val (.row b) f)
  root : ∀ f ∈ V.rootVals, ∀ ty,
    V.rootFieldTy f = some ty → ValHasTy ty (s.val (.glob V.g) f)
  inl : ∀ t, ∀ b ∈ V.allLive s t, ∀ a n, (a, n) ∈ V.inls t → ∀ i < n, ∀ g ∈ V.inlVals t a, ∀ ty,
    V.inlFieldTy (V.pool t).elem a g = some ty → ValHasTy ty (s.val (.inl (.blk b) a i) g)

/-- Every zero value written by `V.alloc` matches its declared CSubset field type. -/
structure ZeroTyped : Prop where
  row : ∀ t, ∀ f ∈ V.rowVals t, ∀ ty,
    V.structFieldTy (V.pool t).elem f = some ty → ValHasTy ty (V.zeroAt t [.fld f])
  inl : ∀ t, ∀ a n, (a, n) ∈ V.inls t → ∀ i < n, ∀ g ∈ V.inlVals t a, ∀ ty,
    V.inlFieldTy (V.pool t).elem a g = some ty → ValHasTy ty (V.zeroAt t [.fld a, .idx i, .fld g])

/-- Decidable check for `V.ZeroTyped` (discharged once per schema by `decide`). -/
def zeroTypedB : Bool :=
  let ts := List.finRange V.np
  ts.all (fun t => (V.rowVals t).all (fun f =>
    match V.structFieldTy (V.pool t).elem f with
    | some ty => valHasTyB ty (V.zeroAt t [.fld f])
    | none => true)) &&
  ts.all (fun t => (V.inls t).all (fun an => (List.range an.2).all (fun i =>
    (V.inlVals t an.1).all (fun g =>
      match V.inlFieldTy (V.pool t).elem an.1 g with
      | some ty => valHasTyB ty (V.zeroAt t [.fld an.1, .idx i, .fld g])
      | none => true))))

theorem zeroTyped_of (h : V.zeroTypedB = true) : V.ZeroTyped := by
  simp only [zeroTypedB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_const,
    List.mem_range] at h
  refine ⟨fun t f hf ty hty => ?_, fun t a n han i hi g hg ty hty => ?_⟩
  · have h1 := h.1 t f hf
    rw [hty] at h1
    exact valHasTyB_sound h1
  · have h2 := h.2 t (a, n) han i hi g hg
    rw [hty] at h2
    exact valHasTyB_sound h2

/-- Typed scalar getters derived directly from `V.Typed s`. -/
theorem Typed.row_u8 {s : State V.np V.ni} (hT : V.Typed s) {t : Fin V.np} {b : Nat} {f : Ident}
    (hb : b ∈ V.allLive s t) (hf : f ∈ V.rowVals t) (hty : V.structFieldTy (V.pool t).elem f = some (.scalar .u8)) :
    s.val (.row b) f = .u8 (decU8 (s.val (.row b) f)) :=
  (hT.row t b hb f hf (.scalar .u8) hty).eq_u8

theorem Typed.row_u32 {s : State V.np V.ni} (hT : V.Typed s) {t : Fin V.np} {b : Nat} {f : Ident}
    (hb : b ∈ V.allLive s t) (hf : f ∈ V.rowVals t) (hty : V.structFieldTy (V.pool t).elem f = some (.scalar .u32)) :
    s.val (.row b) f = .u32 (decU32 (s.val (.row b) f)) :=
  (hT.row t b hb f hf (.scalar .u32) hty).eq_u32

theorem Typed.row_u64 {s : State V.np V.ni} (hT : V.Typed s) {t : Fin V.np} {b : Nat} {f : Ident}
    (hb : b ∈ V.allLive s t) (hf : f ∈ V.rowVals t) (hty : V.structFieldTy (V.pool t).elem f = some (.scalar .u64)) :
    s.val (.row b) f = .u64 (decU64 (s.val (.row b) f)) :=
  (hT.row t b hb f hf (.scalar .u64) hty).eq_u64

theorem Typed.row_bool {s : State V.np V.ni} (hT : V.Typed s) {t : Fin V.np} {b : Nat} {f : Ident}
    (hb : b ∈ V.allLive s t) (hf : f ∈ V.rowVals t) (hty : V.structFieldTy (V.pool t).elem f = some (.scalar .bool)) :
    s.val (.row b) f = .bool (decBool (s.val (.row b) f)) :=
  (hT.row t b hb f hf (.scalar .bool) hty).eq_bool

private theorem allLiveFuel_deallocAt_sub {s : State V.np V.ni} {t : Fin V.np} {po : Obj} {b : Nat} :
    ∀ fuel t' x, x ∈ V.allLiveFuel (V.deallocAt s t po b).live fuel t' → x ∈ V.allLiveFuel s.live fuel t'
  | 0, _, _, hx => hx
  | fuel + 1, t', x, hx => by
    unfold allLiveFuel at hx ⊢
    have hsub : ∀ o, x ∈ (V.deallocAt s t po b).live t' o → x ∈ s.live t' o := fun o h => by
      simp only [VSch.deallocAt] at h
      by_cases e : t' = t ∧ o = po
      · obtain ⟨rfl, rfl⟩ := e; simp only [and_self, ↓reduceIte] at h; exact List.mem_of_mem_erase h
      · simp only [e, ↓reduceIte] at h; exact h
    cases hp : V.poolOwn t' with
    | root => rw [hp] at hx; exact hsub _ hx
    | rootInl f n =>
      rw [hp] at hx
      obtain ⟨i, hi, hxi⟩ := List.mem_flatMap.mp hx
      exact List.mem_flatMap.mpr ⟨i, hi, hsub _ hxi⟩
    | rootSub f fs => rw [hp] at hx; exact hsub _ hx
    | rows pt =>
      rw [hp] at hx
      obtain ⟨y, hy, hxy⟩ := List.mem_flatMap.mp hx
      exact List.mem_flatMap.mpr ⟨y, allLiveFuel_deallocAt_sub fuel pt y hy, hsub _ hxy⟩
    | inl pt f n =>
      rw [hp] at hx
      obtain ⟨y, hy, hxy⟩ := List.mem_flatMap.mp hx
      obtain ⟨i, hi, hxi⟩ := List.mem_flatMap.mp hxy
      exact List.mem_flatMap.mpr ⟨y, allLiveFuel_deallocAt_sub fuel pt y hy,
        List.mem_flatMap.mpr ⟨i, hi, hsub _ hxi⟩⟩
    | sub pt f fs =>
      rw [hp] at hx
      obtain ⟨y, hy, hxy⟩ := List.mem_flatMap.mp hx
      exact List.mem_flatMap.mpr ⟨y, allLiveFuel_deallocAt_sub fuel pt y hy, hsub _ hxy⟩

private theorem allLiveFuel_allocAt_sub {s : State V.np V.ni} {t : Fin V.np} {po : Obj} {b : Nat}
    (hpe : ∀ t' o, OfRow b o → s.live t' o = []) :
    ∀ fuel t' x, x ∈ V.allLiveFuel (V.allocAt s t po b).live fuel t' →
      (t' = t ∧ x = b) ∨ x ∈ V.allLiveFuel s.live fuel t'
  | 0, _, _, hx => Or.inr hx
  | fuel + 1, t', x, hx => by
    unfold allLiveFuel at hx ⊢
    have hstep : ∀ o, x ∈ (V.allocAt s t po b).live t' o → (t' = t ∧ x = b) ∨ x ∈ s.live t' o := fun o h => by
      simp only [VSch.allocAt] at h
      by_cases e : t' = t ∧ o = po
      · obtain ⟨rfl, rfl⟩ := e
        simp only [and_self, ↓reduceIte] at h
        rcases List.mem_cons.mp h with rfl | h
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr h
      · simp only [e, ↓reduceIte] at h; exact Or.inr h
    cases hp : V.poolOwn t' with
    | root => rw [hp] at hx; exact hstep _ hx
    | rootInl f n =>
      rw [hp] at hx
      obtain ⟨i, hi, hxi⟩ := List.mem_flatMap.mp hx
      rcases hstep _ hxi with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_flatMap.mpr ⟨i, hi, h⟩)
    | rootSub f fs => rw [hp] at hx; exact hstep _ hx
    | rows pt =>
      rw [hp] at hx
      obtain ⟨y, hy, hxy⟩ := List.mem_flatMap.mp hx
      rcases allLiveFuel_allocAt_sub hpe fuel pt y hy with ⟨-, rfl⟩ | hy0
      · rcases hstep _ hxy with h | h
        · exact Or.inl h
        · rw [hpe t' (.row y) rfl] at h; cases h
      · rcases hstep _ hxy with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_flatMap.mpr ⟨y, hy0, h⟩)
    | inl pt f n =>
      rw [hp] at hx
      obtain ⟨y, hy, hxy⟩ := List.mem_flatMap.mp hx
      obtain ⟨i, hi, hxi⟩ := List.mem_flatMap.mp hxy
      rcases allLiveFuel_allocAt_sub hpe fuel pt y hy with ⟨-, rfl⟩ | hy0
      · rcases hstep _ hxi with h | h
        · exact Or.inl h
        · rw [hpe t' (.inl (.blk y) f i) rfl] at h; cases h
      · rcases hstep _ hxi with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_flatMap.mpr ⟨y, hy0, List.mem_flatMap.mpr ⟨i, hi, h⟩⟩)
    | sub pt f fs =>
      rw [hp] at hx
      obtain ⟨y, hy, hxy⟩ := List.mem_flatMap.mp hx
      rcases allLiveFuel_allocAt_sub hpe fuel pt y hy with ⟨-, rfl⟩ | hy0
      · rcases hstep _ hxy with h | h
        · exact Or.inl h
        · rw [hpe t' (.sub (.blk y) f fs) rfl] at h; cases h
      · rcases hstep _ hxy with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_flatMap.mpr ⟨y, hy0, h⟩)

/-- `V.Typed` is preserved across `State.setIx` (unconditionally). -/
theorem Typed.setIx {s : State V.np V.ni} (hT : V.Typed s) (k : Fin V.ni) (o : Obj) (l : List Nat) :
    V.Typed (s.setIx k o l) :=
  ⟨hT.row, hT.root, hT.inl⟩

/-- `V.Typed` is preserved across `V.deallocAt` (unconditionally). -/
theorem Typed.deallocAt {s : State V.np V.ni} (hT : V.Typed s) (t : Fin V.np) (po : Obj) (b : Nat) :
    V.Typed (V.deallocAt s t po b) :=
  ⟨fun t' b' hb' => hT.row t' b' (V.allLiveFuel_deallocAt_sub (t'.val + 1) t' b' hb'), hT.root,
   fun t' b' hb' => hT.inl t' b' (V.allLiveFuel_deallocAt_sub (t'.val + 1) t' b' hb')⟩

/-- `V.Typed` is preserved across `V.dealloc` (unconditionally). -/
theorem Typed.dealloc {s : State V.np V.ni} (hT : V.Typed s) (t : Fin V.np) (b : Nat) :
    V.Typed (V.dealloc s t b) :=
  Typed.deallocAt V hT t (.glob V.g) b

/-- `V.Typed` is preserved across `V.allocAt` for any fresh row `b`. -/
theorem Typed.allocAt {s : State V.np V.ni} (hZT : V.ZeroTyped) (hT : V.Typed s)
    {t : Fin V.np} {po : Obj} {b : Nat} (hfresh : ∀ t', b ∉ V.allLive s t')
    (hpe : ∀ t' o, OfRow b o → s.live t' o = []) :
    V.Typed (V.allocAt s t po b) := by
  refine ⟨fun t' b' hb' f hf ty hty => ?_, fun f hf ty hty => hT.root f hf ty hty,
    fun t' b' hb' a n han i hi g hg ty hty => ?_⟩
  · rcases V.allLiveFuel_allocAt_sub hpe (t'.val + 1) t' b' hb' with ⟨rfl, rfl⟩ | hb0
    · rw [V.allocAt_val_row_self]; exact hZT.row t' f hf ty hty
    · have hbb : b' ≠ b := fun e => hfresh t' (e ▸ hb0)
      rw [V.allocAt_val_row_other _ _ hbb]
      exact hT.row t' b' hb0 f hf ty hty
  · rcases V.allLiveFuel_allocAt_sub hpe (t'.val + 1) t' b' hb' with ⟨rfl, rfl⟩ | hb0
    · simp only [VSch.allocAt, ↓reduceIte]
      exact hZT.inl t' a n han i hi g hg ty hty
    · have hbb : b' ≠ b := fun e => hfresh t' (e ▸ hb0)
      simpa [VSch.allocAt, hbb] using hT.inl t' b' hb0 a n han i hi g hg ty hty

/-- `V.Typed` is preserved across `V.alloc` for any fresh row `b`. -/
theorem Typed.alloc {s : State V.np V.ni} (hZT : V.ZeroTyped) (hT : V.Typed s)
    {t : Fin V.np} {b : Nat} (hfresh : ∀ t', b ∉ V.allLive s t')
    (hpe : ∀ t' o, OfRow b o → s.live t' o = []) :
    V.Typed (V.alloc s t b) :=
  Typed.allocAt V hZT hT hfresh hpe

/-- `V.Typed` is preserved across `State.setVal` on a row field when `v` matches every pool
in which `b` is live. -/
theorem Typed.setVal_row {s : State V.np V.ni} (hT : V.Typed s) {b : Nat} {g : Ident} {v : Value}
    (hv : ∀ t, b ∈ V.allLive s t → g ∈ V.rowVals t → ∀ ty,
      V.structFieldTy (V.pool t).elem g = some ty → ValHasTy ty v) :
    V.Typed (s.setVal (.row b) g v) := by
  refine ⟨fun t b' hb' f hf ty hty => ?_,
    fun f hf ty hty => by
      rw [State.setVal_other_obj s (by intro h; cases h)]; exact hT.root f hf ty hty,
    fun t b' hb' a n han i hi f hf ty hty => by
      rw [State.setVal_other_obj s (by intro h; cases h)]; exact hT.inl t b' hb' a n han i hi f hf ty hty⟩
  by_cases hbf : b' = b ∧ f = g
  · obtain ⟨rfl, rfl⟩ := hbf
    rw [State.setVal_self]
    exact hv t hb' hf ty hty
  · rw [State.setVal_other s (by
      by_cases hb'e : b' = b
      · exact Or.inr (fun hfe => hbf ⟨hb'e, hfe⟩)
      · exact Or.inl (fun h => hb'e (by cases h; rfl)))]
    exact hT.row t b' hb' f hf ty hty

/-- `V.Typed` is preserved across `State.setVal` on a live row of a known pool `t` (using `V.Abs`
to know `b` belongs to no other pool). -/
theorem Typed.setVal_row_abs {m : Mem} {s : State V.np V.ni} (hord : V.PoolOrd) (hA : V.Abs m s) (hT : V.Typed s)
    {t : Fin V.np} {b : Nat} (hb : b ∈ V.allLive s t) {g : Ident} {v : Value}
    (hv : ∀ ty, V.structFieldTy (V.pool t).elem g = some ty → ValHasTy ty v) :
    V.Typed (s.setVal (.row b) g v) := by
  obtain ⟨_, hAF⟩ := hA
  exact Typed.setVal_row V hT (fun t' hb' _ ty hty => by
    have htt : t' = t := V.live_apart hord hAF.nodup hAF.pempty hb' hb
    subst htt; exact hv ty hty)

/-- `V.Typed` is preserved across `State.setVal` on a root value field. -/
theorem Typed.setVal_root {s : State V.np V.ni} (hT : V.Typed s) {g : Ident} {v : Value}
    (hv : ∀ ty, V.rootFieldTy g = some ty → ValHasTy ty v) :
    V.Typed (s.setVal (.glob V.g) g v) := by
  refine ⟨fun t b' hb' f hf ty hty => by
      rw [State.setVal_other_obj s (by intro h; cases h)]; exact hT.row t b' hb' f hf ty hty,
    fun f hf ty hty => ?_,
    fun t b' hb' a n han i hi f hf ty hty => by
      rw [State.setVal_other_obj s (by intro h; cases h)]; exact hT.inl t b' hb' a n han i hi f hf ty hty⟩
  by_cases hfg : f = g
  · subst hfg; rw [State.setVal_self]; exact hv ty hty
  · rw [State.setVal_other_fld s _ _ hfg]; exact hT.root f hf ty hty

/-- `V.Typed` is preserved across `State.setVal` on an inline-array element value field. -/
theorem Typed.setVal_inl {s : State V.np V.ni} (hT : V.Typed s) {b : Nat} {a : Ident} {i : Nat}
    {g : Ident} {v : Value}
    (hv : ∀ t, b ∈ V.allLive s t → ∀ n, (a, n) ∈ V.inls t → i < n → g ∈ V.inlVals t a → ∀ ty,
      V.inlFieldTy (V.pool t).elem a g = some ty → ValHasTy ty v) :
    V.Typed (s.setVal (.inl (.blk b) a i) g v) := by
  refine ⟨fun t b' hb' f hf ty hty => by
      rw [State.setVal_other_obj s (by intro h; cases h)]; exact hT.row t b' hb' f hf ty hty,
    fun f hf ty hty => by
      rw [State.setVal_other_obj s (by intro h; cases h)]; exact hT.root f hf ty hty,
    fun t b' hb' a' n han i' hi' f hf ty hty => ?_⟩
  by_cases he : Obj.inl (.blk b') a' i' = Obj.inl (.blk b) a i ∧ f = g
  · obtain ⟨ho, rfl⟩ := he
    cases ho
    rw [State.setVal_self]
    exact hv t hb' n han hi' hf ty hty
  · rw [State.setVal_other s (by
      by_cases ho : Obj.inl (.blk b') a' i' = Obj.inl (.blk b) a i
      · exact Or.inr (fun hf' => he ⟨ho, hf'⟩)
      · exact Or.inl ho)]
    exact hT.inl t b' hb' a' n han i' hi' f hf ty hty

/-- Companion invariant for a `Ptr`/`Upptr` field `f` on pool `t` that always holds either `NULL`
or a `Tpool` row pointer (`encR (decPtr v)`). -/
def RowPtrField (t : Fin V.np) (f : Ident) (s : State V.np V.ni) : Prop :=
  ∀ b ∈ V.allLive s t, s.val (.row b) f = encR (decPtr (s.val (.row b) f))

theorem RowPtrField.setIx {t : Fin V.np} {f : Ident} {s : State V.np V.ni}
    (h : V.RowPtrField t f s) (k : Fin V.ni) (o : Obj) (l : List Nat) :
    V.RowPtrField t f (s.setIx k o l) := h

theorem RowPtrField.deallocAt {t : Fin V.np} {f : Ident} {s : State V.np V.ni}
    (h : V.RowPtrField t f s) (t0 : Fin V.np) (po : Obj) (b0 : Nat) :
    V.RowPtrField t f (V.deallocAt s t0 po b0) :=
  fun b hb => h b (V.allLiveFuel_deallocAt_sub (t.val + 1) t b hb)

theorem RowPtrField.dealloc {t : Fin V.np} {f : Ident} {s : State V.np V.ni}
    (h : V.RowPtrField t f s) (t0 : Fin V.np) (b0 : Nat) :
    V.RowPtrField t f (V.dealloc s t0 b0) :=
  RowPtrField.deallocAt V h t0 (.glob V.g) b0

theorem RowPtrField.allocAt {t : Fin V.np} {f : Ident} {s : State V.np V.ni}
    (h : V.RowPtrField t f s) {t0 : Fin V.np} {po : Obj} {b0 : Nat}
    (hfresh : ∀ t', b0 ∉ V.allLive s t')
    (hpe : ∀ t' o, OfRow b0 o → s.live t' o = [])
    (hz : t0 = t → V.zeroAt t [.fld f] = .null) :
    V.RowPtrField t f (V.allocAt s t0 po b0) := by
  intro b hb
  rcases V.allLiveFuel_allocAt_sub hpe (t.val + 1) t b hb with ⟨rfl, rfl⟩ | hb0
  · rw [V.allocAt_val_row_self, hz rfl]; rfl
  · have hbb : b ≠ b0 := fun e => hfresh t (e ▸ hb0)
    rw [V.allocAt_val_row_other _ _ hbb]
    exact h b hb0

theorem RowPtrField.alloc {t : Fin V.np} {f : Ident} {s : State V.np V.ni}
    (h : V.RowPtrField t f s) {t0 : Fin V.np} {b0 : Nat}
    (hfresh : ∀ t', b0 ∉ V.allLive s t')
    (hpe : ∀ t' o, OfRow b0 o → s.live t' o = [])
    (hz : t0 = t → V.zeroAt t [.fld f] = .null) :
    V.RowPtrField t f (V.alloc s t0 b0) :=
  RowPtrField.allocAt V h hfresh hpe hz

theorem RowPtrField.setVal_other {t : Fin V.np} {f : Ident} {s : State V.np V.ni}
    (h : V.RowPtrField t f s) {y : Obj} {g : Ident} (hg : g ≠ f) (v : Value) :
    V.RowPtrField t f (s.setVal y g v) := fun b hb => by
  rw [State.setVal_other_fld s _ _ hg.symm]; exact h b hb

theorem RowPtrField.setVal_encR {t : Fin V.np} {f : Ident} {s : State V.np V.ni}
    (h : V.RowPtrField t f s) (b0 : Nat) (x : Option Nat) :
    V.RowPtrField t f (s.setVal (.row b0) f (encR x)) := fun b hb => by
  by_cases hbb : b = b0
  · subst hbb; simp [State.setVal_self]
  · rw [State.setVal_row_ne s hbb]; exact h b hb

theorem Typed.tupd {s : State V.np V.ni} (hT : V.Typed s) (c : FieldCtx) (o : Obj)
    (es : List Tary.Row) (B : Option Nat) (mx : Nat) :
    V.Typed (V.tupd s c o es B mx) :=
  ⟨hT.row, hT.root, hT.inl⟩

theorem Typed.tset {s : State V.np V.ni} (hT : V.Typed s) (c : FieldCtx) (o : Obj)
    (i : Nat) (f : Ident) (v : Value) :
    V.Typed (V.tset s c o i f v) :=
  ⟨hT.row, hT.root, hT.inl⟩

theorem RowPtrField.tupd {t : Fin V.np} {f : Ident} {s : State V.np V.ni}
    (h : V.RowPtrField t f s) (c : FieldCtx) (o : Obj) (es : List Tary.Row) (B : Option Nat) (mx : Nat) :
    V.RowPtrField t f (V.tupd s c o es B mx) := h

theorem RowPtrField.tset {t : Fin V.np} {f : Ident} {s : State V.np V.ni}
    (h : V.RowPtrField t f s) (c : FieldCtx) (o : Obj) (i : Nat) (g : Ident) (v : Value) :
    V.RowPtrField t f (V.tset s c o i g v) := h

end VSch

end view_typed

end Amcc.View
