import Amcc.View.Delete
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

theorem nextAfter_map_rowP : ∀ (xs : List Nat) (b : Nat),
    nextAfter (xs.map rowP) (rowP b) = (nextAfter xs b).map rowP
  | [], _ => rfl
  | a :: xs, b => by
    by_cases h : a = b
    · subst h
      simp [nextAfter]
    · have hP : rowP a ≠ rowP b := fun e => h (rowP_inj e)
      simp [nextAfter, h, hP, nextAfter_map_rowP xs b]

theorem find?_map_rowP (P : Path → Bool) : ∀ (xs : List Nat),
    (xs.map rowP).find? P = (xs.find? (fun b => P (rowP b))).map rowP
  | [] => rfl
  | a :: xs => by
    simp only [List.map_cons, List.find?_cons]
    cases P (rowP a)
    · exact find?_map_rowP P xs
    · rfl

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

@[simp] theorem alloc_live_self (t : Fin V.np) (b : Nat) :
    (V.alloc s t b).live t = b :: s.live t := by
  simp [VSch.alloc]

@[simp] theorem alloc_live_other {t t' : Fin V.np} (h : t' ≠ t) (b : Nat) :
    (V.alloc s t b).live t' = s.live t' := by
  simp [VSch.alloc, h]

@[simp] theorem alloc_free_self (t : Fin V.np) (b : Nat) :
    (V.alloc s t b).free t = (s.free t).tail := by
  simp [VSch.alloc]

@[simp] theorem alloc_free_other {t t' : Fin V.np} (h : t' ≠ t) (b : Nat) :
    (V.alloc s t b).free t' = s.free t' := by
  simp [VSch.alloc, h]

@[simp] theorem alloc_ix (t : Fin V.np) (b : Nat) :
    (V.alloc s t b).ix = s.ix := rfl

@[simp] theorem alloc_val_row_self (t : Fin V.np) (b : Nat) (f : Ident) :
    (V.alloc s t b).val (.row b) f = V.zeroAt t [.fld f] := by
  simp [VSch.alloc]

@[simp] theorem alloc_val_row_other (t : Fin V.np) {b b' : Nat} (h : b' ≠ b) (f : Ident) :
    (V.alloc s t b).val (.row b') f = s.val (.row b') f := by
  simp [VSch.alloc, h]

@[simp] theorem alloc_val_glob (t : Fin V.np) (b : Nat) (g f : Ident) :
    (V.alloc s t b).val (.glob g) f = s.val (.glob g) f := rfl

@[simp] theorem dealloc_live_self (t : Fin V.np) (b : Nat) :
    (V.dealloc s t b).live t = (s.live t).erase b := by
  simp [VSch.dealloc]

@[simp] theorem dealloc_live_other {t t' : Fin V.np} (h : t' ≠ t) (b : Nat) :
    (V.dealloc s t b).live t' = s.live t' := by
  simp [VSch.dealloc, h]

@[simp] theorem dealloc_free_self (t : Fin V.np) (b : Nat) :
    (V.dealloc s t b).free t = b :: s.free t := by
  simp [VSch.dealloc]

@[simp] theorem dealloc_free_other {t t' : Fin V.np} (h : t' ≠ t) (b : Nat) :
    (V.dealloc s t b).free t' = s.free t' := by
  simp [VSch.dealloc, h]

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

/-- `Insert` into a constant-room, trivial-fit index (`Llist` or `Rbtree`), lifted to `V.Abs`. -/
theorem ix_insert_const_callAt (hN : V.NamesOk) {m : Mem} (hA : V.Abs m s) {k : Fin V.ni} {o : Obj} {b : Nat}
    (ho : V.Owner s k o) (hb : b ∈ s.live (V.elem k)) (hout : ∀ o', b ∉ s.ix k o')
    (hfit : (V.spec s k).Fit m o.path (V.viewOf s k o) (rowP b))
    (hrc : (V.ix k).roomC = some (2 ^ 29))
    (hlen : (s.ix k o).length + 3 < 2 ^ 29) (d : Nat) :
    ∃ m', callAt p (d + (V.ix k).kIns) m ((V.ixc k).fn (V.spec s k).insOp)
        (argsV (V.ixc k) o.path ++ [.ptr (rowP b)]) = .ok (m', (V.spec s k).insRet) ∧
      V.Abs m' (s.setIx k o ((V.ix k).insN (V.key s k) (s.ix k o) b)) := by
  obtain ⟨F, hAF⟩ := hA
  obtain ⟨m', hc, hAF'⟩ := ix_insert hN hAF ho hb hout hfit hlen (Or.inr ⟨2 ^ 29, hrc, by omega⟩) d
  exact ⟨m', hc, F, hAF'⟩

/-- `Insert` / `InsertMaybe` into a reserved index (`Ohash`, `Thash`, `Bheap`), lifted to `V.Abs`. -/
theorem ix_insert_cap_callAt (hN : V.NamesOk) {m : Mem} (hA : V.Abs m s) {k : Fin V.ni} {o : Obj} {b : Nat}
    (ho : V.Owner s k o) (hb : b ∈ s.live (V.elem k)) (hout : ∀ o', b ∉ s.ix k o')
    (hfit : (V.spec s k).Fit m o.path (V.viewOf s k o) (rowP b))
    (hlen : (s.ix k o).length + 3 < 2 ^ 29)
    (hroom : (s.ix k o).length + 1 ≤ s.cap k o) (d : Nat) :
    ∃ m', callAt p (d + (V.ix k).kIns) m ((V.ixc k).fn (V.spec s k).insOp)
        (argsV (V.ixc k) o.path ++ [.ptr (rowP b)]) = .ok (m', (V.spec s k).insRet) ∧
      V.Abs m' (s.setIx k o ((V.ix k).insN (V.key s k) (s.ix k o) b)) := by
  obtain ⟨F, hAF⟩ := hA
  obtain ⟨m', hc, hAF'⟩ := ix_insert hN hAF ho hb hout hfit hlen (Or.inl hroom) d
  exact ⟨m', hc, F, hAF'⟩

/-- `<Pool>_Alloc()` on a pool with a non-empty free list (`s.free t = b :: rest`), lifted to `V.Abs`. -/
theorem pool_alloc_callAt (hN : V.NamesOk) (hZ : V.ZeroOk) {m : Mem} (hA : V.Abs m s)
    {t : Fin V.np} {b : Nat} {rest : List Nat} (hf : s.free t = b :: rest)
    (hlkM : lookupFun p ((V.pool t).fn "AllocMaybe") = .ok (Tpool.allocMaybeDef (V.pool t) V.structs))
    (hlkA : lookupFun p ((V.pool t).fn "Alloc") = .ok (Tpool.allocDef (V.pool t)))
    (hz : Tpool.ZOk (V.pool t) V.structs p) (d : Nat) :
    ∃ m', callAt p (d + 1) m ((V.pool t).fn "Alloc") [] = .ok (m', some (encR (some b))) ∧
      (∀ t', b ∉ s.live t') ∧ V.Abs m' (V.alloc s t b) := by
  obtain ⟨F, hAF⟩ := hA
  have hown : OwnerAt (V.pool t) V.gP := by unfold OwnerAt; rw [hZ.root t]; rfl
  have hargs : argsV (V.pool t) V.gP = [] := by unfold argsV; rw [hZ.root t]
  obtain ⟨m', hc, hbl, -, hA'⟩ := pool_alloc hN hZ hAF hf hlkM hz hown d
  have hcA := Tpool.alloc_ok hlkA hown ((hAF.pool t).glob hown) hc
  rw [hargs] at hcA
  exact ⟨m', hcA, hbl, hA'⟩

/-- `<Pool>_Delete(row)` on a live row outside all indexes, lifted to `V.Abs`. -/
theorem pool_delete_callAt (hN : V.NamesOk) (hZ : V.ZeroOk) {m : Mem} (hA : V.Abs m s)
    {t : Fin V.np} (hflat : V.flatB t = true)
    (hn : Tpool.NextIn (V.pool t) V.structs) (hz : Tpool.ZOk (V.pool t) V.structs p)
    {b : Nat} (hb : b ∈ s.live t) (hout : ∀ k o, b ∉ s.ix k o) (hown0 : ∀ k o, OfRow b o → s.ix k o = [])
    {elem : Ident} {xs : List XrefIx} (hlkU : lookupFun p s!"{elem}_Unxref" = .ok (unxrefDef elem xs))
    (hlkD : lookupFun p ((V.pool t).fn "Delete") = .ok (Tpool.deleteDef (V.pool t) (some s!"{elem}_Unxref")))
    (hxs : ∀ x ∈ xs, ∃ k, V.ixc k = x.ix.ctx ∧ V.elem k = t)
    (hvs : ∀ x ∈ xs, ∀ v, x.via = some v → v ∈ V.rowVals t) (d : Nat) :
    ∃ m', callAt p (d + 1) m ((V.pool t).fn "Delete") [.ptr (rowP b)] = .ok (m', none) ∧
      V.Abs m' (V.dealloc s t b) := by
  obtain ⟨F, hAF⟩ := hA
  obtain ⟨m', hc, hA'⟩ := pool_delete hN hZ hAF hflat hn hz hb hout hown0 hlkU hlkD hxs hvs d
  have hargs : argsV (V.pool t) V.gP = [] := by unfold argsV; rw [hZ.root t]
  rw [hargs, List.nil_append] at hc
  exact ⟨m', hc, hA'⟩

/-- Pure key-uniqueness implies `Ohash` `Fit` on memory holding `s`. -/
theorem ohash_fit {k : Fin V.ni} {o : Obj} {b : Nat} {t : OhashC.Oh}
    (hb : b ∈ s.live (V.elem k)) (hkv : t.key ∈ V.rowVals (V.elem k))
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
    (hb : b ∈ s.live (V.elem k)) (hkv : t.key ∈ V.rowVals (V.elem k))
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
    (hb : b ∈ s.live (V.elem k)) (hkv : t.key ∈ V.rowVals (V.elem k))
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
    (hb : b ∈ s.live (V.elem k)) (hkv : t.key ∈ V.rowVals (V.elem k))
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
    (hb : b ∈ s.ix k o) : b ∈ s.live (V.elem k) := by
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

end Amcc.View
