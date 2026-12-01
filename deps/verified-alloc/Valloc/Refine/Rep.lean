import Valloc.Model.Inv
import Valloc.Refine.Ops
import Valloc.Refine.Bits

/-!
# How a model heap sits in C memory

`loc a` names the C region that holds model address `a`; the C pointer to
`a` is `pt st loc a`. A model state is represented when:

* every model region lies inside one C region (`RegOk`);
* the header words of each region's blocks and of its sentinel hold the
  block's size and flags and the previous block's address (`HdrReq`);
* the link words of each class list's blocks hold the next and previous
  addresses in the list (`ListReq`), and `heads[c]` the first;
* the bitmaps say which lists are non-empty.

Requirements are stated as predicates `Req a v` ("address `a` must hold
`v`"), so an operation's effect is checked address by address.
-/

namespace Valloc.Refine

open Valloc.C Valloc.Model

/-- The base address of C region `r`. -/
def _root_.Valloc.C.St.baseOf (st : St) (r : Nat) : Nat :=
  match st.regions r with
  | some R => R.base
  | none => 0

/-- The C pointer to model address `a`. -/
def pt (st : St) (loc : Nat → Nat) (a : Nat) : Val := .ptr (loc a) (a - st.baseOf (loc a))

def pto (st : St) (loc : Nat → Nat) : Option Nat → Val
  | some a => pt st loc a
  | none => .null

/-- C regions do not overlap. -/
def _root_.Valloc.C.St.Disjoint (st : St) : Prop :=
  ∀ r r' R R', st.regions r = some R → st.regions r' = some R' → r ≠ r' →
    R.base + R.len ≤ R'.base ∨ R'.base + R'.len ≤ R.base

/-- `a` is a word inside the C region `loc a`. -/
def PtOk (st : St) (loc : Nat → Nat) (a : Nat) : Prop :=
  ∃ CR : C.Region, st.regions (loc a) = some CR ∧ CR.base ≤ a ∧ a + 8 ≤ CR.base + CR.len ∧ a % 8 = 0

/-! ## Pointers -/

theorem PtOk.wordOk {st : St} {loc : Nat → Nat} {a : Nat} (h : PtOk st loc a) :
    st.wordOk (loc a) (a - st.baseOf (loc a)) = true := by
  obtain ⟨CR, h1, h2, h3, h4⟩ := h
  simp only [St.wordOk, St.baseOf, h1]
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  omega

theorem PtOk.addr {st : St} {loc : Nat → Nat} {a : Nat} (h : PtOk st loc a) (k : Nat) :
    st.addr (loc a) (a - st.baseOf (loc a) + k) = a + k := by
  obtain ⟨CR, h1, h2, _, _⟩ := h
  simp only [St.addr, St.baseOf, h1]
  omega

theorem baseOf_eq {st : St} {r : Nat} {R : C.Region} (h : st.regions r = some R) :
    st.baseOf r = R.base := by simp [St.baseOf, h]

/-- Comparing pointers to two model words compares the addresses. -/
theorem binop_eq_pt {st : St} {loc : Nat → Nat} {a a' : Nat} (hd : st.Disjoint)
    (ha : PtOk st loc a) (ha' : PtOk st loc a') :
    binop st .eq (pt st loc a) (pt st loc a') = .ok (boolVal (decide (a = a'))) := by
  have w := ha.wordOk
  have w' := ha'.wordOk
  obtain ⟨CR, h1, h2, h3, _⟩ := ha
  obtain ⟨CR', h1', h2', h3', _⟩ := ha'
  simp only [pt]
  by_cases hr : loc a = loc a'
  · rw [hr] at h1 ⊢
    rw [h1] at h1'; cases h1'
    rw [binop_eq_ptr_same, baseOf_eq h1]
    congr 2
    apply decide_eq_decide.2
    omega
  · rw [binop_eq_ptr_diff hr w w']
    have := hd _ _ _ _ h1 h1' hr
    congr 2
    simp only [Bool.false_eq, decide_eq_false_iff_not]
    omega

theorem binop_ne_pt {st : St} {loc : Nat → Nat} {a a' : Nat} (hd : st.Disjoint)
    (ha : PtOk st loc a) (ha' : PtOk st loc a') :
    binop st .ne (pt st loc a) (pt st loc a') = .ok (boolVal (decide (a ≠ a'))) := by
  have w := ha.wordOk
  have w' := ha'.wordOk
  obtain ⟨CR, h1, h2, h3, _⟩ := ha
  obtain ⟨CR', h1', h2', h3', _⟩ := ha'
  simp only [pt]
  by_cases hr : loc a = loc a'
  · rw [hr] at h1 ⊢
    rw [h1] at h1'; cases h1'
    rw [binop_ne_ptr_same, baseOf_eq h1]
    congr 2
    apply decide_eq_decide.2
    omega
  · simp only [binop, hr, if_false, w, w', Bool.and_self, if_true]
    have := hd _ _ _ _ h1 h1' hr
    congr 2
    simp only [Bool.true_eq, decide_eq_true_eq]
    omega

@[simp] theorem pto_none {st : St} {loc : Nat → Nat} : pto st loc none = .null := rfl
@[simp] theorem pto_some {st : St} {loc : Nat → Nat} {a : Nat} : pto st loc (some a) = pt st loc a := rfl

/-- Loading an integer word through a pointer to a model address. -/
theorem load_pt_int {st : St} {loc : Nat → Nat} {a k x : Nat} (h : PtOk st loc (a + k))
    (hl : loc (a + k) = loc a) (hk : st.baseOf (loc a) ≤ a) (hx : st.word (a + k) = .int .w64 x) :
    load st false (pt st loc a) (.int .w64 k) = .ok (.int .w64 x) := by
  have hw := h.wordOk
  have ha := h.addr 0
  rw [hl] at hw ha
  simp only [pt, load]
  have e : a - st.baseOf (loc a) + k = a + k - st.baseOf (loc a) := by omega
  rw [e, hw, if_pos rfl, Nat.add_zero] at *
  rw [ha, Nat.add_zero, hx]

/-- Loading a pointer word. -/
theorem load_pt_ptr {st : St} {loc : Nat → Nat} {a k : Nat} {v : Val} (h : PtOk st loc (a + k))
    (hl : loc (a + k) = loc a) (hk : st.baseOf (loc a) ≤ a) (hx : st.word (a + k) = v)
    (hv : (∃ r o, v = .ptr r o) ∨ v = .null) :
    load st true (pt st loc a) (.int .w64 k) = .ok v := by
  have hw := h.wordOk
  have ha := h.addr 0
  rw [hl] at hw ha
  simp only [pt, load]
  have e : a - st.baseOf (loc a) + k = a + k - st.baseOf (loc a) := by omega
  rw [e, hw, if_pos rfl, Nat.add_zero] at *
  rw [ha, Nat.add_zero, hx]
  rcases hv with ⟨r, o, rfl⟩ | rfl <;> rfl

end Valloc.Refine

namespace Valloc.Refine

open Valloc.C Valloc.Model

/-! ## Words of headers and lists -/

def prevFreeOf : Option Block → Bool
  | some b => b.free
  | none => false

@[simp] theorem prevFreeOf_some {b : Block} : prevFreeOf (some b) = b.free := rfl
@[simp] theorem prevFreeOf_none : prevFreeOf none = false := rfl

/-- The flag bits of a block's size word. -/
def flags (b : Block) (pf : Bool) : Nat := (if b.free then 1 else 0) + (if pf then 2 else 0)

/-- Header words of blocks `l` after physical predecessor `prev`. -/
def HOk (st : St) (loc : Nat → Nat) : Option Block → List Block → Prop
  | _, [] => True
  | prev, b :: bs =>
    st.word b.addr = pto st loc (prev.map Block.addr) ∧
    st.word (b.addr + 8) = .int .w64 (b.size + flags b (prevFreeOf prev)) ∧
    HOk st loc (some b) bs

/-- The sentinel's words, after the last block. -/
def SOk (st : St) (loc : Nat → Nat) (last : Option Block) (T : Nat) : Prop :=
  st.word T = pto st loc (last.map Block.addr) ∧
  st.word (T + 8) = .int .w64 (if prevFreeOf last then 2 else 0)

/-- Link words of list segment `l`, entered from `prev`, leaving to `nxt`. -/
def LOk (st : St) (loc : Nat → Nat) : Option Nat → List Nat → Option Nat → Prop
  | _, [], _ => True
  | prev, x :: xs, nxt =>
    st.word (x + 24) = pto st loc prev ∧
    st.word (x + 16) = pto st loc (xs.head?.or nxt) ∧
    LOk st loc (some x) xs nxt

/-- The last element, or `prev` for an empty list. -/
def lastOr {β : Type} (prev : Option β) (l : List β) : Option β := l.getLast?.or prev

theorem HOk_append {st : St} {loc : Nat → Nat} :
    ∀ {prev : Option Block} {l₁ l₂ : List Block},
      HOk st loc prev (l₁ ++ l₂) ↔ HOk st loc prev l₁ ∧ HOk st loc (lastOr prev l₁) l₂
  | prev, [], l₂ => by simp [HOk, lastOr]
  | prev, b :: l₁, l₂ => by
    simp only [List.cons_append, HOk]
    rw [HOk_append]
    have : lastOr (some b) l₁ = lastOr prev (b :: l₁) := by
      cases l₁ <;> simp [lastOr, List.getLast?_cons]
    rw [this]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2, h3⟩, h4⟩
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨h1, h2, h3, h4⟩

theorem LOk_append {st : St} {loc : Nat → Nat} :
    ∀ {prev nxt : Option Nat} {l₁ l₂ : List Nat},
      LOk st loc prev (l₁ ++ l₂) nxt ↔
        LOk st loc prev l₁ (l₂.head?.or nxt) ∧ LOk st loc (lastOr prev l₁) l₂ nxt
  | prev, nxt, [], l₂ => by simp [LOk, lastOr]
  | prev, nxt, x :: l₁, l₂ => by
    simp only [List.cons_append, LOk]
    rw [LOk_append]
    have e1 : lastOr (some x) l₁ = lastOr prev (x :: l₁) := by
      cases l₁ <;> simp [lastOr, List.getLast?_cons]
    have e2 : (l₁ ++ l₂).head?.or nxt = l₁.head?.or (l₂.head?.or nxt) := by
      cases l₁ <;> simp
    rw [e1, e2]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2, h3⟩, h4⟩
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨h1, h2, h3, h4⟩

/-! ## Writes -/

@[simp] theorem _root_.Valloc.C.St.write_word {st : St} {a a' : Nat} {v : Val} :
    (st.write a v).word a' = if a' = a then v else st.word a' := rfl
@[simp] theorem _root_.Valloc.C.St.write_regions {st : St} {a : Nat} {v : Val} :
    (st.write a v).regions = st.regions := rfl
@[simp] theorem _root_.Valloc.C.St.write_obj {st : St} {a : Nat} {v : Val} : (st.write a v).obj = st.obj := rfl
@[simp] theorem _root_.Valloc.C.St.setObj_word {st : St} {id i : Nat} {f : Field} {v : Val} :
    (st.setObj id f i v).word = st.word := rfl
@[simp] theorem _root_.Valloc.C.St.setObj_regions {st : St} {id i : Nat} {f : Field} {v : Val} :
    (st.setObj id f i v).regions = st.regions := rfl
@[simp] theorem _root_.Valloc.C.St.setObj_obj {st : St} {id i id' i' : Nat} {f f' : Field} {v : Val} :
    (st.setObj id f i v).obj id' f' i' = if id' = id ∧ f' = f ∧ i' = i then v else st.obj id' f' i' :=
  rfl

/-- `pt` depends only on the regions. -/
theorem pt_congr {st st' : St} (h : st'.regions = st.regions) (loc : Nat → Nat) (a : Nat) :
    pt st' loc a = pt st loc a := by
  simp [pt, St.baseOf, h]

theorem pto_congr {st st' : St} (h : st'.regions = st.regions) (loc : Nat → Nat) (a : Option Nat) :
    pto st' loc a = pto st loc a := by
  cases a <;> simp [pt_congr h]

/-- Header words survive writes elsewhere. -/
theorem HOk.frame {st st' : St} {loc : Nat → Nat} (hr : st'.regions = st.regions) :
    ∀ {prev : Option Block} {l : List Block}, HOk st loc prev l →
      (∀ b ∈ l, st'.word b.addr = st.word b.addr ∧ st'.word (b.addr + 8) = st.word (b.addr + 8)) →
      HOk st' loc prev l
  | _, [], _, _ => trivial
  | prev, b :: bs, ⟨h1, h2, h3⟩, hw => by
    obtain ⟨w1, w2⟩ := hw b (by simp)
    refine ⟨by rw [w1, h1, pto_congr hr], by rw [w2, h2], HOk.frame hr h3 ?_⟩
    intro c hc; exact hw c (by simp [hc])

theorem LOk.frame {st st' : St} {loc : Nat → Nat} (hr : st'.regions = st.regions) :
    ∀ {prev nxt : Option Nat} {l : List Nat}, LOk st loc prev l nxt →
      (∀ x ∈ l, st'.word (x + 16) = st.word (x + 16) ∧ st'.word (x + 24) = st.word (x + 24)) →
      LOk st' loc prev l nxt
  | _, _, [], _, _ => trivial
  | prev, nxt, x :: xs, ⟨h1, h2, h3⟩, hw => by
    obtain ⟨w1, w2⟩ := hw x (by simp)
    refine ⟨by rw [w2, h1, pto_congr hr], by rw [w1, h2, pto_congr hr], LOk.frame hr h3 ?_⟩
    intro c hc; exact hw c (by simp [hc])

end Valloc.Refine

namespace Valloc.Refine

open Valloc.C Valloc.Model

/-- The words at `x`, `x + 8`, `x + 16`, `x + 24` are in `x`'s C region. -/
structure WordsOk (st : St) (loc : Nat → Nat) (x : Nat) : Prop where
  base : st.baseOf (loc x) ≤ x
  w0 : PtOk st loc x
  w8 : PtOk st loc (x + 8)
  w16 : PtOk st loc (x + 16)
  w24 : PtOk st loc (x + 24)
  l8 : loc (x + 8) = loc x
  l16 : loc (x + 16) = loc x
  l24 : loc (x + 24) = loc x

theorem WordsOk.congr {st st' : St} {loc : Nat → Nat} {x : Nat} (h : WordsOk st loc x)
    (hr : st'.regions = st.regions) : WordsOk st' loc x := by
  have hb : ∀ r, st'.baseOf r = st.baseOf r := fun r => by simp [St.baseOf, hr]
  have hp : ∀ a, PtOk st loc a → PtOk st' loc a := fun a ⟨CR, h1, h2⟩ => ⟨CR, by rw [hr]; exact h1, h2⟩
  exact ⟨by rw [hb]; exact h.base, hp _ h.w0, hp _ h.w8, hp _ h.w16, hp _ h.w24, h.l8, h.l16, h.l24⟩

/-- The header word of `x` (all a header read needs; the sentinel has no more). -/
structure HdrOk (st : St) (loc : Nat → Nat) (x : Nat) : Prop where
  base : st.baseOf (loc x) ≤ x
  w8 : PtOk st loc (x + 8)
  l8 : loc (x + 8) = loc x

theorem WordsOk.hdr {st : St} {loc : Nat → Nat} {x : Nat} (h : WordsOk st loc x) : HdrOk st loc x :=
  ⟨h.base, h.w8, h.l8⟩

/-- The control object: list heads and bitmaps for the lists `L`. -/
structure CtlOk (st : St) (hid : Nat) (loc : Nat → Nat) (L : Nat → List Nat) : Prop where
  heads : ∀ c < classes, st.obj hid .heads c = pto st loc (L c).head?
  slbm : ∀ fl < 24, ∃ m, st.obj hid .sl_bitmap fl = .int .w32 m ∧ m < 2 ^ 32 ∧
    ∀ i < 32, m.testBit i = !(L (fl * 32 + i)).isEmpty
  flbm : ∃ m, st.obj hid .fl_bitmap 0 = .int .w32 m ∧ m < 2 ^ 32 ∧
    ∀ i < 32, m.testBit i = (decide (i < 24) && (List.range 32).any fun j => !(L (i * 32 + j)).isEmpty)

/-- A model heap represented in C memory. -/
structure Rep (st : St) (hid : Nat) (loc : Nat → Nat) (s : State) : Prop where
  disj : st.Disjoint
  regs : ∀ R ∈ s.regions, ∃ CR : C.Region, st.regions (loc R.base) = some CR ∧ CR.base ≤ R.base ∧
    R.base + R.len ≤ CR.base + CR.len ∧ ∀ a, R.base ≤ a → a < R.base + R.len → loc a = loc R.base
  hdr : ∀ R ∈ s.regions, R.big = true →
    HOk st loc none R.blocks ∧ SOk st loc R.blocks.getLast? R.sentinel
  lst : ∀ c < classes, LOk st loc none (s.getList c) none
  ctl : CtlOk st hid loc s.getList

/-! ## Stores -/

theorem store_pt_int {st : St} {loc : Nat → Nat} {a k x : Nat} (h : PtOk st loc (a + k))
    (hl : loc (a + k) = loc a) (hk : st.baseOf (loc a) ≤ a) :
    store st false (pt st loc a) (.int .w64 k) (.int .w64 x) = .ok (st.write (a + k) (.int .w64 x)) := by
  have hw := h.wordOk
  have ha := h.addr 0
  rw [hl] at hw ha
  simp only [pt, store]
  have e : a - st.baseOf (loc a) + k = a + k - st.baseOf (loc a) := by omega
  rw [e, hw, if_pos rfl, Nat.add_zero] at *
  rw [ha, Nat.add_zero]

theorem store_pt_ptr {st : St} {loc : Nat → Nat} {a k : Nat} {v : Val} (h : PtOk st loc (a + k))
    (hl : loc (a + k) = loc a) (hk : st.baseOf (loc a) ≤ a)
    (hv : (∃ r o, v = .ptr r o) ∨ v = .null) :
    store st true (pt st loc a) (.int .w64 k) v = .ok (st.write (a + k) v) := by
  have hw := h.wordOk
  have ha := h.addr 0
  rw [hl] at hw ha
  simp only [pt, store]
  have e : a - st.baseOf (loc a) + k = a + k - st.baseOf (loc a) := by omega
  rw [e, hw, if_pos rfl, Nat.add_zero] at *
  rw [ha, Nat.add_zero]
  rcases hv with ⟨r, o, rfl⟩ | rfl <;> rfl

theorem pto_kind {st : St} {loc : Nat → Nat} (a : Option Nat) :
    (∃ r o, pto st loc a = .ptr r o) ∨ pto st loc a = .null := by
  cases a with
  | none => exact Or.inr rfl
  | some x => exact Or.inl ⟨_, _, rfl⟩

end Valloc.Refine

namespace Valloc.Refine
open Valloc.C

@[simp] theorem pt_ne_undef {st : St} {loc : Nat → Nat} {a : Nat} : pt st loc a ≠ .undef := by
  simp [pt]
@[simp] theorem pto_ne_undef {st : St} {loc : Nat → Nat} {a : Option Nat} : pto st loc a ≠ .undef := by
  cases a <;> simp [pto]

end Valloc.Refine

namespace Valloc.Refine
open Valloc.C

@[simp] theorem pt_write {st : St} {loc : Nat → Nat} {a x : Nat} {v : Val} :
    pt (st.write a v) loc x = pt st loc x := rfl
@[simp] theorem pt_setObj {st : St} {loc : Nat → Nat} {id i x : Nat} {f : Field} {v : Val} :
    pt (st.setObj id f i v) loc x = pt st loc x := rfl
@[simp] theorem pto_write {st : St} {loc : Nat → Nat} {a : Nat} {x : Option Nat} {v : Val} :
    pto (st.write a v) loc x = pto st loc x := by cases x <;> rfl
@[simp] theorem pto_setObj {st : St} {loc : Nat → Nat} {id i : Nat} {x : Option Nat} {f : Field} {v : Val} :
    pto (st.setObj id f i v) loc x = pto st loc x := by cases x <;> rfl

end Valloc.Refine

namespace Valloc.Refine
open Valloc.C

/-- `p + k` on a pointer to a model address. -/
theorem ptrAdd_pt {st : St} {loc : Nat → Nat} {a k : Nat} (h : PtOk st loc (a + k))
    (hl : loc (a + k) = loc a) (hk : st.baseOf (loc a) ≤ a) :
    ptrAdd st (pt st loc a) (.int .w64 k) false = .ok (pt st loc (a + k)) := by
  obtain ⟨CR, h1, h2, h3, _⟩ := h
  rw [hl] at h1
  have hb := baseOf_eq h1
  rw [hb] at hk
  simp only [pt, ptrAdd, h1, hl, hb, Bool.false_eq_true, if_false, if_true]
  rw [if_pos (by omega)]
  congr 2; omega

/-- `p - k` on a pointer to a model address. -/
theorem ptrSub_pt {st : St} {loc : Nat → Nat} {a k : Nat} (h : PtOk st loc (a - k))
    (hl : loc (a - k) = loc a) (hk : st.baseOf (loc a) + k ≤ a) :
    ptrAdd st (pt st loc a) (.int .w64 k) true = .ok (pt st loc (a - k)) := by
  obtain ⟨CR, h1, h2, h3, _⟩ := h
  rw [hl] at h1
  have hb := baseOf_eq h1
  rw [hb] at hk
  simp only [pt, ptrAdd, h1, hl, hb, Bool.false_eq_true, if_false, if_true]
  rw [if_pos (by omega)]
  congr 2; omega

end Valloc.Refine

namespace Valloc.Refine
open Valloc.C

theorem binop_band_clear {st : St} {s f g : Nat} (hs : s % 4 = 0) (hf : f < 4) (hg : g < 4)
    (hlt : s < 2 ^ 64) :
    binop st .band (.int .w64 (s + f)) (.int .w64 (18446744073709551615 - g)) =
      .ok (.int .w64 (s + (f &&& (3 - g)))) := by
  rw [binop_band]; congr 2
  exact hdr_clear hs hf hg hlt

end Valloc.Refine

namespace Valloc.Refine
open Valloc.C

/-! Pointer lemmas for a pointer formed at another state with the same regions. -/

theorem load_pt_int' {st st₀ : St} {loc : Nat → Nat} {a k x : Nat} (h0 : st₀.regions = st.regions)
    (h : PtOk st loc (a + k)) (hl : loc (a + k) = loc a) (hk : st.baseOf (loc a) ≤ a)
    (hx : st.word (a + k) = .int .w64 x) :
    load st false (pt st₀ loc a) (.int .w64 k) = .ok (.int .w64 x) := by
  rw [pt_congr h0]; exact load_pt_int h hl hk hx

theorem load_pt_ptr' {st st₀ : St} {loc : Nat → Nat} {a k : Nat} {v : Val} (h0 : st₀.regions = st.regions)
    (h : PtOk st loc (a + k)) (hl : loc (a + k) = loc a) (hk : st.baseOf (loc a) ≤ a)
    (hx : st.word (a + k) = v) (hv : (∃ r o, v = .ptr r o) ∨ v = .null) :
    load st true (pt st₀ loc a) (.int .w64 k) = .ok v := by
  rw [pt_congr h0]; exact load_pt_ptr h hl hk hx hv

theorem store_pt_int' {st st₀ : St} {loc : Nat → Nat} {a k x : Nat} (h0 : st₀.regions = st.regions)
    (h : PtOk st loc (a + k)) (hl : loc (a + k) = loc a) (hk : st.baseOf (loc a) ≤ a) :
    store st false (pt st₀ loc a) (.int .w64 k) (.int .w64 x) = .ok (st.write (a + k) (.int .w64 x)) := by
  rw [pt_congr h0]; exact store_pt_int h hl hk

theorem store_pt_ptr' {st st₀ : St} {loc : Nat → Nat} {a k : Nat} {v : Val} (h0 : st₀.regions = st.regions)
    (h : PtOk st loc (a + k)) (hl : loc (a + k) = loc a) (hk : st.baseOf (loc a) ≤ a)
    (hv : (∃ r o, v = .ptr r o) ∨ v = .null) :
    store st true (pt st₀ loc a) (.int .w64 k) v = .ok (st.write (a + k) v) := by
  rw [pt_congr h0]; exact store_pt_ptr h hl hk hv

theorem ptrAdd_pt' {st st₀ : St} {loc : Nat → Nat} {a k : Nat} (h0 : st₀.regions = st.regions)
    (h : PtOk st loc (a + k)) (hl : loc (a + k) = loc a) (hk : st.baseOf (loc a) ≤ a) :
    ptrAdd st (pt st₀ loc a) (.int .w64 k) false = .ok (pt st₀ loc (a + k)) := by
  rw [pt_congr h0, pt_congr h0]; exact ptrAdd_pt h hl hk

theorem ptrSub_pt' {st st₀ : St} {loc : Nat → Nat} {a k : Nat} (h0 : st₀.regions = st.regions)
    (h : PtOk st loc (a - k)) (hl : loc (a - k) = loc a) (hk : st.baseOf (loc a) + k ≤ a) :
    ptrAdd st (pt st₀ loc a) (.int .w64 k) true = .ok (pt st₀ loc (a - k)) := by
  rw [pt_congr h0, pt_congr h0]; exact ptrSub_pt h hl hk

/-- Stepping back over a header: `(a + k) - k` is `a`. -/
theorem ptrSub_pt_add' {st st₀ : St} {loc : Nat → Nat} {a k : Nat} (h0 : st₀.regions = st.regions)
    (h : PtOk st loc a) (hl : loc a = loc (a + k)) (hk : st.baseOf (loc (a + k)) + k ≤ a + k) :
    ptrAdd st (pt st₀ loc (a + k)) (.int .w64 k) true = .ok (pt st₀ loc a) := by
  have := ptrSub_pt' (a := a + k) (k := k) h0 (by simpa using h) (by simpa using hl) hk
  simpa using this

theorem binop_eq_pt' {st st₀ st₁ : St} {loc : Nat → Nat} {a a' : Nat} (h0 : st₀.regions = st.regions)
    (h1 : st₁.regions = st.regions) (hd : st.Disjoint)
    (ha : PtOk st loc a) (ha' : PtOk st loc a') :
    binop st .eq (pt st₀ loc a) (pt st₁ loc a') = .ok (boolVal (decide (a = a'))) := by
  rw [pt_congr h0, pt_congr h1]; exact binop_eq_pt hd ha ha'

theorem binop_ne_pt' {st st₀ st₁ : St} {loc : Nat → Nat} {a a' : Nat} (h0 : st₀.regions = st.regions)
    (h1 : st₁.regions = st.regions) (hd : st.Disjoint)
    (ha : PtOk st loc a) (ha' : PtOk st loc a') :
    binop st .ne (pt st₀ loc a) (pt st₁ loc a') = .ok (boolVal (decide (a ≠ a'))) := by
  rw [pt_congr h0, pt_congr h1]; exact binop_ne_pt hd ha ha'

end Valloc.Refine
