import Amcc.Codegen.CSem
import Amcc.CSubset.Span

/-!
# Representation invariants and expression refinement (`CSubset` → `CSem`)

Defines the representation relations linking `CSubset` values, stores, and
memories to ISO C17 values, stores, and memories (`Codegen.CSem`), together
with:

1. **`ValRep` & `StoredRep`**: C17 rvalue representation (allowing promoted
   `int`/`unsigned int` for `uint8_t` and `int` for `bool`, reusing `IntC.Rep`
   and `SpanC.Rep`) and storage representation (exact C storage types).
2. **Type-indexed memory invariant (`MemTyped`, `StoreTyped`)**: structural
   value typing `ValHasTy` indexed by a monotone block-type map `HeapTypes`,
   giving clean `readPath` / `writePath` / `alloc` / `free` preservation.
3. **C17 helper soundness**: proves the six `static inline` `cs_*` helpers
   (`cs_is_neg`, `cs_slt`, `cs_sle`, `cs_add_ovf`, `cs_sub_ovf`, `cs_mul_ovf`)
   evaluated under C17 unsigned 64-bit semantics agree with `CSubset.evalUn` /
   `CSubset.evalSignedBin`.
4. **LValue & expression refinement (`cResolveLVal_refines`, `cEvalExpr_refines`)**:
   proves that whenever `Parse.resolveL` / `Parse.resolveE` resolves a raw
   parsed C17 lvalue/expression to a well-typed `CSubset` lvalue/expression
   whose `CSubset` evaluation succeeds, ISO C17 evaluation in `CSem` is defined
   (no UB) and produces a `ValRep`-related C17 value.
-/

namespace Codegen
namespace CRep

open CSubset Parse IntC SpanC CSem

/-! ## Pairwise list relation (`Forall₂`, since AMCC has no Mathlib) -/

/-- Elementwise binary relation on two lists of equal length. -/
inductive Forall₂ {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil  : Forall₂ R [] []
  | cons {a b as bs} : R a b → Forall₂ R as bs → Forall₂ R (a :: as) (b :: bs)

theorem Forall₂.length_eq {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : Forall₂ R xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem Forall₂.append {α β : Type} {R : α → β → Prop} {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h₁ : Forall₂ R xs₁ ys₁) (h₂ : Forall₂ R xs₂ ys₂) : Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hd _ ih => exact .cons hd ih

theorem Forall₂.mono {α β : Type} {R S : α → β → Prop} (hRS : ∀ a b, R a b → S a b)
    {xs : List α} {ys : List β} (h : Forall₂ R xs ys) : Forall₂ S xs ys := by
  induction h with
  | nil => exact .nil
  | cons hd _ ih => exact .cons (hRS _ _ hd) ih

/-! ## Value, environment, heap, host, and store representation -/

mutual
/-- Rvalue representation: C17 value `cv` represents `CSubset` value `v`.
Allows C17 promoted types (`int`/`uint` for `u8`, `int` for `bool`). -/
def ValRep : CSem.Val → CSubset.Value → Prop
  | .scalar c,  .u8 a       => IntC.Rep c (.u8 a)
  | .scalar c,  .u32 a      => IntC.Rep c (.u32 a)
  | .scalar c,  .u64 a      => IntC.Rep c (.u64 a)
  | .scalar c,  .bool b     => IntC.Rep c (.bool b)
  | .null,      .null       => True
  | .ptr p,     .ptr q      => p = q
  | .span s,    .span P o n => SpanC.Rep (.span P o n) s
  | .strct cfs, .strct fs   => ValFieldsRep cfs fs
  | .arr cvs,   .arr vs     => ValListRep cvs vs
  | _,          _           => False

def ValFieldsRep : List (Ident × CSem.Val) → List (Ident × CSubset.Value) → Prop
  | [], [] => True
  | (k₁, v₁) :: r₁, (k₂, v₂) :: r₂ => k₁ = k₂ ∧ ValRep v₁ v₂ ∧ ValFieldsRep r₁ r₂
  | _, _ => False

def ValListRep : List CSem.Val → List CSubset.Value → Prop
  | [], [] => True
  | v₁ :: r₁, v₂ :: r₂ => ValRep v₁ v₂ ∧ ValListRep r₁ r₂
  | _, _ => False
end

mutual
/-- Storage representation: C17 value `cv` stored in memory or a local has its
exact declared C storage type (`uchar`, `uint`, `ull`, `bool`). -/
def StoredRep : CSem.Val → CSubset.Value → Prop
  | .scalar c,  .u8 a       => c.ty = .uchar ∧ c.v = a.toNat
  | .scalar c,  .u32 a      => c.ty = .uint ∧ c.v = a.toNat
  | .scalar c,  .u64 a      => c.ty = .ull ∧ c.v = a.toNat
  | .scalar c,  .bool b     => c.ty = .bool ∧ c.v = if b then 1 else 0
  | .null,      .null       => True
  | .ptr p,     .ptr q      => p = q
  | .span s,    .span P o n => SpanC.Rep (.span P o n) s
  | .strct cfs, .strct fs   => StoredFieldsRep cfs fs
  | .arr cvs,   .arr vs     => StoredListRep cvs vs
  | _,          _           => False

def StoredFieldsRep : List (Ident × CSem.Val) → List (Ident × CSubset.Value) → Prop
  | [], [] => True
  | (k₁, v₁) :: r₁, (k₂, v₂) :: r₂ => k₁ = k₂ ∧ StoredRep v₁ v₂ ∧ StoredFieldsRep r₁ r₂
  | _, _ => False

def StoredListRep : List CSem.Val → List CSubset.Value → Prop
  | [], [] => True
  | v₁ :: r₁, v₂ :: r₂ => StoredRep v₁ v₂ ∧ StoredListRep r₁ r₂
  | _, _ => False
end

theorem storedFieldsRep_iff {cfs : CEnv} {fs : CSubset.Env} :
    StoredFieldsRep cfs fs ↔ Forall₂ (fun a b => a.1 = b.1 ∧ StoredRep a.2 b.2) cfs fs := by
  induction cfs generalizing fs with
  | nil =>
    cases fs with
    | nil => exact ⟨fun _ => .nil, fun _ => trivial⟩
    | cons _ _ => exact ⟨False.elim, fun h => by cases h⟩
  | cons a rest ih =>
    cases fs with
    | nil =>
      simp only [StoredFieldsRep, false_iff]
      intro h; cases h
    | cons b bs =>
      simp only [StoredFieldsRep, ih]
      constructor
      · rintro ⟨hk, hv, hr⟩; exact .cons ⟨hk, hv⟩ hr
      · intro h; cases h with | cons hd tl => exact ⟨hd.1, hd.2, tl⟩

theorem storedListRep_iff {cvs : List CSem.Val} {vs : List Value} :
    StoredListRep cvs vs ↔ Forall₂ StoredRep cvs vs := by
  induction cvs generalizing vs with
  | nil =>
    cases vs with
    | nil => exact ⟨fun _ => .nil, fun _ => trivial⟩
    | cons _ _ => exact ⟨False.elim, fun h => by cases h⟩
  | cons a rest ih =>
    cases vs with
    | nil =>
      simp only [StoredListRep, false_iff]
      intro h; cases h
    | cons b bs =>
      simp only [StoredListRep, ih]
      constructor
      · rintro ⟨hv, hr⟩; exact .cons hv hr
      · intro h; cases h with | cons hd tl => exact ⟨hd, tl⟩

mutual
/-- Every stored representation is an rvalue representation. -/
theorem storedRep_valRep : ∀ {cv : CSem.Val} {v : Value}, StoredRep cv v → ValRep cv v
  | .scalar _, .u8 _, ⟨ht, hv⟩ => ⟨.inl ht, hv⟩
  | .scalar _, .u32 _, h => h
  | .scalar _, .u64 _, h => h
  | .scalar _, .bool _, ⟨ht, hv⟩ => ⟨.inl ht, hv⟩
  | .null, .null, _ => trivial
  | .ptr _, .ptr _, h => h
  | .span _, .span _ _ _, h => h
  | .strct _, .strct _, h => storedFieldsRep_valFieldsRep h
  | .arr _, .arr _, h => storedListRep_valListRep h

theorem storedFieldsRep_valFieldsRep : ∀ {cfs fs}, StoredFieldsRep cfs fs → ValFieldsRep cfs fs
  | [], [], _ => trivial
  | (_, _) :: _, (_, _) :: _, ⟨hk, hv, hr⟩ => ⟨hk, storedRep_valRep hv, storedFieldsRep_valFieldsRep hr⟩

theorem storedListRep_valListRep : ∀ {cvs vs}, StoredListRep cvs vs → ValListRep cvs vs
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨hv, hr⟩ => ⟨storedRep_valRep hv, storedListRep_valListRep hr⟩
end

/-- Optional return value representation. -/
def OptValRep : Option CSem.Val → Option CSubset.Value → Prop
  | none,    none   => True
  | some cv, some v => StoredRep cv v
  | _,       _      => False

/-- Environment representation (`CEnv` vs `CSubset.Env`). -/
def EnvRep (ce : CEnv) (e : CSubset.Env) : Prop :=
  Forall₂ (fun a b => a.1 = b.1 ∧ StoredRep a.2 b.2) ce e

/-- Heap representation (`CHeap` vs `CSubset.Heap`). -/
def HeapRep (ch : CHeap) (h : CSubset.Heap) : Prop :=
  Forall₂ (fun a b => a.1 = b.1 ∧ StoredRep a.2 b.2) ch h

/-- Host event representation. -/
def EventRep (ce : CEvent) (e : CSubset.Event) : Prop :=
  ce.1 = e.1 ∧ Forall₂ ValRep ce.2 e.2

/-- Host ABI compatibility between a C17 host and a `CSubset` host. -/
def HostRep (ch : CHost) (h : CSubset.Host) : Prop :=
  ∀ f cvs vs ctr tr,
    Forall₂ ValRep cvs vs →
    Forall₂ EventRep ctr tr →
    match h.reply f vs tr, ch.reply f cvs ctr with
    | .ret none,      .ret none      => True
    | .ret (some v),  .ret (some cv) => ValRep cv v
    | .trap k,        .trap k'       => k = k'
    | .stuck,         .stuck         => True
    | _,              _              => False

theorem hostRep_none : HostRep CHost.none CSubset.Host.none := by
  intro _ _ _ _ _ _ _; trivial

/-- Persistent memory representation (`CMem` vs `CSubset.Mem`). -/
structure MemRep (cm : CMem) (m : Mem) : Prop where
  glb  : EnvRep cm.glb m.glb
  hp   : HeapRep cm.hp m.hp
  next : cm.next = m.next
  tr   : Forall₂ EventRep cm.tr m.tr
  host : HostRep cm.host m.host
  ah   : cm.ah = m.ah
  al   : cm.al = m.al
  ro   : EnvRep cm.ro m.ro

/-- Full execution store representation (`CStore` vs `CSubset.Store`). -/
structure StoreRep (cσ : CStore) (σ : Store) : Prop where
  mem : MemRep cσ.toMem σ.toMem
  loc : EnvRep cσ.loc σ.loc

/-- Call-result representation (`CSem.CCallRes` vs `Except Err (Mem × Option Value)`). -/
def CallResRep : CCallRes → Except Err (Mem × Option Value) → Prop
  | .ok cm cr, .ok (m, r)        => MemRep cm m ∧ OptValRep cr r
  | .trap k,   .error (.trap k') => k = k'
  | _,         _                 => False

/-! ## Canonical lifting from `CSubset` values/memories to `CSem` -/

mutual
/-- Lift a `CSubset.Value` into its exact C17 storage representation. -/
def toCVal : CSubset.Value → CSem.Val
  | .u8 a       => .scalar ⟨.uchar, a.toNat⟩
  | .u32 a      => .scalar ⟨.uint, a.toNat⟩
  | .u64 a      => .scalar ⟨.ull, a.toNat⟩
  | .bool b     => .scalar ⟨.bool, if b then 1 else 0⟩
  | .null       => .null
  | .ptr p      => .ptr p
  | .span P o n => .span ⟨⟨P, o⟩, UInt32.ofNat n⟩
  | .strct fs   => .strct (toCFields fs)
  | .arr vs     => .arr (toCList vs)

def toCFields : List (Ident × CSubset.Value) → List (Ident × CSem.Val)
  | [] => []
  | (k, v) :: rest => (k, toCVal v) :: toCFields rest

def toCList : List CSubset.Value → List CSem.Val
  | [] => []
  | v :: rest => toCVal v :: toCList rest
end

mutual
/-- Every span length inside a value fits in `uint32_t` (automatic for all
values in memory since memory contains no spans). -/
def SpansFitU32 : CSubset.Value → Prop
  | .span _ _ n => n < 2 ^ 32
  | .strct fs   => SpansFitFields fs
  | .arr vs     => SpansFitList vs
  | _           => True

def SpansFitFields : List (Ident × CSubset.Value) → Prop
  | [] => True
  | (_, v) :: rest => SpansFitU32 v ∧ SpansFitFields rest

def SpansFitList : List CSubset.Value → Prop
  | [] => True
  | v :: rest => SpansFitU32 v ∧ SpansFitList rest
end

mutual
theorem storedRep_toCVal : ∀ {v : Value}, SpansFitU32 v → StoredRep (toCVal v) v
  | .u8 _, _ => ⟨rfl, rfl⟩
  | .u32 _, _ => ⟨rfl, rfl⟩
  | .u64 _, _ => ⟨rfl, rfl⟩
  | .bool _, _ => ⟨rfl, rfl⟩
  | .null, _ => trivial
  | .ptr _, _ => rfl
  | .span P o n, hn => ⟨P, o, n, rfl, rfl, UInt32.toNat_ofNat_of_lt' hn⟩
  | .strct _, h => storedFieldsRep_toCFields h
  | .arr _, h => storedListRep_toCList h

theorem storedFieldsRep_toCFields : ∀ {fs}, SpansFitFields fs → StoredFieldsRep (toCFields fs) fs
  | [], _ => trivial
  | (_, _) :: _, ⟨hv, hr⟩ => ⟨rfl, storedRep_toCVal hv, storedFieldsRep_toCFields hr⟩

theorem storedListRep_toCList : ∀ {vs}, SpansFitList vs → StoredListRep (toCList vs) vs
  | [], _ => trivial
  | _ :: _, ⟨hv, hr⟩ => ⟨storedRep_toCVal hv, storedListRep_toCList hr⟩
end

/-- Canonical lifting of a `CSubset.Mem` (for `Host.none`) to `CSem.CMem`. -/
def toCMem (m : Mem) : CMem :=
  { glb  := m.glb.map (fun kv => (kv.1, toCVal kv.2))
  , hp   := m.hp.map (fun kv => (kv.1, toCVal kv.2))
  , next := m.next
  , tr   := m.tr.map (fun ev => (ev.1, ev.2.map toCVal))
  , host := CHost.none
  , ah   := m.ah
  , al   := m.al
  , ro   := m.ro.map (fun kv => (kv.1, toCVal kv.2)) }

/-! ## Environment, heap, and path lemmas for `StoredRep` -/

theorem envRep_get? {ce : CEnv} {e : CSubset.Env} (h : EnvRep ce e) (x : Ident) :
    match CEnv.get? ce x, CSubset.Env.get? e x with
    | some cv, some v => StoredRep cv v
    | none,    none   => True
    | _,       _      => False := by
  induction h with
  | nil => trivial
  | @cons a b as bs hd _ ih =>
    simp only [CEnv.get?, CSubset.Env.get?, hd.1]
    by_cases hx : b.1 = x
    · subst hx; simp [hd.2]
    · have hne : (x == b.1) = false := beq_false_of_ne (Ne.symm hx)
      simp only [hne, Bool.false_eq_true, ↓reduceIte, hx]
      exact ih

theorem envRep_get?_some {ce : CEnv} {e : CSubset.Env} (h : EnvRep ce e) {x : Ident} {v : Value}
    (hv : CSubset.Env.get? e x = some v) : ∃ cv, CEnv.get? ce x = some cv ∧ StoredRep cv v := by
  have hr := envRep_get? h x
  rw [hv] at hr
  cases hc : CEnv.get? ce x with
  | none => rw [hc] at hr; exact hr.elim
  | some cv => rw [hc] at hr; exact ⟨cv, rfl, hr⟩

theorem envRep_get?_none {ce : CEnv} {e : CSubset.Env} (h : EnvRep ce e) {x : Ident}
    (hv : CSubset.Env.get? e x = none) : CEnv.get? ce x = none := by
  have hr := envRep_get? h x
  rw [hv] at hr
  cases hc : CEnv.get? ce x with
  | none => rfl
  | some cv => rw [hc] at hr; exact hr.elim

theorem envRep_set {ce : CEnv} {e : CSubset.Env} (h : EnvRep ce e) (x : Ident)
    {cv : CSem.Val} {v : Value} (hv : StoredRep cv v) :
    EnvRep (CEnv.set ce x cv) (CSubset.Env.set e x v) := by
  induction h with
  | nil => exact .nil
  | @cons a b as bs hd tl ih =>
    simp only [CEnv.set, CSubset.Env.set, hd.1]
    by_cases hx : b.1 = x
    · subst hx; simp only [beq_self_eq_true, ↓reduceIte]; exact .cons ⟨rfl, hv⟩ tl
    · have hne : (x == b.1) = false := beq_false_of_ne (Ne.symm hx)
      simp only [hne, Bool.false_eq_true, ↓reduceIte, hx]
      exact .cons ⟨rfl, hd.2⟩ ih

theorem envRep_append {ce₁ ce₂ : CEnv} {e₁ e₂ : CSubset.Env}
    (h₁ : EnvRep ce₁ e₁) (h₂ : EnvRep ce₂ e₂) : EnvRep (ce₁ ++ ce₂) (e₁ ++ e₂) :=
  Forall₂.append h₁ h₂

theorem heapRep_get? {ch : CHeap} {h : CSubset.Heap} (hr : HeapRep ch h) (b : Nat) :
    match CHeap.get? ch b, CSubset.Heap.get? h b with
    | some cv, some v => StoredRep cv v
    | none,    none   => True
    | _,       _      => False := by
  induction hr with
  | nil => trivial
  | @cons a c as cs hd _ ih =>
    simp only [CHeap.get?, CSubset.Heap.get?, hd.1]
    by_cases hb : c.1 = b
    · subst hb; simp [hd.2]
    · have hne : (b == c.1) = false := beq_false_of_ne (Ne.symm hb)
      simp only [hne, Bool.false_eq_true, ↓reduceIte, hb]
      exact ih

theorem heapRep_get?_some {ch : CHeap} {h : CSubset.Heap} (hr : HeapRep ch h) {b : Nat} {v : Value}
    (hv : CSubset.Heap.get? h b = some v) : ∃ cv, CHeap.get? ch b = some cv ∧ StoredRep cv v := by
  have hk := heapRep_get? hr b
  rw [hv] at hk
  cases hc : CHeap.get? ch b with
  | none => rw [hc] at hk; exact hk.elim
  | some cv => rw [hc] at hk; exact ⟨cv, rfl, hk⟩

theorem heapRep_set {ch : CHeap} {h : CSubset.Heap} (hr : HeapRep ch h) (b : Nat)
    {cv : CSem.Val} {v : Value} (hv : StoredRep cv v) :
    HeapRep (CHeap.set ch b cv) (CSubset.Heap.set h b v) := by
  induction hr with
  | nil => exact .nil
  | @cons a c as cs hd tl ih =>
    simp only [CHeap.set, CSubset.Heap.set, hd.1]
    by_cases hb : c.1 = b
    · subst hb; simp only [beq_self_eq_true, ↓reduceIte]; exact .cons ⟨rfl, hv⟩ tl
    · have hne : (b == c.1) = false := beq_false_of_ne (Ne.symm hb)
      simp only [hne, Bool.false_eq_true, ↓reduceIte, hb]
      exact .cons ⟨rfl, hd.2⟩ ih

theorem heapRep_filter {ch : CHeap} {h : CSubset.Heap} (hr : HeapRep ch h) (b : Nat) :
    HeapRep (ch.filter (fun kv => !(kv.1 == b))) (h.filter (fun kv => !(kv.1 == b))) := by
  induction hr with
  | nil => exact .nil
  | cons hd _ ih =>
    simp only [List.filter_cons, hd.1]
    split
    · exact .cons hd ih
    · exact ih

private theorem forall₂_getElem? {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : Forall₂ R xs ys) (i : Nat) :
    match xs[i]?, ys[i]? with
    | some x, some y => R x y
    | none,   none   => True
    | _,      _      => False := by
  induction h generalizing i with
  | nil => simp
  | cons hd _ ih =>
    cases i with
    | zero => exact hd
    | succ j => exact ih j

private theorem forall₂_set {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : Forall₂ R xs ys) (i : Nat) {a : α} {b : β} (hab : R a b) :
    Forall₂ R (xs.set i a) (ys.set i b) := by
  induction h generalizing i with
  | nil => exact .nil
  | cons hd tl ih =>
    cases i with
    | zero => exact .cons hab tl
    | succ j => exact .cons hd (ih j)

theorem val_getStep_rep {cv : CSem.Val} {v : Value} (hr : StoredRep cv v) (s : PathStep)
    {w : Value} (hw : v.getStep s = some w) :
    ∃ cw, cv.getStep s = some cw ∧ StoredRep cw w := by
  cases s with
  | fld f =>
    cases v with
    | strct fs =>
      cases cv <;> simp only [StoredRep] at hr <;> try exact hr.elim
      simp only [Value.getStep] at hw
      obtain ⟨cw, hcw, hrep⟩ := envRep_get?_some (storedFieldsRep_iff.mp hr) hw
      exact ⟨cw, hcw, hrep⟩
    | _ => simp only [Value.getStep] at hw; cases hw
  | idx i =>
    cases v with
    | arr vs =>
      cases cv <;> simp only [StoredRep] at hr <;> try exact hr.elim
      rename_i cvs
      simp only [Value.getStep] at hw
      have hg := forall₂_getElem? (storedListRep_iff.mp hr) i
      rw [hw] at hg
      cases hc : cvs[i]? with
      | none => rw [hc] at hg; exact hg.elim
      | some cw => rw [hc] at hg; exact ⟨cw, hc, hg⟩
    | _ => simp only [Value.getStep] at hw; cases hw

theorem val_getPath_rep {cv : CSem.Val} {v : Value} (hr : StoredRep cv v) :
    ∀ (steps : List PathStep) {w : Value}, v.getPath steps = some w →
      ∃ cw, cv.getPath steps = some cw ∧ StoredRep cw w
  | [], _, hw => by simp only [Value.getPath] at hw; cases hw; exact ⟨cv, rfl, hr⟩
  | s :: ss, w, hw => by
    simp only [Value.getPath] at hw
    cases hs : v.getStep s with
    | none => rw [hs] at hw; cases hw
    | some sub =>
      rw [hs] at hw
      obtain ⟨csub, hcs, hsub⟩ := val_getStep_rep hr s hs
      obtain ⟨cw, hcw, hrw⟩ := val_getPath_rep hsub ss hw
      exact ⟨cw, by simp only [Val.getPath, hcs, Option.bind_some, hcw], hrw⟩

theorem val_setStep_rep {cv : CSem.Val} {v : Value} (hr : StoredRep cv v) (s : PathStep)
    {cw : CSem.Val} {w v' : Value} (hw : StoredRep cw w) (hs : v.setStep s w = some v') :
    ∃ cv', cv.setStep s cw = some cv' ∧ StoredRep cv' v' := by
  cases s with
  | fld f =>
    cases v with
    | strct fs =>
      cases cv <;> simp only [StoredRep] at hr <;> try exact hr.elim
      rename_i cfs
      simp only [Value.setStep] at hs
      have hrf := storedFieldsRep_iff.mp hr
      cases hg : CSubset.Env.get? fs f with
      | none => rw [hg] at hs; cases hs
      | some u =>
        rw [hg] at hs; cases hs
        obtain ⟨cu, hcu, _⟩ := envRep_get?_some hrf hg
        exact ⟨.strct (CEnv.set cfs f cw), by simp only [Val.setStep, hcu],
          storedFieldsRep_iff.mpr (envRep_set hrf f hw)⟩
    | _ => simp only [Value.setStep] at hs; cases hs
  | idx i =>
    cases v with
    | arr vs =>
      cases cv <;> simp only [StoredRep] at hr <;> try exact hr.elim
      rename_i cvs
      simp only [Value.setStep] at hs
      have hrl := storedListRep_iff.mp hr
      split at hs
      · rename_i hlt; cases hs
        have hlen := hrl.length_eq
        exact ⟨.arr (cvs.set i cw), by simp only [Val.setStep, hlen, if_pos hlt],
          storedListRep_iff.mpr (forall₂_set hrl i hw)⟩
      · cases hs
    | _ => simp only [Value.setStep] at hs; cases hs

theorem val_setPath_rep {cv : CSem.Val} {v : Value} (hr : StoredRep cv v) :
    ∀ (steps : List PathStep) {cw : CSem.Val} {w v' : Value},
      StoredRep cw w → v.setPath steps w = some v' →
      ∃ cv', cv.setPath steps cw = some cv' ∧ StoredRep cv' v'
  | [], cw, _, _, hw, hs => by simp only [Value.setPath] at hs; cases hs; exact ⟨cw, rfl, hw⟩
  | s :: ss, cw, w, v', hw, hs => by
    simp only [Value.setPath] at hs
    cases hget : v.getStep s with
    | none => rw [hget] at hs; cases hs
    | some sub =>
      rw [hget] at hs
      simp only at hs
      cases hsp : sub.setPath ss w with
      | none => rw [hsp] at hs; cases hs
      | some sub' =>
        rw [hsp] at hs
        simp only at hs
        obtain ⟨csub, hcget, hrsub⟩ := val_getStep_rep hr s hget
        obtain ⟨csub', hcsp, hrsub'⟩ := val_setPath_rep hrsub ss hw hsp
        obtain ⟨cv', hcset, hrv'⟩ := val_setStep_rep hr s hrsub' hs
        exact ⟨cv', by simp only [Val.setPath, hcget, hcsp, hcset, Option.bind_some], hrv'⟩

theorem storeRep_rootVal_some {cσ : CStore} {σ : Store} (hr : StoreRep cσ σ) {r : Root} {v : Value}
    (hv : σ.rootVal r = some v) : ∃ cv, cσ.rootVal r = some cv ∧ StoredRep cv v := by
  cases r with
  | glob g => exact envRep_get?_some hr.mem.glb hv
  | blk b  => exact heapRep_get?_some hr.mem.hp hv
  | ro g   => exact envRep_get?_some hr.mem.ro hv

theorem storeRep_readPath_some {cσ : CStore} {σ : Store} (hr : StoreRep cσ σ) {p : Path} {v : Value}
    (hv : σ.readPath p = some v) : ∃ cv, cσ.readPath p = some cv ∧ StoredRep cv v := by
  simp only [Store.readPath] at hv
  cases hrt : σ.rootVal p.root with
  | none => rw [hrt] at hv; cases hv
  | some rv =>
    rw [hrt] at hv
    obtain ⟨crv, hcrt, hrrv⟩ := storeRep_rootVal_some hr hrt
    obtain ⟨cv, hgp, hrcv⟩ := val_getPath_rep hrrv p.steps hv
    exact ⟨cv, by simp only [CStore.readPath, hcrt, Option.bind_some, hgp], hrcv⟩

theorem storeRep_setRoot {cσ : CStore} {σ : Store} (hr : StoreRep cσ σ) (r : Root)
    {cv : CSem.Val} {v : Value} (hv : StoredRep cv v) :
    StoreRep (cσ.setRoot r cv) (σ.setRoot r v) := by
  cases r with
  | glob g =>
    exact ⟨{ hr.mem with glb := envRep_set hr.mem.glb g hv }, hr.loc⟩
  | blk b =>
    exact ⟨{ hr.mem with hp := heapRep_set hr.mem.hp b hv }, hr.loc⟩
  | ro g =>
    exact ⟨{ hr.mem with ro := envRep_set hr.mem.ro g hv }, hr.loc⟩

theorem storeRep_writePath {cσ : CStore} {σ σ' : Store} (hr : StoreRep cσ σ) {p : Path}
    {cw : CSem.Val} {w : Value} (hw : StoredRep cw w) (hwp : σ.writePath p w = some σ') :
    ∃ cσ', cσ.writePath p cw = some cσ' ∧ StoreRep cσ' σ' := by
  simp only [Store.writePath] at hwp
  cases hrt : σ.rootVal p.root with
  | none => rw [hrt] at hwp; cases hwp
  | some rv =>
    rw [hrt] at hwp
    simp only at hwp
    cases hsp : rv.setPath p.steps w with
    | none => rw [hsp] at hwp; cases hwp
    | some rv' =>
      rw [hsp] at hwp; cases hwp
      obtain ⟨crv, hcrt, hrrv⟩ := storeRep_rootVal_some hr hrt
      obtain ⟨crv', hcsp, hrrv'⟩ := val_setPath_rep hrrv p.steps hw hsp
      exact ⟨cσ.setRoot p.root crv',
        by simp only [CStore.writePath, hcrt, hcsp, Option.bind_some, Option.map_some],
        storeRep_setRoot hr p.root hrrv'⟩

/-! ## C17 storage conversions and zero initialization -/

/-- Two `CSubset.Value`s have the same storage kind (same scalar type, or both
pointers, or both spans). -/
def SameKind : Value → Value → Prop
  | .u8 _,       .u8 _       => True
  | .u32 _,      .u32 _      => True
  | .u64 _,      .u64 _      => True
  | .bool _,     .bool _     => True
  | .null,       .null       => True
  | .null,       .ptr _      => True
  | .ptr _,      .null       => True
  | .ptr _,      .ptr _      => True
  | .span _ _ _, .span _ _ _ => True
  | _,           _           => False

/-- C17 assignment conversion preserves representation and restores exact storage type. -/
theorem cConvertAssign_rep {oldCV newCV : CSem.Val} {oldV newV : Value}
    (hold : StoredRep oldCV oldV) (hnew : ValRep newCV newV) (hk : SameKind oldV newV) :
    ∃ cv', cConvertAssign oldCV newCV = some cv' ∧ StoredRep cv' newV := by
  cases oldV <;> cases newV <;> simp only [SameKind] at hk <;> try exact hk.elim
  all_goals (cases oldCV <;> simp only [StoredRep] at hold <;> try exact hold.elim)
  all_goals (cases newCV <;> simp only [ValRep] at hnew <;> try exact hnew.elim)
  · rename_i a b co cn
    have hb := b.toNat_lt
    simp only [cConvertAssign, hold.1, IntC.conv, hnew.2, Option.map_some]
    exact ⟨_, rfl, rfl, by dsimp only; omega⟩
  · rename_i a b co cn
    have hb := b.toNat_lt
    simp only [cConvertAssign, hold.1, IntC.conv, hnew.2, Option.map_some]
    exact ⟨_, rfl, rfl, by dsimp only; omega⟩
  · rename_i a b co cn
    have hb := b.toNat_lt
    simp only [cConvertAssign, hold.1, IntC.conv, hnew.2, Option.map_some]
    exact ⟨_, rfl, rfl, by dsimp only; omega⟩
  · rename_i a b co cn
    simp only [cConvertAssign, hold.1, IntC.conv, hnew.2, Option.map_some]
    cases b <;> exact ⟨_, rfl, rfl, by simp⟩
  · exact ⟨.null, rfl, trivial⟩
  · exact ⟨.ptr _, rfl, hnew⟩
  · exact ⟨.null, rfl, trivial⟩
  · exact ⟨.ptr _, rfl, hnew⟩
  · exact ⟨.span _, rfl, hnew⟩

/-- Value matches a `ValTy`'s runtime shape. -/
def HasValKind : Value → ValTy → Prop
  | .u8 _,       .scalar .u8   => True
  | .u32 _,      .scalar .u32  => True
  | .u64 _,      .scalar .u64  => True
  | .bool _,     .scalar .bool => True
  | .null,       .ptr _        => True
  | .ptr _,      .ptr _        => True
  | .null,       .cptr _       => True
  | .ptr _,      .cptr _       => True
  | .span _ _ _, .span         => True
  | _,           _             => False

/-- C17 parameter/initializer/return conversion restores exact storage type. -/
theorem cConvertValTy_rep {cv : CSem.Val} {v : Value} {vt : ValTy}
    (hv : ValRep cv v) (hk : HasValKind v vt) :
    ∃ cv', cConvertValTy vt cv = some cv' ∧ StoredRep cv' v := by
  cases vt with
  | scalar st =>
    cases st <;> cases v <;> simp only [HasValKind] at hk <;> try exact hk.elim
    all_goals (cases cv <;> simp only [ValRep] at hv <;> try exact hv.elim)
    · rename_i a c; have ha := a.toNat_lt
      simp only [cConvertValTy, cConvScalar, IntC.cTy, IntC.conv, hv.2, Option.map_some]
      exact ⟨_, rfl, rfl, by dsimp only; omega⟩
    · rename_i a c; have ha := a.toNat_lt
      simp only [cConvertValTy, cConvScalar, IntC.cTy, IntC.conv, hv.2, Option.map_some]
      exact ⟨_, rfl, rfl, by dsimp only; omega⟩
    · rename_i a c; have ha := a.toNat_lt
      simp only [cConvertValTy, cConvScalar, IntC.cTy, IntC.conv, hv.2, Option.map_some]
      exact ⟨_, rfl, rfl, by dsimp only; omega⟩
    · rename_i b c
      simp only [cConvertValTy, cConvScalar, IntC.cTy, IntC.conv, hv.2, Option.map_some]
      cases b <;> exact ⟨_, rfl, rfl, by simp⟩
  | ptr t | cptr t =>
    cases v <;> simp only [HasValKind] at hk <;> try exact hk.elim
    · cases cv <;> simp only [ValRep] at hv <;> try exact hv.elim
      exact ⟨.null, rfl, trivial⟩
    · cases cv <;> simp only [ValRep] at hv <;> try exact hv.elim
      exact ⟨.ptr _, rfl, hv⟩
  | span =>
    cases v <;> simp only [HasValKind] at hk <;> try exact hk.elim
    cases cv <;> simp only [ValRep] at hv <;> try exact hv.elim
    exact ⟨.span _, rfl, hv⟩

/-- Zero initialization of types produces `StoredRep`-matching C17 objects. -/
theorem cZeroOfTy_rep {czt : CEnv} {zt : CSubset.Env} (hzt : EnvRep czt zt) :
    ∀ (t : Ty) {v : Value}, zeroOfTy zt t = some v →
      ∃ cv, cZeroOfTy czt t = some cv ∧ StoredRep cv v
  | .scalar .u8, _, h   => by cases h; exact ⟨.scalar ⟨.uchar, 0⟩, rfl, rfl, rfl⟩
  | .scalar .u32, _, h  => by cases h; exact ⟨.scalar ⟨.uint, 0⟩, rfl, rfl, rfl⟩
  | .scalar .u64, _, h  => by cases h; exact ⟨.scalar ⟨.ull, 0⟩, rfl, rfl, rfl⟩
  | .scalar .bool, _, h => by cases h; exact ⟨.scalar ⟨.bool, 0⟩, rfl, rfl, rfl⟩
  | .ptr _, _, h        => by cases h; exact ⟨.null, rfl, trivial⟩
  | .strct n, _, h      => envRep_get?_some hzt h
  | .arr t n, _, h      => by
    simp only [zeroOfTy] at h
    cases hz : zeroOfTy zt t with
    | none => rw [hz] at h; cases h
    | some z =>
      rw [hz] at h; cases h
      obtain ⟨cz, hcz, hrz⟩ := cZeroOfTy_rep hzt t hz
      refine ⟨.arr (List.replicate n cz), by simp only [cZeroOfTy, hcz, Option.map_some], ?_⟩
      clear hz hcz
      induction n with
      | zero => trivial
      | succ k ih => exact ⟨hrz, ih⟩
  | .span, _, h         => by cases h

private theorem mapM_fields_zero_rep {czt : CEnv} {zt : CSubset.Env} (hzt : EnvRep czt zt) :
    ∀ (fs : List (Ident × Ty)) {vs : CSubset.Env},
      fs.mapM (fun fv => (zeroOfTy zt fv.2).map (fun v => (fv.1, v))) = some vs →
      ∃ cvs, fs.mapM (fun fv => (cZeroOfTy czt fv.2).map (fun v => (fv.1, v))) = some cvs ∧ EnvRep cvs vs
  | [], _, h => by cases h; exact ⟨[], rfl, .nil⟩
  | (f, t) :: rest, _, h => by
    simp only [List.mapM_cons, bind, Option.bind, Option.pure_def] at h ⊢
    cases hz : zeroOfTy zt t with
    | none => simp [hz] at h
    | some z =>
      simp only [hz, Option.map_some] at h
      cases hr : rest.mapM (fun fv => (zeroOfTy zt fv.2).map (fun v => (fv.1, v))) with
      | none => simp [hr] at h
      | some tl =>
        simp only [hr] at h; cases h
        obtain ⟨cz, hcz, hrz⟩ := cZeroOfTy_rep hzt t hz
        obtain ⟨ctl, hctl, hrtl⟩ := mapM_fields_zero_rep hzt rest hr
        exact ⟨(f, cz) :: ctl, by simp [hcz, hctl], .cons ⟨rfl, hrz⟩ hrtl⟩

private theorem mapM_fields_zero_none {czt : CEnv} {zt : CSubset.Env} (hzt : EnvRep czt zt) :
    ∀ (fs : List (Ident × Ty)),
      fs.mapM (fun fv => (zeroOfTy zt fv.2).map (fun v => (fv.1, v))) = none →
      fs.mapM (fun fv => (cZeroOfTy czt fv.2).map (fun v => (fv.1, v))) = none
  | [], h => by cases h
  | (f, t) :: rest, h => by
    simp only [List.mapM_cons, bind, Option.bind, Option.pure_def] at h ⊢
    cases hz : zeroOfTy zt t with
    | none =>
      have hcz : cZeroOfTy czt t = none := by
        cases hcz' : cZeroOfTy czt t with
        | none => rfl
        | some cz =>
          -- impossible: zeroOfTy and cZeroOfTy have identical domain
          exfalso
          have dom : ∀ (t : Ty), (cZeroOfTy czt t).isSome → (zeroOfTy zt t).isSome := by
            intro ty
            induction ty with
            | scalar s => cases s <;> simp [zeroOfTy]
            | ptr _ => simp [zeroOfTy]
            | span => simp [cZeroOfTy]
            | strct n =>
              intro hs
              cases hg : CSubset.Env.get? zt n with
              | some _ => simp [zeroOfTy, hg]
              | none => rw [cZeroOfTy, envRep_get?_none hzt hg] at hs; simp at hs
            | arr a k ih =>
              intro hs
              simp only [cZeroOfTy] at hs
              cases hc : cZeroOfTy czt a with
              | none => simp [hc] at hs
              | some _ =>
                have := ih (by simp [hc])
                obtain ⟨z, hza⟩ := Option.isSome_iff_exists.mp this
                simp [zeroOfTy, hza]
          have := dom t (by simp [hcz'])
          simp [hz] at this
      simp [hcz]
    | some z =>
      simp only [hz, Option.map_some] at h
      obtain ⟨cz, hcz, _⟩ := cZeroOfTy_rep hzt t hz
      cases hr : rest.mapM (fun fv => (zeroOfTy zt fv.2).map (fun v => (fv.1, v))) with
      | none => simp [hcz, mapM_fields_zero_none hzt rest hr]
      | some tl => simp [hr] at h

/-- Struct zero-value tables match between `CSem` and `CSubset`. -/
theorem cZeroTableFwd_rep (ss : List StructDef) :
    EnvRep (cZeroTableFwd ss) (zeroTable ss) := by
  unfold cZeroTableFwd zeroTable
  suffices ∀ (czt : CEnv) (zt : CSubset.Env), EnvRep czt zt →
      EnvRep
        (ss.foldl (fun acc sd =>
          match sd.fields.mapM (fun fv => (cZeroOfTy acc fv.2).map (fun v => (fv.1, v))) with
          | some fs => acc ++ [(sd.name, .strct fs)]
          | none    => acc) czt)
        (ss.foldl (fun acc sd =>
          match sd.fields.mapM (fun fv => (zeroOfTy acc fv.2).map (fun v => (fv.1, v))) with
          | some fs => acc ++ [(sd.name, .strct fs)]
          | none    => acc) zt) from this [] [] .nil
  induction ss with
  | nil => intro _ _ h; exact h
  | cons sd rest ih =>
    intro czt zt hzt
    simp only [List.foldl_cons]
    cases hm : sd.fields.mapM (fun fv => (zeroOfTy zt fv.2).map (fun v => (fv.1, v))) with
    | none =>
      rw [mapM_fields_zero_none hzt sd.fields hm]
      exact ih czt zt hzt
    | some fs =>
      obtain ⟨cfs, hcfs, hrfs⟩ := mapM_fields_zero_rep hzt sd.fields hm
      rw [hcfs]
      exact ih _ _ (envRep_append hzt (.cons ⟨rfl, storedFieldsRep_iff.mpr hrfs⟩ .nil))

private theorem mapM_globals_zero_rep {czt : CEnv} {zt : CSubset.Env} (hzt : EnvRep czt zt) :
    ∀ (gs : List GlobalDef) {e : CSubset.Env},
      gs.mapM (fun g => (zeroOfTy zt g.ty).map (fun v => (g.name, v))) = some e →
      ∃ ce, gs.mapM (fun g => (cZeroOfTy czt g.ty).map (fun v => (g.name, v))) = some ce ∧ EnvRep ce e
  | [], _, h => by cases h; exact ⟨[], rfl, .nil⟩
  | g :: rest, _, h => by
    simp only [List.mapM_cons, bind, Option.bind, Option.pure_def] at h ⊢
    cases hz : zeroOfTy zt g.ty with
    | none => simp [hz] at h
    | some z =>
      simp only [hz, Option.map_some] at h
      cases hr : rest.mapM (fun g => (zeroOfTy zt g.ty).map (fun v => (g.name, v))) with
      | none => simp [hr] at h
      | some tl =>
        simp only [hr] at h; cases h
        obtain ⟨cz, hcz, hrz⟩ := cZeroOfTy_rep hzt g.ty hz
        obtain ⟨ctl, hctl, hrtl⟩ := mapM_globals_zero_rep hzt rest hr
        exact ⟨(g.name, cz) :: ctl, by simp [hcz, hctl], .cons ⟨rfl, hrz⟩ hrtl⟩

theorem cInitGlobals_rep {cp : CProgram} {p : Program}
    (hs : cp.structs = p.structs) (hg : cp.globals = p.globals)
    {glb : CSubset.Env} (h : initGlobals p = some glb) :
    ∃ cgl, cInitGlobals cp = some cgl ∧ EnvRep cgl glb := by
  unfold cInitGlobals initGlobals at *
  rw [hs, hg]
  exact mapM_globals_zero_rep (cZeroTableFwd_rep p.structs) p.globals h

theorem cInitRo_rep {cp : CProgram} {p : Program}
    (hs : cp.structs = p.structs) (hro : cp.ro = p.ro)
    {ro : CSubset.Env} (h : initRo p = some ro) :
    ∃ cro, cInitRo cp = some cro ∧ EnvRep cro ro := by
  unfold cInitRo initRo at *
  rw [hs, hro]
  exact mapM_globals_zero_rep (cZeroTableFwd_rep p.structs) p.ro h

/-! ## C17 soundness of the six `cs_*` signed-word helpers -/

private theorem u64_le_cbin {ca cb : IntC.CVal} {a b : UInt64}
    (ha : IntC.Rep ca (.u64 a)) (hb : IntC.Rep cb (.u64 b)) :
    IntC.cBin .le ca cb = some (IntC.cmp (decide (a ≤ b))) := by
  obtain ⟨cr, hcr, _, hval⟩ := IntC.bin_u64 .le a b (.bool (decide (a ≤ b))) ca cb rfl ha hb rfl
  have hcr' : cr = IntC.cmp (decide (a ≤ b)) := by
    rcases cr with ⟨t, v⟩
    simp only [IntC.cBin, IntC.usual_u64 ha hb, Option.pure_def] at hcr
    cases hcr
    simp only [IntC.cmp] at hval ⊢
    congr 1
  rw [← hcr']; exact hcr

private theorem cCast_bool_cmp (b : Bool) :
    IntC.cCast .bool (IntC.cmp b) = some ⟨.bool, if b then 1 else 0⟩ := by
  cases b <;> rfl

theorem cEvalCsIsNeg_agrees {ca : IntC.CVal} {a : UInt64} (ha : IntC.Rep ca (.u64 a)) :
    ∃ cr, cEvalCsIsNeg ca = some cr ∧ IntC.Rep cr (.bool (decide (0x8000000000000000 ≤ a))) := by
  have hs : IntC.Rep cSignBit64 (.u64 0x8000000000000000) := ⟨rfl, rfl⟩
  unfold cEvalCsIsNeg
  rw [if_neg (by simp [ha.1])]
  dsimp only [bind, Option.bind]
  rw [u64_le_cbin hs ha]; dsimp only
  rw [cCast_bool_cmp]
  exact ⟨_, rfl, .inl rfl, rfl⟩

private theorem u64_add_cbin {ca cb : IntC.CVal} {a b : UInt64}
    (ha : IntC.Rep ca (.u64 a)) (hb : IntC.Rep cb (.u64 b)) :
    IntC.cBin .add ca cb = some ⟨.ull, (a + b).toNat⟩ := by
  obtain ⟨cr, hcr, hty, hval⟩ := IntC.bin_u64 .add a b (.u64 (a + b)) ca cb rfl ha hb rfl
  rcases cr with ⟨t, v⟩; simp only at hty hval; subst hty; subst hval; exact hcr

private theorem u64_sub_cbin {ca cb : IntC.CVal} {a b : UInt64}
    (ha : IntC.Rep ca (.u64 a)) (hb : IntC.Rep cb (.u64 b)) :
    IntC.cBin .sub ca cb = some ⟨.ull, (a - b).toNat⟩ := by
  obtain ⟨cr, hcr, hty, hval⟩ := IntC.bin_u64 .sub a b (.u64 (a - b)) ca cb rfl ha hb rfl
  rcases cr with ⟨t, v⟩; simp only at hty hval; subst hty; subst hval; exact hcr

private theorem u64_div_cbin {ca cb : IntC.CVal} {a b : UInt64} (hb0 : b ≠ 0)
    (ha : IntC.Rep ca (.u64 a)) (hb : IntC.Rep cb (.u64 b)) :
    IntC.cBin .div ca cb = some ⟨.ull, (a / b).toNat⟩ := by
  have hev : evalBin .div (.u64 a) (.u64 b) = .ok (.u64 (a / b)) := by
    simp [evalBin, evalDivMod, hb0]
  obtain ⟨cr, hcr, hty, hval⟩ := IntC.bin_u64 .div a b (.u64 (a / b)) ca cb hev ha hb rfl
  rcases cr with ⟨t, v⟩; simp only at hty hval; subst hty; subst hval; exact hcr

private theorem u64_lt_cbin {ca cb : IntC.CVal} {a b : UInt64}
    (ha : IntC.Rep ca (.u64 a)) (hb : IntC.Rep cb (.u64 b)) :
    IntC.cBin .lt ca cb = some (IntC.cmp (decide (a < b))) := by
  obtain ⟨cr, hcr, _, hval⟩ := IntC.bin_u64 .lt a b (.bool (decide (a < b))) ca cb rfl ha hb rfl
  have hcr' : cr = IntC.cmp (decide (a < b)) := by
    rcases cr with ⟨t, v⟩
    simp only [IntC.cBin, IntC.usual_u64 ha hb, Option.pure_def] at hcr
    cases hcr
    simp only [IntC.cmp] at hval ⊢
    congr 1
  rw [← hcr']; exact hcr

private theorem u64_ne_cbin {ca cb : IntC.CVal} {a b : UInt64}
    (ha : IntC.Rep ca (.u64 a)) (hb : IntC.Rep cb (.u64 b)) :
    IntC.cBin .ne ca cb = some (IntC.cmp (a != b)) := by
  obtain ⟨cr, hcr, _, hval⟩ := IntC.bin_u64 .ne a b (.bool (a != b)) ca cb rfl ha hb rfl
  have hcr' : cr = IntC.cmp (a != b) := by
    rcases cr with ⟨t, v⟩
    simp only [IntC.cBin, IntC.usual_u64 ha hb, Option.pure_def] at hcr
    cases hcr
    simp only [IntC.cmp] at hval ⊢
    congr 1
  rw [← hcr']; exact hcr

private theorem rep_bool_cval (b : Bool) :
    IntC.Rep ⟨.bool, if b then 1 else 0⟩ (.bool b) :=
  ⟨.inl rfl, rfl⟩

theorem cEvalCsSlt_agrees {ca cb : IntC.CVal} {a b : UInt64}
    (ha : IntC.Rep ca (.u64 a)) (hb : IntC.Rep cb (.u64 b)) :
    ∃ cr, cEvalCsSlt ca cb = some cr ∧
      IntC.Rep cr (.bool (decide (a + 0x8000000000000000 < b + 0x8000000000000000))) := by
  have hs : IntC.Rep cSignBit64 (.u64 0x8000000000000000) := ⟨rfl, rfl⟩
  have h1 := u64_add_cbin ha hs
  have h2 := u64_add_cbin hb hs
  have h3 := u64_lt_cbin
    (⟨rfl, rfl⟩ : IntC.Rep ⟨.ull, (a + 0x8000000000000000).toNat⟩ (.u64 (a + 0x8000000000000000)))
    (⟨rfl, rfl⟩ : IntC.Rep ⟨.ull, (b + 0x8000000000000000).toNat⟩ (.u64 (b + 0x8000000000000000)))
  unfold cEvalCsSlt
  rw [if_neg (by simp [ha.1, hb.1])]
  dsimp only [bind, Option.bind]
  rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3]; dsimp only
  rw [cCast_bool_cmp]
  exact ⟨_, rfl, rep_bool_cval _⟩

theorem cEvalCsSle_agrees {ca cb : IntC.CVal} {a b : UInt64}
    (ha : IntC.Rep ca (.u64 a)) (hb : IntC.Rep cb (.u64 b)) :
    ∃ cr, cEvalCsSle ca cb = some cr ∧
      IntC.Rep cr (.bool (decide (a + 0x8000000000000000 ≤ b + 0x8000000000000000))) := by
  have hs : IntC.Rep cSignBit64 (.u64 0x8000000000000000) := ⟨rfl, rfl⟩
  have h1 := u64_add_cbin ha hs
  have h2 := u64_add_cbin hb hs
  have h3 := u64_le_cbin
    (⟨rfl, rfl⟩ : IntC.Rep ⟨.ull, (a + 0x8000000000000000).toNat⟩ (.u64 (a + 0x8000000000000000)))
    (⟨rfl, rfl⟩ : IntC.Rep ⟨.ull, (b + 0x8000000000000000).toNat⟩ (.u64 (b + 0x8000000000000000)))
  unfold cEvalCsSle
  rw [if_neg (by simp [ha.1, hb.1])]
  dsimp only [bind, Option.bind]
  rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3]; dsimp only
  rw [cCast_bool_cmp]
  exact ⟨_, rfl, rep_bool_cval _⟩

private theorem cmp_v_ne_zero (b : Bool) : ((IntC.cmp b).v != 0) = b := by
  cases b <;> rfl

theorem cEvalCsAddOvf_agrees {ca cb : IntC.CVal} {a b : UInt64}
    (ha : IntC.Rep ca (.u64 a)) (hb : IntC.Rep cb (.u64 b)) :
    ∃ cr, cEvalCsAddOvf ca cb = some cr ∧
      IntC.Rep cr (.bool (
        (decide (a < 0x8000000000000000) && decide (b < 0x8000000000000000) && decide (0x8000000000000000 ≤ a + b)) ||
        (decide (0x8000000000000000 ≤ a) && decide (0x8000000000000000 ≤ b) && decide (a + b < 0x8000000000000000)))) := by
  have hs : IntC.Rep cSignBit64 (.u64 0x8000000000000000) := ⟨rfl, rfl⟩
  have hr : IntC.Rep ⟨.ull, (a + b).toNat⟩ (.u64 (a + b)) := ⟨rfl, rfl⟩
  unfold cEvalCsAddOvf
  rw [if_neg (by simp [ha.1, hb.1])]
  dsimp only [bind, Option.bind]
  rw [u64_add_cbin ha hb]; dsimp only
  rw [u64_lt_cbin ha hs]; dsimp only
  rw [u64_lt_cbin hb hs]; dsimp only
  rw [u64_le_cbin hs hr]; dsimp only
  rw [u64_le_cbin hs ha]; dsimp only
  rw [u64_le_cbin hs hb]; dsimp only
  rw [u64_lt_cbin hr hs]; dsimp only
  rw [cmp_v_ne_zero, cmp_v_ne_zero, cmp_v_ne_zero, cmp_v_ne_zero, cmp_v_ne_zero, cmp_v_ne_zero,
      cCast_bool_cmp]
  exact ⟨_, rfl, .inl rfl, rfl⟩

theorem cEvalCsSubOvf_agrees {ca cb : IntC.CVal} {a b : UInt64}
    (ha : IntC.Rep ca (.u64 a)) (hb : IntC.Rep cb (.u64 b)) :
    ∃ cr, cEvalCsSubOvf ca cb = some cr ∧
      IntC.Rep cr (.bool (
        (decide (a < 0x8000000000000000) && decide (0x8000000000000000 ≤ b) && decide (0x8000000000000000 ≤ a - b)) ||
        (decide (0x8000000000000000 ≤ a) && decide (b < 0x8000000000000000) && decide (a - b < 0x8000000000000000)))) := by
  have hs : IntC.Rep cSignBit64 (.u64 0x8000000000000000) := ⟨rfl, rfl⟩
  have hr : IntC.Rep ⟨.ull, (a - b).toNat⟩ (.u64 (a - b)) := ⟨rfl, rfl⟩
  unfold cEvalCsSubOvf
  rw [if_neg (by simp [ha.1, hb.1])]
  dsimp only [bind, Option.bind]
  rw [u64_sub_cbin ha hb]; dsimp only
  rw [u64_lt_cbin ha hs]; dsimp only
  rw [u64_le_cbin hs hb]; dsimp only
  rw [u64_le_cbin hs hr]; dsimp only
  rw [u64_le_cbin hs ha]; dsimp only
  rw [u64_lt_cbin hb hs]; dsimp only
  rw [u64_lt_cbin hr hs]; dsimp only
  rw [cmp_v_ne_zero, cmp_v_ne_zero, cmp_v_ne_zero, cmp_v_ne_zero, cmp_v_ne_zero, cmp_v_ne_zero,
      cCast_bool_cmp]
  exact ⟨_, rfl, .inl rfl, rfl⟩

theorem cEvalCsMulOvf_agrees {ca cb : IntC.CVal} {a b : UInt64}
    (ha : IntC.Rep ca (.u64 a)) (hb : IntC.Rep cb (.u64 b)) :
    ∃ cr, cEvalCsMulOvf ca cb = some cr ∧
      IntC.Rep cr (.bool (
        let na := decide (0x8000000000000000 ≤ a)
        let nb := decide (0x8000000000000000 ≤ b)
        let ua := if na then 0 - a else a
        let ub := if nb then 0 - b else b
        let lim : UInt64 := 0x7FFFFFFFFFFFFFFF + (if na != nb then 1 else 0)
        (ub != 0) && decide (lim / ub < ua))) := by
  have hs : IntC.Rep cSignBit64 (.u64 0x8000000000000000) := ⟨rfl, rfl⟩
  have hz : IntC.Rep cZero64 (.u64 0) := ⟨rfl, rfl⟩
  have hm : IntC.Rep cMaxInt64 (.u64 0x7FFFFFFFFFFFFFFF) := ⟨rfl, rfl⟩
  have hca : ca = ⟨.ull, a.toNat⟩ := by rcases ca with ⟨t, v⟩; obtain ⟨rfl, rfl⟩ := ha; rfl
  have hcb : cb = ⟨.ull, b.toNat⟩ := by rcases cb with ⟨t, v⟩; obtain ⟨rfl, rfl⟩ := hb; rfl
  have finish : ∀ (na nb : Bool) (ua ub : UInt64),
      let lim : UInt64 := 0x7FFFFFFFFFFFFFFF + (if na != nb then 1 else 0)
      ∃ cr,
        (do
          let diffSign ← IntC.cBin .ne (IntC.cmp na) (IntC.cmp nb)
          let diffU64 ← IntC.cCast .u64 diffSign
          let clim ← IntC.cBin .add cMaxInt64 diffU64
          let nz ← IntC.cBin .ne ⟨.ull, ub.toNat⟩ cZero64
          if nz.v == 0 then IntC.cCast .bool (IntC.cmp false)
          else do
            let q ← IntC.cBin .div clim ⟨.ull, ub.toNat⟩
            let ovf ← IntC.cBin .lt q ⟨.ull, ua.toNat⟩
            IntC.cCast .bool ovf) = some cr ∧
        IntC.Rep cr (.bool ((ub != 0) && decide (lim / ub < ua))) := by
    intro na nb ua ub
    dsimp only [bind, Option.bind]
    have hdiff : IntC.cBin .ne (IntC.cmp na) (IntC.cmp nb) = some (IntC.cmp (na != nb)) := by
      cases na <;> cases nb <;> rfl
    have hdiff64 : IntC.cCast .u64 (IntC.cmp (na != nb)) =
        some ⟨.ull, (if na != nb then (1 : UInt64) else 0).toNat⟩ := by
      cases na != nb <;> rfl
    have hlim : IntC.cBin .add cMaxInt64 ⟨.ull, (if na != nb then (1 : UInt64) else 0).toNat⟩ =
        some ⟨.ull, ((0x7FFFFFFFFFFFFFFF : UInt64) + (if na != nb then 1 else 0)).toNat⟩ :=
      u64_add_cbin hm ⟨rfl, rfl⟩
    have hnz : IntC.cBin .ne ⟨.ull, ub.toNat⟩ cZero64 = some (IntC.cmp (ub != 0)) :=
      u64_ne_cbin ⟨rfl, rfl⟩ hz
    rw [hdiff]; dsimp only
    rw [hdiff64]; dsimp only
    rw [hlim]; dsimp only
    rw [hnz]; dsimp only
    by_cases hub0 : ub = 0
    · have hbz : (ub != 0) = false := by simp [hub0]
      rw [hbz]
      simp only [IntC.cmp, Bool.false_and]
      exact ⟨_, rfl, rep_bool_cval false⟩
    · have hbnz : (ub != 0) = true := bne_iff_ne.mpr hub0
      rw [hbnz]
      simp only [IntC.cmp, ↓reduceIte, show ((1 : Int) == 0) = false from rfl, Bool.false_eq_true,
        Bool.true_and]
      let lim : UInt64 := 0x7FFFFFFFFFFFFFFF + (if na != nb then 1 else 0)
      have hdiv := u64_div_cbin hub0
        (⟨rfl, rfl⟩ : IntC.Rep ⟨.ull, lim.toNat⟩ (.u64 lim))
        (⟨rfl, rfl⟩ : IntC.Rep ⟨.ull, ub.toNat⟩ (.u64 ub))
      have hlt := u64_lt_cbin
        (⟨rfl, rfl⟩ : IntC.Rep ⟨.ull, (lim / ub).toNat⟩ (.u64 (lim / ub)))
        (⟨rfl, rfl⟩ : IntC.Rep ⟨.ull, ua.toNat⟩ (.u64 ua))
      rw [hdiv]; dsimp only
      rw [hlt]; dsimp only
      rw [cCast_bool_cmp]
      exact ⟨_, rfl, .inl rfl, rfl⟩
  unfold cEvalCsMulOvf
  rw [if_neg (by simp [ha.1, hb.1])]
  dsimp only [bind, Option.bind]
  rw [u64_le_cbin hs ha]; dsimp only
  rw [u64_le_cbin hs hb]; dsimp only
  rw [cmp_v_ne_zero, cmp_v_ne_zero]
  cases hna : decide ((0x8000000000000000 : UInt64) ≤ a) <;>
  cases hnb : decide ((0x8000000000000000 : UInt64) ≤ b)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hca, hcb]; exact finish false false a b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [u64_sub_cbin hz hb]; dsimp only
    rw [hca]; exact finish false true a (0 - b)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [u64_sub_cbin hz ha]; dsimp only
    rw [hcb]; exact finish true false (0 - a) b
  · simp only [↓reduceIte]
    rw [u64_sub_cbin hz ha]; dsimp only
    rw [u64_sub_cbin hz hb]; dsimp only
    exact finish true true (0 - a) (0 - b)

/-! ## Structural value typing (`ValHasTy`, `MemTyped`, `StoreTyped`) -/

/-- Ghost type map recording the allocated `Ty` of each heap block ID. -/
abbrev HeapTypes := Nat → Option Ty

/-- Type of a path root in program `p` under block types `ht`. -/
def rootTy (p : Program) (ht : HeapTypes) : Root → Option Ty
  | .glob g => (p.globals.find? (·.name == g)).map GlobalDef.ty
  | .ro g   => (p.ro.find? (·.name == g)).map GlobalDef.ty
  | .blk b  => ht b

/-- Type after one path step inside a struct or array. -/
def stepTy (ss : List StructDef) : Ty → PathStep → Option Ty
  | .strct n, .fld f => Parse.fieldTy ss n f
  | .arr t _, .idx _ => some t
  | _,        _      => none

/-- Type after a sequence of path steps. -/
def stepsTy (ss : List StructDef) : Ty → List PathStep → Option Ty
  | t, []      => some t
  | t, s :: ss' => (stepTy ss t s).bind (stepsTy ss · ss')

/-- Type of a rooted access path. -/
def pathTy (p : Program) (ht : HeapTypes) (q : Path) : Option Ty :=
  (rootTy p ht q.root).bind (stepsTy p.structs · q.steps)

mutual
/-- Structural typing of a `CSubset.Value` against a `CSubset.Ty`.
Pointer values check `pathTy`; spans check `n < 2^32` and a `u8` array base path. -/
def ValHasTy (p : Program) (ht : HeapTypes) : Value → Ty → Prop
  | .u8 _,       .scalar .u8   => True
  | .u32 _,      .scalar .u32  => True
  | .u64 _,      .scalar .u64  => True
  | .bool _,     .scalar .bool => True
  | .null,       .ptr _        => True
  | .ptr q,      .ptr t        => pathTy p ht q = some t
  | .span q _ n, .span         => n < 2 ^ 32 ∧ ∃ k, pathTy p ht q = some (.arr (.scalar .u8) k)
  | .strct fs,   .strct nm     =>
      ∃ sd, p.structs.find? (·.name == nm) = some sd ∧ ValFieldsHasTy p ht fs sd.fields
  | .arr vs,     .arr t _      => ValListHasTy p ht vs t
  | _,           _             => False

def ValFieldsHasTy (p : Program) (ht : HeapTypes) : List (Ident × Value) → List (Ident × Ty) → Prop
  | [], [] => True
  | (k₁, v) :: r₁, (k₂, t) :: r₂ => k₁ = k₂ ∧ ValHasTy p ht v t ∧ ValFieldsHasTy p ht r₁ r₂
  | _, _ => False

def ValListHasTy (p : Program) (ht : HeapTypes) : List Value → Ty → Prop
  | [], _ => True
  | v :: rest, t => ValHasTy p ht v t ∧ ValListHasTy p ht rest t
end

theorem valFieldsHasTy_iff {p : Program} {ht : HeapTypes} {fs : CSubset.Env} {fts : List (Ident × Ty)} :
    ValFieldsHasTy p ht fs fts ↔ Forall₂ (fun fv ft => fv.1 = ft.1 ∧ ValHasTy p ht fv.2 ft.2) fs fts := by
  induction fs generalizing fts with
  | nil =>
    cases fts with
    | nil => exact ⟨fun _ => .nil, fun _ => trivial⟩
    | cons _ _ => exact ⟨False.elim, fun h => by cases h⟩
  | cons a rest ih =>
    cases fts with
    | nil => simp only [ValFieldsHasTy, false_iff]; intro h; cases h
    | cons b bs =>
      simp only [ValFieldsHasTy, ih]
      constructor
      · rintro ⟨hk, hv, hr⟩; exact .cons ⟨hk, hv⟩ hr
      · intro h; cases h with | cons hd tl => exact ⟨hd.1, hd.2, tl⟩

theorem valListHasTy_iff {p : Program} {ht : HeapTypes} {vs : List Value} {t : Ty} :
    ValListHasTy p ht vs t ↔ ∀ v ∈ vs, ValHasTy p ht v t := by
  induction vs with
  | nil => simp [ValListHasTy]
  | cons v rest ih =>
    simp only [ValListHasTy, ih, List.mem_cons, forall_eq_or_imp]

theorem valHasTy_sameKind {p : Program} {ht : HeapTypes} {v₁ v₂ : Value} {t : Ty}
    (h₁ : ValHasTy p ht v₁ t) (h₂ : ValHasTy p ht v₂ t) (hv : Wf.isValTy t = true) :
    SameKind v₁ v₂ := by
  cases t with
  | scalar st =>
    cases st <;> cases v₁ <;> cases v₂ <;> simp_all [ValHasTy, SameKind]
  | ptr _ =>
    cases v₁ <;> cases v₂ <;> simp_all [ValHasTy, SameKind]
  | span =>
    cases v₁ <;> cases v₂ <;> simp_all [ValHasTy, SameKind]
  | strct _ | arr _ _ => simp [Wf.isValTy] at hv

theorem valHasTy_hasValKind {p : Program} {ht : HeapTypes} {v : Value} {vt : ValTy}
    (h : ValHasTy p ht v vt.toTy) : HasValKind v vt := by
  cases vt with
  | scalar st => cases st <;> cases v <;> simp_all [ValTy.toTy, ValHasTy, HasValKind]
  | ptr _ | cptr _ => cases v <;> simp_all [ValTy.toTy, ValHasTy, HasValKind]
  | span => cases v <;> simp_all [ValTy.toTy, ValHasTy, HasValKind]

/-- Monotonicity: extending `ht` on a fresh block preserves `ValHasTy`. -/
def HtLe (ht ht' : HeapTypes) : Prop := ∀ b t, ht b = some t → ht' b = some t

theorem pathTy_mono {p : Program} {ht ht' : HeapTypes} (hle : HtLe ht ht') {q : Path} {t : Ty}
    (h : pathTy p ht q = some t) : pathTy p ht' q = some t := by
  unfold pathTy at h ⊢
  cases hr : rootTy p ht q.root with
  | none => rw [hr] at h; cases h
  | some rt =>
    rw [hr] at h
    have hr' : rootTy p ht' q.root = some rt := by
      cases hqr : q.root with
      | glob _ | ro _ => rw [hqr] at hr; exact hr
      | blk b => rw [hqr] at hr; exact hle b rt hr
    rw [hr']; exact h

mutual
theorem valHasTy_mono {p : Program} {ht ht' : HeapTypes} (hle : HtLe ht ht') :
    ∀ {v : Value} {t : Ty}, ValHasTy p ht v t → ValHasTy p ht' v t
  | .u8 _, .scalar .u8, _ => trivial
  | .u32 _, .scalar .u32, _ => trivial
  | .u64 _, .scalar .u64, _ => trivial
  | .bool _, .scalar .bool, _ => trivial
  | .null, .ptr _, _ => trivial
  | .ptr _, .ptr _, h => pathTy_mono hle h
  | .span _ _ _, .span, ⟨hn, k, hq⟩ => ⟨hn, k, pathTy_mono hle hq⟩
  | .strct _, .strct _, ⟨sd, hsd, hfs⟩ => ⟨sd, hsd, valFieldsHasTy_mono hle hfs⟩
  | .arr _, .arr _ _, h => valListHasTy_mono hle h

theorem valFieldsHasTy_mono {p : Program} {ht ht' : HeapTypes} (hle : HtLe ht ht') :
    ∀ {fs fts}, ValFieldsHasTy p ht fs fts → ValFieldsHasTy p ht' fs fts
  | [], [], _ => trivial
  | (_, _) :: _, (_, _) :: _, ⟨hk, hv, hr⟩ => ⟨hk, valHasTy_mono hle hv, valFieldsHasTy_mono hle hr⟩

theorem valListHasTy_mono {p : Program} {ht ht' : HeapTypes} (hle : HtLe ht ht') :
    ∀ {vs t}, ValListHasTy p ht vs t → ValListHasTy p ht' vs t
  | [], _, _ => trivial
  | _ :: _, _, ⟨hv, hr⟩ => ⟨valHasTy_mono hle hv, valListHasTy_mono hle hr⟩
end

/-- Typed environment: keys match `decls` in order and each value has its declared type. -/
def EnvTyped (p : Program) (ht : HeapTypes) (e : CSubset.Env) (decls : List (Ident × Ty)) : Prop :=
  Forall₂ (fun kv dt => kv.1 = dt.1 ∧ ValHasTy p ht kv.2 dt.2) e decls

theorem envTyped_get? {p : Program} {ht : HeapTypes} {e : CSubset.Env} {ds : List (Ident × Ty)}
    (h : EnvTyped p ht e ds) (x : Ident) :
    match CSubset.Env.get? e x, ds.find? (·.1 == x) with
    | some v, some (_, t) => ValHasTy p ht v t
    | none,   none        => True
    | _,      _           => False := by
  induction h with
  | nil => trivial
  | @cons a b as bs hd _ ih =>
    simp only [CSubset.Env.get?, List.find?, hd.1]
    by_cases hx : b.1 = x
    · subst hx; simp [hd.2]
    · have hne : (b.1 == x) = false := beq_false_of_ne hx
      simp only [hx, ↓reduceIte, hne]
      exact ih

theorem envTyped_get?_some {p : Program} {ht : HeapTypes} {e : CSubset.Env} {ds : List (Ident × Ty)}
    (h : EnvTyped p ht e ds) {x : Ident} {v : Value} {t : Ty}
    (hv : CSubset.Env.get? e x = some v) (htx : (ds.find? (·.1 == x)).map Prod.snd = some t) :
    ValHasTy p ht v t := by
  have hr := envTyped_get? h x
  rw [hv] at hr
  cases hf : ds.find? (·.1 == x) with
  | none => simp [hf] at htx
  | some dt =>
    simp [hf] at htx; subst htx
    rw [hf] at hr; exact hr

theorem envTyped_get?_isSome_iff {p : Program} {ht : HeapTypes} {e : CSubset.Env} {ds : List (Ident × Ty)}
    (h : EnvTyped p ht e ds) (x : Ident) :
    (CSubset.Env.get? e x).isSome = ds.any (·.1 == x) := by
  induction h with
  | nil => rfl
  | @cons a b as bs hd _ ih =>
    simp only [CSubset.Env.get?, List.any_cons, hd.1]
    by_cases hx : b.1 = x
    · subst hx; simp
    · have hne : (b.1 == x) = false := beq_false_of_ne hx
      simp only [hx, ↓reduceIte, hne, Bool.false_or]
      exact ih

theorem envTyped_set {p : Program} {ht : HeapTypes} {e : CSubset.Env} {ds : List (Ident × Ty)}
    (h : EnvTyped p ht e ds) {x : Ident} {v : Value} {t : Ty}
    (htx : (ds.find? (·.1 == x)).map Prod.snd = some t) (hv : ValHasTy p ht v t) :
    EnvTyped p ht (CSubset.Env.set e x v) ds := by
  induction h with
  | nil => exact .nil
  | @cons a b as bs hd tl ih =>
    simp only [CSubset.Env.set, hd.1]
    simp only [List.find?] at htx
    by_cases hx : b.1 = x
    · subst hx
      simp only [beq_self_eq_true, Option.map_some, Option.some.injEq] at htx
      subst htx
      simp only [↓reduceIte]
      exact .cons ⟨rfl, hv⟩ tl
    · have hne : (b.1 == x) = false := beq_false_of_ne hx
      simp only [hne] at htx
      simp only [hx, ↓reduceIte]
      exact .cons ⟨rfl, hd.2⟩ (ih htx)

/-- Memory typing invariant for `CSubset.Mem` against `Program p` and `HeapTypes ht`. -/
structure MemTyped (p : Program) (ht : HeapTypes) (m : Mem) : Prop where
  glb   : EnvTyped p ht m.glb (p.globals.map fun g => (g.name, g.ty))
  ro    : EnvTyped p ht m.ro (p.ro.map fun g => (g.name, g.ty))
  hp    : ∀ b v, m.hp.get? b = some v → ∃ tb, ht b = some tb ∧ ValHasTy p ht v tb
  fresh : ∀ b, (ht b).isSome → b < m.next

/-- Every span reachable in `σ` (locals or memory) points to a live array with
`o + n ≤ vs.length`. -/
def SpansLive (σ : Store) : Prop :=
  (∀ x P o n, σ.getLocal x = some (.span P o n) → SpanIn σ (.span P o n)) ∧
  (∀ q P o n, σ.readPath q = some (.span P o n) → SpanIn σ (.span P o n))

/-- Full store typing invariant against local scope `scope` and program `p`. -/
structure StoreTyped (p : Program) (ht : HeapTypes) (scope : List (Ident × ValTy)) (σ : Store) : Prop where
  mem   : MemTyped p ht σ.toMem
  loc   : EnvTyped p ht σ.loc (scope.map fun lv => (lv.1, lv.2.toTy))
  spans : SpansLive σ

private theorem mem_of_mem_list_set {α : Type} :
    ∀ {xs : List α} {i : Nat} {a x : α}, x ∈ xs.set i a → x ∈ xs ∨ x = a
  | [], _, _, _, h => by cases h
  | _ :: _, 0, _, _, h => by
    simp only [List.set_cons_zero, List.mem_cons] at h
    rcases h with rfl | hm
    · exact .inr rfl
    · exact .inl (List.mem_cons_of_mem _ hm)
  | y :: ys, i + 1, a, x, h => by
    simp only [List.set_cons_succ, List.mem_cons] at h
    rcases h with rfl | hm
    · exact .inl (List.mem_cons_self ..)
    · rcases mem_of_mem_list_set hm with h1 | h2
      · exact .inl (List.mem_cons_of_mem _ h1)
      · exact .inr h2

theorem getStep_hasTy {p : Program} {ht : HeapTypes} {v w : Value} {t t' : Ty} {s : PathStep}
    (hv : ValHasTy p ht v t) (hs : stepTy p.structs t s = some t') (hg : v.getStep s = some w) :
    ValHasTy p ht w t' := by
  cases s with
  | fld f =>
    cases t <;> simp only [stepTy] at hs <;> try cases hs
    cases v <;> simp only [ValHasTy] at hv <;> try exact hv.elim
    obtain ⟨sd, hsd, hfs⟩ := hv
    simp only [Parse.fieldTy, hsd] at hs
    exact envTyped_get?_some (valFieldsHasTy_iff.mp hfs) hg hs
  | idx i =>
    cases t <;> simp only [stepTy] at hs <;> try cases hs
    cases v <;> simp only [ValHasTy] at hv <;> try exact hv.elim
    simp only [Value.getStep] at hg
    exact (valListHasTy_iff.mp hv) w (List.mem_of_getElem? hg)

theorem getPath_hasTy {p : Program} {ht : HeapTypes} :
    ∀ (steps : List PathStep) {v w : Value} {t t' : Ty},
      ValHasTy p ht v t → stepsTy p.structs t steps = some t' → v.getPath steps = some w →
      ValHasTy p ht w t'
  | [], _, _, _, _, hv, hs, hg => by cases hs; cases hg; exact hv
  | s :: ss, v, w, t, t', hv, hs, hg => by
    simp only [stepsTy] at hs
    cases hst : stepTy p.structs t s with
    | none => rw [hst] at hs; cases hs
    | some tm =>
      rw [hst] at hs
      simp only [Value.getPath] at hg
      cases hget : v.getStep s with
      | none => rw [hget] at hg; cases hg
      | some sub =>
        rw [hget] at hg
        exact getPath_hasTy ss (getStep_hasTy hv hst hget) hs hg

theorem setStep_hasTy {p : Program} {ht : HeapTypes} {v w v' : Value} {t t' : Ty} {s : PathStep}
    (hv : ValHasTy p ht v t) (hs : stepTy p.structs t s = some t')
    (hw : ValHasTy p ht w t') (hset : v.setStep s w = some v') :
    ValHasTy p ht v' t := by
  cases s with
  | fld f =>
    cases t <;> simp only [stepTy] at hs <;> try cases hs
    cases v <;> simp only [ValHasTy] at hv <;> try exact hv.elim
    obtain ⟨sd, hsd, hfs⟩ := hv
    simp only [Parse.fieldTy, hsd] at hs
    simp only [Value.setStep] at hset
    cases hg : CSubset.Env.get? _ f with
    | none => rw [hg] at hset; cases hset
    | some _ =>
      rw [hg] at hset; cases hset
      exact ⟨sd, hsd, valFieldsHasTy_iff.mpr (envTyped_set (valFieldsHasTy_iff.mp hfs) hs hw)⟩
  | idx i =>
    cases t <;> simp only [stepTy] at hs <;> try cases hs
    cases v <;> simp only [ValHasTy] at hv <;> try exact hv.elim
    simp only [Value.setStep] at hset
    split at hset
    · cases hset
      apply valListHasTy_iff.mpr
      intro u hu
      rcases mem_of_mem_list_set hu with hm | rfl
      · exact (valListHasTy_iff.mp hv) u hm
      · exact hw
    · cases hset

theorem setPath_hasTy {p : Program} {ht : HeapTypes} :
    ∀ (steps : List PathStep) {v w v' : Value} {t t' : Ty},
      ValHasTy p ht v t → stepsTy p.structs t steps = some t' →
      ValHasTy p ht w t' → v.setPath steps w = some v' →
      ValHasTy p ht v' t
  | [], _, _, _, _, _, _, hs, hw, hsp => by cases hs; cases hsp; exact hw
  | s :: ss, v, w, v', t, t', hv, hs, hw, hsp => by
    simp only [stepsTy] at hs
    cases hst : stepTy p.structs t s with
    | none => rw [hst] at hs; cases hs
    | some tm =>
      rw [hst] at hs
      simp only [Value.setPath] at hsp
      cases hget : v.getStep s with
      | none => rw [hget] at hsp; cases hsp
      | some sub =>
        rw [hget] at hsp; simp only at hsp
        cases hsub : sub.setPath ss w with
        | none => rw [hsub] at hsp; cases hsp
        | some sub' =>
          rw [hsub] at hsp; simp only at hsp
          have hsub' := setPath_hasTy ss (getStep_hasTy hv hst hget) hs hw hsub
          exact setStep_hasTy hv hst hsub' hsp

private theorem find?_map_global (gs : List GlobalDef) (g : Ident) :
    ((gs.map fun d => (d.name, d.ty)).find? (·.1 == g)).map Prod.snd =
      (gs.find? (·.name == g)).map GlobalDef.ty := by
  induction gs with
  | nil => rfl
  | cons d rest ih =>
    simp only [List.map_cons, List.find?]
    cases hd : (d.name == g)
    · exact ih
    · rfl

private theorem find?_map_valTy (ls : List (Ident × ValTy)) (x : Ident) :
    ((ls.map fun lv => (lv.1, lv.2.toTy)).find? (·.1 == x)).map Prod.snd =
      (ls.find? (·.1 == x)).map (fun lv => lv.2.toTy) := by
  induction ls with
  | nil => rfl
  | cons lv rest ih =>
    simp only [List.map_cons, List.find?]
    cases hx : (lv.1 == x)
    · exact ih
    · rfl

theorem readPath_hasTy {p : Program} {ht : HeapTypes} {σ : Store}
    (hm : MemTyped p ht σ.toMem) {q : Path} {t : Ty} {v : Value}
    (hq : pathTy p ht q = some t) (hr : σ.readPath q = some v) :
    ValHasTy p ht v t := by
  simp only [pathTy, Store.readPath] at hq hr
  cases hrt : rootTy p ht q.root with
  | none => rw [hrt] at hq; cases hq
  | some rt =>
    rw [hrt] at hq; simp only [Option.bind_some] at hq
    cases hrv : σ.rootVal q.root with
    | none => rw [hrv] at hr; cases hr
    | some rv =>
      rw [hrv] at hr
      have hrvTy : ValHasTy p ht rv rt := by
        cases hqr : q.root with
        | glob g =>
          rw [hqr] at hrt hrv
          exact envTyped_get?_some hm.glb hrv (by rw [find?_map_global]; exact hrt)
        | ro g =>
          rw [hqr] at hrt hrv
          exact envTyped_get?_some hm.ro hrv (by rw [find?_map_global]; exact hrt)
        | blk b =>
          rw [hqr] at hrt hrv
          simp only [Store.rootVal] at hrv
          obtain ⟨tb, htb, hty⟩ := hm.hp b rv hrv
          simp only [rootTy] at hrt
          rw [htb] at hrt; cases hrt; exact hty
      exact getPath_hasTy q.steps hrvTy hq hr

theorem writePath_preserves_memTyped {p : Program} {ht : HeapTypes} {σ σ' : Store}
    (hm : MemTyped p ht σ.toMem) {q : Path} {t : Ty} {w : Value}
    (hq : pathTy p ht q = some t) (hw : ValHasTy p ht w t) (hwp : σ.writePath q w = some σ') :
    MemTyped p ht σ'.toMem := by
  simp only [pathTy] at hq
  cases hrt : rootTy p ht q.root with
  | none => rw [hrt] at hq; cases hq
  | some rt =>
    rw [hrt] at hq; simp only [Option.bind_some] at hq
    simp only [Store.writePath] at hwp
    cases hrv : σ.rootVal q.root with
    | none => rw [hrv] at hwp; cases hwp
    | some rv =>
      rw [hrv] at hwp; simp only at hwp
      cases hsp : rv.setPath q.steps w with
      | none => rw [hsp] at hwp; cases hwp
      | some rv' =>
        rw [hsp] at hwp; cases hwp
        cases hqr : q.root with
        | glob g =>
          rw [hqr] at hrt hrv
          have hrvTy := envTyped_get?_some hm.glb hrv (by rw [find?_map_global]; exact hrt)
          have hrv'Ty := setPath_hasTy q.steps hrvTy hq hw hsp
          exact { hm with glb := envTyped_set hm.glb (by rw [find?_map_global]; exact hrt) hrv'Ty }
        | ro g =>
          rw [hqr] at hrt hrv
          have hrvTy := envTyped_get?_some hm.ro hrv (by rw [find?_map_global]; exact hrt)
          have hrv'Ty := setPath_hasTy q.steps hrvTy hq hw hsp
          exact { hm with ro := envTyped_set hm.ro (by rw [find?_map_global]; exact hrt) hrv'Ty }
        | blk b =>
          rw [hqr] at hrt hrv
          simp only [Store.rootVal] at hrv
          obtain ⟨tb, htb, hrvTy⟩ := hm.hp b rv hrv
          simp only [rootTy] at hrt; rw [htb] at hrt; cases hrt
          have hrv'Ty := setPath_hasTy q.steps hrvTy hq hw hsp
          refine { hm with hp := fun b' v' hv' => ?_ }
          by_cases hbb : b' = b
          · subst hbb
            simp only [Store.setRoot, Store.toMem, Heap.get?_set_self, hrv, Option.map_some,
              Option.some.injEq] at hv'
            subst hv'
            exact ⟨rt, htb, hrv'Ty⟩
          · simp only [Store.setRoot, Store.toMem, Heap.get?_set_ne _ hbb] at hv'
            exact hm.hp b' v' hv'

/-! ## Alignment of `Parse.exTy` / `Parse.lvTy` with `Wf.inferExpr` / `Wf.inferLVal` -/

/-- A `Parse.Ctx` agrees with a `Wf.Ctx` on structs, globals, and local scope. -/
structure CtxMatch (pc : Parse.Ctx) (wc : Wf.Ctx) : Prop where
  structs : pc.structs = wc.structs
  globals : pc.globals = Wf.allGlobals wc.globals wc.ro
  scope   : pc.scope = wc.locals

theorem find?_allGlobals (gs ros : List GlobalDef) (g : Ident) :
    ((Wf.allGlobals gs ros).find? (·.name == g)) =
      match gs.find? (·.name == g) with
      | some d => some d
      | none   => ros.find? (·.name == g) := by
  cases ros with
  | nil =>
    simp only [Wf.allGlobals, List.find?_nil]
    cases gs.find? (·.name == g) <;> rfl
  | cons r rs =>
    simp only [Wf.allGlobals, List.find?_append]
    cases gs.find? (·.name == g) <;> rfl

theorem lvTy_eq_inferLVal {pc : Parse.Ctx} {wc : Wf.Ctx} (hm : CtxMatch pc wc) :
    ∀ {l : LVal} {t : Ty}, Wf.inferLVal wc l = some t → Parse.lvTy pc l = some t
  | .var x, t, h => by
    simp only [Wf.inferLVal, Wf.Ctx.local?, Parse.lvTy, Parse.varTy, hm.scope] at h ⊢
    cases hf : wc.locals.find? (fun lv => lv.1 == x) <;> simp_all
  | .glob g, t, h => by
    simp only [Wf.inferLVal, Wf.Ctx.global?, Parse.lvTy, hm.globals, find?_allGlobals] at h ⊢
    cases hg : wc.globals.find? (·.name == g) <;> simp [hg] at h ⊢ <;> exact h
  | .deref p, t, h => by
    simp only [Wf.inferLVal, Wf.Ctx.local?, Parse.lvTy, Parse.varTy, hm.scope] at h ⊢
    cases hf : wc.locals.find? (fun lv => lv.1 == p) with
    | none => simp [hf] at h
    | some lv =>
      simp only [hf, Option.map_some] at h ⊢
      cases hlv : lv.2 <;> rw [hlv] at h <;> simp only [ValTy.toTy] at h ⊢ <;> cases h <;> rfl
  | .fld l f, t, h => by
    simp only [Wf.inferLVal] at h
    cases hl : Wf.inferLVal wc l with
    | none => simp [hl] at h
    | some lt =>
      simp only [hl] at h
      cases lt <;> try cases h
      rename_i nm
      rw [Parse.lvTy, lvTy_eq_inferLVal hm hl]
      simp only [Wf.Ctx.field?, Wf.Ctx.struct?, Parse.fieldTy, hm.structs, bind, Option.bind] at h ⊢
      cases hs : wc.structs.find? (·.name == nm) with
      | none => simp [hs] at h
      | some sd =>
        simp only [hs] at h ⊢
        cases hff : sd.fields.find? (·.1 == f) with
        | none => simp [hff] at h
        | some fv => simp only [hff, Option.map_some] at h ⊢; exact h
  | .idx l i, t, h => by
    simp only [Wf.inferLVal] at h
    split at h
    · cases hl : Wf.inferLVal wc l with
      | none => simp [hl] at h
      | some lt =>
        simp only [hl] at h
        cases lt <;> try cases h
        rw [Parse.lvTy, lvTy_eq_inferLVal hm hl]
    · cases h

theorem exTy_eq_inferExpr {pc : Parse.Ctx} {wc : Wf.Ctx} (hm : CtxMatch pc wc) :
    ∀ {e : Expr} {t : Ty}, Wf.inferExpr wc e = some t → Parse.exTy pc e = some t
  | .lit (.u8 _), _, h | .lit (.u32 _), _, h | .lit (.u64 _), _, h | .lit (.bool _), _, h => by
    simpa [Wf.inferExpr, Wf.litTy, Parse.exTy] using h
  | .null _, _, h => by simpa [Wf.inferExpr, Parse.exTy] using h
  | .rd l, t, h => by
    simp only [Wf.inferExpr] at h
    cases hl : Wf.inferLVal wc l with
    | none => simp [hl] at h
    | some lt =>
      simp only [hl] at h
      split at h
      · cases h; exact lvTy_eq_inferLVal hm hl
      · cases h
  | .un o e, t, h => by
    simp only [Wf.inferExpr, bind, Option.bind] at h
    cases he : Wf.inferExpr wc e with
    | none => simp [he] at h
    | some te =>
      simp only [he] at h
      cases o with
      | lnot =>
        cases te <;> simp [Wf.unTy] at h
        rename_i s; cases s <;> simp at h
        subst h; rfl
      | isNeg =>
        cases te <;> simp [Wf.unTy] at h
        rename_i s; cases s <;> simp at h
        subst h; rfl
      | bnot =>
        simp only [Wf.unTy] at h
        split at h
        · cases h; simp only [Parse.exTy]; exact exTy_eq_inferExpr hm he
        · cases h
  | .bin o a b, t, h => by
    simp only [Wf.inferExpr, bind, Option.bind] at h
    cases ha : Wf.inferExpr wc a with
    | none => simp [ha] at h
    | some ta =>
      simp only [ha] at h
      cases hb : Wf.inferExpr wc b with
      | none => simp [hb] at h
      | some tb =>
        simp only [hb] at h
        cases o <;> simp only [Wf.binTy, Parse.exTy, Parse.isCmp] at h ⊢
        all_goals (split at h <;> try cases h)
        all_goals first | rfl | exact exTy_eq_inferExpr hm ha
  | .cast s e, t, h => by
    simp only [Wf.inferExpr, bind, Option.bind] at h
    cases he : Wf.inferExpr wc e with
    | none => simp [he] at h
    | some te =>
      simp only [he] at h; split at h
      · cases h; rfl
      · cases h
  | .addr l, t, h => by
    simp only [Wf.inferExpr, bind, Option.bind] at h
    cases hl : Wf.inferLVal wc l with
    | none => simp [hl] at h
    | some lt =>
      simp only [hl] at h; split at h
      · cases h
      · cases h; simp [Parse.exTy, lvTy_eq_inferLVal hm hl]
  | .cond c a b, t, h => by
    simp only [Wf.inferExpr, bind, Option.bind] at h
    cases hc : Wf.inferExpr wc c with
    | none => simp [hc] at h
    | some tc =>
      simp only [hc] at h
      cases ha : Wf.inferExpr wc a with
      | none => simp [ha] at h
      | some ta =>
        simp only [ha] at h
        cases hb : Wf.inferExpr wc b with
        | none => simp [hb] at h
        | some tb =>
          simp only [hb] at h; split at h
          · cases h; simp only [Parse.exTy]; exact exTy_eq_inferExpr hm ha
          · cases h
  | .spanOf l o n, t, h => by
    simp only [Wf.inferExpr, bind, Option.bind] at h
    cases hl : Wf.inferLVal wc l <;> simp [hl] at h
    cases ho : Wf.inferExpr wc o <;> simp [ho] at h
    cases hn : Wf.inferExpr wc n <;> simp [hn] at h
    split at h <;> try cases h
    split at h <;> cases h; rfl
  | .spanLen e, t, h => by
    simp only [Wf.inferExpr, bind, Option.bind] at h
    cases he : Wf.inferExpr wc e <;> simp [he] at h
    rw [← h.2]; rfl
  | .spanAt e i, t, h => by
    simp only [Wf.inferExpr, bind, Option.bind] at h
    cases he : Wf.inferExpr wc e <;> simp [he] at h
    cases hi : Wf.inferExpr wc i <;> simp [hi] at h
    rw [← h.2]; rfl
  | .spanSub e o n, t, h => by
    simp only [Wf.inferExpr, bind, Option.bind] at h
    cases he : Wf.inferExpr wc e <;> simp [he] at h
    cases ho : Wf.inferExpr wc o <;> simp [ho] at h
    cases hn : Wf.inferExpr wc n <;> simp [hn] at h
    rw [← h.2]; rfl

/-! ## Expression and lvalue type soundness (`resolve_hasTy`, `evalExpr_hasTy`) -/

/-- A `Wf.Ctx` belongs to program `p` (same structs, globals, ro). -/
structure CtxOfProg (p : Program) (wc : Wf.Ctx) : Prop where
  structs : wc.structs = p.structs
  globals : wc.globals = p.globals
  ro      : wc.ro = p.ro

private theorem stepsTy_append (ss : List StructDef) :
    ∀ (t : Ty) (s₁ s₂ : List PathStep),
      stepsTy ss t (s₁ ++ s₂) = (stepsTy ss t s₁).bind (stepsTy ss · s₂)
  | t, [], s₂ => rfl
  | t, a :: as, s₂ => by
    simp only [List.cons_append, stepsTy]
    cases stepTy ss t a with
    | none => rfl
    | some t' => exact stepsTy_append ss t' as s₂

theorem resolve_hasTy {p : Program} {wc : Wf.Ctx} {ht : HeapTypes} {σ : Store}
    (hp : CtxOfProg p wc) (hst : StoreTyped p ht wc.locals σ) :
    ∀ {l : LVal} {t : Ty} {loc : Loc},
      Wf.inferLVal wc l = some t → resolve σ l = .ok loc →
      (match loc with
       | .lcl x => ∃ v, σ.getLocal x = some v ∧ ValHasTy p ht v t
       | .glb q => pathTy p ht q = some t)
  | .var x, t, loc, ht', hr => by
    simp only [Wf.inferLVal, Wf.Ctx.local?] at ht'
    simp only [resolve] at hr
    cases hx : σ.getLocal x with
    | none => rw [hx] at hr; cases hr
    | some v =>
      rw [hx] at hr; cases hr
      have hmap : ((wc.locals.map fun lv => (lv.1, lv.2.toTy)).find? (·.1 == x)).map Prod.snd = some t := by
        rw [find?_map_valTy]
        cases hfx : wc.locals.find? (·.1 == x) with
        | none => simp [hfx] at ht'
        | some lv => simp only [hfx, Option.map_some] at ht' ⊢; exact ht'
      exact ⟨v, hx, envTyped_get?_some hst.loc hx hmap⟩
  | .glob g, t, loc, ht', hr => by
    simp only [Wf.inferLVal, Wf.Ctx.global?, hp.globals, hp.ro] at ht'
    simp only [resolve] at hr
    cases hg : σ.glb.get? g with
    | some v =>
      rw [hg] at hr; cases hr
      have hg' : (p.globals.find? (·.name == g)).isSome := by
        have hi := envTyped_get?_isSome_iff hst.mem.glb g
        simp only [Store.toMem] at hi
        rw [hg] at hi
        simp only [Option.isSome_some] at hi
        have ⟨kv, hmem, heq⟩ := List.any_eq_true.mp hi.symm
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hmem
        exact Option.isSome_iff_exists.mpr (by
          cases hf : p.globals.find? (·.name == g) with
          | some d' => exact ⟨d', rfl⟩
          | none => have := List.find?_eq_none.mp hf d hd; simp [heq] at this)
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hg'
      rw [hd] at ht'; cases ht'
      simp [pathTy, rootTy, hd, stepsTy]
    | none =>
      rw [hg] at hr
      cases hro : σ.ro.get? g with
      | none => rw [hro] at hr; cases hr
      | some v =>
        rw [hro] at hr; cases hr
        have hgNone : p.globals.find? (·.name == g) = none := by
          cases hf : p.globals.find? (·.name == g) with
          | none => rfl
          | some d =>
            exfalso
            have hi := envTyped_get?_isSome_iff hst.mem.glb g
            simp only [Store.toMem] at hi
            rw [hg] at hi
            have hmem : (d.name, d.ty) ∈ p.globals.map (fun d => (d.name, d.ty)) :=
              List.mem_map_of_mem (List.mem_of_find?_eq_some hf)
            have htrue : (p.globals.map fun d => (d.name, d.ty)).any (·.1 == g) = true :=
              List.any_eq_true.mpr ⟨(d.name, d.ty), hmem, by simpa using List.find?_some hf⟩
            simp [htrue] at hi
        rw [hgNone] at ht'
        cases hrf : p.ro.find? (·.name == g) with
        | none => rw [hrf] at ht'; cases ht'
        | some d =>
          rw [hrf] at ht'; cases ht'
          simp [pathTy, rootTy, hrf, stepsTy]
  | .deref x, t, loc, ht', hr => by
    simp only [Wf.inferLVal, Wf.Ctx.local?] at ht'
    simp only [resolve] at hr
    cases hx : σ.getLocal x with
    | none => rw [hx] at hr; cases hr
    | some v =>
      rw [hx] at hr
      cases v <;> try cases hr
      rename_i q
      simp only at hr
      cases hrt : σ.rootVal q.root with
      | none => rw [hrt] at hr; cases hr
      | some rv =>
        rw [hrt] at hr; cases hr
        cases hfx : wc.locals.find? (fun lv => lv.1 == x) with
        | none => simp [hfx] at ht'
        | some lv =>
          simp only [hfx, Option.map_some] at ht'
          have hvt : lv.2.toTy = .ptr t := by
            cases hlv : lv.2 <;> rw [hlv] at ht' <;> simp only [ValTy.toTy] <;> cases ht' <;> rfl
          have hmap : ((wc.locals.map fun lv => (lv.1, lv.2.toTy)).find? (·.1 == x)).map Prod.snd = some (.ptr t) := by
            rw [find?_map_valTy, hfx, Option.map_some, hvt]
          exact envTyped_get?_some hst.loc hx hmap
  | .fld l f, t, loc, ht', hr => by
    simp only [Wf.inferLVal] at ht'
    cases hl : Wf.inferLVal wc l with
    | none => simp [hl] at ht'
    | some lt =>
      simp only [hl] at ht'
      cases lt <;> try cases ht'
      rename_i nm
      simp only [resolve, bind, Except.bind] at hr
      cases hrl : resolve σ l with
      | error _ => rw [hrl] at hr; cases hr
      | ok loc₀ =>
        rw [hrl] at hr
        cases loc₀ with
        | lcl _ => cases hr
        | glb q =>
          simp only at hr
          cases hread : σ.readPath ⟨q.root, q.steps ++ [.fld f]⟩ with
          | none => rw [hread] at hr; cases hr
          | some _ =>
            rw [hread] at hr; cases hr
            have hq : pathTy p ht q = some (.strct nm) := resolve_hasTy hp hst hl hrl
            simp only [pathTy, stepsTy_append] at hq ⊢
            cases hrt : rootTy p ht q.root with
            | none => rw [hrt] at hq; cases hq
            | some rt =>
              rw [hrt] at hq; simp only [Option.bind_some] at hq ⊢
              rw [hq, Option.bind_some, stepsTy, stepTy]
              simp only [Wf.Ctx.field?, Wf.Ctx.struct?, Parse.fieldTy, hp.structs, bind, Option.bind] at ht' ⊢
              cases hsd : p.structs.find? (·.name == nm) with
              | none => simp [hsd] at ht'
              | some sd =>
                simp only [hsd] at ht' ⊢
                cases hfv : sd.fields.find? (·.1 == f) with
                | none => simp [hfv] at ht'
                | some fv => simp only [hfv, Option.map_some, stepsTy] at ht' ⊢; exact ht'
  | .idx l i, t, loc, ht', hr => by
    simp only [Wf.inferLVal] at ht'
    split at ht'
    · cases hl : Wf.inferLVal wc l with
      | none => simp [hl] at ht'
      | some lt =>
        simp only [hl] at ht'
        cases lt <;> try cases ht'
        rename_i k
        simp only [resolve, bind, Except.bind] at hr
        cases hi : evalIndex σ i with
        | error _ => rw [hi] at hr; cases hr
        | ok n =>
          rw [hi] at hr
          cases hrl : resolve σ l with
          | error _ => rw [hrl] at hr; cases hr
          | ok loc₀ =>
            rw [hrl] at hr
            cases loc₀ with
            | lcl _ => cases hr
            | glb q =>
              simp only at hr
              cases hread : σ.readPath q with
              | none => rw [hread] at hr; cases hr
              | some av =>
                rw [hread] at hr
                cases av <;> try cases hr
                rename_i vs
                simp only at hr
                split at hr
                · cases hr
                  have hq : pathTy p ht q = some (.arr t k) := resolve_hasTy hp hst hl hrl
                  simp only [pathTy, stepsTy_append] at hq ⊢
                  cases hrt : rootTy p ht q.root with
                  | none => rw [hrt] at hq; cases hq
                  | some rt =>
                    rw [hrt] at hq; simp only [Option.bind_some] at hq ⊢
                    rw [hq, Option.bind_some, stepsTy, stepTy]; rfl
                · cases hr
    · cases ht'

theorem readLoc_hasTy {p : Program} {wc : Wf.Ctx} {ht : HeapTypes} {σ : Store}
    (hp : CtxOfProg p wc) (hst : StoreTyped p ht wc.locals σ)
    {l : LVal} {t : Ty} {loc : Loc} {v : Value}
    (ht' : Wf.inferLVal wc l = some t) (hr : resolve σ l = .ok loc) (hread : readLoc σ loc = .ok v) :
    ValHasTy p ht v t := by
  have hl := resolve_hasTy hp hst ht' hr
  cases loc with
  | lcl x =>
    obtain ⟨v', hx, hv'⟩ := hl
    simp only [readLoc, hx] at hread; cases hread; exact hv'
  | glb q =>
    simp only [readLoc] at hread
    cases hq : σ.readPath q with
    | none => rw [hq] at hread; cases hread
    | some v' => rw [hq] at hread; cases hread; exact readPath_hasTy hst.mem hl hq

/-- **Expression type soundness**: any well-typed `CSubset` expression that
evaluates to `v` produces a value satisfying `ValHasTy` (and `SpanIn` for spans). -/
theorem evalExpr_hasTy {p : Program} {wc : Wf.Ctx} {ht : HeapTypes} {σ : Store}
    (hp : CtxOfProg p wc) (hst : StoreTyped p ht wc.locals σ) :
    ∀ {e : Expr} {t : Ty} {v : Value},
      Wf.inferExpr wc e = some t → evalExpr σ e = .ok v →
      ValHasTy p ht v t ∧ (t = .span → SpanIn σ v)
  | .lit (.u8 _), _, _, ht', he => by
    simp only [Wf.inferExpr, Wf.litTy] at ht'; cases ht'
    simp only [evalExpr] at he; cases he; exact ⟨trivial, fun h => by cases h⟩
  | .lit (.u32 _), _, _, ht', he => by
    simp only [Wf.inferExpr, Wf.litTy] at ht'; cases ht'
    simp only [evalExpr] at he; cases he; exact ⟨trivial, fun h => by cases h⟩
  | .lit (.u64 _), _, _, ht', he => by
    simp only [Wf.inferExpr, Wf.litTy] at ht'; cases ht'
    simp only [evalExpr] at he; cases he; exact ⟨trivial, fun h => by cases h⟩
  | .lit (.bool _), _, _, ht', he => by
    simp only [Wf.inferExpr, Wf.litTy] at ht'; cases ht'
    simp only [evalExpr] at he; cases he; exact ⟨trivial, fun h => by cases h⟩
  | .null _, _, _, ht', he => by
    simp only [Wf.inferExpr] at ht'; cases ht'
    simp only [evalExpr] at he; cases he; exact ⟨trivial, fun h => by cases h⟩
  | .rd l, t, v, ht', he => by
    simp only [Wf.inferExpr] at ht'
    cases hl : Wf.inferLVal wc l with
    | none => simp [hl] at ht'
    | some lt =>
      simp only [hl] at ht'
      split at ht'
      · cases ht'
        simp only [evalExpr, bind, Except.bind] at he
        cases hrl : resolve σ l with
        | error _ => rw [hrl] at he; cases he
        | ok loc =>
          rw [hrl] at he
          refine ⟨readLoc_hasTy hp hst hl hrl he, fun hsp => ?_⟩
          subst hsp
          cases loc with
          | lcl x =>
            simp only [readLoc] at he
            cases hx : σ.getLocal x with
            | none => rw [hx] at he; cases he
            | some w =>
              rw [hx] at he; cases he
              have hv : ValHasTy p ht v .span := readLoc_hasTy hp hst hl hrl (by simp [readLoc, hx])
              cases v <;> simp [ValHasTy] at hv
              exact hst.spans.1 x _ _ _ hx
          | glb q =>
            simp only [readLoc] at he
            cases hq : σ.readPath q with
            | none => rw [hq] at he; cases he
            | some w =>
              rw [hq] at he; cases he
              have hv : ValHasTy p ht v .span := readLoc_hasTy hp hst hl hrl (by simp [readLoc, hq])
              cases v <;> simp [ValHasTy] at hv
              exact hst.spans.2 q _ _ _ hq
      · cases ht'
  | .un o e, t, v, ht', he => by
    simp only [Wf.inferExpr, bind, Option.bind] at ht'
    cases hte : Wf.inferExpr wc e with
    | none => simp [hte] at ht'
    | some te =>
      simp only [hte] at ht'
      simp only [evalExpr, bind, Except.bind] at he
      cases hve : evalExpr σ e with
      | error _ => rw [hve] at he; cases he
      | ok ve =>
        rw [hve] at he
        have ih := (evalExpr_hasTy hp hst hte hve).1
        cases o with
        | lnot =>
          cases te <;> simp [Wf.unTy] at ht'
          rename_i s; cases s <;> simp at ht'
          subst ht'
          cases ve <;> simp [ValHasTy] at ih
          simp only [evalUn] at he; cases he
          exact ⟨trivial, fun h => by cases h⟩
        | isNeg =>
          cases te <;> simp [Wf.unTy] at ht'
          rename_i s; cases s <;> simp at ht'
          subst ht'
          cases ve <;> simp [ValHasTy] at ih
          simp only [evalUn, evalIsNeg] at he; cases he
          exact ⟨trivial, fun h => by cases h⟩
        | bnot =>
          simp only [Wf.unTy] at ht'
          split at ht'
          · rename_i hw; cases ht'
            cases t <;> simp [Wf.isWord] at hw
            rename_i s; cases s <;> simp at hw <;>
              (cases ve <;> simp [ValHasTy] at ih; simp only [evalUn] at he; cases he;
               exact ⟨trivial, fun h => by cases h⟩)
          · cases ht'
  | .bin o a b, t, v, ht', he => by
    simp only [Wf.inferExpr, bind, Option.bind] at ht'
    cases hta : Wf.inferExpr wc a with
    | none => simp [hta] at ht'
    | some ta =>
      simp only [hta] at ht'
      cases htb : Wf.inferExpr wc b with
      | none => simp [htb] at ht'
      | some tb =>
        simp only [htb] at ht'
        cases o with
        | land =>
          simp only [Wf.binTy] at ht'; split at ht'
          · cases ht'
            simp only [evalExpr, bind, Except.bind] at he
            cases hva : evalExpr σ a with
            | error _ => rw [hva] at he; cases he
            | ok va =>
              rw [hva] at he
              cases va <;> try cases he
              rename_i ba; cases ba
              · cases he; exact ⟨trivial, fun h => by cases h⟩
              · cases hvb : evalExpr σ b with
                | error _ => rw [hvb] at he; cases he
                | ok vb => rw [hvb] at he; cases vb <;> cases he; exact ⟨trivial, fun h => by cases h⟩
          · cases ht'
        | lor =>
          simp only [Wf.binTy] at ht'; split at ht'
          · cases ht'
            simp only [evalExpr, bind, Except.bind] at he
            cases hva : evalExpr σ a with
            | error _ => rw [hva] at he; cases he
            | ok va =>
              rw [hva] at he
              cases va <;> try cases he
              rename_i ba; cases ba
              · cases hvb : evalExpr σ b with
                | error _ => rw [hvb] at he; cases he
                | ok vb => rw [hvb] at he; cases vb <;> cases he; exact ⟨trivial, fun h => by cases h⟩
              · cases he; exact ⟨trivial, fun h => by cases h⟩
          · cases ht'
        | add | sub | mul | band | bor | bxor | div | mod | shr | shl =>
          simp only [Wf.binTy] at ht'; split at ht'
          · rename_i hw; cases ht'
            simp only [evalExpr, bind, Except.bind] at he
            cases hva : evalExpr σ a with
            | error _ => rw [hva] at he; cases he
            | ok va =>
              rw [hva] at he
              cases hvb : evalExpr σ b with
              | error _ => rw [hvb] at he; cases he
              | ok vb =>
                rw [hvb] at he
                have iha := (evalExpr_hasTy hp hst hta hva).1
                have hteq : t = tb := eq_of_beq (Bool.and_eq_true_iff.mp hw).2
                subst hteq
                have ihb := (evalExpr_hasTy hp hst htb hvb).1
                have hw1 : Wf.isWord t = true := (Bool.and_eq_true_iff.mp hw).1
                cases t <;> simp [Wf.isWord] at hw1
                rename_i s; cases s <;> simp at hw1 <;>
                  (cases va <;> simp [ValHasTy] at iha; cases vb <;> simp [ValHasTy] at ihb;
                   simp only [evalBin, evalDivMod, evalShr, evalShl] at he;
                   (try split at he) <;> cases he; exact ⟨trivial, fun h => by cases h⟩)
          · cases ht'
        | eq | ne | lt | le | slt | sle | addOvf | subOvf | mulOvf =>
          simp only [Wf.binTy] at ht'; split at ht'
          · cases ht'
            simp only [evalExpr, bind, Except.bind] at he
            cases hva : evalExpr σ a with
            | error _ => rw [hva] at he; cases he
            | ok va =>
              rw [hva] at he
              cases hvb : evalExpr σ b with
              | error _ => rw [hvb] at he; cases he
              | ok vb =>
                rw [hvb] at he
                cases va <;> cases vb <;>
                  simp only [evalBin, evalSignedBin, reduceCtorEq] at he <;>
                  cases he <;> exact ⟨trivial, fun h => by cases h⟩
          · cases ht'
  | .cast s e, t, v, ht', he => by
    simp only [Wf.inferExpr, bind, Option.bind] at ht'
    cases hte : Wf.inferExpr wc e with
    | none => simp [hte] at ht'
    | some te =>
      simp only [hte] at ht'; split at ht'
      · cases ht'
        simp only [evalExpr, bind, Except.bind] at he
        cases hve : evalExpr σ e with
        | error _ => rw [hve] at he; cases he
        | ok ve =>
          rw [hve] at he
          cases s <;> cases ve <;> simp only [evalCast, reduceCtorEq] at he <;>
            cases he <;> exact ⟨trivial, fun h => by cases h⟩
      · cases ht'
  | .addr l, t, v, ht', he => by
    simp only [Wf.inferExpr, bind, Option.bind] at ht'
    cases hl : Wf.inferLVal wc l with
    | none => simp [hl] at ht'
    | some lt =>
      simp only [hl] at ht'; split at ht'
      · cases ht'
      · cases ht'
        simp only [evalExpr, bind, Except.bind] at he
        cases hrl : resolve σ l with
        | error _ => rw [hrl] at he; cases he
        | ok loc =>
          rw [hrl] at he
          cases loc with
          | lcl _ => cases he
          | glb q =>
            cases he
            exact ⟨resolve_hasTy hp hst hl hrl, fun h => by cases h⟩
  | .cond c a b, t, v, ht', he => by
    simp only [Wf.inferExpr, bind, Option.bind] at ht'
    cases htc : Wf.inferExpr wc c with
    | none => simp [htc] at ht'
    | some tc =>
      simp only [htc] at ht'
      cases hta : Wf.inferExpr wc a with
      | none => simp [hta] at ht'
      | some ta =>
        simp only [hta] at ht'
        cases htb : Wf.inferExpr wc b with
        | none => simp [htb] at ht'
        | some tb =>
          simp only [htb] at ht'; split at ht'
          · rename_i hcond; cases ht'
            have htab : t = tb := eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hcond).1).2
            simp only [evalExpr, bind, Except.bind] at he
            cases hvc : evalExpr σ c with
            | error _ => rw [hvc] at he; cases he
            | ok vc =>
              rw [hvc] at he
              cases vc <;> try cases he
              rename_i bc; cases bc
              · exact evalExpr_hasTy hp hst (htab ▸ htb) he
              · exact evalExpr_hasTy hp hst hta he
          · cases ht'
  | .spanOf l eo en, t, v, ht', he => by
    simp only [Wf.inferExpr, bind, Option.bind] at ht'
    cases hl : Wf.inferLVal wc l with
    | none => simp [hl] at ht'
    | some lt =>
      simp only [hl] at ht'
      cases ho : Wf.inferExpr wc eo with
      | none => simp [ho] at ht'
      | some to =>
        simp only [ho] at ht'
        cases hn : Wf.inferExpr wc en with
        | none => simp [hn] at ht'
        | some tn =>
          simp only [hn] at ht'
          cases lt with
          | arr et k =>
            cases et with
            | scalar st =>
              cases st with
              | u8 =>
                simp only at ht'
                split at ht'
                · cases ht'
                  simp only [evalExpr, bind, Except.bind] at he
                  cases hrl : resolve σ l with
                  | error _ => rw [hrl] at he; cases he
                  | ok loc =>
                    rw [hrl] at he
                    cases hvo : evalExpr σ eo with
                    | error _ => rw [hvo] at he; cases he
                    | ok vo =>
                      rw [hvo] at he
                      cases hvn : evalExpr σ en with
                      | error _ => rw [hvn] at he; cases he
                      | ok vn =>
                        rw [hvn] at he
                        obtain ⟨q, o, n, vs, rfl, rfl, rfl, hq, hbn, rfl⟩ := spanOfLoc_inv he
                        have hpty : pathTy p ht q = some (.arr (.scalar .u8) k) := resolve_hasTy hp hst hl hrl
                        exact ⟨⟨n.toNat_lt, k, hpty⟩, fun _ => ⟨vs, hq, hbn⟩⟩
                · cases ht'
              | _ => cases ht'
            | _ => cases ht'
          | _ => cases ht'
  | .spanLen e, t, v, ht', he => by
    simp only [Wf.inferExpr, bind, Option.bind] at ht'
    cases hte : Wf.inferExpr wc e with
    | none => simp [hte] at ht'
    | some te =>
      simp only [hte] at ht'; split at ht'
      · cases ht'
        simp only [evalExpr, bind, Except.bind] at he
        cases hve : evalExpr σ e with
        | error _ => rw [hve] at he; cases he
        | ok ve =>
          rw [hve] at he
          cases ve <;> simp [spanLenV] at he
          cases he; exact ⟨trivial, fun h => by cases h⟩
      · cases ht'
  | .spanAt e ei, t, v, ht', he => by
    simp only [Wf.inferExpr, bind, Option.bind] at ht'
    cases hte : Wf.inferExpr wc e with
    | none => simp [hte] at ht'
    | some te =>
      simp only [hte] at ht'
      cases hti : Wf.inferExpr wc ei with
      | none => simp [hti] at ht'
      | some ti =>
        simp only [hti] at ht'; split at ht'
        · cases ht'
          simp only [evalExpr, bind, Except.bind] at he
          cases hve : evalExpr σ e with
          | error _ => rw [hve] at he; cases he
          | ok ve =>
            rw [hve] at he
            cases hvi : evalExpr σ ei with
            | error _ => rw [hvi] at he; cases he
            | ok vi =>
              rw [hvi] at he
              obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ := spanAtV_inv he
              exact ⟨trivial, fun h => by cases h⟩
        · cases ht'
  | .spanSub e eo en, t, v, ht', he => by
    simp only [Wf.inferExpr, bind, Option.bind] at ht'
    cases hte : Wf.inferExpr wc e with
    | none => simp [hte] at ht'
    | some te =>
      simp only [hte] at ht'
      cases ho : Wf.inferExpr wc eo with
      | none => simp [ho] at ht'
      | some to =>
        simp only [ho] at ht'
        cases hn : Wf.inferExpr wc en with
        | none => simp [hn] at ht'
        | some tn =>
          simp only [hn] at ht'; split at ht'
          · rename_i hcond; cases ht'
            have hteSpan : te = .span := eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hcond).1).1
            simp only [evalExpr, bind, Except.bind] at he
            cases hve : evalExpr σ e with
            | error _ => rw [hve] at he; cases he
            | ok ve =>
              rw [hve] at he
              cases hvo : evalExpr σ eo with
              | error _ => rw [hvo] at he; cases he
              | ok vo =>
                rw [hvo] at he
                cases hvn : evalExpr σ en with
                | error _ => rw [hvn] at he; cases he
                | ok vn =>
                  rw [hvn] at he
                  have ih := evalExpr_hasTy hp hst (hteSpan ▸ hte) hve
                  obtain ⟨q, o, n, a, b, rfl, rfl, rfl, hab, rfl⟩ := spanSubV_inv he
                  exact ⟨⟨b.toNat_lt, ih.1.2⟩, fun _ => spanIn_of_spanSubV (ih.2 rfl) he⟩
          · cases ht'

/-! ## LValue and expression refinement (`Parse.resolveL` / `Parse.resolveE` → `CSem`) -/

theorem cEvalIndex_refines {cσ : CStore} {σ : Store} (hr : StoreRep cσ σ) :
    ∀ {i : Index} {n : Nat}, n < 2 ^ 32 → evalIndex σ i = .ok n → cEvalIndex cσ i = some n
  | .lit k, n, hlt, h => by
    simp only [evalIndex] at h; cases h
    simp only [cEvalIndex, if_pos hlt]
  | .var x, n, _, h => by
    simp only [evalIndex] at h
    cases hx : σ.getLocal x with
    | none => rw [hx] at h; cases h
    | some v =>
      rw [hx] at h
      cases v with
      | u32 u =>
        cases h
        obtain ⟨cv, hcv, hrep⟩ := envRep_get?_some hr.loc hx
        cases cv <;> simp only [StoredRep] at hrep <;> try exact hrep.elim
        rename_i c
        have hu := u.toNat_lt
        simp only [cEvalIndex, CStore.getLocal, hcv, hrep.1, hrep.2]
        rw [if_pos ⟨trivial, by omega, by omega⟩]
        simp
      | _ => cases h

/-- Every literal array subscript in an `LVal` fits in `uint32_t` (since C prints
it with a `u` suffix). -/
def lvalIdxOk : LVal → Bool
  | .var _ | .glob _ | .deref _ => true
  | .fld l _ => lvalIdxOk l
  | .idx l (.lit k) => decide (k < 2 ^ 32) && lvalIdxOk l
  | .idx l (.var _) => lvalIdxOk l

/-- Every literal array subscript inside an `Expr` fits in `uint32_t`. -/
def exprIdxOk : Expr → Bool
  | .lit _ | .null _ => true
  | .rd l | .addr l => lvalIdxOk l
  | .un _ e | .cast _ e | .spanLen e => exprIdxOk e
  | .bin _ a b | .spanAt a b => exprIdxOk a && exprIdxOk b
  | .cond c a b | .spanSub c a b => exprIdxOk c && exprIdxOk a && exprIdxOk b
  | .spanOf l o n => lvalIdxOk l && exprIdxOk o && exprIdxOk n

/-- **LValue refinement**: if `Parse.resolveL pc pl = some l` and `CSubset.resolve σ l = .ok loc`,
then ISO C17 `cResolveLVal cσ pl = some loc`.
`PLVal.name x` uses C17 innermost-first lexical lookup (matching `Parse.resolveL`),
and `PLVal.arrow p f` uses C17 `(*p).f`. -/
theorem cResolveLVal_refines {p : Program} {pc : Parse.Ctx} {wc : Wf.Ctx} {ht : HeapTypes}
    {cσ : CStore} {σ : Store} (hm : CtxMatch pc wc) (hr : StoreRep cσ σ)
    (hst : StoreTyped p ht wc.locals σ) :
    ∀ {pl : PLVal} {l : LVal} {loc : Loc},
      Parse.resolveL pc pl = some l →
      lvalIdxOk l = true →
      resolve σ l = .ok loc →
      cResolveLVal cσ pl = some loc
  | .name x, l, loc, hres, _, hrel => by
    simp only [Parse.resolveL] at hres
    split at hres
    · cases hres
      simp only [resolve] at hrel
      cases hx : σ.getLocal x with
      | none => rw [hx] at hrel; cases hrel
      | some v =>
        rw [hx] at hrel; cases hrel
        obtain ⟨cv, hcv, _⟩ := envRep_get?_some hr.loc hx
        simp only [cResolveLVal, CStore.getLocal, hcv]
    · rename_i hnotin
      split at hres
      · cases hres
        have hlocNone : σ.getLocal x = none := by
          have hi := envTyped_get?_isSome_iff hst.loc x
          have hfalse : (wc.locals.map fun lv => (lv.1, lv.2.toTy)).any (·.1 == x) = false := by
            rw [← hm.scope]
            cases ha : (pc.scope.map fun lv => (lv.1, lv.2.toTy)).any (·.1 == x) with
            | false => rfl
            | true =>
              exfalso; apply hnotin
              obtain ⟨kv, hmem, heq⟩ := List.any_eq_true.mp ha
              obtain ⟨lv, hlv, rfl⟩ := List.mem_map.mp hmem
              exact List.any_eq_true.mpr ⟨lv, hlv, heq⟩
          rw [hfalse] at hi
          exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hi)
        have hclocNone : cσ.getLocal x = none := envRep_get?_none hr.loc hlocNone
        simp only [resolve] at hrel
        cases hglb : σ.glb.get? x with
        | some v =>
          rw [hglb] at hrel; cases hrel
          obtain ⟨cv, hcv, _⟩ := envRep_get?_some hr.mem.glb hglb
          simp only [CStore.toMem] at hcv
          simp only [cResolveLVal, hclocNone, hcv]
        | none =>
          rw [hglb] at hrel
          have hcglbNone : CEnv.get? cσ.glb x = none := envRep_get?_none hr.mem.glb hglb
          cases hro : σ.ro.get? x with
          | none => rw [hro] at hrel; cases hrel
          | some v =>
            rw [hro] at hrel; cases hrel
            obtain ⟨cv, hcv, _⟩ := envRep_get?_some hr.mem.ro hro
            simp only [CStore.toMem] at hcv
            simp only [cResolveLVal, hclocNone, hcglbNone, hcv]
      · cases hres
  | .deref x, l, loc, hres, _, hrel => by
    simp only [Parse.resolveL] at hres; cases hres
    simp only [resolve] at hrel
    cases hx : σ.getLocal x with
    | none => rw [hx] at hrel; cases hrel
    | some v =>
      rw [hx] at hrel
      cases v <;> try cases hrel
      rename_i q
      simp only at hrel
      cases hrt : σ.rootVal q.root with
      | none => rw [hrt] at hrel; cases hrel
      | some rv =>
        rw [hrt] at hrel; cases hrel
        obtain ⟨cv, hcv, hrep⟩ := envRep_get?_some hr.loc hx
        cases cv <;> simp only [StoredRep] at hrep <;> try exact hrep.elim
        subst hrep
        obtain ⟨crv, hcrv, _⟩ := storeRep_rootVal_some hr hrt
        simp only [cResolveLVal, CStore.getLocal, hcv, hcrv]
  | .arrow x f, l, loc, hres, _, hrel => by
    simp only [Parse.resolveL] at hres; cases hres
    simp only [resolve, bind, Except.bind] at hrel
    cases hx : σ.getLocal x with
    | none => rw [hx] at hrel; cases hrel
    | some v =>
      rw [hx] at hrel
      cases v <;> try cases hrel
      rename_i q
      simp only at hrel
      cases hrt : σ.rootVal q.root with
      | none => rw [hrt] at hrel; cases hrel
      | some rv =>
        rw [hrt] at hrel; simp only at hrel
        cases hrp : σ.readPath ⟨q.root, q.steps ++ [.fld f]⟩ with
        | none => rw [hrp] at hrel; cases hrel
        | some fv =>
          rw [hrp] at hrel; cases hrel
          obtain ⟨cv, hcv, hrep⟩ := envRep_get?_some hr.loc hx
          cases cv <;> simp only [StoredRep] at hrep <;> try exact hrep.elim
          subst hrep
          obtain ⟨crv, hcrv, _⟩ := storeRep_rootVal_some hr hrt
          obtain ⟨cfv, hcfv, _⟩ := storeRep_readPath_some hr hrp
          simp only [cResolveLVal, CStore.getLocal, hcv, hcrv, hcfv]
  | .fld pl' f, l, loc, hres, hidx, hrel => by
    simp only [Parse.resolveL] at hres
    cases hpl : Parse.resolveL pc pl' with
    | none => simp [hpl] at hres
    | some l' =>
      simp only [hpl, Option.map_some, Option.some.injEq] at hres; subst hres
      simp only [lvalIdxOk] at hidx
      simp only [resolve, bind, Except.bind] at hrel
      cases hr0 : resolve σ l' with
      | error _ => rw [hr0] at hrel; cases hrel
      | ok loc₀ =>
        rw [hr0] at hrel
        cases loc₀ with
        | lcl _ => cases hrel
        | glb q =>
          simp only at hrel
          cases hrp : σ.readPath ⟨q.root, q.steps ++ [.fld f]⟩ with
          | none => rw [hrp] at hrel; cases hrel
          | some fv =>
            rw [hrp] at hrel; cases hrel
            have ih := cResolveLVal_refines hm hr hst hpl hidx hr0
            obtain ⟨cfv, hcfv, _⟩ := storeRep_readPath_some hr hrp
            simp only [cResolveLVal, bind, Option.bind, ih, hcfv]
  | .idx pl' i, l, loc, hres, hidx, hrel => by
    simp only [Parse.resolveL] at hres
    cases hpl : Parse.resolveL pc pl' with
    | none => simp [hpl] at hres
    | some l' =>
      simp only [hpl, Option.map_some, Option.some.injEq] at hres; subst hres
      simp only [resolve, bind, Except.bind] at hrel
      cases hi : evalIndex σ i with
      | error _ => rw [hi] at hrel; cases hrel
      | ok n =>
        rw [hi] at hrel
        cases hr0 : resolve σ l' with
        | error _ => rw [hr0] at hrel; cases hrel
        | ok loc₀ =>
          rw [hr0] at hrel
          cases loc₀ with
          | lcl _ => cases hrel
          | glb q =>
            simp only at hrel
            cases hrp : σ.readPath q with
            | none => rw [hrp] at hrel; cases hrel
            | some av =>
              rw [hrp] at hrel
              cases av <;> try cases hrel
              rename_i vs
              simp only at hrel
              split at hrel
              · rename_i hlt; cases hrel
                have ⟨hnlt, hidx'⟩ : n < 2 ^ 32 ∧ lvalIdxOk l' = true := by
                  cases i with
                  | lit k =>
                    simp only [evalIndex] at hi; cases hi
                    simp only [lvalIdxOk, Bool.and_eq_true, decide_eq_true_eq] at hidx
                    exact hidx
                  | var x =>
                    simp only [evalIndex] at hi
                    cases hx : σ.getLocal x with
                    | none => rw [hx] at hi; cases hi
                    | some w =>
                      rw [hx] at hi; cases w <;> try cases hi
                      exact ⟨UInt32.toNat_lt _, hidx⟩
                have hci := cEvalIndex_refines hr hnlt hi
                have ih := cResolveLVal_refines hm hr hst hpl hidx' hr0
                obtain ⟨cav, hcav, hrav⟩ := storeRep_readPath_some hr hrp
                cases cav <;> simp only [StoredRep] at hrav <;> try exact hrav.elim
                rename_i cvs
                have hlen := (storedListRep_iff.mp hrav).length_eq
                simp only [cResolveLVal, bind, Option.bind, hci, ih, hcav, hlen, if_pos hlt]
              · cases hrel

theorem cReadLoc_refines {cσ : CStore} {σ : Store} (hr : StoreRep cσ σ) {loc : Loc} {v : Value}
    (h : readLoc σ loc = .ok v) : ∃ cv, cReadLoc cσ loc = some cv ∧ StoredRep cv v := by
  cases loc with
  | lcl x =>
    simp only [readLoc] at h
    cases hx : σ.getLocal x with
    | none => rw [hx] at h; cases h
    | some w => rw [hx] at h; cases h; exact envRep_get?_some hr.loc hx
  | glb q =>
    simp only [readLoc] at h
    cases hq : σ.readPath q with
    | none => rw [hq] at h; cases h
    | some w => rw [hq] at h; cases h; exact storeRep_readPath_some hr hq

private theorem cIsTrue_of_bool {cv : CSem.Val} {b : Bool} (h : ValRep cv (.bool b)) :
    cIsTrue cv = some b := by
  cases cv <;> simp only [ValRep] at h <;> try exact h.elim
  rename_i c
  simp only [cIsTrue, h.2]
  cases b <;> rfl

private theorem cAsU32_of_rep {cv : CSem.Val} {u : UInt32} (h : ValRep cv (.u32 u)) :
    cAsU32 cv = some u := by
  cases cv <;> simp only [ValRep] at h <;> try exact h.elim
  rename_i c
  have hu := u.toNat_lt
  simp only [cAsU32, h.1, h.2]
  rw [if_pos ⟨trivial, by omega, by omega⟩]
  simp

/-- Helper for `binWith` inversion: splits the two operands cleanly. -/
private theorem binWith_inv {c : Parse.Ctx} {o : BinOp} {af bf : Bool}
    {ra rb : Option Ty → Option Expr} {exp : Option Ty} {e : Expr}
    (h : Parse.binWith c o af bf ra rb exp = some e) :
    ∃ a' b' ea eb, ra ea = some a' ∧ rb eb = some b' ∧ e = .bin o a' b' := by
  unfold Parse.binWith at h
  split at h
  · simp only [bind, Option.bind, Option.pure_def] at h
    cases ha : ra Parse.boolTy <;> simp [ha] at h
    cases hb : rb Parse.boolTy <;> simp [hb] at h
    cases h; exact ⟨_, _, _, _, ha, hb, rfl⟩
  · split at h
    · simp only [bind, Option.bind, Option.pure_def] at h
      cases ha : ra Parse.u64Ty <;> simp [ha] at h
      cases hb : rb Parse.u64Ty <;> simp [hb] at h
      cases h; exact ⟨_, _, _, _, ha, hb, rfl⟩
    · dsimp only at h
      split at h
      · simp only [bind, Option.bind, Option.pure_def] at h
        cases hb : rb (if Parse.isCmp o then none else exp) with
        | none => rw [hb] at h; cases h
        | some b' =>
          rw [hb] at h; dsimp only at h
          cases ha : ra (Parse.orElse (Parse.exTy c b') (if Parse.isCmp o then none else exp)) with
          | none => rw [ha] at h; cases h
          | some a' => rw [ha] at h; cases h; exact ⟨_, _, _, _, ha, hb, rfl⟩
      · simp only [bind, Option.bind, Option.pure_def] at h
        cases ha : ra (if Parse.isCmp o then none else exp) with
        | none => rw [ha] at h; cases h
        | some a' =>
          rw [ha] at h; dsimp only at h
          cases hb : rb (Parse.orElse (Parse.exTy c a') (if Parse.isCmp o then none else exp)) with
          | none => rw [hb] at h; cases h
          | some b' => rw [hb] at h; cases h; exact ⟨_, _, _, _, ha, hb, rfl⟩

private theorem valRep_of_intCRep {cr : IntC.CVal} {v : Value} (h : IntC.Rep cr v) :
    ValRep (.scalar cr) v := by
  cases v <;> simp only [IntC.Rep] at h <;> first | exact h | exact h.elim

private theorem valRep_scalar_of_evalUn {o : UnOp} {ve v : Value} {cve : CSem.Val}
    (he : evalUn o ve = .ok v) (hr : ValRep cve ve) :
    ∃ c, cve = .scalar c ∧ IntC.Rep c ve := by
  cases o <;> cases ve <;> simp only [evalUn, evalIsNeg, reduceCtorEq] at he
  all_goals (cases cve <;> simp only [ValRep] at hr <;> try exact hr.elim)
  all_goals exact ⟨_, rfl, hr⟩

private theorem valRep_scalar_of_evalCast {s : ScalarTy} {ve v : Value} {cve : CSem.Val}
    (he : evalCast s ve = .ok v) (hr : ValRep cve ve) :
    ∃ c, cve = .scalar c ∧ IntC.Rep c ve := by
  cases ve <;> simp only [evalCast, reduceCtorEq] at he
  all_goals (cases cve <;> simp only [ValRep] at hr <;> try exact hr.elim)
  all_goals exact ⟨_, rfl, hr⟩

private theorem cEvalBin_arith {o : BinOp} {va vb r : Value} {ca cb : CSem.Val}
    (hnoLand : o ≠ .land ∧ o ≠ .lor)
    (hc : ∀ sca scb, cEvalBinOp o (.scalar sca) (.scalar scb) = (IntC.cBin o sca scb).map .scalar)
    (he : evalBin o va vb = .ok r) (ha : ValRep ca va) (hb : ValRep cb vb)
    (hscalar : (∃ c, ca = .scalar c ∧ IntC.Rep c va) ∧ (∃ c, cb = .scalar c ∧ IntC.Rep c vb))
    (hparen : Print.isParenBin o = true) :
    (Print.arithOp o = true ∧ IntC.isU8 va = true →
      ∃ cr, (cEvalBinOp o ca cb).bind (fun v => match v with | .scalar c => (IntC.cCast .u8 c).map .scalar | _ => none) = some cr ∧
        ValRep cr r) ∧
    (¬(Print.arithOp o = true ∧ IntC.isU8 va = true) →
      ∃ cr, cEvalBinOp o ca cb = some cr ∧ ValRep cr r) := by
  obtain ⟨⟨sca, rfl, hsca⟩, ⟨scb, rfl, hscb⟩⟩ := hscalar
  obtain ⟨cr, hcr, hrep⟩ := IntC.bin_agrees o va vb r sca scb hparen hnoLand he hsca hscb
  have hvalRep : ValRep (.scalar cr) r := valRep_of_intCRep hrep
  constructor
  · intro ⟨har, hu8⟩
    simp only [IntC.printedBin, har, hu8, Bool.and_self, ↓reduceIte] at hcr
    cases hbin : IntC.cBin o sca scb with
    | none => rw [hbin] at hcr; cases hcr
    | some cm =>
      rw [hbin, Option.bind_some] at hcr
      exact ⟨.scalar cr, by simp [hc, hbin, hcr], hvalRep⟩
  · intro hnot
    have hf : (Print.arithOp o && IntC.isU8 va) = false := by
      cases h1 : Print.arithOp o <;> cases h2 : IntC.isU8 va <;> simp_all
    simp only [IntC.printedBin, hf, Bool.false_eq_true, ↓reduceIte] at hcr
    exact ⟨.scalar cr, by simp [hc, hcr], hvalRep⟩

private theorem valHasTy_u8_inv {p : Program} {ht : HeapTypes} {a : UInt8} {t : Ty}
    (h : ValHasTy p ht (.u8 a) t) : t = .scalar .u8 := by
  cases t with
  | scalar s => cases s <;> first | rfl | exact False.elim h
  | _ => exact False.elim h

private theorem valHasTy_inv_u8 {p : Program} {ht : HeapTypes} {v : Value}
    (h : ValHasTy p ht v (.scalar .u8)) : ∃ a, v = .u8 a := by
  cases v with
  | u8 a => exact ⟨a, rfl⟩
  | _ => exact False.elim h

/-- Core binary-operator agreement: connects `CSubset.evalBin` with `CSem.cEvalBinOp`
(and optional `(uint8_t)` wrap) across all scalar, pointer, and `cs_*` operators. -/
private theorem cEvalBin_core {o : BinOp} {va vb r : Value} {ca cb : CSem.Val}
    (hnoLand : o ≠ .land ∧ o ≠ .lor)
    (he : evalBin o va vb = .ok r) (ha : ValRep ca va) (hb : ValRep cb vb) :
    (Print.arithOp o = true ∧ IntC.isU8 va = true →
      ∃ cr, (cEvalBinOp o ca cb).bind (fun v => match v with | .scalar c => (IntC.cCast .u8 c).map .scalar | _ => none) = some cr ∧
        ValRep cr r) ∧
    (¬(Print.arithOp o = true ∧ IntC.isU8 va = true) →
      ∃ cr, cEvalBinOp o ca cb = some cr ∧ ValRep cr r) := by
  cases o with
  | land => exact absurd rfl hnoLand.1
  | lor  => exact absurd rfl hnoLand.2
  | slt =>
    refine ⟨fun h => by simp [Print.arithOp] at h, fun _ => ?_⟩
    cases va <;> cases vb <;> simp only [evalBin, evalSignedBin, reduceCtorEq] at he
    cases ca <;> simp only [ValRep] at ha <;> try exact ha.elim
    cases cb <;> simp only [ValRep] at hb <;> try exact hb.elim
    cases he
    obtain ⟨cr, hcr, hrep⟩ := cEvalCsSlt_agrees ha hb
    exact ⟨.scalar cr, by simp [cEvalBinOp, hcr], hrep⟩
  | sle =>
    refine ⟨fun h => by simp [Print.arithOp] at h, fun _ => ?_⟩
    cases va <;> cases vb <;> simp only [evalBin, evalSignedBin, reduceCtorEq] at he
    cases ca <;> simp only [ValRep] at ha <;> try exact ha.elim
    cases cb <;> simp only [ValRep] at hb <;> try exact hb.elim
    cases he
    obtain ⟨cr, hcr, hrep⟩ := cEvalCsSle_agrees ha hb
    exact ⟨.scalar cr, by simp [cEvalBinOp, hcr], hrep⟩
  | addOvf =>
    refine ⟨fun h => by simp [Print.arithOp] at h, fun _ => ?_⟩
    cases va <;> cases vb <;> simp only [evalBin, evalSignedBin, reduceCtorEq] at he
    cases ca <;> simp only [ValRep] at ha <;> try exact ha.elim
    cases cb <;> simp only [ValRep] at hb <;> try exact hb.elim
    cases he
    obtain ⟨cr, hcr, hrep⟩ := cEvalCsAddOvf_agrees ha hb
    exact ⟨.scalar cr, by simp [cEvalBinOp, hcr], hrep⟩
  | subOvf =>
    refine ⟨fun h => by simp [Print.arithOp] at h, fun _ => ?_⟩
    cases va <;> cases vb <;> simp only [evalBin, evalSignedBin, reduceCtorEq] at he
    cases ca <;> simp only [ValRep] at ha <;> try exact ha.elim
    cases cb <;> simp only [ValRep] at hb <;> try exact hb.elim
    cases he
    obtain ⟨cr, hcr, hrep⟩ := cEvalCsSubOvf_agrees ha hb
    exact ⟨.scalar cr, by simp [cEvalBinOp, hcr], hrep⟩
  | mulOvf =>
    refine ⟨fun h => by simp [Print.arithOp] at h, fun _ => ?_⟩
    cases va <;> cases vb <;> simp only [evalBin, evalSignedBin, reduceCtorEq] at he
    cases ca <;> simp only [ValRep] at ha <;> try exact ha.elim
    cases cb <;> simp only [ValRep] at hb <;> try exact hb.elim
    cases he
    obtain ⟨cr, hcr, hrep⟩ := cEvalCsMulOvf_agrees ha hb
    exact ⟨.scalar cr, by simp [cEvalBinOp, hcr], hrep⟩
  | eq =>
    refine ⟨fun h => by simp [Print.arithOp] at h, fun _ => ?_⟩
    cases va <;> cases vb <;> simp only [evalBin, evalSignedBin, reduceCtorEq] at he
    · cases ca <;> simp only [ValRep] at ha <;> try exact ha.elim
      cases cb <;> simp only [ValRep] at hb <;> try exact hb.elim
      cases he
      obtain ⟨cr, hcr, hrep⟩ := IntC.bin_agrees .eq _ _ _ _ _ rfl hnoLand rfl ha hb
      simp only [IntC.printedBin, Print.arithOp, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hcr
      exact ⟨.scalar cr, by simp [cEvalBinOp, hcr], valRep_of_intCRep hrep⟩
    · cases ca <;> simp only [ValRep] at ha <;> try exact ha.elim
      cases cb <;> simp only [ValRep] at hb <;> try exact hb.elim
      cases he
      obtain ⟨cr, hcr, hrep⟩ := IntC.bin_agrees .eq _ _ _ _ _ rfl hnoLand rfl ha hb
      simp only [IntC.printedBin, Print.arithOp, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hcr
      exact ⟨.scalar cr, by simp [cEvalBinOp, hcr], valRep_of_intCRep hrep⟩
    · cases ca <;> simp only [ValRep] at ha <;> try exact ha.elim
      cases cb <;> simp only [ValRep] at hb <;> try exact hb.elim
      cases he
      obtain ⟨cr, hcr, hrep⟩ := IntC.bin_agrees .eq _ _ _ _ _ rfl hnoLand rfl ha hb
      simp only [IntC.printedBin, Print.arithOp, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hcr
      exact ⟨.scalar cr, by simp [cEvalBinOp, hcr], valRep_of_intCRep hrep⟩
    · cases ca <;> simp only [ValRep] at ha <;> try exact ha.elim
      cases cb <;> simp only [ValRep] at hb <;> try exact hb.elim
      cases he
      obtain ⟨cr, hcr, hrep⟩ := IntC.bin_agrees .eq _ _ _ _ _ rfl hnoLand rfl ha hb
      simp only [IntC.printedBin, Print.arithOp, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hcr
      exact ⟨.scalar cr, by simp [cEvalBinOp, hcr], valRep_of_intCRep hrep⟩
    · cases ca <;> simp only [ValRep] at ha <;> try exact ha.elim
      cases cb <;> simp only [ValRep] at hb <;> try exact hb.elim
      cases he; exact ⟨.scalar (IntC.cmp true), rfl, IntC.rep_cmp true⟩
    · cases ca <;> simp only [ValRep] at ha <;> try exact ha.elim
      cases cb <;> simp only [ValRep] at hb <;> try exact hb.elim
      cases he; exact ⟨.scalar (IntC.cmp false), rfl, IntC.rep_cmp false⟩
    · cases ca <;> simp only [ValRep] at ha <;> try exact ha.elim
      cases cb <;> simp only [ValRep] at hb <;> try exact hb.elim
      cases he; exact ⟨.scalar (IntC.cmp false), rfl, IntC.rep_cmp false⟩
    · cases ca <;> simp only [ValRep] at ha <;> try exact ha.elim
      cases cb <;> simp only [ValRep] at hb <;> try exact hb.elim
      subst ha; subst hb; cases he; exact ⟨.scalar (IntC.cmp _), rfl, IntC.rep_cmp _⟩
  | ne =>
    refine ⟨fun h => by simp [Print.arithOp] at h, fun _ => ?_⟩
    cases va <;> cases vb <;> simp only [evalBin, evalSignedBin, reduceCtorEq] at he
    · cases ca <;> simp only [ValRep] at ha <;> try exact ha.elim
      cases cb <;> simp only [ValRep] at hb <;> try exact hb.elim
      cases he
      obtain ⟨cr, hcr, hrep⟩ := IntC.bin_agrees .ne _ _ _ _ _ rfl hnoLand rfl ha hb
      simp only [IntC.printedBin, Print.arithOp, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hcr
      exact ⟨.scalar cr, by simp [cEvalBinOp, hcr], valRep_of_intCRep hrep⟩
    · cases ca <;> simp only [ValRep] at ha <;> try exact ha.elim
      cases cb <;> simp only [ValRep] at hb <;> try exact hb.elim
      cases he
      obtain ⟨cr, hcr, hrep⟩ := IntC.bin_agrees .ne _ _ _ _ _ rfl hnoLand rfl ha hb
      simp only [IntC.printedBin, Print.arithOp, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hcr
      exact ⟨.scalar cr, by simp [cEvalBinOp, hcr], valRep_of_intCRep hrep⟩
    · cases ca <;> simp only [ValRep] at ha <;> try exact ha.elim
      cases cb <;> simp only [ValRep] at hb <;> try exact hb.elim
      cases he
      obtain ⟨cr, hcr, hrep⟩ := IntC.bin_agrees .ne _ _ _ _ _ rfl hnoLand rfl ha hb
      simp only [IntC.printedBin, Print.arithOp, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hcr
      exact ⟨.scalar cr, by simp [cEvalBinOp, hcr], valRep_of_intCRep hrep⟩
    · cases ca <;> simp only [ValRep] at ha <;> try exact ha.elim
      cases cb <;> simp only [ValRep] at hb <;> try exact hb.elim
      cases he
      obtain ⟨cr, hcr, hrep⟩ := IntC.bin_agrees .ne _ _ _ _ _ rfl hnoLand rfl ha hb
      simp only [IntC.printedBin, Print.arithOp, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hcr
      exact ⟨.scalar cr, by simp [cEvalBinOp, hcr], valRep_of_intCRep hrep⟩
    · cases ca <;> simp only [ValRep] at ha <;> try exact ha.elim
      cases cb <;> simp only [ValRep] at hb <;> try exact hb.elim
      cases he; exact ⟨.scalar (IntC.cmp false), rfl, IntC.rep_cmp false⟩
    · cases ca <;> simp only [ValRep] at ha <;> try exact ha.elim
      cases cb <;> simp only [ValRep] at hb <;> try exact hb.elim
      cases he; exact ⟨.scalar (IntC.cmp true), rfl, IntC.rep_cmp true⟩
    · cases ca <;> simp only [ValRep] at ha <;> try exact ha.elim
      cases cb <;> simp only [ValRep] at hb <;> try exact hb.elim
      cases he; exact ⟨.scalar (IntC.cmp true), rfl, IntC.rep_cmp true⟩
    · cases ca <;> simp only [ValRep] at ha <;> try exact ha.elim
      cases cb <;> simp only [ValRep] at hb <;> try exact hb.elim
      subst ha; subst hb; cases he; exact ⟨.scalar (IntC.cmp _), rfl, IntC.rep_cmp _⟩
  | add | sub | mul | band | bor | bxor | div | mod | shr | shl | lt | le =>
    refine cEvalBin_arith hnoLand (fun _ _ => rfl) he ha hb ?_ rfl
    cases va <;> cases vb <;>
      simp only [evalBin, evalDivMod, evalShr, evalShl, evalSignedBin, reduceCtorEq] at he
    all_goals (
      cases ca <;> simp only [ValRep] at ha <;> try exact ha.elim
      cases cb <;> simp only [ValRep] at hb <;> try exact hb.elim)
    all_goals exact ⟨⟨_, rfl, ha⟩, ⟨_, rfl, hb⟩⟩

/-- **Expression refinement (`CSubset.evalExpr` → ISO C17 `CSem.cEvalExpr`)**:
for any raw parsed C17 expression `pe` resolved by `Parse.resolveE pc pe exp = some e`
where `e` is well-typed (`Wf.inferExpr wc e = some t`) and evaluates in `CSubset`
to `v`, ISO C17 evaluation `cEvalExpr cσ pe` is defined (zero C17 UB!) and produces
a C17 value `cv` representing `v`. -/
theorem cEvalExpr_refines {p : Program} {pc : Parse.Ctx} {wc : Wf.Ctx} {ht : HeapTypes}
    {cσ : CStore} {σ : Store} (hp : CtxOfProg p wc) (hm : CtxMatch pc wc)
    (hr : StoreRep cσ σ) (hst : StoreTyped p ht wc.locals σ) :
    ∀ {pe : PExpr} {exp : Option Ty} {e : Expr} {t : Ty} {v : Value},
      Parse.resolveE pc pe exp = some e →
      Wf.inferExpr wc e = some t →
      exprIdxOk e = true →
      evalExpr σ e = .ok v →
      ∃ cv, cEvalExpr cσ pe = some cv ∧ ValRep cv v
  | .null, exp, e, t, v, hres, _, _, he => by
    cases exp with
    | none => cases hres
    | some pt =>
      cases pt <;> cases hres
      simp only [evalExpr] at he; cases he
      exact ⟨.null, rfl, trivial⟩
  | .numU k, exp, e, t, v, hres, _, _, he => by
    simp only [Parse.resolveE] at hres
    split at hres
    · rename_i h8; cases hres; simp only [evalExpr] at he; cases he
      have hk8 : k < 2 ^ 8 := of_decide_eq_true (Bool.and_eq_true_iff.mp h8).2
      have hk : k < 2 ^ 32 := by omega
      refine ⟨.scalar ⟨.uint, k⟩, by simp [cEvalExpr, hk], .inr (.inr rfl), ?_⟩
      simp [UInt8.toNat_ofNat_of_lt' hk8]
    · split at hres
      · rename_i h32; cases hres; simp only [evalExpr] at he; cases he
        refine ⟨.scalar ⟨.uint, k⟩, by simp [cEvalExpr, h32], rfl, ?_⟩
        simp [UInt32.toNat_ofNat_of_lt' h32]
      · cases hres
  | .numULL k, exp, e, t, v, hres, _, _, he => by
    simp only [Parse.resolveE] at hres
    split at hres
    · rename_i h64; cases hres; simp only [evalExpr] at he; cases he
      refine ⟨.scalar ⟨.ull, k⟩, by simp [cEvalExpr, h64], rfl, ?_⟩
      simp [UInt64.toNat_ofNat_of_lt' h64]
    · cases hres
  | .bool b, _, e, _, v, hres, _, _, he => by
    cases hres; simp only [evalExpr] at he; cases he
    exact ⟨.scalar ⟨.int, if b then 1 else 0⟩, rfl, .inr rfl, rfl⟩
  | .rd pl, _, e, _, v, hres, _, hidx, he => by
    simp only [Parse.resolveE] at hres
    cases hl : Parse.resolveL pc pl with
    | none => simp [hl] at hres
    | some l =>
      simp only [hl, Option.map_some, Option.some.injEq] at hres; subst hres
      simp only [evalExpr, bind, Except.bind] at he
      cases hrl : resolve σ l with
      | error _ => rw [hrl] at he; cases he
      | ok loc =>
        rw [hrl] at he
        have hcrl := cResolveLVal_refines hm hr hst hl hidx hrl
        obtain ⟨cv, hcr, hsr⟩ := cReadLoc_refines hr he
        exact ⟨cv, by simp [cEvalExpr, hcrl, hcr], storedRep_valRep hsr⟩
  | .addr pl, _, e, _, v, hres, _, hidx, he => by
    simp only [Parse.resolveE] at hres
    cases hl : Parse.resolveL pc pl with
    | none => simp [hl] at hres
    | some l =>
      simp only [hl, Option.map_some, Option.some.injEq] at hres; subst hres
      simp only [evalExpr, bind, Except.bind] at he
      cases hrl : resolve σ l with
      | error _ => rw [hrl] at he; cases he
      | ok loc =>
        rw [hrl] at he
        cases loc with
        | lcl _ => cases he
        | glb q =>
          cases he
          have hcrl := cResolveLVal_refines hm hr hst hl hidx hrl
          exact ⟨.ptr q, by simp [cEvalExpr, hcrl], rfl⟩
  | .un .lnot pe', _, e, t, v, hres, hwf, hidx, he => by
    simp only [Parse.resolveE] at hres
    cases hr' : Parse.resolveE pc pe' Parse.boolTy with
    | none => simp [hr'] at hres
    | some e' =>
      simp only [hr', Option.map_some, Option.some.injEq] at hres; subst hres
      simp only [Wf.inferExpr, bind, Option.bind] at hwf
      cases hte : Wf.inferExpr wc e' <;> simp [hte] at hwf
      simp only [evalExpr, bind, Except.bind] at he
      cases hve : evalExpr σ e' with
      | error _ => rw [hve] at he; cases he
      | ok ve =>
        rw [hve] at he
        obtain ⟨cve, hcve, hrve⟩ := cEvalExpr_refines hp hm hr hst hr' hte hidx hve
        obtain ⟨sc, rfl, hsc⟩ := valRep_scalar_of_evalUn he hrve
        obtain ⟨cr, hcr, hrep⟩ := IntC.un_agrees .lnot ve v sc (by decide) he hsc
        simp only [IntC.printedUn, show (UnOp.lnot == UnOp.bnot) = false from rfl,
          Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hcr
        exact ⟨.scalar cr, by simp [cEvalExpr, hcve, hcr], valRep_of_intCRep hrep⟩
  | .un .isNeg pe', _, e, t, v, hres, hwf, hidx, he => by
    simp only [Parse.resolveE] at hres
    cases hr' : Parse.resolveE pc pe' Parse.u64Ty with
    | none => simp [hr'] at hres
    | some e' =>
      simp only [hr', Option.map_some, Option.some.injEq] at hres; subst hres
      simp only [Wf.inferExpr, bind, Option.bind] at hwf
      cases hte : Wf.inferExpr wc e' <;> simp [hte] at hwf
      simp only [evalExpr, bind, Except.bind] at he
      cases hve : evalExpr σ e' with
      | error _ => rw [hve] at he; cases he
      | ok ve =>
        rw [hve] at he
        obtain ⟨cve, hcve, hrve⟩ := cEvalExpr_refines hp hm hr hst hr' hte hidx hve
        cases ve <;> simp only [evalUn, evalIsNeg, reduceCtorEq] at he
        cases cve <;> simp only [ValRep] at hrve <;> try exact hrve.elim
        cases he
        obtain ⟨cr, hcr, hrep⟩ := cEvalCsIsNeg_agrees hrve
        exact ⟨.scalar cr, by simp [cEvalExpr, hcve, hcr], hrep⟩
  | .un .bnot pe', exp, e, t, v, hres, hwf, hidx, he => by
    simp only [Parse.resolveE, bind, Option.bind, Option.pure_def] at hres
    cases hr' : Parse.resolveE pc pe' exp with
    | none => simp [hr'] at hres
    | some e' =>
      simp only [hr', Option.map_some] at hres
      split at hres
      · cases hres
      · rename_i hnotU8; cases hres
        simp only [Wf.inferExpr, bind, Option.bind] at hwf
        cases hte : Wf.inferExpr wc e' with
        | none => simp [hte] at hwf
        | some te =>
          simp only [hte] at hwf
          have hnotU8' : te ≠ .scalar .u8 := by
            intro h; subst h
            exact hnotU8 (by simp [Parse.exTy, exTy_eq_inferExpr hm hte, Parse.u8Ty])
          simp only [evalExpr, bind, Except.bind] at he
          cases hve : evalExpr σ e' with
          | error _ => rw [hve] at he; cases he
          | ok ve =>
            rw [hve] at he
            have htyVe := (evalExpr_hasTy hp hst hte hve).1
            have hnotVeU8 : IntC.isU8 ve = false := by
              cases ve with
              | u8 a => exact absurd (valHasTy_u8_inv htyVe) hnotU8'
              | _ => rfl
            obtain ⟨cve, hcve, hrve⟩ := cEvalExpr_refines hp hm hr hst hr' hte hidx hve
            obtain ⟨sc, rfl, hsc⟩ := valRep_scalar_of_evalUn he hrve
            obtain ⟨cr, hcr, hrep⟩ := IntC.un_agrees .bnot ve v sc (by decide) he hsc
            simp only [IntC.printedUn, hnotVeU8, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hcr
            exact ⟨.scalar cr, by simp [cEvalExpr, hcve, hcr], valRep_of_intCRep hrep⟩
  | .cast s pe', exp, e, t, v, hres, hwf, hidx, he => by
    have handleRealCast : (Parse.resolveE pc pe' none).map (.cast s) = some e →
        ∃ cv, cEvalExpr cσ (.cast s pe') = some cv ∧ ValRep cv v := by
      intro hcast
      cases hrb : Parse.resolveE pc pe' none with
      | none => simp [hrb] at hcast
      | some eb =>
        simp only [hrb, Option.map_some, Option.some.injEq] at hcast; subst hcast
        simp only [Wf.inferExpr, bind, Option.bind] at hwf
        cases hteb : Wf.inferExpr wc eb <;> simp [hteb] at hwf
        simp only [evalExpr, bind, Except.bind] at he
        cases hveb : evalExpr σ eb with
        | error _ => rw [hveb] at he; cases he
        | ok veb =>
          rw [hveb] at he
          obtain ⟨cveb, hcveb, hrveb⟩ := cEvalExpr_refines hp hm hr hst hrb hteb hidx hveb
          obtain ⟨sc, rfl, hsc⟩ := valRep_scalar_of_evalCast he hrveb
          obtain ⟨cr, hcr, hrep⟩ := IntC.cast_agrees s veb v sc he hsc
          exact ⟨.scalar cr, by simp [cEvalExpr, hcveb, hcr], valRep_of_intCRep hrep⟩
    cases s with
    | u32 | u64 | bool =>
      conv at hres => lhs; unfold Parse.resolveE
      exact handleRealCast hres
    | u8 =>
      cases pe' with
      | bin o pa pb =>
        conv at hres => lhs; unfold Parse.resolveE
        split at hres
        · rename_i har
          cases hbw : Parse.binWith pc o pa.flex pb.flex (Parse.resolveE pc pa) (Parse.resolveE pc pb) Parse.u8Ty with
          | none => rw [hbw] at hres; exact handleRealCast hres
          | some r =>
            rw [hbw] at hres; dsimp only at hres
            split at hres
            · rename_i hexU8; cases hres
              obtain ⟨a', b', ea, eb, hra, hrb, rfl⟩ := binWith_inv hbw
              have hnoLand : o ≠ .land ∧ o ≠ .lor := by cases o <;> simp [Print.arithOp] at har ⊢
              simp only [Wf.inferExpr, bind, Option.bind] at hwf
              cases hta : Wf.inferExpr wc a' with
              | none => simp [hta] at hwf
              | some ta =>
                simp only [hta] at hwf
                cases htb : Wf.inferExpr wc b' with
                | none => simp [htb] at hwf
                | some tb =>
                  simp only [htb] at hwf
                  simp only [exprIdxOk, Bool.and_eq_true] at hidx
                  have he' : evalExpr σ (.bin o a' b') =
                      (do evalBin o (← evalExpr σ a') (← evalExpr σ b')) := by
                    cases o <;> simp [Print.arithOp] at har <;> rfl
                  rw [he'] at he
                  simp only [bind, Except.bind] at he
                  cases hva : evalExpr σ a' with
                  | error _ => rw [hva] at he; cases he
                  | ok va =>
                    rw [hva] at he
                    cases hvb : evalExpr σ b' with
                    | error _ => rw [hvb] at he; cases he
                    | ok vb =>
                      rw [hvb] at he
                      obtain ⟨ca, hca, hrca⟩ := cEvalExpr_refines hp hm hr hst hra hta hidx.1 hva
                      obtain ⟨cb, hcb, hrcb⟩ := cEvalExpr_refines hp hm hr hst hrb htb hidx.2 hvb
                      have htaU8 : ta = Ty.scalar .u8 := by
                        have h1 := exTy_eq_inferExpr hm hta
                        simp only [Parse.exTy, Parse.u8Ty] at hexU8
                        have hnc : Parse.isCmp o = false := by cases o <;> simp [Print.arithOp] at har <;> rfl
                        simp only [hnc, Bool.false_eq_true, ↓reduceIte, h1, Option.some.injEq] at hexU8
                        exact hexU8
                      have htyVa := (evalExpr_hasTy hp hst (htaU8 ▸ hta) hva).1
                      have hu8 : IntC.isU8 va = true := by
                        obtain ⟨a, rfl⟩ := valHasTy_inv_u8 htyVa; rfl
                      obtain ⟨cr, hcr, hrep⟩ := (cEvalBin_core hnoLand he hrca hrcb).1 ⟨har, hu8⟩
                      have hcbin : cEvalExpr cσ (.bin o pa pb) = cEvalBinOp o ca cb := by
                        cases o <;> simp [Print.arithOp] at har <;> simp [cEvalExpr, hca, hcb]
                      simp only [cEvalExpr, hcbin]
                      cases hbo : cEvalBinOp o ca cb with
                      | none => rw [hbo] at hcr; cases hcr
                      | some vm =>
                        rw [hbo, Option.bind_some] at hcr
                        exact ⟨cr, hcr, hrep⟩
            · exact handleRealCast hres
        · exact handleRealCast hres
      | un u pe'' =>
        cases u with
        | lnot | isNeg =>
          conv at hres => lhs; unfold Parse.resolveE
          exact handleRealCast hres
        | bnot =>
          conv at hres => lhs; unfold Parse.resolveE
          cases hr' : Parse.resolveE pc pe'' Parse.u8Ty with
          | none => rw [hr'] at hres; exact handleRealCast hres
          | some e' =>
            rw [hr'] at hres; dsimp only at hres
            split at hres
            · rename_i hexU8; cases hres
              simp only [Wf.inferExpr, bind, Option.bind] at hwf
              cases hte : Wf.inferExpr wc e' with
              | none => simp [hte] at hwf
              | some te =>
                simp only [hte] at hwf
                simp only [evalExpr, bind, Except.bind] at he
                cases hve : evalExpr σ e' with
                | error _ => rw [hve] at he; cases he
                | ok ve =>
                  rw [hve] at he
                  obtain ⟨cve, hcve, hrve⟩ := cEvalExpr_refines hp hm hr hst hr' hte hidx hve
                  have hteU8 : te = Ty.scalar .u8 := by
                    have h1 := exTy_eq_inferExpr hm hte
                    rw [h1] at hexU8; cases hexU8; rfl
                  have htyVe := (evalExpr_hasTy hp hst (hteU8 ▸ hte) hve).1
                  obtain ⟨a, rfl⟩ := valHasTy_inv_u8 htyVe
                  cases cve <;> simp only [ValRep] at hrve <;> try exact hrve.elim
                  obtain ⟨cr, hcr, hrep⟩ := IntC.un_agrees .bnot _ v _ (by decide) he hrve
                  simp only [IntC.printedUn, IntC.isU8, show (UnOp.bnot == UnOp.bnot && true) = true from rfl,
                    ↓reduceIte] at hcr
                  cases hun : IntC.cUn .bnot _ with
                  | none => rw [hun] at hcr; cases hcr
                  | some cm =>
                    rw [hun, Option.bind_some] at hcr
                    exact ⟨.scalar cr, by simp [cEvalExpr, hcve, hun, hcr], valRep_of_intCRep hrep⟩
            · exact handleRealCast hres
      | _ =>
        conv at hres => lhs; unfold Parse.resolveE
        exact handleRealCast hres
  | .bin o pa pb, exp, e, t, v, hres, hwf, hidx, he => by
    simp only [Parse.resolveE, bind, Option.bind, Option.pure_def] at hres
    cases hbw : Parse.binWith pc o pa.flex pb.flex (Parse.resolveE pc pa) (Parse.resolveE pc pb) exp with
    | none => simp [hbw] at hres
    | some r =>
      simp only [hbw] at hres
      split at hres
      · cases hres
      · rename_i hnotWrap; cases hres
        obtain ⟨a', b', ea, eb, hra, hrb, rfl⟩ := binWith_inv hbw
        simp only [Wf.inferExpr, bind, Option.bind] at hwf
        cases hta : Wf.inferExpr wc a' with
        | none => simp [hta] at hwf
        | some ta =>
          simp only [hta] at hwf
          cases htb : Wf.inferExpr wc b' with
          | none => simp [htb] at hwf
          | some tb =>
            simp only [htb] at hwf
            simp only [exprIdxOk, Bool.and_eq_true] at hidx
            by_cases hll : o = .land ∨ o = .lor
            · rcases hll with rfl | rfl
              · simp only [evalExpr, bind, Except.bind] at he
                cases hva : evalExpr σ a' with
                | error _ => rw [hva] at he; cases he
                | ok va =>
                  rw [hva] at he
                  cases va <;> try cases he
                  rename_i ba
                  obtain ⟨ca, hca, hrca⟩ := cEvalExpr_refines hp hm hr hst hra hta hidx.1 hva
                  have hta' := cIsTrue_of_bool hrca
                  cases ba
                  · cases he
                    exact ⟨.scalar (IntC.cmp false), by simp [cEvalExpr, hca, hta'], IntC.rep_cmp false⟩
                  · cases hvb : evalExpr σ b' with
                    | error _ => rw [hvb] at he; cases he
                    | ok vb =>
                      rw [hvb] at he; cases vb <;> try cases he
                      rename_i bb
                      obtain ⟨cb, hcb, hrcb⟩ := cEvalExpr_refines hp hm hr hst hrb htb hidx.2 hvb
                      have htb' := cIsTrue_of_bool hrcb
                      exact ⟨.scalar (IntC.cmp bb), by simp [cEvalExpr, hca, hta', hcb, htb'], IntC.rep_cmp bb⟩
              · simp only [evalExpr, bind, Except.bind] at he
                cases hva : evalExpr σ a' with
                | error _ => rw [hva] at he; cases he
                | ok va =>
                  rw [hva] at he
                  cases va <;> try cases he
                  rename_i ba
                  obtain ⟨ca, hca, hrca⟩ := cEvalExpr_refines hp hm hr hst hra hta hidx.1 hva
                  have hta' := cIsTrue_of_bool hrca
                  cases ba
                  · cases hvb : evalExpr σ b' with
                    | error _ => rw [hvb] at he; cases he
                    | ok vb =>
                      rw [hvb] at he; cases vb <;> try cases he
                      rename_i bb
                      obtain ⟨cb, hcb, hrcb⟩ := cEvalExpr_refines hp hm hr hst hrb htb hidx.2 hvb
                      have htb' := cIsTrue_of_bool hrcb
                      exact ⟨.scalar (IntC.cmp bb), by simp [cEvalExpr, hca, hta', hcb, htb'], IntC.rep_cmp bb⟩
                  · cases he
                    exact ⟨.scalar (IntC.cmp true), by simp [cEvalExpr, hca, hta'], IntC.rep_cmp true⟩
            · have hnoLand : o ≠ .land ∧ o ≠ .lor := ⟨fun h => hll (.inl h), fun h => hll (.inr h)⟩
              have he' : evalExpr σ (.bin o a' b') = (do evalBin o (← evalExpr σ a') (← evalExpr σ b')) := by
                cases o <;> first | exact absurd rfl hnoLand.1 | exact absurd rfl hnoLand.2 | rfl
              rw [he'] at he
              simp only [bind, Except.bind] at he
              cases hva : evalExpr σ a' with
              | error _ => rw [hva] at he; cases he
              | ok va =>
                rw [hva] at he
                cases hvb : evalExpr σ b' with
                | error _ => rw [hvb] at he; cases he
                | ok vb =>
                  rw [hvb] at he
                  obtain ⟨ca, hca, hrca⟩ := cEvalExpr_refines hp hm hr hst hra hta hidx.1 hva
                  obtain ⟨cb, hcb, hrcb⟩ := cEvalExpr_refines hp hm hr hst hrb htb hidx.2 hvb
                  have hnotU8 : ¬(Print.arithOp o = true ∧ IntC.isU8 va = true) := by
                    intro ⟨har, hu8⟩
                    apply hnotWrap
                    have htyVa := (evalExpr_hasTy hp hst hta hva).1
                    have htaU8 : ta = Ty.scalar .u8 := by
                      cases va with
                      | u8 a => exact valHasTy_u8_inv htyVa
                      | _ => simp [IntC.isU8] at hu8
                    have hnc : Parse.isCmp o = false := by cases o <;> simp [Print.arithOp] at har <;> rfl
                    have hex := exTy_eq_inferExpr hm (htaU8 ▸ hta)
                    simp [har, Parse.exTy, hnc, hex, Parse.u8Ty]
                  obtain ⟨cr, hcr, hrep⟩ := (cEvalBin_core hnoLand he hrca hrcb).2 hnotU8
                  have hce : cEvalExpr cσ (.bin o pa pb) = cEvalBinOp o ca cb := by
                    cases o <;> first | exact absurd rfl hnoLand.1 | exact absurd rfl hnoLand.2 | simp [cEvalExpr, hca, hcb]
                  exact ⟨cr, by rw [hce, hcr], hrep⟩
  | .cond pc' pa pb, exp, e, t, v, hres, hwf, hidx, he => by
    simp only [Parse.resolveE, bind, Option.bind, Option.pure_def] at hres
    cases hrc : Parse.resolveE pc pc' Parse.boolTy with
    | none => simp [hrc] at hres
    | some c' =>
      rw [hrc] at hres; dsimp only at hres
      have hsplit : ∃ a' b' ea eb,
          Parse.resolveE pc pa ea = some a' ∧ Parse.resolveE pc pb eb = some b' ∧ e = .cond c' a' b' := by
        split at hres
        · cases hrb : Parse.resolveE pc pb exp with
          | none => rw [hrb] at hres; cases hres
          | some b' =>
            rw [hrb] at hres; dsimp only at hres
            cases hra : Parse.resolveE pc pa (Parse.orElse (Parse.exTy pc b') exp) with
            | none => rw [hra] at hres; cases hres
            | some a' => rw [hra] at hres; cases hres; exact ⟨_, _, _, _, hra, hrb, rfl⟩
        · cases hra : Parse.resolveE pc pa exp with
          | none => rw [hra] at hres; cases hres
          | some a' =>
            rw [hra] at hres; dsimp only at hres
            cases hrb : Parse.resolveE pc pb (Parse.orElse (Parse.exTy pc a') exp) with
            | none => rw [hrb] at hres; cases hres
            | some b' => rw [hrb] at hres; cases hres; exact ⟨_, _, _, _, hra, hrb, rfl⟩
      obtain ⟨a', b', ea, eb, hra, hrb, rfl⟩ := hsplit
      simp only [Wf.inferExpr, bind, Option.bind] at hwf
      cases htc : Wf.inferExpr wc c' <;> simp [htc] at hwf
      cases hta : Wf.inferExpr wc a' <;> simp [hta] at hwf
      cases htb : Wf.inferExpr wc b' <;> simp [htb] at hwf
      simp only [exprIdxOk, Bool.and_eq_true] at hidx
      simp only [evalExpr, bind, Except.bind] at he
      cases hvc : evalExpr σ c' with
      | error _ => rw [hvc] at he; cases he
      | ok vc =>
        rw [hvc] at he
        cases vc <;> try cases he
        rename_i bc
        obtain ⟨cc, hcc, hrcc⟩ := cEvalExpr_refines hp hm hr hst hrc htc hidx.1.1 hvc
        have hct := cIsTrue_of_bool hrcc
        cases bc
        · obtain ⟨cb, hcb, hrcb⟩ := cEvalExpr_refines hp hm hr hst hrb htb hidx.2 he
          exact ⟨cb, by simp [cEvalExpr, hcc, hct, hcb], hrcb⟩
        · obtain ⟨ca, hca, hrca⟩ := cEvalExpr_refines hp hm hr hst hra hta hidx.1.2 he
          exact ⟨ca, by simp [cEvalExpr, hcc, hct, hca], hrca⟩
  | .spanOf pl po pn, _, e, t, v, hres, hwf, hidx, he => by
    simp only [Parse.resolveE, bind, Option.bind, Option.pure_def] at hres
    cases hrl : Parse.resolveL pc pl with
    | none => rw [hrl] at hres; cases hres
    | some l =>
      rw [hrl] at hres; dsimp only at hres
      cases hro : Parse.resolveE pc po Parse.u32Ty with
      | none => rw [hro] at hres; cases hres
      | some eo =>
        rw [hro] at hres; dsimp only at hres
        cases hrn : Parse.resolveE pc pn Parse.u32Ty with
        | none => rw [hrn] at hres; cases hres
        | some en =>
          rw [hrn] at hres; cases hres
          simp only [Wf.inferExpr, bind, Option.bind] at hwf
          cases htl : Wf.inferLVal wc l with
          | none => rw [htl] at hwf; cases hwf
          | some lt =>
            rw [htl] at hwf; dsimp only at hwf
            cases hto : Wf.inferExpr wc eo with
            | none => rw [hto] at hwf; cases hwf
            | some to =>
              rw [hto] at hwf; dsimp only at hwf
              cases htn : Wf.inferExpr wc en with
              | none => rw [htn] at hwf; cases hwf
              | some tn =>
                simp only [exprIdxOk, Bool.and_eq_true] at hidx
                simp only [evalExpr, bind, Except.bind] at he
                cases hloc : resolve σ l with
                | error _ => rw [hloc] at he; cases he
                | ok loc =>
                  rw [hloc] at he
                  cases hvo : evalExpr σ eo with
                  | error _ => rw [hvo] at he; cases he
                  | ok vo =>
                    rw [hvo] at he
                    cases hvn : evalExpr σ en with
                    | error _ => rw [hvn] at he; cases he
                    | ok vn =>
                      rw [hvn] at he
                      obtain ⟨q, o, n, vs, rfl, rfl, rfl, hq, hbn, rfl⟩ := spanOfLoc_inv he
                      have hcrl := cResolveLVal_refines hm hr hst hrl hidx.1.1 hloc
                      obtain ⟨co, hco, hrco⟩ := cEvalExpr_refines hp hm hr hst hro hto hidx.1.2 hvo
                      obtain ⟨cn, hcn, hrcn⟩ := cEvalExpr_refines hp hm hr hst hrn htn hidx.2 hvn
                      obtain ⟨cav, hcav, hrav⟩ := storeRep_readPath_some hr hq
                      cases cav <;> simp only [StoredRep] at hrav <;> try exact hrav.elim
                      rename_i cvs
                      have hlen := (storedListRep_iff.mp hrav).length_eq
                      obtain ⟨cs, hcs, hrep⟩ := SpanC.spanOf_agrees hq he
                      exact ⟨.span cs, by
                        simp only [cEvalExpr, bind, Option.bind, hcrl, hco, hcn, cEvalSpanOf,
                          cAsU32_of_rep hrco, cAsU32_of_rep hrcn, hcav, hlen, if_pos hbn, hcs, Option.map_some],
                        hrep⟩
  | .spanLen pe', _, e, t, v, hres, hwf, hidx, he => by
    simp only [Parse.resolveE, bind, Option.bind, Option.pure_def] at hres
    cases hr' : Parse.resolveE pc pe' Parse.spanTy with
    | none => rw [hr'] at hres; cases hres
    | some e' =>
      rw [hr'] at hres; dsimp only at hres
      split at hres
      · cases hres
        simp only [Wf.inferExpr, bind, Option.bind] at hwf
        cases hte : Wf.inferExpr wc e' with
        | none => rw [hte] at hwf; cases hwf
        | some te =>
          simp only [evalExpr, bind, Except.bind] at he
          cases hve : evalExpr σ e' with
          | error _ => rw [hve] at he; cases he
          | ok ve =>
            rw [hve] at he
            obtain ⟨cve, hcve, hrve⟩ := cEvalExpr_refines hp hm hr hst hr' hte hidx hve
            cases ve <;> simp only [spanLenV, reduceCtorEq] at he
            cases cve <;> simp only [ValRep] at hrve <;> try exact hrve.elim
            have hlen := SpanC.spanLen_agrees hrve he
            subst hlen
            exact ⟨.scalar ⟨.uint, (SpanC.cSpanLen _).toNat⟩, by simp [cEvalExpr, hcve, cEvalSpanLen], rfl, rfl⟩
      · cases hres
  | .spanAt pe' pi, _, e, t, v, hres, hwf, hidx, he => by
    simp only [Parse.resolveE, bind, Option.bind, Option.pure_def] at hres
    cases hr' : Parse.resolveE pc pe' Parse.spanTy with
    | none => rw [hr'] at hres; cases hres
    | some e' =>
      rw [hr'] at hres; dsimp only at hres
      split at hres
      · cases hri : Parse.resolveE pc pi Parse.u32Ty with
        | none => rw [hri] at hres; cases hres
        | some ei =>
          rw [hri] at hres; cases hres
          simp only [Wf.inferExpr, bind, Option.bind] at hwf
          cases hte : Wf.inferExpr wc e' with
          | none => rw [hte] at hwf; cases hwf
          | some te =>
            rw [hte] at hwf; dsimp only at hwf
            cases hti : Wf.inferExpr wc ei with
            | none => rw [hti] at hwf; cases hwf
            | some ti =>
              simp only [exprIdxOk, Bool.and_eq_true] at hidx
              simp only [evalExpr, bind, Except.bind] at he
              cases hve : evalExpr σ e' with
              | error _ => rw [hve] at he; cases he
              | ok ve =>
                rw [hve] at he
                cases hvi : evalExpr σ ei with
                | error _ => rw [hvi] at he; cases he
                | ok vi =>
                  rw [hvi] at he
                  obtain ⟨q, o, n, i, vs, b, rfl, rfl, hi, hq, hb, rfl⟩ := spanAtV_inv he
                  obtain ⟨cve, hcve, hrve⟩ := cEvalExpr_refines hp hm hr hst hr' hte hidx.1 hve
                  obtain ⟨cvi, hcvi, hrvi⟩ := cEvalExpr_refines hp hm hr hst hri hti hidx.2 hvi
                  cases cve <;> simp only [ValRep] at hrve <;> try exact hrve.elim
                  rename_i cs
                  obtain ⟨q', o', n', heq, hsp, hsn⟩ := hrve
                  cases heq
                  obtain ⟨cav, hcav, hrav⟩ := storeRep_readPath_some hr hq
                  cases cav <;> simp only [StoredRep] at hrav <;> try exact hrav.elim
                  rename_i cvs
                  have hlen := (storedListRep_iff.mp hrav).length_eq
                  have hlt : o + i.toNat < vs.length := (List.getElem?_eq_some_iff.mp hb).1
                  have hroot : (σ.rootVal q.root).isSome := Store.rootVal_isSome_of_readPath hq
                  obtain ⟨rv, hrv⟩ := Option.isSome_iff_exists.mp hroot
                  obtain ⟨crv, hcrv, _⟩ := storeRep_rootVal_some hr hrv
                  have hg := forall₂_getElem? (storedListRep_iff.mp hrav) (o + i.toNat)
                  rw [hb] at hg
                  cases hcb : cvs[o + i.toNat]? with
                  | none => rw [hcb] at hg; exact hg.elim
                  | some cb =>
                    rw [hcb] at hg
                    cases cb <;> simp only [StoredRep] at hg <;> try exact hg.elim
                    rename_i sc
                    have hblt := b.toNat_lt
                    refine ⟨.scalar sc, ?_, .inl hg.1, hg.2⟩
                    simp only [cEvalExpr, bind, Option.bind, hcve, hcvi, cEvalSpanAt,
                      cAsU32_of_rep hrvi, hsn, if_pos hi, hsp, hcav, SpanC.CPtr.add, hlen,
                      if_pos (by omega : o + i.toNat ≤ vs.length), cSpanLoad,
                      if_pos hlt, hcrv, hcb, hg.1, hg.2]
                    rw [if_pos ⟨trivial, by omega, by omega⟩]
      · cases hres
  | .spanSub pe' po pn, _, e, t, v, hres, hwf, hidx, he => by
    simp only [Parse.resolveE, bind, Option.bind, Option.pure_def] at hres
    cases hr' : Parse.resolveE pc pe' Parse.spanTy with
    | none => rw [hr'] at hres; cases hres
    | some e' =>
      rw [hr'] at hres; dsimp only at hres
      split at hres
      · cases hro : Parse.resolveE pc po Parse.u32Ty with
        | none => rw [hro] at hres; cases hres
        | some eo =>
          rw [hro] at hres; dsimp only at hres
          cases hrn : Parse.resolveE pc pn Parse.u32Ty with
          | none => rw [hrn] at hres; cases hres
          | some en =>
            rw [hrn] at hres; cases hres
            simp only [Wf.inferExpr, bind, Option.bind] at hwf
            cases hte : Wf.inferExpr wc e' with
            | none => rw [hte] at hwf; cases hwf
            | some te =>
              rw [hte] at hwf; dsimp only at hwf
              cases hto : Wf.inferExpr wc eo with
              | none => rw [hto] at hwf; cases hwf
              | some to =>
                rw [hto] at hwf; dsimp only at hwf
                cases htn : Wf.inferExpr wc en with
                | none => rw [htn] at hwf; cases hwf
                | some tn =>
                  rw [htn] at hwf; dsimp only at hwf
                  split at hwf
                  · rename_i hcond
                    have hteSpan : te = Ty.span := eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hcond).1).1
                    simp only [exprIdxOk, Bool.and_eq_true] at hidx
                    simp only [evalExpr, bind, Except.bind] at he
                    cases hve : evalExpr σ e' with
                    | error _ => rw [hve] at he; cases he
                    | ok ve =>
                      rw [hve] at he
                      cases hvo : evalExpr σ eo with
                      | error _ => rw [hvo] at he; cases he
                      | ok vo =>
                        rw [hvo] at he
                        cases hvn : evalExpr σ en with
                        | error _ => rw [hvn] at he; cases he
                        | ok vn =>
                          rw [hvn] at he
                          have hspanIn := (evalExpr_hasTy hp hst (hteSpan ▸ hte) hve).2 rfl
                          obtain ⟨q, o, n, a, b, rfl, rfl, rfl, hab, rfl⟩ := spanSubV_inv he
                          obtain ⟨vs, hq, hin⟩ := hspanIn
                          obtain ⟨cve, hcve, hrve⟩ := cEvalExpr_refines hp hm hr hst hr' hte hidx.1.1 hve
                          obtain ⟨cvo, hcvo, hrvo⟩ := cEvalExpr_refines hp hm hr hst hro hto hidx.1.2 hvo
                          obtain ⟨cvn, hcvn, hrvn⟩ := cEvalExpr_refines hp hm hr hst hrn htn hidx.2 hvn
                          cases cve <;> simp only [ValRep] at hrve <;> try exact hrve.elim
                          rename_i cs
                          obtain ⟨q'', o'', n'', heq2, hsp, hsn⟩ := hrve
                          cases heq2
                          obtain ⟨cav, hcav, hrav⟩ := storeRep_readPath_some hr hq
                          cases cav <;> simp only [StoredRep] at hrav <;> try exact hrav.elim
                          rename_i cvs
                          have hlen := (storedListRep_iff.mp hrav).length_eq
                          have hrve' : SpanC.Rep (.span q o n) cs := ⟨q, o, n, rfl, hsp, hsn⟩
                          obtain ⟨cs', hcs', hrep'⟩ := SpanC.spanSub_agrees hq hin hrve' he
                          exact ⟨.span cs', by
                            simp only [cEvalExpr, bind, Option.bind, hcve, hcvo, hcvn, cEvalSpanSub,
                              cAsU32_of_rep hrvo, cAsU32_of_rep hrvn, hsp, hcav, hsn, if_pos hab,
                              hlen, hcs', Option.map_some],
                            hrep'⟩
                  · cases hwf
      · cases hres

/-! ## Canonical memory lifting and zero-initialization typing -/

mutual
theorem valHasTy_spansFitU32 {p : Program} {ht : HeapTypes} :
    ∀ {v : Value} {t : Ty}, ValHasTy p ht v t → SpansFitU32 v
  | .u8 _,       .scalar .u8,   _ => trivial
  | .u32 _,      .scalar .u32,  _ => trivial
  | .u64 _,      .scalar .u64,  _ => trivial
  | .bool _,     .scalar .bool, _ => trivial
  | .null,       .ptr _,        _ => trivial
  | .ptr _,      .ptr _,        _ => trivial
  | .span _ _ _, .span,         ⟨hn, _⟩ => hn
  | .strct _,    .strct _,      ⟨_, _, hfs⟩ => valFieldsHasTy_spansFit hfs
  | .arr _,      .arr _ _,      h => valListHasTy_spansFit h

theorem valFieldsHasTy_spansFit {p : Program} {ht : HeapTypes} :
    ∀ {fs fts}, ValFieldsHasTy p ht fs fts → SpansFitFields fs
  | [], [], _ => trivial
  | (_, _) :: _, (_, _) :: _, ⟨_, hv, hr⟩ => ⟨valHasTy_spansFitU32 hv, valFieldsHasTy_spansFit hr⟩

theorem valListHasTy_spansFit {p : Program} {ht : HeapTypes} :
    ∀ {vs t}, ValListHasTy p ht vs t → SpansFitList vs
  | [], _, _ => trivial
  | _ :: _, _, ⟨hv, hr⟩ => ⟨valHasTy_spansFitU32 hv, valListHasTy_spansFit hr⟩
end

theorem envRep_toCMem_map {α : Type} {xs : List (α × Value)}
    (h : ∀ kv ∈ xs, SpansFitU32 kv.2) :
    Forall₂ (fun a b => a.1 = b.1 ∧ StoredRep a.2 b.2)
      (xs.map fun kv => (kv.1, toCVal kv.2)) xs := by
  induction xs with
  | nil => exact .nil
  | cons kv rest ih =>
    exact .cons ⟨rfl, storedRep_toCVal (h kv (List.mem_cons_self ..))⟩
      (ih fun kv' hm => h kv' (List.mem_cons_of_mem _ hm))

theorem vals_map_toCVal_valRep {vs : List Value} (h : ∀ v ∈ vs, SpansFitU32 v) :
    Forall₂ ValRep (vs.map toCVal) vs := by
  induction vs with
  | nil => exact .nil
  | cons v rest ih =>
    exact .cons (storedRep_valRep (storedRep_toCVal (h v (List.mem_cons_self ..))))
      (ih fun v' hm => h v' (List.mem_cons_of_mem _ hm))

theorem memRep_toCMem {m : Mem}
    (hhost : m.host = CSubset.Host.none)
    (hglb : ∀ kv ∈ m.glb, SpansFitU32 kv.2)
    (hhp  : ∀ kv ∈ m.hp,  SpansFitU32 kv.2)
    (hro  : ∀ kv ∈ m.ro,  SpansFitU32 kv.2)
    (htr  : ∀ ev ∈ m.tr, ∀ v ∈ ev.2, SpansFitU32 v) :
    MemRep (toCMem m) m where
  glb  := envRep_toCMem_map hglb
  hp   := envRep_toCMem_map hhp
  next := rfl
  tr   := by
    dsimp only [toCMem]
    generalize m.tr = tr at htr ⊢
    induction tr with
    | nil => exact .nil
    | cons ev rest ih =>
      exact .cons ⟨rfl, vals_map_toCVal_valRep (htr ev (List.mem_cons_self ..))⟩
        (ih fun ev' hm => htr ev' (List.mem_cons_of_mem _ hm))
  host := by rw [hhost]; exact hostRep_none
  ah   := rfl
  al   := rfl
  ro   := envRep_toCMem_map hro

theorem envTyped_spansFitU32 {p : Program} {ht : HeapTypes} {e : CSubset.Env} {ds : List (Ident × Ty)}
    (h : EnvTyped p ht e ds) : ∀ kv ∈ e, SpansFitU32 kv.2 := by
  induction h with
  | nil => intro _ hm; cases hm
  | @cons a b as bs hd _ ih =>
    intro kv hm
    rcases List.mem_cons.mp hm with rfl | hrest
    · exact valHasTy_spansFitU32 hd.2
    · exact ih kv hrest

theorem memRep_toCMem_of_typed {p : Program} {ht : HeapTypes} {m : Mem}
    (hmt : MemTyped p ht m) (hhost : m.host = CSubset.Host.none)
    (hhp : ∀ kv ∈ m.hp, SpansFitU32 kv.2)
    (htr : ∀ ev ∈ m.tr, ∀ v ∈ ev.2, SpansFitU32 v) :
    MemRep (toCMem m) m :=
  memRep_toCMem hhost (envTyped_spansFitU32 hmt.glb) hhp (envTyped_spansFitU32 hmt.ro) htr

/-- Zero-value table invariant: every entry `(nm, v)` in `zt` has `ValHasTy p ht v (.strct nm)`. -/
def ZeroTableTyped (p : Program) (ht : HeapTypes) (zt : CSubset.Env) : Prop :=
  ∀ nm v, CSubset.Env.get? zt nm = some v → ValHasTy p ht v (.strct nm)

theorem zeroOfTy_hasTy {p : Program} {ht : HeapTypes} {zt : CSubset.Env}
    (hzt : ZeroTableTyped p ht zt) :
    ∀ (t : Ty) {v : Value}, zeroOfTy zt t = some v → ValHasTy p ht v t
  | .scalar .u8, _, h   => by cases h; trivial
  | .scalar .u32, _, h  => by cases h; trivial
  | .scalar .u64, _, h  => by cases h; trivial
  | .scalar .bool, _, h => by cases h; trivial
  | .ptr _, _, h        => by cases h; trivial
  | .span, _, h         => by cases h
  | .strct nm, _, h     => hzt nm _ h
  | .arr t n, _, h      => by
    simp only [zeroOfTy] at h
    cases hz : zeroOfTy zt t with
    | none => rw [hz] at h; cases h
    | some z =>
      rw [hz] at h; cases h
      have htz := zeroOfTy_hasTy hzt t hz
      clear hz
      induction n with
      | zero => trivial
      | succ k ih => exact ⟨htz, ih⟩

private theorem mapM_fields_zero_hasTy {p : Program} {ht : HeapTypes} {zt : CSubset.Env}
    (hzt : ZeroTableTyped p ht zt) :
    ∀ (fs : List (Ident × Ty)) {vs : CSubset.Env},
      fs.mapM (fun fv => (zeroOfTy zt fv.2).map (fun v => (fv.1, v))) = some vs →
      ValFieldsHasTy p ht vs fs
  | [], _, h => by cases h; trivial
  | (f, t) :: rest, _, h => by
    simp only [List.mapM_cons, bind, Option.bind, Option.pure_def] at h
    cases hz : zeroOfTy zt t with
    | none => simp [hz] at h
    | some z =>
      simp only [hz, Option.map_some] at h
      cases hr : rest.mapM (fun fv => (zeroOfTy zt fv.2).map (fun v => (fv.1, v))) with
      | none => simp [hr] at h
      | some tl =>
        simp only [hr] at h; cases h
        exact ⟨rfl, zeroOfTy_hasTy hzt t hz, mapM_fields_zero_hasTy hzt rest hr⟩

private theorem env_get?_append_singleton (e : CSubset.Env) (k : Ident) (v : Value) (x : Ident) :
    CSubset.Env.get? (e ++ [(k, v)]) x =
      match CSubset.Env.get? e x with
      | some w => some w
      | none   => if k = x then some v else none := by
  induction e with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.cons_append, CSubset.Env.get?]
    split
    · rfl
    · exact ih

theorem zeroTable_typed {p : Program} {ht : HeapTypes}
    (huniq : ∀ sd ∈ p.structs, p.structs.find? (·.name == sd.name) = some sd) :
    ZeroTableTyped p ht (zeroTable p.structs) := by
  unfold zeroTable
  suffices ∀ (ss : List StructDef), (∀ sd ∈ ss, p.structs.find? (·.name == sd.name) = some sd) →
      ∀ (zt : CSubset.Env), ZeroTableTyped p ht zt →
      ZeroTableTyped p ht
        (ss.foldl (fun tbl sd =>
          match sd.fields.mapM (fun fv => (zeroOfTy tbl fv.2).map (fun v => (fv.1, v))) with
          | some fvs => tbl ++ [(sd.name, .strct fvs)]
          | none     => tbl) zt) from
    this p.structs huniq [] (fun _ _ h => by cases h)
  intro ss
  induction ss with
  | nil => intro _ zt hzt; exact hzt
  | cons sd rest ih =>
    intro hsub zt hzt
    simp only [List.foldl_cons]
    have hrest : ∀ s ∈ rest, p.structs.find? (·.name == s.name) = some s :=
      fun s hs => hsub s (List.mem_cons_of_mem _ hs)
    cases hm : sd.fields.mapM (fun fv => (zeroOfTy zt fv.2).map (fun v => (fv.1, v))) with
    | none => exact ih hrest zt hzt
    | some fvs =>
      apply ih hrest
      intro nm v hg
      rw [env_get?_append_singleton] at hg
      cases h0 : CSubset.Env.get? zt nm with
      | some w =>
        rw [h0] at hg; simp only at hg; cases hg
        exact hzt nm v h0
      | none =>
        rw [h0] at hg; simp only at hg
        split at hg
        · rename_i heq; subst heq; cases hg
          exact ⟨sd, hsub sd (List.mem_cons_self ..), mapM_fields_zero_hasTy hzt sd.fields hm⟩
        · cases hg

private theorem mapM_globals_zero_typed {p : Program} {ht : HeapTypes} {zt : CSubset.Env}
    (hzt : ZeroTableTyped p ht zt) :
    ∀ (gs : List GlobalDef) {e : CSubset.Env},
      gs.mapM (fun g => (zeroOfTy zt g.ty).map (fun v => (g.name, v))) = some e →
      EnvTyped p ht e (gs.map fun g => (g.name, g.ty))
  | [], _, h => by cases h; exact .nil
  | g :: rest, _, h => by
    simp only [List.mapM_cons, bind, Option.bind, Option.pure_def] at h
    cases hz : zeroOfTy zt g.ty with
    | none => simp [hz] at h
    | some z =>
      simp only [hz, Option.map_some] at h
      cases hr : rest.mapM (fun g => (zeroOfTy zt g.ty).map (fun v => (g.name, v))) with
      | none => simp [hr] at h
      | some tl =>
        simp only [hr] at h; cases h
        exact .cons ⟨rfl, zeroOfTy_hasTy hzt g.ty hz⟩ (mapM_globals_zero_typed hzt rest hr)

theorem initGlobals_typed {p : Program} {ht : HeapTypes}
    (huniq : ∀ sd ∈ p.structs, p.structs.find? (·.name == sd.name) = some sd)
    {glb : CSubset.Env} (h : initGlobals p = some glb) :
    EnvTyped p ht glb (p.globals.map fun g => (g.name, g.ty)) :=
  mapM_globals_zero_typed (zeroTable_typed huniq) p.globals h

theorem initRo_typed {p : Program} {ht : HeapTypes}
    (huniq : ∀ sd ∈ p.structs, p.structs.find? (·.name == sd.name) = some sd)
    {ro : CSubset.Env} (h : initRo p = some ro) :
    EnvTyped p ht ro (p.ro.map fun g => (g.name, g.ty)) :=
  mapM_globals_zero_typed (zeroTable_typed huniq) p.ro h

end CRep
end Codegen
