import Amcc.Logic.Frame
import Amcc.Logic.Fresh

/-!
# A representation's footprint

A container's proofs relate a memory to an abstract state through a
representation relation `Enc m a`. When `Enc` reads only some blocks, the
blocks `Own a` selects, and agrees on the globals, every call specified
against it is local: it acts the same on any larger memory, and leaves every
other block alone. This is what lets several containers, or several
instances of one, share one heap.

The generic part of the multi-asset exchange's `Store/C/Footprint.lean`,
stated over any representation `Rep` instead of the exchange's record heap.

## The theorems

* `callAt_footprint`: for a call specified from every memory encoding `a`,
  and every memory `m₂` that agrees with an encoding memory on the globals,
  the counter, the allocator, the footprint and above the counter: the call
  on `m₂` returns the same value, leaves a memory encoding the same new
  state, writes the same contents to the footprint, leaves every other
  block of `m₂` below the counter as it was, and the new state's footprint
  is inside the old one and the blocks the call allocated.
* `CallSpec.footprint`, `CallSpec.outside`: the same for a `CallSpec`.
* `disjoint_call`, `disjoint_call_mem`: two states whose footprints are
  disjoint, on one fresh heap (in one memory): a call on the one leaves the
  other's encoding intact.

A call may allocate (`Stmt.alloc`): the blocks it allocates are issued at
or above the counter, so they belong to no other state of a fresh memory
(`Mem.Fresh`, `Amcc/Logic/Fresh.lean`).
-/

namespace Amcc.Logic.Footprint

open CSubset Amcc.Logic Amcc.Logic.Frame

/-- A representation of states `α` in memory that reads only the globals
and the blocks `Own a` selects, all of which an encoding memory holds. -/
structure Rep (α : Type) where
  Enc : Mem → α → Prop
  Own : α → Nat → Bool
  agree : ∀ {m m₂ : Mem} {a : α}, Enc m a → m₂.glb = m.glb →
    (∀ x, Own a x = true → m₂.hp.get? x = m.hp.get? x) → Enc m₂ a
  own_isSome : ∀ {m : Mem} {a : α} {x : Nat}, Enc m a → Own a x = true → (m.hp.get? x).isSome

/-- Function `f` of program `p`, called with `args a` from a memory encoding
`a` that meets `pre`, returns `(F a).2` and leaves a memory encoding
`(F a).1`. -/
def CallSpec {α : Type} (R : Rep α) (p : Program) (f : Ident) (args : α → List Value)
    (pre : α → Prop) (F : α → α × Option Value) : Prop :=
  ∀ m a, R.Enc m a → pre a →
    ∃ m', callFun p m f (args a) = .ok (m', (F a).2) ∧ R.Enc m' (F a).1

variable {α : Type} {R : Rep α} {p : Program} {m m₂ : Mem} {a : α}

namespace Rep

/-- A write to a block outside the footprint keeps the encoding. -/
theorem set_out (R : Rep α) (he : R.Enc m a) {x : Nat} (hx : R.Own a x = false) (v : Value) :
    R.Enc { m with hp := m.hp.set x v } a :=
  R.agree he rfl fun y hy => Heap.get?_set_ne _ (fun e => by rw [e, hx] at hy; cases hy) v

/-- A field write to a block outside the footprint keeps the encoding. -/
theorem wrB_out (R : Rep α) (he : R.Enc m a) {x : Nat} (hx : R.Own a x = false)
    (f : Ident) (w : Value) : R.Enc (wrB m x f w) a :=
  R.set_out he hx _

/-- The memory cut down to the footprint still encodes the state. -/
theorem restrict (R : Rep α) (he : R.Enc m a) : R.Enc (Frame.restrict m (R.Own a)) a :=
  R.agree he rfl fun x hx => by rw [restrict_get?, if_pos hx]

end Rep

/-- **The footprint of a call.** Let a call be specified from every memory
encoding `a`: it returns, leaving a memory that encodes some `a'` with
`Q a' v`. Then, from a memory `m` encoding `a`, the call has one outcome
(`ms'`, `a'`, `v`) such that on every memory `m₂` that agrees with `m` on
the globals, the counter, the allocator, the footprint and above the
counter, the call returns `v`, leaves a memory encoding `a'` that holds
`ms'`'s blocks on the footprint and above the old counter and `m₂`'s own
blocks everywhere else; and `a'` owns only blocks `a` owned or blocks the
call allocated (at or above the old counter). -/
theorem callAt_footprint (hp : p.hostFree = true) {d : Nat} {f : Ident} {args : List Value}
    {Q : α → Option Value → Prop}
    (hspec : ∀ m₀, R.Enc m₀ a → ∃ m₀' a' v, callAt p d m₀ f args = .ok (m₀', v) ∧
      R.Enc m₀' a' ∧ Q a' v)
    (he : R.Enc m a) :
    ∃ (ms' : Mem) (a' : α) (v : Option Value), Q a' v ∧
      (∀ x, R.Own a' x = true → R.Own a x = true ∨ m.next ≤ x) ∧
      ∀ m₂ : Mem, m₂.glb = m.glb → m₂.next = m.next → m₂.ah = m.ah → m₂.al = m.al → m₂.ro = m.ro →
        (∀ x, R.Own a x = true → m₂.hp.get? x = m.hp.get? x) →
        (∀ x, m.next ≤ x → m₂.hp.get? x = m.hp.get? x) →
        ∃ m₂', callAt p d m₂ f args = .ok (m₂', v) ∧ R.Enc m₂' a' ∧
          (∀ x, R.Own a x = true ∨ m.next ≤ x → m₂'.hp.get? x = ms'.hp.get? x) ∧
          (∀ x, R.Own a x = false → x < m.next → m₂'.hp.get? x = m₂.hp.get? x) := by
  let K : Nat → Bool := fun x => R.Own a x || decide (m.next ≤ x)
  have hfr : ∀ x, m.next ≤ x → K x = true := fun x hx => by simp [K, hx]
  have hres : R.Enc (Frame.restrict m K) a :=
    R.agree he rfl fun x hx => by rw [restrict_get?, if_pos (by simp [K, hx])]
  obtain ⟨ms', a', v, hc, he', hQ⟩ := hspec _ hres
  have hout : ∀ x, K x = false → ms'.hp.get? x = none := by
    obtain ⟨_, _, _, _, _, _, hout, _, _⟩ :=
      callAt_split hp hfr (m₂ := m) hc rfl rfl rfl rfl (fun _ _ => rfl)
    exact hout
  have hsub : ∀ x, R.Own a' x = true → R.Own a x = true ∨ m.next ≤ x := fun x hx => by
    cases e : K x
    · have := R.own_isSome he' hx; rw [hout x e] at this; cases this
    · simpa [K] using e
  refine ⟨ms', a', v, hQ, hsub, fun m₂ hg hn ha hal hro hK hab => ?_⟩
  have hK' : ∀ x, K x = true → m₂.hp.get? x = m.hp.get? x := fun x hx => by
    simp only [K, Bool.or_eq_true, decide_eq_true_eq] at hx
    rcases hx with hx | hx
    · exact hK x hx
    · exact hab x hx
  obtain ⟨m₂', hc2, hg2, _, _, _, _, hin, hout2⟩ := callAt_split hp hfr hc hg hn ha hal hK' hro
  refine ⟨m₂', hc2, R.agree he' hg2 fun x hx => hin x ?_, fun x hx => hin x ?_,
    fun x hx hlt => hout2 x ?_⟩
  · rcases hsub x hx with h | h <;> simp [K, h]
  · rcases hx with h | h <;> simp [K, h]
  · simp only [K, hx, Bool.false_or, decide_eq_false_iff_not, Nat.not_le]; exact hlt

/-- **The footprint of a `CallSpec`.** From a memory encoding `a` with the
precondition, the call returns its specified value, leaves a memory encoding
the specified state, and leaves every block below the counter outside the
footprint as it was; the new footprint is inside the old one and the blocks
the call allocated. -/
theorem CallSpec.footprint (hp : p.hostFree = true) {f : Ident} {args : α → List Value}
    {pre : α → Prop} {F : α → α × Option Value} (hs : CallSpec R p f args pre F)
    (he : R.Enc m a) (hpre : pre a) :
    ∃ m', callFun p m f (args a) = .ok (m', (F a).2) ∧ R.Enc m' (F a).1 ∧
      (∀ x, R.Own a x = false → x < m.next → m'.hp.get? x = m.hp.get? x) ∧
      (∀ x, R.Own (F a).1 x = true → R.Own a x = true ∨ m.next ≤ x) := by
  obtain ⟨ms', a', v, ⟨hr, hv⟩, hsub, H⟩ := callAt_footprint hp (d := p.funs.length)
    (Q := fun a' v => a' = (F a).1 ∧ v = (F a).2)
    (fun m₀ he₀ => by
      obtain ⟨m₀', hc, he₀'⟩ := hs m₀ a he₀ hpre
      exact ⟨m₀', _, _, by rw [← callFun_eq_callAt]; exact hc, he₀', rfl, rfl⟩) he
  subst hr hv
  obtain ⟨m', hc, he', _, hout⟩ := H m rfl rfl rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
  exact ⟨m', by rw [callFun_eq_callAt]; exact hc, he', hout, hsub⟩

/-- **Writes outside the footprint do not change a call.** If `m` encodes
`a` and `m₂` agrees with it on the globals and the footprint (any other
block may differ), the call on `m₂` returns the specified value, leaves a
memory encoding the specified state, and leaves `m₂`'s other blocks below
its counter alone. -/
theorem CallSpec.outside (hp : p.hostFree = true) {f : Ident} {args : α → List Value}
    {pre : α → Prop} {F : α → α × Option Value} (hs : CallSpec R p f args pre F)
    (he : R.Enc m a) (hpre : pre a) (hg : m₂.glb = m.glb)
    (hb : ∀ x, R.Own a x = true → m₂.hp.get? x = m.hp.get? x) :
    ∃ m₂', callFun p m₂ f (args a) = .ok (m₂', (F a).2) ∧
      R.Enc m₂' (F a).1 ∧ (∀ x, R.Own a x = false → x < m₂.next → m₂'.hp.get? x = m₂.hp.get? x) :=
  (hs.footprint hp (R.agree he hg hb) hpre).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

/-- **Two states on one heap.** State `A` is encoded by `mA` under `RA`,
state `B` by `mB` under `R`; the memories share the heap, `mB` is fresh, and
the footprints are disjoint. A call on `B` returns as specified, and the
heap it leaves still encodes `A`; `B`'s footprint stays disjoint from
`A`'s. The two representations may differ: `A` may be another container. -/
theorem disjoint_call {β : Type} {RA : Rep β} (hp : p.hostFree = true) {f : Ident}
    {args : α → List Value} {pre : α → Prop} {F : α → α × Option Value}
    (hs : CallSpec R p f args pre F) {mA mB : Mem} {aA : β} {aB : α}
    (heA : RA.Enc mA aA) (heB : R.Enc mB aB) (hpre : pre aB) (hheap : mB.hp = mA.hp)
    (hfr : mB.Fresh)
    (hdisj : ∀ x, RA.Own aA x = true → R.Own aB x = false) :
    ∃ mB', callFun p mB f (args aB) = .ok (mB', (F aB).2) ∧
      R.Enc mB' (F aB).1 ∧ RA.Enc { mA with hp := mB'.hp } aA ∧
      (∀ x, RA.Own aA x = true → R.Own (F aB).1 x = false) := by
  obtain ⟨mB', hc, he', hout, hsub⟩ := hs.footprint hp heB hpre
  have hlt : ∀ x, RA.Own aA x = true → x < mB.next := fun x hx =>
    hfr.lt (by rw [hheap]; exact RA.own_isSome heA hx)
  refine ⟨mB', hc, he', RA.agree heA rfl fun x hx => ?_, fun x hx => ?_⟩
  · show mB'.hp.get? x = mA.hp.get? x
    rw [hout x (hdisj x hx) (hlt x hx), hheap]
  · cases e : R.Own (F aB).1 x
    · rfl
    · rcases hsub x e with h | h
      · have := hdisj x hx; rw [h] at this; cases this
      · have := hlt x hx; omega

/-- **Two states in one memory.** One fresh memory `m` encodes both `A` and
`B`, with disjoint footprints. A call on `B` returns as specified and leaves
a memory that encodes `B`'s new state and still encodes `A`, provided the
call keeps the globals (every template that writes no global does); `B`'s
footprint stays disjoint from `A`'s. -/
theorem disjoint_call_mem {β : Type} {RA : Rep β} (hp : p.hostFree = true) {f : Ident}
    {args : α → List Value} {pre : α → Prop} {F : α → α × Option Value}
    (hs : CallSpec R p f args pre F) {aA : β} {aB : α}
    (heA : RA.Enc m aA) (heB : R.Enc m aB) (hpre : pre aB) (hfr : m.Fresh)
    (hdisj : ∀ x, RA.Own aA x = true → R.Own aB x = false)
    (hkeep : ∀ m', callFun p m f (args aB) = .ok (m', (F aB).2) → m'.glb = m.glb) :
    ∃ m', callFun p m f (args aB) = .ok (m', (F aB).2) ∧
      R.Enc m' (F aB).1 ∧ RA.Enc m' aA ∧
      (∀ x, RA.Own aA x = true → R.Own (F aB).1 x = false) := by
  obtain ⟨m', hc, he', hA, hd⟩ := disjoint_call hp hs heA heB hpre rfl hfr hdisj
  exact ⟨m', hc, he', RA.agree hA (hkeep m' hc) fun _ _ => rfl, hd⟩

end Amcc.Logic.Footprint
