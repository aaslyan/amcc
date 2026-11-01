import Amcc.CSubset.Span

/-!
# The span helpers, as C reads them (card `csubset-bytespan`, §3 item 4)

The C-reading argument for the rest of the subset lives in the exchange
repository (`CReading`), not here. For spans it is stated here, once, for the
two fixed helpers of `Print.spanHeaderText` and the two printed accessors:
a small model of C17 object pointers into a byte array, the helpers' bodies
read in it, and the agreement of each with the CSubset semantics. The model
is the trusted part; each definition names the C17 clause it transcribes.

* `CPtr`: a pointer into an array object of `N` elements, as the array (its
  access path) and an element index `0 ≤ k ≤ N`; `CPtr.add` is 6.5.6p8
  (defined up to one past the end), `CPtr.load` is 6.5.3.2p4 (defined on an
  element, not one past the end).
* `cSpanOf`: `amcc_span_of(a, off, len)`, with `a` an array lvalue that
  converts to a pointer to element 0 (6.3.2.1p3), body `{ a + off, len }`.
* `cSpanSub`: `amcc_span_sub(s, off, len)`, `s` passed by value (6.5.2.2p4),
  body `{ s.p + off, len }`.
* `cSpanAt`: `s.p[i]`, which is `*(s.p + i)` (6.5.2.1p2); `cSpanLen`: `s.n`.

`Rep v s`: the C struct `s` lays out the CSubset span `v`. The theorems: a
span the semantics makes, narrows or reads in bounds is made, narrowed or
read by the C helpers with **defined** behaviour and the same result
(`spanOf_agrees`, `spanSub_agrees`, `spanAt_agrees`, `spanLen_agrees`); and
the `-DAMCC_SPAN_CHECK` assertion of `amcc_span_of` (`off + len <= sizeof(a)`,
`sizeof` of a `uint8_t[N]` being `N`) holds exactly when the semantics makes
the span (`spanOf_check_agrees`).
-/

namespace Codegen
namespace SpanC

open CSubset

/-- A C pointer into a byte array: the array object, by its access path, and
an element index; `k = N` is one past the end. -/
structure CPtr where
  arr : Path
  k   : Nat

/-- `q + j` in an array of `N` elements (C17 6.5.6p8): defined while the
result is an element or one past the last. -/
def CPtr.add (N : Nat) (q : CPtr) (j : Nat) : Option CPtr :=
  if q.k + j ≤ N then some ⟨q.arr, q.k + j⟩ else none

/-- `*q` (C17 6.5.3.2p4): defined on an element, not one past the end. -/
def CPtr.load (σ : Store) (N : Nat) (q : CPtr) : Option UInt8 :=
  if q.k < N then
    match σ.readPath q.arr with
    | some (.arr vs) =>
      match vs[q.k]? with
      | some (.u8 b) => some b
      | _ => none
    | _ => none
  else none

/-- `amcc_span`: `{ const uint8_t *p; uint32_t n; }`. -/
structure CSpan where
  p : CPtr
  n : UInt32

/-- `amcc_span_of(a, off, len)`, `a` an array of `N` elements. -/
def cSpanOf (N : Nat) (a : Path) (off len : UInt32) : Option CSpan :=
  (CPtr.add N ⟨a, 0⟩ off.toNat).map (fun q => ⟨q, len⟩)

/-- `amcc_span_sub(s, off, len)`. -/
def cSpanSub (N : Nat) (s : CSpan) (off len : UInt32) : Option CSpan :=
  (s.p.add N off.toNat).map (fun q => ⟨q, len⟩)

/-- `s.p[i]`, that is `*(s.p + i)`. -/
def cSpanAt (σ : Store) (N : Nat) (s : CSpan) (i : UInt32) : Option UInt8 :=
  (s.p.add N i.toNat).bind (CPtr.load σ N)

/-- `s.n`. -/
def cSpanLen (s : CSpan) : UInt32 := s.n

/-- The C struct `s` lays out the CSubset span `v`: its pointer is element
`o` of the array at `P`, its length `n`. -/
def Rep (v : Value) (s : CSpan) : Prop :=
  ∃ P o n, v = .span P o n ∧ s.p = ⟨P, o⟩ ∧ s.n.toNat = n

/-- **`amcc_span_of` agrees**: a span the semantics makes is made by the C
helper with defined pointer arithmetic, and laid out as `Rep` says. -/
theorem spanOf_agrees {σ : Store} {P : Path} {vs : List Value} {o n : UInt32} {v : Value}
    (hP : σ.readPath P = some (.arr vs))
    (h : spanOfLoc σ (.glb P) (.u32 o) (.u32 n) = .ok v) :
    ∃ s, cSpanOf vs.length P o n = some s ∧ Rep v s := by
  obtain ⟨P', o', n', vs', he, ho, hn, hr, hb, rfl⟩ := spanOfLoc_inv h
  cases he; cases ho; cases hn
  rw [hP] at hr; cases hr
  refine ⟨⟨⟨P, o.toNat⟩, n⟩, ?_, P, o.toNat, n.toNat, rfl, rfl, rfl⟩
  simp only [cSpanOf, CPtr.add, Nat.zero_add]
  rw [if_pos (by omega)]
  rfl

/-- The `-DAMCC_SPAN_CHECK` assertion of `amcc_span_of` holds exactly when
the semantics makes the span. -/
theorem spanOf_check_agrees {σ : Store} {P : Path} {vs : List Value} {o n : UInt32}
    (hP : σ.readPath P = some (.arr vs)) :
    (∃ v, spanOfLoc σ (.glb P) (.u32 o) (.u32 n) = .ok v)
      ↔ o.toNat + n.toNat ≤ vs.length := by
  constructor
  · rintro ⟨v, h⟩
    obtain ⟨P', o', n', vs', he, ho, hn, hr, hb, -⟩ := spanOfLoc_inv h
    cases he; cases ho; cases hn
    rw [hP] at hr; cases hr
    exact hb
  · intro hb
    exact ⟨_, spanOfLoc_ok hP hb⟩

/-- **`amcc_span_sub` agrees**, for a span inside its array (`SpanIn`, which
every span the semantics makes satisfies: `spanIn_of_spanOfLoc`,
`spanIn_of_spanSubV`). -/
theorem spanSub_agrees {σ : Store} {P : Path} {vs : List Value} {o n : Nat} {s : CSpan}
    {a b : UInt32} {v' : Value} (hP : σ.readPath P = some (.arr vs)) (hin : o + n ≤ vs.length)
    (hrep : Rep (.span P o n) s) (h : spanSubV (.span P o n) (.u32 a) (.u32 b) = .ok v') :
    ∃ s', cSpanSub vs.length s a b = some s' ∧ Rep v' s' := by
  obtain ⟨P₁, o₁, n₁, a₁, b₁, he, ha, hb', hab, rfl⟩ := spanSubV_inv h
  cases he; cases ha; cases hb'
  obtain ⟨P₂, o₂, n₂, he, hp, hn⟩ := hrep
  cases he
  refine ⟨⟨⟨P, o + a.toNat⟩, b⟩, ?_, P, o + a.toNat, b.toNat, rfl, rfl, rfl⟩
  simp only [cSpanSub, CPtr.add, hp]
  rw [if_pos (by omega)]
  rfl

/-- **`s.p[i]` agrees**: a byte the semantics reads, the C expression reads
with defined behaviour, and it is the same byte. -/
theorem spanAt_agrees {σ : Store} {v : Value} {s : CSpan} {i : UInt32} {w : Value}
    (hrep : Rep v s) (h : spanAtV σ v (.u32 i) = .ok w) :
    ∃ P vs b, σ.readPath P = some (.arr vs) ∧ cSpanAt σ vs.length s i = some b
      ∧ w = .u8 b := by
  obtain ⟨P, o, n, i', vs, b, rfl, hi', hi, hP, hb, rfl⟩ := spanAtV_inv h
  cases hi'
  obtain ⟨P₂, o₂, n₂, he, hp, -⟩ := hrep
  cases he
  have hlt : o + i.toNat < vs.length := (List.getElem?_eq_some_iff.mp hb).1
  refine ⟨P, vs, b, hP, ?_, rfl⟩
  simp only [cSpanAt, CPtr.add, hp]
  rw [if_pos (by omega)]
  simp only [Option.bind_some, CPtr.load]
  rw [if_pos hlt, hP]
  simp only [hb]

/-- **`s.n` agrees.** -/
theorem spanLen_agrees {v : Value} {s : CSpan} {w : Value} (hrep : Rep v s)
    (h : spanLenV v = .ok w) : w = .u32 (cSpanLen s) := by
  obtain ⟨P, o, n, rfl, -, hn⟩ := hrep
  simp only [spanLenV] at h
  cases h
  simp only [cSpanLen, ← hn, UInt32.ofNat_toNat]

end SpanC
end Codegen
