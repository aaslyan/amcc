import Amcc.View.ReadOnly
import Amcc.Gen.SmallstrProof
import Amcc.CSubset.Span

/-!
# Byte spans, on the database (card `csubset-bytespan`, §3 item 7)

The database view models value fields, not byte arrays, so the bytes a span
reads come in as a fact about the state: `V.VBytes s P bs`, the `u8` array at
`P` holds `bs` in every memory holding `s`. A client states it of a buffer
(a message the host copied in, a string field), and the four forms evaluate
on the view:

* `veval_spanOf` (and `veval_spanOf_glob`, `veval_spanOf_deref`,
  `veval_spanOf_fld` for the three lvalue shapes: a global array, a heap
  array `*buf`, a field `row->f`), `veval_spanLen`, `veval_spanSub`,
  `veval_spanAt`: in bounds, the span forms evaluate as the bytes say;
  `veval_tac` (`Amcc/View/Tactic.lean`) applies them.
* `rep_spanAt`: a span over a `Smallstr` field (`Gen.Smallstr.Rep`) of
  length the count reads the string's bytes (`absRpascal`).
-/

namespace Amcc.View

open CSubset Amcc.Logic Amcc.Gen

variable {p : Program}

/-- **The bytes of an array, on the database**: in every memory holding `s`,
the `u8` array at `P` holds `bs`. -/
def VSch.VBytes (V : VSch p) (s : State V.np V.ni) (P : Path) (bs : List UInt8) : Prop :=
  ∀ m, V.Abs m s → readMem m P = some (.arr (bs.map .u8))

/-- Byte `k` of `bs` (`0` past the end). A definition of its own, so that
`simp` leaves it whole and a client's hypothesis about it applies. -/
def byteAt (bs : List UInt8) (k : Nat) : UInt8 := bs.getD k 0

variable {V : VSch p} {s : State V.np V.ni} {loc : Env}

theorem readPath_of_vbytes {P : Path} {bs : List UInt8} (hB : V.VBytes s P bs) {m : Mem}
    (hA : V.Abs m s) (loc : Env) : (m.toStore loc).readPath P = some (.arr (bs.map .u8)) := by
  rw [readMem_toStore]; exact hB m hA

theorem getElem?_map_u8 {bs : List UInt8} {k : Nat} (h : k < bs.length) :
    (bs.map Value.u8)[k]? = some (.u8 (bs.getD k 0)) := by
  simp [List.getElem?_eq_getElem h, List.getD_eq_getElem?_getD]

/-! ## The four forms -/

/-- `spanOf l off len`, with `l` resolving to the array at `P` in every
memory holding `s`. -/
theorem veval_spanOf {l : LVal} {P : Path} {bs : List UInt8} {eo en : Expr} {o n : UInt32}
    (hl : ∀ m, V.Abs m s → resolve (m.toStore loc) l = .ok (.glb P)) (hB : V.VBytes s P bs)
    (ho : V.VEval s loc eo (.u32 o)) (hn : V.VEval s loc en (.u32 n))
    (hb : o.toNat + n.toNat ≤ bs.length) :
    V.VEval s loc (.spanOf l eo en) (.span P o.toNat n.toNat) := fun m hA => by
  rw [evalExpr_spanOf_ok (hl m hA) (ho m hA) (hn m hA)]
  exact spanOfLoc_ok (readPath_of_vbytes hB hA loc) (by simpa using hb)

theorem resolve_glob_of_readPath {σ : Store} {g : Ident} {v : Value}
    (h : σ.readPath ⟨.glob g, []⟩ = some v) : resolve σ (.glob g) = .ok (.glb ⟨.glob g, []⟩) := by
  have hr := Store.rootVal_isSome_of_readPath h
  simp only [Store.rootVal] at hr
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hr
  simp only [resolve, hw]

theorem resolve_deref_of_readPath {σ : Store} {x : Ident} {P : Path} {v : Value}
    (hx : σ.getLocal x = some (.ptr P)) (h : σ.readPath P = some v) :
    resolve σ (.deref x) = .ok (.glb P) := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (Store.rootVal_isSome_of_readPath h)
  simp only [resolve, hx, hw]

theorem resolve_fld_of_readPath {σ : Store} {x f : Ident} {q : Path} {v : Value}
    (hx : σ.getLocal x = some (.ptr q)) (h : σ.readPath (fldPath q f) = some v) :
    resolve σ (.fld (.deref x) f) = .ok (.glb (fldPath q f)) := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (Store.rootVal_isSome_of_readPath h)
  have hw' : σ.rootVal q.root = some w := hw
  simp only [resolve, hx, hw', bind, Except.bind]
  simp only [fldPath] at h
  simp only [h]
  rfl

/-- `spanOf g off len` of a global array. -/
theorem veval_spanOf_glob {g : Ident} {bs : List UInt8} {eo en : Expr} {o n : UInt32}
    (hB : V.VBytes s ⟨.glob g, []⟩ bs) (ho : V.VEval s loc eo (.u32 o))
    (hn : V.VEval s loc en (.u32 n)) (hb : o.toNat + n.toNat ≤ bs.length) :
    V.VEval s loc (.spanOf (.glob g) eo en) (.span ⟨.glob g, []⟩ o.toNat n.toNat) :=
  veval_spanOf (fun _ hA => resolve_glob_of_readPath (readPath_of_vbytes hB hA loc)) hB ho hn hb

/-- `spanOf (*x) off len` of a heap array (a `Tary` block). -/
theorem veval_spanOf_deref {x : Ident} {P : Path} {bs : List UInt8} {eo en : Expr} {o n : UInt32}
    (hx : loc.get? x = some (.ptr P)) (hB : V.VBytes s P bs) (ho : V.VEval s loc eo (.u32 o))
    (hn : V.VEval s loc en (.u32 n)) (hb : o.toNat + n.toNat ≤ bs.length) :
    V.VEval s loc (.spanOf (.deref x) eo en) (.span P o.toNat n.toNat) :=
  veval_spanOf (fun _ hA => resolve_deref_of_readPath hx (readPath_of_vbytes hB hA loc)) hB ho hn hb

/-- `spanOf (x->f) off len` of an array field (a `Smallstr`'s bytes). -/
theorem veval_spanOf_fld {x f : Ident} {q : Path} {bs : List UInt8} {eo en : Expr} {o n : UInt32}
    (hx : loc.get? x = some (.ptr q)) (hB : V.VBytes s (fldPath q f) bs)
    (ho : V.VEval s loc eo (.u32 o)) (hn : V.VEval s loc en (.u32 n))
    (hb : o.toNat + n.toNat ≤ bs.length) :
    V.VEval s loc (.spanOf (.fld (.deref x) f) eo en) (.span (fldPath q f) o.toNat n.toNat) :=
  veval_spanOf (fun _ hA => resolve_fld_of_readPath hx (readPath_of_vbytes hB hA loc)) hB ho hn hb

/-- `spanLen s`. -/
theorem veval_spanLen {e : Expr} {P : Path} {o n : Nat} (he : V.VEval s loc e (.span P o n)) :
    V.VEval s loc (.spanLen e) (.u32 (UInt32.ofNat n)) := fun m hA => by
  rw [evalExpr_spanLen_ok (he m hA)]; rfl

/-- `spanSub s off len`, in bounds. -/
theorem veval_spanSub {e eo en : Expr} {P : Path} {o n : Nat} {a b : UInt32}
    (he : V.VEval s loc e (.span P o n)) (ha : V.VEval s loc eo (.u32 a))
    (hb : V.VEval s loc en (.u32 b)) (hab : a.toNat + b.toNat ≤ n) :
    V.VEval s loc (.spanSub e eo en) (.span P (o + a.toNat) b.toNat) := fun m hA => by
  rw [evalExpr_spanSub_ok (he m hA) (ha m hA) (hb m hA)]
  exact spanSubV_ok hab

/-- **`spanAt s i`, in bounds: byte `o + i` of the array.** -/
theorem veval_spanAt {e ei : Expr} {P : Path} {o n : Nat} {i : UInt32} {bs : List UInt8}
    (he : V.VEval s loc e (.span P o n)) (hi : V.VEval s loc ei (.u32 i))
    (hB : V.VBytes s P bs) (hin : i.toNat < n) (hlt : o + i.toNat < bs.length) :
    V.VEval s loc (.spanAt e ei) (.u8 (byteAt bs (o + i.toNat))) := fun m hA => by
  rw [evalExpr_spanAt_ok (he m hA) (hi m hA)]
  exact spanAtV_ok (readPath_of_vbytes hB hA loc) hin (getElem?_map_u8 hlt)

/-! ## A `Smallstr` field, through a span -/

/-- **A span over a `Smallstr` field reads the string**: the row at `o`
holds `v` (`Gen.Smallstr.Rep`), so a span of the field from 0 of length
`|v|` reads byte `i` of `v`. -/
theorem rep_spanAt {fld : Ident} {N : Nat} {m : Mem} {o : Path} {v : Templates.Smallstr.Str}
    (h : Amcc.Gen.Smallstr.Rep fld N m o v) (loc : Env) {i : UInt32} (hi : i.toNat < v.length) :
    spanAtV (m.toStore loc) (.span (fldPath o fld) 0 v.length) (.u32 i)
      = .ok (.u8 (v.getD i.toNat 0)) := by
  obtain ⟨bs, k, hbs, -, hI, rfl⟩ := h
  have hlen : (Templates.Smallstr.absRpascal bs k.toNat).length ≤ bs.length := by
    simp only [Templates.Smallstr.absRpascal, List.length_take]; exact Nat.min_le_right _ _
  have hlt : i.toNat < bs.length := Nat.lt_of_lt_of_le hi hlen
  refine spanAtV_ok (by rw [readMem_toStore]; exact hbs) hi ?_
  rw [Nat.zero_add, getElem?_map_u8 hlt]
  congr 2
  have hi' : i.toNat < (bs.take k.toNat).length := hi
  simp only [Templates.Smallstr.absRpascal, List.getD_eq_getElem?_getD, List.getElem?_take]
  rw [if_pos (by simp at hi'; omega)]

end Amcc.View
