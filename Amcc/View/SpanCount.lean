import Amcc.View.Tactic

/-!
# A client over a byte span, on the database (card `csubset-bytespan`)

`count(s, c)`: how many bytes of the span `s` are `c`, a bounded loop over
`spanAt`. Proved on the database view for any schema, from a `VBytes` fact
about the array the span is over: it returns the count of `c` in the span's
window `bs[o … o + n - 1]`, and leaves memory as it was (`count_call`). The
straight-line steps are `vstep`, which evaluates the span forms with
`veval_tac`; the loop is `vexr_forN` with the count so far as invariant.
-/

namespace Amcc.View
namespace SpanCount

open CSubset Amcc.Logic Amcc.Gen Amcc.Exec

/-- `count`'s body. -/
def countBody : List Stmt := [
  .assign (.var "n") (.spanLen (.rd (.var "s"))),
  .forN "i" (.var "n") (Stmt.block [
    .cond (.bin .eq (.spanAt (.rd (.var "s")) (.rd (.var "i"))) (.rd (.var "c")))
      (.assign (.var "k") (.bin .add (.rd (.var "k")) (.lit (.u32 1)))) .skip]),
  .ret (some (.rd (.var "k")))]

/-- `uint32_t count(amcc_span s, uint8_t c)`. -/
def countFun : FunDef :=
  { name := "count", params := [("s", .span), ("c", .scalar .u8)], ret := some (.scalar .u32),
    locals := [LocalDef.zeroed "k" .u32, LocalDef.zeroed "i" .u32, LocalDef.zeroed "n" .u32],
    body := Stmt.block countBody }

/-- `count`'s frame. -/
def frame (sv : Value) (c : UInt8) (k i n : Value) : Env :=
  [("s", sv), ("c", .u8 c), ("k", k), ("i", i), ("n", n)]

/-- How many of the first `i` bytes of the window from `o` are `b`. -/
def cnt (bs : List UInt8) (o i : Nat) (b : UInt8) : Nat := ((bs.drop o).take i).count b

theorem cnt_succ (bs : List UInt8) (o i : Nat) (b : UInt8) (h : o + i < bs.length) :
    cnt bs o (i + 1) b = cnt bs o i b + (if byteAt bs (o + i) = b then 1 else 0) := by
  unfold cnt byteAt
  rw [List.take_add_one, List.count_append]
  simp only [List.getElem?_drop, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h,
    Option.toList_some, Option.getD_some]
  by_cases e : bs[o + i] = b <;> simp [e]

theorem frame_set_i (sv : Value) (c : UInt8) (k i n i' : Value) :
    (frame sv c k i n).set "i" i' = frame sv c k i' n := rfl
theorem frame_set_n (sv : Value) (c : UInt8) (k i n n' : Value) :
    (frame sv c k i n).set "n" n' = frame sv c k i n' := rfl
theorem frame_set_k (sv : Value) (c : UInt8) (k i n k' : Value) :
    (frame sv c k i n).set "k" k' = frame sv c k' i n := rfl

variable {p q : Program} {V : VSch p} {cl : Cl} {s : State V.np V.ni}

/-- **`count`, on the database**: over a span inside an array holding `bs`,
it returns the number of `b`s in the window. -/
theorem count_spec {P : Path} {bs : List UInt8} {o n : Nat} {b : UInt8} (i0 n0 : Value)
    (hB : V.VBytes s P bs) (hin : o + n ≤ bs.length) (hn : n < 4294967296) :
    V.VExR q cl countBody s (frame (.span P o n) b (.u32 0) i0 n0)
      (fun _ r => outV r = some (.u32 (UInt32.ofNat (cnt bs o n b)))) := by
  unfold countBody
  -- `n = (s).n;`: `vstep`, `veval_tac` takes the span's length.
  vstep
  rw [frame_set_n]
  have hb : ∀ m, V.Abs m s → evalIndex (m.toStore (frame (.span P o n) b (.u32 0) i0
      (.u32 (UInt32.ofNat n)))) (.var "n") = .ok n := fun _ _ => by
    show (Except.ok (UInt32.ofNat n).toNat : Except Err Nat) = .ok n
    rw [UInt32.toNat_ofNat_of_lt' hn]
  refine vexr_forN (n := n) hb
    (fun i loc => ∃ iV, loc = frame (.span P o n) b (.u32 (UInt32.ofNat (cnt bs o i b))) iV
      (.u32 (UInt32.ofNat n)))
    ⟨i0, by simp [cnt, frame]⟩ (fun i loc hi ⟨iV, hloc⟩ => ?_) (fun loc ⟨iV, hloc⟩ => ?_)
  · subst hloc
    rw [frame_set_i]
    have hii : (UInt32.ofNat i).toNat = i :=
      UInt32.toNat_ofNat_of_lt' (show i < 4294967296 by omega)
    have hi' : (UInt32.ofNat i).toNat < n := by omega
    have hlt : o + (UInt32.ofNat i).toNat < bs.length := by omega
    have hc := cnt_succ bs o i b (by omega)
    by_cases hbyte : byteAt bs (o + i) = b
    · -- The byte is `b`: `k` goes up by one.
      vstep
      vstep
      rw [frame_set_k]
      refine vexr_nil ⟨rfl, .u32 (UInt32.ofNat i), ?_⟩
      rw [hc, if_pos hbyte, UInt32.ofNat_add]
      rfl
    · -- It is not: nothing changes.
      vstep
      vstep
      refine vexr_nil ⟨rfl, .u32 (UInt32.ofNat i), ?_⟩
      rw [hc, if_neg hbyte, Nat.add_zero]
  · subst hloc
    rw [frame_set_i]
    exact vexr_ret (veval_var rfl) rfl

/-- **`count`, as a call**: it returns the count and changes no memory. -/
theorem count_call {d : Nat} {m : Mem} {P : Path} {bs : List UInt8} {o n : Nat} {b : UInt8}
    (hlk : lookupFun q "count" = .ok countFun) (hB : V.VBytes s P bs)
    (hin : o + n ≤ bs.length) (hn : n < 4294967296) (hA : V.Abs m s) :
    callAt q d m "count" [.span P o n, .u8 b]
      = .ok (m, some (.u32 (UInt32.ofNat (cnt bs o n b)))) :=
  vcallR (fr := frame (.span P o n) b (.u32 0) (.u32 0) (.u32 0)) hlk (fun _ => rfl) rfl
    (count_spec _ _ hB hin hn) hA

end SpanCount
end Amcc.View
