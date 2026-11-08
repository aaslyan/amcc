import Amcc.Gen.Msgs
import Amcc.Gen.SsimPrint
import Amcc.Gen.FconstProof

/-!
# Length-framed messages' call specifications (card `t6c`)

The length field of the message at `o` holds `n` (`Lf.Holds`), the record's
own one `k`. Bottom-up:

* `ev_present`: the emitted test is `present g op n k`, the integer
  inequalities of `amc`'s `Get`, evaluated without overflow;
* `len_spec`: `GetMsgLength` returns `n * S - E` modulo `2^32`;
* `get_spec`: `Get` returns the record's path when `present`, else `NULL`;
  memory unchanged;
* `print_spec`: `Print` writes the record's line (`SsimPrint.print_spec`) when
  `present`, and returns its length; `0` and nothing written when not;
* `read_spec`: `ReadStrptrMaybe` reads the record (`SsimProof.readStrptr_spec`)
  and, on success, sets the length field to `cover`, which makes the record
  present (`read_present`).
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.Msgs

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen Amcc.Gen.MemStep

/-- A value of a length field's type. -/
def lenV : ScalarTy → Nat → Value
  | .u8, n => .u8 n.toUInt8
  | .u32, n => .u32 n.toUInt32
  | .u64, n => .u64 n.toUInt64
  | .bool, n => .bool (n != 0)

/-- The length field of the object at `q` holds `n`. -/
def Lf.Holds (l : Lf) (m : Mem) (q : Path) (n : Nat) : Prop :=
  rdP m q l.fld = some (lenV l.ty n) ∧ n < 2 ^ l.bits

theorem Lf.ok_facts {l : Lf} (h : l.ok = true) :
    (l.ty = .u8 ∨ l.ty = .u32) ∧ 1 ≤ l.scale ∧ l.scale < 65536 ∧ l.ep < 65536 ∧ l.en < 65536 := by
  simp only [Lf.ok, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem Lf.bits_le {l : Lf} (h : l.ok = true) : l.bits ≤ 32 := by
  rcases (Lf.ok_facts h).1 with e | e <;> simp [Lf.bits, e, Dmmeta.bitfldBits]

/-! ## Arithmetic on `uint64_t` -/

theorem u64_ofNat_toNat {a : Nat} (h : a < 2 ^ 64) : (UInt64.ofNat a).toNat = a := by
  simp only [UInt64.toNat_ofNat']; omega

theorem u64_add_ofNat {a b : Nat} (h : a + b < 2 ^ 64) :
    UInt64.ofNat a + UInt64.ofNat b = UInt64.ofNat (a + b) := by
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat']
  omega

theorem u64_mul_ofNat {a b : Nat} (h : a * b < 2 ^ 64) :
    UInt64.ofNat a * UInt64.ofNat b = UInt64.ofNat (a * b) := by
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_mul, UInt64.toNat_ofNat']
  have ha : a ≤ a * b ∨ b = 0 := by
    rcases Nat.eq_zero_or_pos b with hb | hb
    · exact Or.inr hb
    · exact Or.inl (Nat.le_mul_of_pos_right a hb)
  rcases ha with ha | rfl
  · have hb : b ≤ a * b ∨ a = 0 := by
      rcases Nat.eq_zero_or_pos a with h0 | h0
      · exact Or.inr h0
      · exact Or.inl (Nat.le_mul_of_pos_left b h0)
    rcases hb with hb | rfl
    · rw [Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]
    · simp
  · simp

theorem u64_le_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (UInt64.ofNat a ≤ UInt64.ofNat b) = (a ≤ b) := by
  apply propext
  rw [UInt64.le_iff_toNat_le, u64_ofNat_toNat ha, u64_ofNat_toNat hb]

/-- A length field, widened: `(uint64_t)b.f * S`. -/
theorem ev_wide {m : Mem} {loc : Env} {l : Lf} (hl : l.ok = true) {b : LVal} {n : Nat}
    (he : ME m loc (.rd (.fld b l.fld)) (lenV l.ty n)) (hn : n < 2 ^ l.bits) :
    ME m loc (l.wide b) (.u64 (UInt64.ofNat (n * l.scale))) := by
  obtain ⟨ht, h1, h2, -, -⟩ := Lf.ok_facts hl
  have hb := Lf.bits_le hl
  have hnb : n < 2 ^ 32 := Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) hb)
  have hns : n * l.scale < 2 ^ 64 := by
    have : n * l.scale < 2 ^ 32 * 65536 := Nat.mul_lt_mul_of_lt_of_lt hnb h2
    omega
  have hc : ME m loc (.cast .u64 (.rd (.fld b l.fld))) (.u64 (UInt64.ofNat n)) := by
    refine me_cast he ?_
    rcases ht with e | e <;> rw [e] <;> simp only [lenV, evalCast] <;>
      congr 2 <;> apply UInt64.toNat_inj.mp <;>
      simp only [Lf.bits, e, Dmmeta.bitfldBits] at hn <;>
      simp [Nat.toUInt8, Nat.toUInt32, UInt8.toNat_toUInt64, UInt32.toNat_toUInt64] <;> omega
  refine me_bin (by decide) (by decide) hc rfl ?_
  simp only [evalBin, Nat.toUInt64]
  rw [u64_mul_ofNat hns]

theorem ext_parts (e : Int) : (e.toNat : Int) - ((-e).toNat : Int) = e := by omega

/-- `A ≤ W + B` on `uint64_t`, all three in range. -/
theorem ev_le_add {m : Mem} {loc : Env} {a b : Expr} {A W B : Nat}
    (ha : ME m loc a (.u64 (UInt64.ofNat A))) (hw : ME m loc b (.u64 (UInt64.ofNat W)))
    (hA : A < 2 ^ 64) (hWB : W + B < 2 ^ 64) :
    ME m loc (le a (add b (u64l B))) (.bool (decide (A ≤ W + B))) := by
  have hs : ME m loc (add b (u64l B)) (.u64 (UInt64.ofNat (W + B))) := by
    refine me_bin (by decide) (by decide) hw rfl ?_
    simp only [evalBin, Nat.toUInt64]; rw [u64_add_ofNat hWB]
  refine me_bin (by decide) (by decide) ha hs ?_
  simp only [evalBin, u64_le_ofNat hA hWB]

/-- `a.f.g`, two fields deep from a pointer local. -/
theorem ev_pq2 {m : Mem} {loc : Env} {x f g : Ident} {q : Path} {v w : Value}
    (hx : loc.get? x = some (.ptr q)) (hf : readMem m (fldPath q f) = some v)
    (hg : rdP m (fldPath q f) g = some w) :
    ME m loc (.rd (.fld (.fld (.deref x) f) g)) w := by
  have h1 := Amcc.Gen.Smallstr.resolve_rowFld (σ := m.toStore loc) (x := x) (f := f) (q := q)
    (by simpa [Store.getLocal, Mem.toStore] using hx) (readPath_of_readMem hf)
  have hr : (m.toStore loc).readPath (fldPath (fldPath q f) g) = some w := readPath_of_readMem hg
  have h2 : CSubset.resolve (m.toStore loc) (.fld (.fld (.deref x) f) g) = .ok (.glb (fldPath (fldPath q f) g)) := by
    rw [CSubset.resolve, h1]
    simp only [bind, Except.bind]
    simp only [fldPath] at hr ⊢
    rw [hr]
  unfold ME
  simp only [evalExpr, h2, bind, Except.bind, readLoc]
  simp only [fldPath] at hr ⊢
  rw [hr]

theorem ev_add_lit {m : Mem} {loc : Env} {b : Expr} {W B : Nat}
    (hw : ME m loc b (.u64 (UInt64.ofNat W))) (h : W + B < 2 ^ 64) :
    ME m loc (add b (u64l B)) (.u64 (UInt64.ofNat (W + B))) := by
  refine me_bin (by decide) (by decide) hw rfl ?_
  simp only [evalBin, Nat.toUInt64]; rw [u64_add_ofNat h]

theorem ev_le64 {m : Mem} {loc : Env} {a b : Expr} {A B : Nat}
    (ha : ME m loc a (.u64 (UInt64.ofNat A))) (hb : ME m loc b (.u64 (UInt64.ofNat B)))
    (hA : A < 2 ^ 64) (hB : B < 2 ^ 64) :
    ME m loc (le a b) (.bool (decide (A ≤ B))) := by
  refine me_bin (by decide) (by decide) ha hb ?_
  simp only [evalBin, u64_le_ofNat hA hB]

theorem ev_lit64 {m : Mem} {loc : Env} (A : Nat) : ME m loc (u64l A) (.u64 (UInt64.ofNat A)) := rfl

theorem Mg.ok_facts {g : Mg} (h : g.ok = true) : g.len.ok = true ∧ g.hdr < 1048576 := by
  simp only [Mg.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2⟩

theorem Mg.ok_op {g : Mg} (h : g.ok = true) {op : Op} (hop : g.opt = some op) :
    op.size < 1048576 ∧ (∀ cl, op.clen = some cl → cl.ok = true) ∧
      g.len.cover (g.hdr + op.size) < 2 ^ g.len.bits ∧ op.fld ≠ g.len.fld := by
  simp only [Mg.ok, hop, Op.ok, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  refine ⟨h.2.1.1.1, fun cl hc => ?_, h.2.1.2, h.2.2⟩
  have := h.2.1.1.2
  rw [hc] at this
  exact this

theorem Lf.wide_lt {l : Lf} (hl : l.ok = true) {n : Nat} (hn : n < 2 ^ l.bits) : n * l.scale < 2 ^ 48 := by
  obtain ⟨-, -, h2, -, -⟩ := Lf.ok_facts hl
  have hnb : n < 2 ^ 32 := Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (Lf.bits_le hl))
  have : n * l.scale < 2 ^ 32 * 65536 := Nat.mul_lt_mul_of_lt_of_lt hnb h2
  omega

/-- **The emitted test is `present`**: the row at `o` holds length value
`n`, its record (at `o.f`) length value `k` when it has a length field. -/
theorem ev_present {g : Mg} (hv : g.Valid) {op : Op} (hop : g.opt = some op)
    {m : Mem} {loc : Env} {o : Path} {n k : Nat} {v : Value} (hx : loc.get? "row" = some (.ptr o))
    (hn : g.len.Holds m o n) (hs : readMem m (fldPath o op.fld) = some v)
    (hk : ∀ cl, op.clen = some cl → cl.Holds m (fldPath o op.fld) k) :
    ME m loc (presentE g op) (.bool (present g op n k)) := by
  obtain ⟨hl, hH⟩ := Mg.ok_facts hv
  obtain ⟨hS, hcl, -, -⟩ := Mg.ok_op hv hop
  obtain ⟨-, -, -, hep, hen⟩ := Lf.ok_facts hl
  have hW := ev_wide (loc := loc) hl (b := rowL) (ev_pq hx hn.1) hn.2
  have hWl := Lf.wide_lt hl hn.2
  have hE := ext_parts g.len.extra
  have hbase := ev_le64 (ev_lit64 (m := m) (loc := loc) (g.hdr + op.size + g.len.ep))
    (ev_add_lit hW (B := g.len.en) (by omega)) (by omega) (by omega)
  have eA : decide ((g.hdr + op.size : Int) ≤ g.len.total n)
      = decide (g.hdr + op.size + g.len.ep ≤ n * g.len.scale + g.len.en) := by
    apply decide_eq_decide.mpr
    simp only [Lf.total, Lf.ep, Lf.en] at hE ⊢
    simp only [Int.natCast_add, Int.natCast_mul] at *; omega
  unfold presentE present
  cases hc : op.clen with
  | none =>
    simp only [Bool.and_true]
    rw [eA]; exact hbase
  | some cl =>
    simp only
    have hcl' := hcl cl hc
    obtain ⟨-, -, -, hcep, hcen⟩ := Lf.ok_facts hcl'
    have hkk := hk cl hc
    have hC := ev_wide (loc := loc) hcl' (b := op.lv) (ev_pq2 hx hs hkk.1) hkk.2
    have hCl := Lf.wide_lt hcl' hkk.2
    have hE' := ext_parts cl.extra
    have h2 := ev_le64 (ev_lit64 (m := m) (loc := loc) (op.size + cl.ep))
      (ev_add_lit hC (B := cl.en) (by omega)) (by omega) (by omega)
    have h3 := ev_le64 (ev_add_lit hC (B := g.hdr + cl.en + g.len.ep) (by omega))
      (ev_add_lit hW (B := g.len.en + cl.ep) (by omega)) (by omega) (by omega)
    have eB : decide ((op.size : Int) ≤ cl.total k) = decide (op.size + cl.ep ≤ k * cl.scale + cl.en) := by
      apply decide_eq_decide.mpr
      simp only [Lf.total, Lf.ep, Lf.en] at hE' ⊢
      simp only [Int.natCast_add, Int.natCast_mul] at *; omega
    have eC : decide ((g.hdr : Int) + cl.total k ≤ g.len.total n)
        = decide (k * cl.scale + (g.hdr + cl.en + g.len.ep) ≤ n * g.len.scale + (g.len.en + cl.ep)) := by
      apply decide_eq_decide.mpr
      simp only [Lf.total, Lf.ep, Lf.en] at hE hE' ⊢
      simp only [Int.natCast_add, Int.natCast_mul] at *; omega
    rw [eA, eB, eC]
    exact me_land hbase (me_land h2 h3)

/-! ## `GetMsgLength`, `Get` -/

/-- The message's length, `n * S - E`, as `uint32_t` (two's complement). -/
def Lf.len32 (l : Lf) (n : Nat) : UInt32 := UInt32.ofNat ((l.total n % 4294967296).toNat)

theorem ev_len32 {m : Mem} {loc : Env} {l : Lf} (hl : l.ok = true) {b : LVal} {n : Nat}
    (he : ME m loc (.rd (.fld b l.fld)) (lenV l.ty n)) (hn : n < 2 ^ l.bits) :
    ME m loc (let x := Expr.bin .mul (.cast .u32 (.rd (.fld b l.fld))) (u32l l.scale)
      if 0 ≤ l.extra then sub x (u32l l.ep) else add x (u32l l.en)) (.u32 (l.len32 n)) := by
  obtain ⟨ht, h1, h2, h3, h4⟩ := Lf.ok_facts hl
  have hb := Lf.bits_le hl
  have hnb : n < 2 ^ 32 := Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) hb)
  have hc : ME m loc (.cast .u32 (.rd (.fld b l.fld))) (.u32 (UInt32.ofNat n)) := by
    refine me_cast he ?_
    rcases ht with e | e <;> rw [e] <;> simp only [lenV, evalCast] <;>
      congr 2 <;> apply UInt32.toNat_inj.mp <;>
      simp only [Lf.bits, e, Dmmeta.bitfldBits] at hn <;>
      simp [Nat.toUInt8, Nat.toUInt32, UInt8.toNat_toUInt32] <;> omega
  have hx : ME m loc (Expr.bin .mul (.cast .u32 (.rd (.fld b l.fld))) (u32l l.scale))
      (.u32 (UInt32.ofNat n * UInt32.ofNat l.scale)) :=
    me_bin (by decide) (by decide) hc rfl rfl
  have hE := ext_parts l.extra
  simp only
  by_cases h0 : 0 ≤ l.extra
  · rw [if_pos h0]
    refine me_bin (by decide) (by decide) hx rfl ?_
    simp only [evalBin, Lf.len32, Nat.toUInt32]
    congr 2
    apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_sub, UInt32.toNat_mul, UInt32.toNat_ofNat', Lf.total, Lf.ep, Lf.en] at hE ⊢
    have hen : (-l.extra).toNat = 0 := by omega
    rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 32), Nat.mod_eq_of_lt (by omega : l.scale < 2 ^ 32),
      ← Int.natCast_mul]
    have hNl : n * l.scale < 2 ^ 48 := Lf.wide_lt hl hn
    generalize n * l.scale = N at *
    omega
  · rw [if_neg h0]
    refine me_bin (by decide) (by decide) hx rfl ?_
    simp only [evalBin, Lf.len32, Nat.toUInt32]
    congr 2
    apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_add, UInt32.toNat_mul, UInt32.toNat_ofNat', Lf.total, Lf.ep, Lf.en] at hE ⊢
    have hep : l.extra.toNat = 0 := by omega
    rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 32), Nat.mod_eq_of_lt (by omega : l.scale < 2 ^ 32),
      ← Int.natCast_mul]
    have hNl : n * l.scale < 2 ^ 48 := Lf.wide_lt hl hn
    generalize n * l.scale = N at *
    omega

/-- **`GetMsgLength(row)`**: `n * S - E` as `uint32_t`; memory unchanged. -/
theorem len_spec {p : Program} {g : Mg} (hv : g.Valid) (hlk : lookupFun p g.lenFn = .ok (lenDef g))
    {m : Mem} {o : Path} {n : Nat} (hn : g.len.Holds m o n) (d : Nat) :
    callAt p d m g.lenFn [.ptr o] = .ok (m, some (.u32 (g.len.len32 n))) :=
  callAt_val hlk rfl rfl (ex_ret (x_ret_some (ev_len32 (Mg.ok_facts hv).1 (ev_pq rfl hn.1) hn.2)) ⟨rfl, rfl⟩)

/-- **`Get(row)`**: the record's path when `present`, else `NULL`; memory
unchanged. -/
theorem get_spec {p : Program} {g : Mg} (hv : g.Valid) {op : Op} (hop : g.opt = some op)
    (hlk : lookupFun p (g.fn op "Get") = .ok (getDef g op))
    {m : Mem} {o : Path} {n k : Nat} {v : Value}
    (hn : g.len.Holds m o n) (hs : readMem m (fldPath o op.fld) = some v)
    (hk : ∀ cl, op.clen = some cl → cl.Holds m (fldPath o op.fld) k) (d : Nat) :
    callAt p d m (g.fn op "Get") [.ptr o] =
      .ok (m, some (if present g op n k then .ptr (fldPath o op.fld) else .null)) := by
  refine callAt_val hlk rfl rfl (ex_ret (x_ret_some ?_) ⟨rfl, rfl⟩)
  have hP := ev_present (loc := [("row", .ptr o)]) hv hop rfl hn hs hk
  rw [Amcc.Gen.Smallstr.ev_cond hP]
  cases present g op n k
  · rfl
  · have h1 := Amcc.Gen.Smallstr.resolve_rowFld (σ := m.toStore [("row", .ptr o)]) (x := "row") (f := op.fld)
      (q := o) rfl (readPath_of_readMem hs)
    simp only [if_true, evalExpr, Op.lv, rowL, h1, bind, Except.bind]

/-! ## `Print`, `ReadStrptrMaybe` -/

open Amcc.Gen.SsimModel (printLine readLine Row)
open Amcc.Gen.SsimProof (RowRep RowFoot Readers Distinct fldPath_apart FldRep_frame readMem_keep)
open Amcc.Gen.SpanLib (win)
open Amcc.Gen.SsimLib (wr)

/-- **`Print(row, out)`**: when the record is there (`present`), its line
written from the start of the array at `Q` (`C_Print`) and its length
returned; `0`, nothing written, when not. Only `Q` is written. -/
theorem print_spec {p : Program} {g : Mg} (hv : g.Valid) {op : Op} (hop : g.opt = some op)
    (hlk : lookupFun p (g.fn op "Print") = .ok (printDef g op))
    (hP : Amcc.Gen.SsimPrint.Printers p) {tag : List UInt8} {fs : List Templates.Ssim.Fld}
    (hlkC : lookupFun p (Templates.Ssim.names op.arg).print = .ok (Templates.Ssim.printDef op.arg tag fs))
    {m : Mem} {o : Path} {n k : Nat} {v : Value} {r : Row}
    (hn : g.len.Holds m o n) (hs : readMem m (fldPath o op.fld) = some v)
    (hk : ∀ cl, op.clen = some cl → cl.Holds m (fldPath o op.fld) k)
    (hR : RowRep fs m (fldPath o op.fld) r)
    {Q : Path} {bs : List UInt8} (hQ : readMem m Q = some (.arr (bs.map .u8))) (hbl : bs.length < 4294967296)
    (hap : o.overlaps Q = false) (hfit : ∀ l, printLine tag fs r = some l → l.length ≤ bs.length) (d : Nat) :
    ∃ m', callAt p (d + 3) m (g.fn op "Print") [.ptr o, .ptr Q]
        = .ok (m', some (.u32 (if present g op n k
            then UInt32.ofNat (((printLine tag fs r).map List.length).getD 0) else 0))) ∧
      (present g op n k = true → ∀ l, printLine tag fs r = some l → readMem m' Q = some (.arr ((wr bs 0 l).map .u8))) ∧
      PWrites (· = Q) m m' := by
  obtain ⟨m', rv, hc, h1⟩ := callAt_ex (d := d + 3) (m := m) (args := [.ptr o, .ptr Q])
    (fr := [("row", .ptr o), ("out", .ptr Q), ("_r", .u32 0)])
    (R := fun m' rv => rv = some (.u32 (if present g op n k
            then UInt32.ofNat (((printLine tag fs r).map List.length).getD 0) else 0)) ∧
      (present g op n k = true → ∀ l, printLine tag fs r = some l → readMem m' Q = some (.arr ((wr bs 0 l).map .u8))) ∧
      PWrites (· = Q) m m') hlk rfl rfl (by
    have hPr := ev_present (loc := [("row", .ptr o), ("out", .ptr Q), ("_r", .u32 0)]) hv hop rfl hn hs hk
    simp only [printDef]
    refine ex_when hPr ?_
    cases hpr : present g op n k
    · simp only [if_false, List.nil_append, Bool.false_eq_true]
      exact ex_ret (x_ret_some (ev_var rfl)) ⟨rfl, fun h => absurd h (by simp), PWrites.refl _ _⟩
    · simp only [if_true, List.cons_append, List.nil_append]
      obtain ⟨m1, hc1, hQ1, hW1⟩ := Amcc.Gen.SsimPrint.print_spec hP (d := d) hlkC hR hQ hbl
        (fldPath_apart hap op.fld) hfit
      have h1 := Amcc.Gen.Smallstr.resolve_rowFld (σ := m.toStore [("row", .ptr o), ("out", .ptr Q), ("_r", .u32 0)])
        (x := "row") (f := op.fld) (q := o) rfl (readPath_of_readMem hs)
      have ha : evalExpr (m.toStore [("row", .ptr o), ("out", .ptr Q), ("_r", .u32 0)]) (.addr op.lv)
          = .ok (.ptr (fldPath o op.fld)) := by
        simp only [evalExpr, Op.lv, rowL, h1, bind, Except.bind]
      refine ex_call_to (x := "_r") rfl (args2 ha (ev_var rfl)) hc1 ?_
      exact ex_ret (x_ret_some (ev_var rfl)) ⟨rfl, fun _ => hQ1, hW1⟩)
  exact ⟨m', by rw [hc, h1.1], h1.2⟩

theorem cover_ge {S : Nat} (hS : 1 ≤ S) (need : Nat) (E : Int) :
    (need : Int) ≤ ((((need : Int) + E).toNat + S - 1) / S : Nat) * S - E := by
  generalize ht : ((need : Int) + E).toNat = t
  have h1 : (need : Int) + E ≤ t := by omega
  have hd := Nat.div_add_mod (t + S - 1) S
  have hm := Nat.mod_lt (t + S - 1) (by omega : 0 < S)
  have h2 : t ≤ (t + S - 1) / S * S := by
    rw [Nat.mul_comm]; omega
  have h3 : ((t : Nat) : Int) ≤ (((t + S - 1) / S * S : Nat) : Int) := Int.ofNat_le.mpr h2
  rw [Int.natCast_mul] at h3
  omega

/-- `cover` makes the record present: the length it sets covers the header
and the record. -/
theorem read_present {g : Mg} (hv : g.Valid) {op : Op} (hop : g.opt = some op) (hc : op.clen = none) (k : Nat) :
    present g op (g.len.cover (g.hdr + op.size)) k = true := by
  obtain ⟨hl, -⟩ := Mg.ok_facts hv
  obtain ⟨-, h1, -, -, -⟩ := Lf.ok_facts hl
  simp only [present, hc, Bool.and_true, decide_eq_true_eq, Lf.total, Lf.cover]
  have := cover_ge h1 (g.hdr + op.size) g.len.extra
  simp only [Int.natCast_add] at this ⊢
  exact this

/-- **`ReadStrptrMaybe(row, s)`**, `s` the bytes `a … a + n - 1` of the
array at `P` apart from the row: the record read as `C_ReadStrptrMaybe`
reads it (`readLine`), and the answer its success; on success the length
field holds `cover`, which makes the record present (`read_present`), else
it is unchanged. Only the record's fields and the length field are written. -/
theorem read_spec {p : Program} {g : Mg} (hv : g.Valid) {op : Op} (hop : g.opt = some op)
    (hlk : lookupFun p (g.fn op "ReadStrptrMaybe") = .ok (readDef g op))
    {tag : List UInt8} {fs : List Templates.Ssim.Fld} (hQ : Readers p op.arg fs)
    (hlkF : lookupFun p (Templates.Ssim.names op.arg).readField = .ok (Templates.Ssim.readFieldDef op.arg fs))
    (hlkR : lookupFun p (Templates.Ssim.names op.arg).readStrptr = .ok (Templates.Ssim.readStrptrDef op.arg tag fs))
    (hinit : ∀ f ∈ fs, ∀ N, f.kind = .str N → lookupFun p (Templates.Smallstr.names op.arg f.c).init
      = .ok (Templates.Smallstr.initDef (Templates.Smallstr.names op.arg f.c) op.arg))
    (hD : Distinct fs) (htag : tag.length < 4294967296)
    {m : Mem} {o : Path} {n : Nat} {v : Value} {r : Row} (hn : g.len.Holds m o n)
    (hs : readMem m (fldPath o op.fld) = some v) (hR : RowRep fs m (fldPath o op.fld) r)
    {P : Path} {bs : List UInt8} {a len : Nat} (hB : readMem m P = some (.arr (bs.map .u8)))
    (hin : a + len ≤ bs.length) (hlen : len < 4294967296) (hap : o.overlaps P = false) (d : Nat) :
    ∃ m', callAt p (d + 4) m (g.fn op "ReadStrptrMaybe") [.ptr o, .span P a len]
        = .ok (m', some (.bool (readLine tag fs (win bs a len) r).1)) ∧
      RowRep fs m' (fldPath o op.fld) (readLine tag fs (win bs a len) r).2 ∧
      g.len.Holds m' o (if (readLine tag fs (win bs a len) r).1 then g.len.cover (g.hdr + op.size) else n) ∧
      PWrites (fun q => RowFoot fs (fldPath o op.fld) q ∨ q = fldPath o g.len.fld) m m' := by
  obtain ⟨-, -, hcov, hne⟩ := Mg.ok_op hv hop
  have hap' := fldPath_apart hap op.fld
  have hsep : (fldPath o op.fld).overlaps (fldPath o g.len.fld) = false := CSubset.fldPath_ne_disjoint hne
  obtain ⟨m', rv, hc, h1⟩ := callAt_ex (d := d + 4) (m := m) (args := [.ptr o, .span P a len])
    (fr := [("row", .ptr o), ("s", .span P a len), ("_ok", .bool false)])
    (R := fun m' rv => rv = some (.bool (readLine tag fs (win bs a len) r).1) ∧
      RowRep fs m' (fldPath o op.fld) (readLine tag fs (win bs a len) r).2 ∧
      g.len.Holds m' o (if (readLine tag fs (win bs a len) r).1 then g.len.cover (g.hdr + op.size) else n) ∧
      PWrites (fun q => RowFoot fs (fldPath o op.fld) q ∨ q = fldPath o g.len.fld) m m') hlk rfl rfl (by
    obtain ⟨m1, hc1, hR1, hW1⟩ := Amcc.Gen.SsimProof.readStrptr_spec (d := d) hQ hlkF hlkR hinit hD htag hR hB hin hlen hap'
    have hL1 : rdP m1 o g.len.fld = some (lenV g.len.ty n) := readMem_keep hsep hW1 hn.1
    have h1 := Amcc.Gen.Smallstr.resolve_rowFld (σ := m.toStore [("row", .ptr o), ("s", .span P a len), ("_ok", .bool false)])
      (x := "row") (f := op.fld) (q := o) rfl (readPath_of_readMem hs)
    have ha : evalExpr (m.toStore [("row", .ptr o), ("s", .span P a len), ("_ok", .bool false)]) (.addr op.lv)
        = .ok (.ptr (fldPath o op.fld)) := by
      simp only [evalExpr, Op.lv, rowL, h1, bind, Except.bind]
    refine ex_call_to (x := "_ok") rfl (args2 ha (ev_var rfl)) hc1 ?_
    refine ex_when (ev_var rfl) ?_
    have hW1' : PWrites (fun q => RowFoot fs (fldPath o op.fld) q ∨ q = fldPath o g.len.fld) m m1 :=
      PWrites.mono (fun _ h => Or.inl h) hW1
    cases hb : (readLine tag fs (win bs a len) r).1
    · simp only [if_false, List.nil_append, Bool.false_eq_true]
      exact ex_ret (x_ret_some (ev_var rfl)) ⟨rfl, hR1, ⟨hL1, hn.2⟩, hW1'⟩
    · simp only [if_true, List.cons_append, List.nil_append]
      refine ex_cons (x_set_pq (x := "row") rfl hL1 (Amcc.Gen.Fconst.ev_litOf _ _)) ?_
      refine ex_ret (x_ret_some (ev_var rfl)) ⟨rfl, ?_, ⟨?_, hcov⟩, ?_⟩
      · simp only [Mem.toStore_toMem]
        have hW2 : PWrites (· = fldPath o g.len.fld) m1 (wrP m1 o g.len.fld (Amcc.Gen.Fconst.enc g.len.ty
            (g.len.cover (g.hdr + op.size)))) :=
          (PWrites.refl (fun q => q = fldPath o g.len.fld) m1).wrP (q := o) (f := g.len.fld) rfl _
        refine ⟨hR1.1, fun i f w hf hw => FldRep_frame hW2 (fun q hq => ?_) (hR1.2 i f w hf hw)⟩
        subst hq
        rw [CSubset.overlaps_symm, CSubset.overlaps_symm (fldPath o g.len.fld)]
        exact ⟨CSubset.overlaps_ext hsep, CSubset.overlaps_ext hsep⟩
      · simp only [Mem.toStore_toMem]
        have := rdP_wrP_self (m := m1) (q := o) (f := g.len.fld) (by rw [hL1]; rfl)
          (Amcc.Gen.Fconst.enc g.len.ty (g.len.cover (g.hdr + op.size)))
        rw [this]
        obtain ⟨hl, -⟩ := Mg.ok_facts hv
        rcases (Lf.ok_facts hl).1 with e | e <;> rw [e] <;> rfl
      · simp only [Mem.toStore_toMem]
        exact hW1'.trans ((PWrites.refl (fun q => RowFoot fs (fldPath o op.fld) q ∨ q = fldPath o g.len.fld) m1).wrP
          (q := o) (f := g.len.fld) (Or.inr rfl) _))
  exact ⟨m', by rw [hc, h1.1], h1.2⟩

end Amcc.Gen.Msgs
