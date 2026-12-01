import Amcc.View.Str
import Amcc.View.GStoreIx

/-!
# Generic Store — `Smallstr` Operations and String-Keyed `hashFind` (`Amcc.View.GStoreStr`)

Implements `rpascal` `Smallstr` operations on pool rows and unique string-keyed
`Thash.Find` for `Amcc.View.GStore`:

1. `strClear (t : Fin V.np) (f : Ident)` — clears `row.f` to `[]` via `<Elem>_<f>_Init`.
2. `strPush (t : Fin V.np) (f : Ident) (N : Nat)` — appends one byte via `<Elem>_<f>_Add`
   (length rule: clips silently when `|v| = N`, i.e. `Smallstr.addM N v byte`).
3. `strLen (t : Fin V.np) (f : Ident)` — reads `|row.f|` directly from `row->n_<f>`.
4. `strGetByte (t : Fin V.np) (f : Ident)` — reads byte `idx` directly from `row-><f>[idx]`
   (precondition: `idx < |row.f|`).
5. `strEq (t : Fin V.np) (f : Ident)` — compares `a.<f>` and `b.<f>` with a bounded `forN` loop.
6. `hashFindStr` — unique string-keyed `Thash` lookup (`IxMeta.thashStr`) taking a live probe row
   holding the search string and passing `amcc_span_of(key->kf, 0u, (uint32_t)key->n_kf)` to
   `<Owner>_<ix>_Find`. Because `funHasSpan` only inspects parameters and locals, every shim
   here satisfies `shimC17Ok = true` and uses only VLang-compatible ABI types (`int`, `bool`, `h t`).

In addition, direct CSubset span theorems (`strSetSpan_callAt`, `hashFindStr_span_callAt`) lift
`<Elem>_<f>_SetStrptr` (length rule: `src.take N`) and `<Owner>_<ix>_Find` on arbitrary byte spans
directly to `GAbs`.
-/

namespace Amcc.View.GStore

open CSubset Amcc.Logic Amcc.Gen Amcc.Exec Amcc.Gen.MemStep Amcc.View Amcc.View.ExactAlloc
open Amcc.Gen.Tpool (rowP encR)
open Codegen.CRep Codegen.CCompileProof

/-! ## 1. `Smallstr` proof bundle and helper lemmas -/

/-- Proof bundle for one registered `rpascal` `Smallstr` field `(t, f, N)` on pool `t`. -/
structure StrProof {p : Program} (V : VSch p) (t : Fin V.np) (f : Ident) (N : Nat) where
  hsf          : (f, N) ∈ V.strFlds t
  hN256        : N < 256
  hlkInit      : lookupFun p (Templates.Smallstr.names (V.pool t).elem f).init =
    .ok (Templates.Smallstr.initDef (Templates.Smallstr.names (V.pool t).elem f) (V.pool t).elem)
  hlkAdd       : lookupFun p (Templates.Smallstr.names (V.pool t).elem f).add =
    .ok (Templates.Smallstr.addDef (Templates.Smallstr.names (V.pool t).elem f) (V.pool t).elem f N)
  hlkSetStrptr : lookupFun p (Templates.Smallstr.names (V.pool t).elem f).setStrptr =
    .ok (Templates.Smallstr.setStrptrDef (Templates.Smallstr.names (V.pool t).elem f) (V.pool t).elem f N)

/-- Updating only `db.sval` preserves `AryEmpty`. -/
theorem aryEmpty_setSVal {p : Program} (V : VSch p) {db : View.State V.np V.ni}
    (h : AryEmpty V db) (y : Obj) (f : Ident) (v : List UInt8) :
    AryEmpty V (db.setSVal y f v) := h

/-- Updating only `db.sval` preserves `GWf`. -/
theorem gWf_setSVal {p : Program} (V : VSch p) {st : GState V}
    (hwf : GWf V st) (y : Obj) (f : Ident) (v : List UInt8) :
    GWf V { st with db := st.db.setSVal y f v } :=
  ⟨⟨hwf.dbInv.poolOrd, hwf.dbInv.nodup, hwf.dbInv.poolEmpty, hwf.dbInv.ixLive,
    hwf.dbInv.ixUniq, hwf.dbInv.ixEmpty, hwf.dbInv.aryEmpty, hwf.dbInv.aryNoBlk,
    hwf.dbInv.aryPos, hwf.dbInv.aryLe⟩, hwf.ltNext⟩

/-- Frame theorem for `State.setSVal`: only `.sval y f` changes. -/
theorem sameOutside_setSVal {p : Program} (V : VSch p) (st : GState V) (y : Obj) (f : Ident) (v : List UInt8) :
    SameOutside V (fun sl => sl = .sval y f) st { st with db := st.db.setSVal y f v } := by
  intro sl hne
  cases sl with
  | pool _ _ | val _ _ | ix _ _ | ary _ _ | alloc | oracle => rfl
  | sval o g =>
    have hneq : ¬ (o = y ∧ g = f) := fun ⟨h1, h2⟩ => hne (by subst h1; subst h2; rfl)
    simp only [read, State.setSVal_other st.db v hneq]

/-- Length rule for `Smallstr.addM`: appends when below capacity `N`, clips silently at `N`. -/
theorem smallstr_addM_length (N : Nat) (v : List UInt8) (c : UInt8) (hle : v.length ≤ N) :
    (Smallstr.addM N v c).length = min (v.length + 1) N := by
  unfold Smallstr.addM
  split
  · simp; omega
  · omega

/-- Length rule for `Smallstr.setM`: clips any source byte slice to `N`. -/
theorem smallstr_setM_length (N : Nat) (src : List UInt8) :
    (Smallstr.setM N src).length = min src.length N := by
  simp [Smallstr.setM, List.length_take, Nat.min_comm]

private theorem u8_toUInt64_eq_ofNat (b : UInt8) : b.toUInt64 = UInt64.ofNat b.toNat := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change b.toNat = b.toNat % 2 ^ 64
  have hlt : b.toNat < 2 ^ 64 := by have := b.toNat_lt; omega
  exact (Nat.mod_eq_of_lt hlt).symm

/-! ## 2. `strClear` (`<Elem>_<f>_Init`) -/

section StrClear

variable {p : Program} (V : VSch p)

def strClearShimName (t : Fin V.np) (f : Ident) : Ident :=
  s!"gs_{(V.pool t).elem}_{f}_StrClear"

def strClearShim (instTy : Ty) (t : Fin V.np) (f : Ident) : FunDef :=
  { name   := strClearShimName V t f
    params := [("_inst", .ptr instTy), ("row", .ptr (.strct (V.pool t).elem))]
    ret    := none
    locals := []
    body   := .call none (Templates.Smallstr.names (V.pool t).elem f).init [rv "row"] }

theorem strClearShim_c17Ok (instTy : Ty) (t : Fin V.np) (f : Ident) :
    shimC17Ok (strClearShim V instTy t f) = true := by
  simp [shimC17Ok, strClearShim, funHasSpan, stmtLoopOk, stmtIdxOk, exprIdxOk, lvalIdxOk, rv]

def strClear_pre (t : Fin V.np) (f : Ident) (db : View.State V.np V.ni) (mb : Option Nat) : Bool :=
  match mb with
  | some b => (V.allLive db t).contains b && V.writeStrKeyOkB db t f b
  | none   => false

def strClear_run (f : Ident) (st : GState V) (mb : Option Nat) : GState V :=
  match mb with
  | some b => { st with db := st.db.setSVal (.row b) f [] }
  | none   => st

def strClear_spec (f : Ident) (db db' : View.State V.np V.ni) (mb : Option Nat) : Prop :=
  ∃ b, mb = some b ∧ db' = db.setSVal (.row b) f []

def strClear_fp (f : Ident) (mb : Option Nat) : Slot V → Prop :=
  fun sl => ∃ b, mb = some b ∧ sl = .sval (.row b) f

theorem strClear_run_gWf (f : Ident) {st : GState V} (hwf : GWf V st) (mb : Option Nat) :
    GWf V (strClear_run V f st mb) := by
  cases mb with
  | none   => exact hwf
  | some b => exact gWf_setSVal V hwf (.row b) f []

theorem strClear_spec_holds (t : Fin V.np) (f : Ident) (st : GState V) {mb : Option Nat}
    (hpre : strClear_pre V t f st.db mb = true) :
    strClear_spec V f st.db (strClear_run V f st mb).db mb := by
  cases mb with
  | none   => simp [strClear_pre] at hpre
  | some b => exact ⟨b, rfl, rfl⟩

theorem strClear_frame (f : Ident) (st : GState V) (mb : Option Nat) :
    SameOutside V (strClear_fp V f mb) st (strClear_run V f st mb) := by
  cases mb with
  | none   => exact SameOutside.refl _ st
  | some b =>
    intro sl hne
    exact sameOutside_setSVal V st (.row b) f [] sl (fun h => hne ⟨b, rfl, h⟩)

theorem strClear_shim_callAt {q : Program} {instTy : Ty} {t : Fin V.np} {f : Ident} {N : Nat}
    (sp : StrProof V t f N) {m : Mem} {st : GState V} {mb : Option Nat} {instV : Value}
    (hE : ExtOf p q) (hN : V.NamesOk) (hA : GAbs V m st)
    (hlkS : lookupFun q (strClearShimName V t f) = .ok (strClearShim V instTy t f))
    (hpre : strClear_pre V t f st.db mb = true) (d : Nat) :
    ∃ m', callAt q (d + 1) m (strClearShimName V t f) [instV, encR mb] = .ok (m', none) ∧
      GAbs V m' (strClear_run V f st mb) := by
  cases mb with
  | none => simp [strClear_pre] at hpre
  | some b =>
    simp only [strClear_pre, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hpre
    obtain ⟨hb, hok⟩ := hpre
    obtain ⟨F, hAF⟩ := hA.1
    have hkey := V.writeStrKeyOkB_sound hAF hok
    obtain ⟨m', hcP, hAbs', hal, hah, hnx⟩ := str_init_abs hN ⟨F, hAF⟩ hb sp.hsf hkey sp.hlkInit d
    have hcQ := callAt_extOf hE hcP
    refine ⟨m', ?_, hAbs', hal.trans hA.2.1, hah.trans hA.2.2.1, hnx.trans hA.2.2.2.1,
      aryEmpty_setSVal V hA.2.2.2.2 (.row b) f []⟩
    have hfr : buildFrame m (strClearShim V instTy t f) [instV, encR (some b)] =
        .ok [("_inst", instV), ("row", .ptr (rowP b))] := rfl
    simp only [callAt, hlkS, hfr, bind, Except.bind]
    have hbody : (strClearShim V instTy t f).body =
        .call none (Templates.Smallstr.names (V.pool t).elem f).init [rv "row"] := rfl
    rw [hbody, execStmt]
    have hargs : [rv "row"].mapM (evalExpr (m.toStore [("_inst", instV), ("row", .ptr (rowP b))])) =
        .ok [.ptr (rowP b)] := rfl
    rw [x_call_none hargs hcQ]
    rfl

end StrClear

/-! ## 3. `strPush` (`<Elem>_<f>_Add`) -/

section StrPush

variable {p : Program} (V : VSch p)

def strPushShimName (t : Fin V.np) (f : Ident) : Ident :=
  s!"gs_{(V.pool t).elem}_{f}_StrPush"

def strPushShim (instTy : Ty) (t : Fin V.np) (f : Ident) : FunDef :=
  { name   := strPushShimName V t f
    params := [("_inst", .ptr instTy), ("row", .ptr (.strct (V.pool t).elem)), ("c", .scalar .u64)]
    ret    := none
    locals := []
    body   := .call none (Templates.Smallstr.names (V.pool t).elem f).add [rv "row", .cast .u8 (rv "c")] }

theorem strPushShim_c17Ok (instTy : Ty) (t : Fin V.np) (f : Ident) :
    shimC17Ok (strPushShim V instTy t f) = true := by
  simp [shimC17Ok, strPushShim, funHasSpan, stmtLoopOk, stmtIdxOk, exprIdxOk, lvalIdxOk, rv]

def strPush_pre (t : Fin V.np) (f : Ident) (db : View.State V.np V.ni) (mb : Option Nat) (c : Nat) : Bool :=
  match mb with
  | some b => (V.allLive db t).contains b && V.writeStrKeyOkB db t f b && decide (c < 256)
  | none   => false

def strPush_run (f : Ident) (N : Nat) (st : GState V) (mb : Option Nat) (c : Nat) : GState V :=
  match mb with
  | some b => { st with db := st.db.setSVal (.row b) f (Smallstr.addM N (st.db.sval (.row b) f) (UInt8.ofNat c)) }
  | none   => st

def strPush_spec (f : Ident) (N : Nat) (db db' : View.State V.np V.ni) (mb : Option Nat) (c : Nat) : Prop :=
  ∃ b, mb = some b ∧ db' = db.setSVal (.row b) f (Smallstr.addM N (db.sval (.row b) f) (UInt8.ofNat c))

def strPush_fp (f : Ident) (mb : Option Nat) : Slot V → Prop :=
  fun sl => ∃ b, mb = some b ∧ sl = .sval (.row b) f

theorem strPush_run_gWf (f : Ident) (N : Nat) {st : GState V} (hwf : GWf V st) (mb : Option Nat) (c : Nat) :
    GWf V (strPush_run V f N st mb c) := by
  cases mb with
  | none   => exact hwf
  | some b => exact gWf_setSVal V hwf (.row b) f _

theorem strPush_spec_holds (t : Fin V.np) (f : Ident) (N : Nat) (st : GState V) {mb : Option Nat} {c : Nat}
    (hpre : strPush_pre V t f st.db mb c = true) :
    strPush_spec V f N st.db (strPush_run V f N st mb c).db mb c := by
  cases mb with
  | none   => simp [strPush_pre] at hpre
  | some b => exact ⟨b, rfl, rfl⟩

theorem strPush_frame (f : Ident) (N : Nat) (st : GState V) (mb : Option Nat) (c : Nat) :
    SameOutside V (strPush_fp V f mb) st (strPush_run V f N st mb c) := by
  cases mb with
  | none   => exact SameOutside.refl _ st
  | some b =>
    intro sl hne
    exact sameOutside_setSVal V st (.row b) f _ sl (fun h => hne ⟨b, rfl, h⟩)

theorem strPush_shim_callAt {q : Program} {instTy : Ty} {t : Fin V.np} {f : Ident} {N : Nat}
    (sp : StrProof V t f N) {m : Mem} {st : GState V} {mb : Option Nat} {c : Nat} {instV : Value}
    (hE : ExtOf p q) (hN : V.NamesOk) (hA : GAbs V m st)
    (hlkS : lookupFun q (strPushShimName V t f) = .ok (strPushShim V instTy t f))
    (hpre : strPush_pre V t f st.db mb c = true) (d : Nat) :
    ∃ m', callAt q (d + 1) m (strPushShimName V t f) [instV, encR mb, .u64 (UInt64.ofNat c)] = .ok (m', none) ∧
      GAbs V m' (strPush_run V f N st mb c) := by
  cases mb with
  | none => simp [strPush_pre] at hpre
  | some b =>
    simp only [strPush_pre, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hpre
    obtain ⟨⟨hb, hok⟩, hc256⟩ := hpre
    obtain ⟨F, hAF⟩ := hA.1
    have hkey := V.writeStrKeyOkB_sound hAF hok
    have hu8 : (UInt64.ofNat c).toUInt8 = UInt8.ofNat c := by
      apply UInt8.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      change (UInt64.ofNat c).toNat % 2 ^ 8 = c % 2 ^ 8
      have hc64 : c < 2 ^ 64 := by omega
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hc64]
    obtain ⟨m', hcP, hAbs', hal, hah, hnx⟩ :=
      str_add_abs hN ⟨F, hAF⟩ sp.hN256 hb sp.hsf hkey sp.hlkAdd (UInt8.ofNat c) d
    have hcQ := callAt_extOf hE hcP
    refine ⟨m', ?_, hAbs', hal.trans hA.2.1, hah.trans hA.2.2.1, hnx.trans hA.2.2.2.1,
      aryEmpty_setSVal V hA.2.2.2.2 (.row b) f _⟩
    have hfr : buildFrame m (strPushShim V instTy t f) [instV, encR (some b), .u64 (UInt64.ofNat c)] =
        .ok [("_inst", instV), ("row", .ptr (rowP b)), ("c", .u64 (UInt64.ofNat c))] := rfl
    simp only [callAt, hlkS, hfr, bind, Except.bind]
    have hbody : (strPushShim V instTy t f).body =
        .call none (Templates.Smallstr.names (V.pool t).elem f).add [rv "row", .cast .u8 (rv "c")] := rfl
    rw [hbody, execStmt]
    have hargs : [rv "row", .cast .u8 (rv "c")].mapM
        (evalExpr (m.toStore [("_inst", instV), ("row", .ptr (rowP b)), ("c", .u64 (UInt64.ofNat c))])) =
        .ok [.ptr (rowP b), .u8 (UInt8.ofNat c)] := by
      simp [evalExpr, evalCast, hu8, bind, Except.bind, pure, Except.pure, rv, Mem.toStore,
        resolve, readLoc, Store.getLocal, Env.get?]
    rw [x_call_none hargs hcQ]
    rfl

end StrPush

/-! ## 4. `strLen` (direct count-byte read) -/

section StrLen

variable {p : Program} (V : VSch p)

def strLenShimName (t : Fin V.np) (f : Ident) : Ident :=
  s!"gs_{(V.pool t).elem}_{f}_StrLen"

def strLenShim (instTy : Ty) (t : Fin V.np) (f : Ident) : FunDef :=
  { name   := strLenShimName V t f
    params := [("_inst", .ptr instTy), ("row", .ptr (.strct (V.pool t).elem))]
    ret    := some (.scalar .u64)
    locals := []
    body   := .ret (some (.cast .u64 (.rd (.fld (.deref "row") (Smallstr.cntF f))))) }

theorem strLenShim_c17Ok (instTy : Ty) (t : Fin V.np) (f : Ident) :
    shimC17Ok (strLenShim V instTy t f) = true := by
  simp [shimC17Ok, strLenShim, funHasSpan, stmtLoopOk, stmtIdxOk, exprIdxOk, lvalIdxOk]

def strLen_pre (t : Fin V.np) (db : View.State V.np V.ni) (mb : Option Nat) : Bool :=
  match mb with
  | some b => (V.allLive db t).contains b
  | none   => false

def strLen_run (f : Ident) (st : GState V) (mb : Option Nat) : Nat :=
  match mb with
  | some b => (st.db.sval (.row b) f).length
  | none   => 0

def strLen_spec (f : Ident) (db db' : View.State V.np V.ni) (mb : Option Nat) (res : Nat) : Prop :=
  db' = db ∧ ∃ b, mb = some b ∧ res = (db.sval (.row b) f).length

def strLen_fp : Slot V → Prop := fun _ => False

theorem strLen_spec_holds (t : Fin V.np) (f : Ident) (st : GState V) {mb : Option Nat}
    (hpre : strLen_pre V t st.db mb = true) :
    strLen_spec V f st.db st.db mb (strLen_run V f st mb) := by
  cases mb with
  | none   => simp [strLen_pre] at hpre
  | some b => exact ⟨rfl, b, rfl, rfl⟩

theorem strLen_frame (st : GState V) : SameOutside V (strLen_fp V) st st := SameOutside.refl _ _

theorem strLen_shim_callAt {q : Program} {instTy : Ty} {t : Fin V.np} {f : Ident} {N : Nat}
    (sp : StrProof V t f N) {m : Mem} {st : GState V} {mb : Option Nat} {instV : Value}
    (hA : GAbs V m st)
    (hlkS : lookupFun q (strLenShimName V t f) = .ok (strLenShim V instTy t f))
    (hpre : strLen_pre V t st.db mb = true) (d : Nat) :
    callAt q d m (strLenShimName V t f) [instV, encR mb] =
      .ok (m, some (.u64 (UInt64.ofNat (strLen_run V f st mb)))) := by
  cases mb with
  | none => simp [strLen_pre] at hpre
  | some b =>
    simp only [strLen_pre, List.contains_eq_mem, decide_eq_true_eq] at hpre
    obtain ⟨hC, hle⟩ := str_cnt_read hA.1 hpre sp.hsf
    have hlt256 : (st.db.sval (.row b) f).length < 256 := Nat.lt_of_le_of_lt hle sp.hN256
    have hu64 : (st.db.sval (.row b) f).length.toUInt8.toUInt64 = UInt64.ofNat (st.db.sval (.row b) f).length := by
      rw [u8_toUInt64_eq_ofNat]
      congr 1
      simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlt256]
    have hfr : buildFrame m (strLenShim V instTy t f) [instV, encR (some b)] =
        .ok [("_inst", instV), ("row", .ptr (rowP b))] := rfl
    have hev : evalExpr (m.toStore [("_inst", instV), ("row", .ptr (rowP b))])
        (.cast .u64 (.rd (.fld (.deref "row") (Smallstr.cntF f)))) =
        .ok (.u64 (UInt64.ofNat (st.db.sval (.row b) f).length)) := by
      rw [Smallstr.ev_cast (ev_pq (x := "row") rfl hC)]
      simp [evalCast, hu64]
    exact callAt_ret_read hlkS hfr rfl hev d

end StrLen

/-! ## 5. `strGetByte` (direct indexed byte read) -/

section StrGetByte

variable {p : Program} (V : VSch p)

def strGetByteShimName (t : Fin V.np) (f : Ident) : Ident :=
  s!"gs_{(V.pool t).elem}_{f}_StrGetByte"

def strGetByteShim (instTy : Ty) (t : Fin V.np) (f : Ident) : FunDef :=
  { name   := strGetByteShimName V t f
    params := [("_inst", .ptr instTy), ("row", .ptr (.strct (V.pool t).elem)), ("idx", .scalar .u64)]
    ret    := some (.scalar .u64)
    locals := [u32L "_i"]
    body   := .seq
      (.assign (.var "_i") (.cast .u32 (rv "idx")))
      (.ret (some (.cast .u64 (.rd (.idx (.fld (.deref "row") f) (.var "_i")))))) }

theorem strGetByteShim_c17Ok (instTy : Ty) (t : Fin V.np) (f : Ident) :
    shimC17Ok (strGetByteShim V instTy t f) = true := by
  simp [shimC17Ok, strGetByteShim, funHasSpan, u32L, LocalDef.zeroed, stmtLoopOk, stmtIdxOk,
    exprIdxOk, lvalIdxOk, rv]

def strGetByte_pre (t : Fin V.np) (f : Ident) (db : View.State V.np V.ni) (mb : Option Nat) (idx : Nat) : Bool :=
  match mb with
  | some b => (V.allLive db t).contains b && decide (idx < (db.sval (.row b) f).length)
  | none   => false

def strGetByte_run (f : Ident) (st : GState V) (mb : Option Nat) (idx : Nat) : Nat :=
  match mb with
  | some b => ((st.db.sval (.row b) f).getD idx 0).toNat
  | none   => 0

def strGetByte_spec (f : Ident) (db db' : View.State V.np V.ni) (mb : Option Nat) (idx : Nat) (res : Nat) : Prop :=
  db' = db ∧ ∃ b, mb = some b ∧ idx < (db.sval (.row b) f).length ∧
    res = ((db.sval (.row b) f).getD idx 0).toNat

def strGetByte_fp : Slot V → Prop := fun _ => False

theorem strGetByte_spec_holds (t : Fin V.np) (f : Ident) (st : GState V) {mb : Option Nat} {idx : Nat}
    (hpre : strGetByte_pre V t f st.db mb idx = true) :
    strGetByte_spec V f st.db st.db mb idx (strGetByte_run V f st mb idx) := by
  cases mb with
  | none   => simp [strGetByte_pre] at hpre
  | some b =>
    simp only [strGetByte_pre, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hpre
    exact ⟨rfl, b, rfl, hpre.2, rfl⟩

theorem strGetByte_frame (st : GState V) : SameOutside V (strGetByte_fp V) st st := SameOutside.refl _ _

/-- Helper: evaluate `.rd (.idx (.fld (.deref x) f) (.var iv))` on a byte-array field `f`. -/
private theorem eval_row_byte_idx {m : Mem} {loc : Env} {x f iv : Ident} {b : Nat}
    {bs : List UInt8} {k : UInt32} {byte : UInt8}
    (hx : loc.get? x = some (.ptr (rowP b)))
    (hi : loc.get? iv = some (.u32 k))
    (hA : rdP m (rowP b) f = some (.arr (bs.map .u8)))
    (hk : k.toNat < bs.length)
    (hget : bs[k.toNat]? = some byte) :
    evalExpr (m.toStore loc) (.rd (.idx (.fld (.deref x) f) (.var iv))) = .ok (.u8 byte) := by
  have hP : (m.toStore loc).readPath (fldPath (rowP b) f) = some (.arr (bs.map .u8)) := readPath_of_readMem hA
  have hres0 : resolve (m.toStore loc) (.fld (.deref x) f) = .ok (.glb (fldPath (rowP b) f)) :=
    Smallstr.resolve_rowFld hx hP
  have hlen : k.toNat < (bs.map Value.u8).length := by rw [List.length_map]; exact hk
  have hres : resolve (m.toStore loc) (.idx (.fld (.deref x) f) (.var iv)) =
      .ok (.glb (Inlary.elemP (rowP b) f k.toNat)) := by
    have hidx : evalIndex (m.toStore loc) (.var iv) = .ok k.toNat := by
      simp [evalIndex, Store.getLocal, Mem.toStore, hi]
    unfold resolve
    rw [hres0, hidx]
    simp only [bind, Except.bind, hP, hlen, if_true]
    rfl
  have hrp : (m.toStore loc).readPath (Inlary.elemP (rowP b) f k.toNat) = some (.u8 byte) := by
    have hrm := Smallstr.readMem_elemP m (rowP b) f k.toNat
    rw [hA] at hrm
    simp only [Option.bind_some, Value.getStep, List.getElem?_map, hget, Option.map_some] at hrm
    exact readPath_of_readMem hrm
  simp only [evalExpr, hres, readLoc, hrp, bind, Except.bind]

theorem strGetByte_shim_callAt {q : Program} {instTy : Ty} {t : Fin V.np} {f : Ident} {N : Nat}
    (sp : StrProof V t f N) {m : Mem} {st : GState V} {mb : Option Nat} {idx : Nat} {instV : Value}
    (hA : GAbs V m st)
    (hlkS : lookupFun q (strGetByteShimName V t f) = .ok (strGetByteShim V instTy t f))
    (hpre : strGetByte_pre V t f st.db mb idx = true) (d : Nat) :
    callAt q d m (strGetByteShimName V t f) [instV, encR mb, .u64 (UInt64.ofNat idx)] =
      .ok (m, some (.u64 (UInt64.ofNat (strGetByte_run V f st mb idx)))) := by
  cases mb with
  | none => simp [strGetByte_pre] at hpre
  | some b =>
    simp only [strGetByte_pre, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hpre
    obtain ⟨hb, hidx⟩ := hpre
    obtain ⟨_, hle⟩ := str_cnt_read hA.1 hb sp.hsf
    obtain ⟨bs, hArr, hlt, hget⟩ := str_byte_read hA.1 hb sp.hsf hidx
    have hidx32 : idx < 2 ^ 32 := by have := sp.hN256; omega
    have hu32 : ((UInt64.ofNat idx).toUInt32).toNat = idx := by
      simp [UInt64.toUInt32, UInt32.toNat_ofNat', UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (show idx < 2 ^ 64 by omega), Nat.mod_eq_of_lt hidx32]
    let loc0 : Env := [("_inst", instV), ("row", .ptr (rowP b)), ("idx", .u64 (UInt64.ofNat idx)), ("_i", .u32 0)]
    let loc1 : Env := [("_inst", instV), ("row", .ptr (rowP b)), ("idx", .u64 (UInt64.ofNat idx)),
      ("_i", .u32 (UInt64.ofNat idx).toUInt32)]
    have hfr : buildFrame m (strGetByteShim V instTy t f) [instV, encR (some b), .u64 (UInt64.ofNat idx)] =
        .ok loc0 := rfl
    have hlt' : (UInt64.ofNat idx).toUInt32.toNat < bs.length := by rw [hu32]; exact hlt
    have hget' : bs[(UInt64.ofNat idx).toUInt32.toNat]? = some ((st.db.sval (.row b) f).getD idx 0) := by
      rw [hu32]; exact hget
    have hevByte : evalExpr (m.toStore loc1)
        (.rd (.idx (.fld (.deref "row") f) (.var "_i"))) =
        .ok (.u8 ((st.db.sval (.row b) f).getD idx 0)) :=
      eval_row_byte_idx (x := "row") (f := f) (iv := "_i") rfl rfl hArr hlt' hget'
    have hcast : ((st.db.sval (.row b) f).getD idx 0).toUInt64 =
        UInt64.ofNat (((st.db.sval (.row b) f).getD idx 0).toNat) :=
      u8_toUInt64_eq_ofNat _
    have hx : ∀ cc, execAt q cc (strGetByteShim V instTy t f).body (m.toStore loc0) =
        .ok (m.toStore loc1, .ret (some (.u64 (UInt64.ofNat (((st.db.sval (.row b) f).getD idx 0).toNat))))) := by
      intro cc
      have hevCast : evalExpr (m.toStore loc0) (.cast .u32 (rv "idx")) =
          .ok (.u32 (UInt64.ofNat idx).toUInt32) := by
        unfold rv; rw [Smallstr.ev_cast (ev_var (x := "idx") (loc := loc0) rfl)]; rfl
      have h1 : execAt q cc (.assign (.var "_i") (.cast .u32 (rv "idx"))) (m.toStore loc0) =
          .ok (m.toStore loc1, .normal) :=
        x_set_var (x := "_i") (loc := loc0) rfl hevCast
      refine (x_seq h1).trans ?_
      simp only [execAt, Smallstr.ev_cast hevByte, evalCast, hcast, bind, Except.bind]
    simp only [callAt, hlkS, hfr, execStmt_of_forall hx d, strGetByte_run, bind, Except.bind]
    rfl

end StrGetByte

/-! ## 6. `strEq` (bounded `forN` byte-by-byte comparison) -/

section StrEq

variable {p : Program} (V : VSch p)

def strEqShimName (t : Fin V.np) (f : Ident) : Ident :=
  s!"gs_{(V.pool t).elem}_{f}_StrEq"

def strEqShim (instTy : Ty) (t : Fin V.np) (f : Ident) : FunDef :=
  { name   := strEqShimName V t f
    params := [("_inst", .ptr instTy), ("a", .ptr (.strct (V.pool t).elem)), ("b", .ptr (.strct (V.pool t).elem))]
    ret    := some (.scalar .bool)
    locals := [u32L "_n", boolL "_eq", u32L "_i"]
    body   := blk
      [ .assign (.var "_n") (.cast .u32 (.rd (.fld (.deref "a") (Smallstr.cntF f))))
      , .assign (.var "_eq") (.bin .eq (.rd (.fld (.deref "a") (Smallstr.cntF f)))
                                       (.rd (.fld (.deref "b") (Smallstr.cntF f))))
      , .cond (rv "_eq")
          (.forN "_i" (.var "_n") (blk
            [ .cond (.bin .ne (.rd (.idx (.fld (.deref "a") f) (.var "_i")))
                              (.rd (.idx (.fld (.deref "b") f) (.var "_i"))))
                (.assign (.var "_eq") (.lit (.bool false)))
                .skip ]))
          .skip
      , .ret (some (rv "_eq")) ] }

theorem strEqShim_c17Ok (instTy : Ty) (t : Fin V.np) (f : Ident) :
    shimC17Ok (strEqShim V instTy t f) = true := by
  simp [shimC17Ok, strEqShim, funHasSpan, u32L, boolL, LocalDef.zeroed, blk, Stmt.block,
    stmtLoopOk, stmtIdxOk, exprIdxOk, lvalIdxOk, rv, Wf.Stmt.assigns]

def strEq_pre (t : Fin V.np) (db : View.State V.np V.ni) (ma mb : Option Nat) : Bool :=
  match ma, mb with
  | some a, some b => (V.allLive db t).contains a && (V.allLive db t).contains b
  | _, _           => false

def strEq_run (f : Ident) (st : GState V) (ma mb : Option Nat) : Bool :=
  match ma, mb with
  | some a, some b => st.db.sval (.row a) f == st.db.sval (.row b) f
  | _, _           => false

def strEq_spec (f : Ident) (db db' : View.State V.np V.ni) (ma mb : Option Nat) (res : Bool) : Prop :=
  db' = db ∧ ∃ a b, ma = some a ∧ mb = some b ∧ res = (db.sval (.row a) f == db.sval (.row b) f)

def strEq_fp : Slot V → Prop := fun _ => False

theorem strEq_spec_holds (t : Fin V.np) (f : Ident) (st : GState V) {ma mb : Option Nat}
    (hpre : strEq_pre V t st.db ma mb = true) :
    strEq_spec V f st.db st.db ma mb (strEq_run V f st ma mb) := by
  cases ma <;> cases mb <;> simp [strEq_pre] at hpre
  exact ⟨rfl, _, _, rfl, rfl, rfl⟩

theorem strEq_frame (st : GState V) : SameOutside V (strEq_fp V) st st := SameOutside.refl _ _

private theorem list_take_succ_eq_iff {α : Type} [DecidableEq α] {xs ys : List α} {i : Nat}
    (hx : i < xs.length) (hy : i < ys.length) :
    decide (xs.take (i + 1) = ys.take (i + 1)) =
      (decide (xs.take i = ys.take i) && decide (xs[i] = ys[i])) := by
  apply Bool.eq_iff_iff.mpr
  rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem hx, List.getElem?_eq_getElem hy]
  simp only [Option.toList_some, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    have hlen : (xs.take i).length = (ys.take i).length := by
      simp [Nat.min_eq_left (by omega : i ≤ xs.length), Nat.min_eq_left (by omega : i ≤ ys.length)]
    have ⟨h1, h2⟩ := List.append_inj h hlen
    exact ⟨h1, (List.cons.inj h2).1⟩
  · rintro ⟨h1, h2⟩; rw [h1, h2]

theorem strEq_shim_callAt {q : Program} {instTy : Ty} {t : Fin V.np} {f : Ident} {N : Nat}
    (sp : StrProof V t f N) {m : Mem} {st : GState V} {ma mb : Option Nat} {instV : Value}
    (hA : GAbs V m st)
    (hlkS : lookupFun q (strEqShimName V t f) = .ok (strEqShim V instTy t f))
    (hpre : strEq_pre V t st.db ma mb = true) (d : Nat) :
    callAt q d m (strEqShimName V t f) [instV, encR ma, encR mb] =
      .ok (m, some (.bool (strEq_run V f st ma mb))) := by
  cases ma with
  | none => simp [strEq_pre] at hpre
  | some a =>
    cases mb with
    | none => simp [strEq_pre] at hpre
    | some b =>
      simp only [strEq_pre, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hpre
      obtain ⟨ha, hb⟩ := hpre
      obtain ⟨F, hAF⟩ := hA.1
      obtain ⟨bsA, kA, hArrA, hCntA, hInvA, hvA⟩ := hAF.sval t a ha f N sp.hsf
      obtain ⟨bsB, kB, hArrB, hCntB, hInvB, hvB⟩ := hAF.sval t b hb f N sp.hsf
      let sa := st.db.sval (.row a) f
      let sb := st.db.sval (.row b) f
      have hlenA : sa.length = kA.toNat := by dsimp [sa]; rw [← hvA, Smallstr.absRpascal_length hInvA]
      have hlenB : sb.length = kB.toNat := by dsimp [sb]; rw [← hvB, Smallstr.absRpascal_length hInvB]
      let mkLoc : Value → Value → Value → Env := fun nV eqV iV =>
        [("_inst", instV), ("a", .ptr (rowP a)), ("b", .ptr (rowP b)),
         ("_n", nV), ("_eq", eqV), ("_i", iV)]
      have hfr : buildFrame m (strEqShim V instTy t f) [instV, encR (some a), encR (some b)] =
          .ok (mkLoc (.u32 0) (.bool false) (.u32 0)) := rfl
      have hbody : MR q (cl q d)
          [ .assign (.var "_n") (.cast .u32 (.rd (.fld (.deref "a") (Smallstr.cntF f))))
          , .assign (.var "_eq") (.bin .eq (.rd (.fld (.deref "a") (Smallstr.cntF f)))
                                           (.rd (.fld (.deref "b") (Smallstr.cntF f))))
          , .cond (rv "_eq")
              (.forN "_i" (.var "_n") (blk
                [ .cond (.bin .ne (.rd (.idx (.fld (.deref "a") f) (.var "_i")))
                                  (.rd (.idx (.fld (.deref "b") f) (.var "_i"))))
                    (.assign (.var "_eq") (.lit (.bool false)))
                    .skip ]))
              .skip
          , .ret (some (rv "_eq")) ]
          m (mkLoc (.u32 0) (.bool false) (.u32 0))
          (fun _ r => outV r = some (.bool (sa == sb))) := by
        -- 1. _n = (uint32_t) a->n_f
        refine mr_svar (x := "_n") rfl (me_cast (ev_pq (x := "a") rfl hCntA) rfl) ?_
        -- 2. _eq = (a->n_f == b->n_f)
        refine mr_svar (x := "_eq") rfl (ev_bin_ok (by decide) (by decide)
          (ev_pq (x := "a") rfl hCntA) (ev_pq (x := "b") rfl hCntB) rfl) ?_
        by_cases hkeq : kA = kB
        · -- Same length: run bounded forN loop
          have hbe : (kA == kB) = true := beq_iff_eq.mpr hkeq
          have hloc1 : ((mkLoc (.u32 0) (.bool false) (.u32 0)).set "_n" (.u32 kA.toUInt32)).set
              "_eq" (.bool (kA == kB)) = mkLoc (.u32 kA.toUInt32) (.bool true) (.u32 0) := by
            simp [mkLoc, Env.set, hbe]
          rw [hloc1]
          refine mr_cond (β := true) (ev_var (x := "_eq") (by simp [mkLoc, Env.get?])) ?_
          simp only [if_true]
          have hbd : evalIndex (m.toStore (mkLoc (.u32 kA.toUInt32) (.bool true) (.u32 0))) (.var "_n") =
              .ok kA.toNat := by
            simp [mkLoc, evalIndex, Store.getLocal, Mem.toStore, Env.get?]
          refine mr_forN (n := kA.toNat) hbd
            (fun i loc => ∃ iV, loc = mkLoc (.u32 kA.toUInt32) (.bool (decide (sa.take i = sb.take i))) iV)
            ⟨.u32 0, rfl⟩ ?_ ?_
          · rintro i loc hi ⟨iV, rfl⟩
            have hi32 : (UInt32.ofNat i).toNat = i :=
              UInt32.toNat_ofNat_of_lt' (show i < 2 ^ 32 by have := kA.toNat_lt; omega)
            have hiA : i < sa.length := by omega
            have hiB : i < sb.length := by rw [hlenB, ← hkeq]; omega
            have hiBsA : i < bsA.length := by have := hInvA.size; have := hInvA.count; omega
            have hiBsB : i < bsB.length := by rw [← hkeq] at hInvB; have := hInvB.size; have := hInvB.count; omega
            have hgetA : bsA[i]? = some (sa[i]'hiA) := by
              have h1 : (bsA.take kA.toNat)[i]? = some (sa[i]'hiA) := by
                have htake : bsA.take kA.toNat = sa := hvA
                rw [htake]; exact List.getElem?_eq_getElem hiA
              rwa [List.getElem?_take_of_lt hi] at h1
            have hgetB : bsB[i]? = some (sb[i]'hiB) := by
              have h1 : (bsB.take kB.toNat)[i]? = some (sb[i]'hiB) := by
                have htake : bsB.take kB.toNat = sb := hvB
                rw [htake]; exact List.getElem?_eq_getElem hiB
              rwa [List.getElem?_take_of_lt (hkeq ▸ hi)] at h1
            have hiBsA' : (UInt32.ofNat i).toNat < bsA.length := by rw [hi32]; exact hiBsA
            have hiBsB' : (UInt32.ofNat i).toNat < bsB.length := by rw [hi32]; exact hiBsB
            have hgetA' : bsA[(UInt32.ofNat i).toNat]? = some (sa[i]'hiA) := by rw [hi32]; exact hgetA
            have hgetB' : bsB[(UInt32.ofNat i).toNat]? = some (sb[i]'hiB) := by rw [hi32]; exact hgetB
            have hsetI : (mkLoc (.u32 kA.toUInt32) (.bool (decide (sa.take i = sb.take i))) iV).set
                "_i" (.u32 (UInt32.ofNat i)) =
                mkLoc (.u32 kA.toUInt32) (.bool (decide (sa.take i = sb.take i))) (.u32 (UInt32.ofNat i)) := by
              simp [mkLoc, Env.set]
            rw [hsetI]
            have hevA := eval_row_byte_idx (m := m)
              (loc := mkLoc (.u32 kA.toUInt32) (.bool (decide (sa.take i = sb.take i))) (.u32 (UInt32.ofNat i)))
              (x := "a") (f := f) (iv := "_i") rfl rfl hArrA hiBsA' hgetA'
            have hevB := eval_row_byte_idx (m := m)
              (loc := mkLoc (.u32 kA.toUInt32) (.bool (decide (sa.take i = sb.take i))) (.u32 (UInt32.ofNat i)))
              (x := "b") (f := f) (iv := "_i") rfl rfl hArrB hiBsB' hgetB'
            have hneEv : ME m (mkLoc (.u32 kA.toUInt32)
                (.bool (decide (sa.take i = sb.take i))) (.u32 (UInt32.ofNat i)))
                (.bin .ne (.rd (.idx (.fld (.deref "a") f) (.var "_i")))
                          (.rd (.idx (.fld (.deref "b") f) (.var "_i"))))
                (.bool (sa[i]'hiA != sb[i]'hiB)) :=
              ev_bin_ok (by decide) (by decide) hevA hevB rfl
            by_cases hbeI : sa[i]'hiA = sb[i]'hiB
            · have hbfI : (sa[i]'hiA != sb[i]'hiB) = false := by simp [hbeI]
              rw [hbfI] at hneEv
              refine mr_cond (β := false) hneEv ?_
              simp only [Bool.false_eq_true, if_false]
              refine mr_skip (mr_nil ⟨rfl, .u32 (UInt32.ofNat i), ?_⟩)
              rw [list_take_succ_eq_iff hiA hiB]
              simp [hbeI]
            · have hbtI : (sa[i]'hiA != sb[i]'hiB) = true := bne_iff_ne.mpr hbeI
              rw [hbtI] at hneEv
              refine mr_cond (β := true) hneEv ?_
              simp only [if_true]
              refine mr_svar (x := "_eq") rfl rfl ?_
              refine mr_nil ⟨rfl, .u32 (UInt32.ofNat i), ?_⟩
              rw [list_take_succ_eq_iff hiA hiB]
              simp [hbeI, mkLoc, Env.set]
          · rintro loc ⟨iV, rfl⟩
            refine mr_ret (v := .bool (decide (sa.take kA.toNat = sb.take kA.toNat)))
              (ev_var (by simp [mkLoc, Env.set, Env.get?])) ?_
            simp only [outV, Option.some.injEq, Value.bool.injEq]
            have htakeA : sa.take kA.toNat = sa := List.take_of_length_le (by omega)
            have htakeB : sb.take kA.toNat = sb := List.take_of_length_le (by rw [hlenB, hkeq]; exact Nat.le_refl _)
            rw [htakeA, htakeB]
            by_cases h : sa = sb <;> simp [h]
        · -- Different lengths: _eq is false, skip loop, return false
          have hbf : (kA == kB) = false := beq_false_of_ne hkeq
          have hneS : sa ≠ sb := fun h => hkeq (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
            show kA.toNat = kB.toNat; rw [← hlenA, ← hlenB, h])))
          have hbfS : (sa == sb) = false := beq_false_of_ne hneS
          have hloc1 : ((mkLoc (.u32 0) (.bool false) (.u32 0)).set "_n" (.u32 kA.toUInt32)).set
              "_eq" (.bool (kA == kB)) = mkLoc (.u32 kA.toUInt32) (.bool false) (.u32 0) := by
            simp [mkLoc, Env.set, hbf]
          rw [hloc1]
          refine mr_cond (β := false) (ev_var (x := "_eq") (by simp [mkLoc, Env.get?])) ?_
          simp only [Bool.false_eq_true, if_false]
          refine mr_skip (mr_ret (v := .bool false) (ev_var (by simp [mkLoc, Env.get?])) ?_)
          simp [outV, hbfS]
      simpa [strEq_run, sa, sb] using mr_callR hlkS hfr rfl hbody

end StrEq

/-! ## 7. Unique string-keyed `Thash` `hashFind` (`IxMeta.thashStr`) -/

section HashFindStr

variable {p : Program} (V : VSch p)

/-- Witness that index `k` is a unique string-keyed `Thash` supporting `Find(own..., span)`. -/
structure HasHashFindStr (k : Fin V.ni) (kf : Ident) where
  cntField : Ident
  hcnt : (V.ix k).cntF = some cntField
  N    : Nat
  hsf  : (kf, N) ∈ V.strFlds (V.elem k)
  find_span_callAt : ∀ (m : Mem) (db : View.State V.np V.ni) (o : Obj)
    (kv : Value) (kstr : List UInt8) (d : Nat),
    V.Abs m db → V.Owner db k o → ThashStr.KA m kv kstr →
    callAt p (d + 1) m ((V.ixc k).fn "Find") (argsV (V.ixc k) o.path ++ [kv]) =
      .ok (m, some (encR ((db.ix k o).find? (fun r => db.sval (.row r) kf == kstr))))

/-- Build `HasHashFindStr` from any unique `thashStrV` index. -/
def hasHashFindStr_of_thashStr {k : Fin V.ni} {c : FieldCtx} {key : Ident} {N : Nat}
    (hN : V.NamesOk) (hc : V.ixc k = c) (hv : (ThashStr.strG c key).Valid)
    (hsf : (key, N) ∈ V.strFlds (V.elem k))
    (hlkI : lookupFun p (c.fn "InsertMaybe") = .ok (Thash.insertMaybeStrDef c key))
    (hlkH : lookupFun p (c.fn "Hash") = .ok (Thash.hashStrDef c))
    (hlkE : lookupFun p "span_eq" = .ok SpanLib.eqDef)
    (hlkR : lookupFun p (c.fn "Reserve") = .ok (Thash.reserveDef c))
    (hlkA : lookupFun p (c.fn "AbsReserve") = .ok (Thash.absReserveDef c))
    (hlkF : lookupFun p (c.fn "Find") = .ok (Thash.findStrDef c key))
    (hlkD : lookupFun p (c.fn "Remove") = .ok (Thash.removeDef c))
    (hix : V.ix k = hc ▸ thashStrV c key N p hv hlkI hlkH hlkE hlkR hlkA hlkF hlkD) :
    HasHashFindStr V k key := by
  have haux : ∀ {c0 : FieldCtx} {ix0 : VIx p c0} (e : c0 = c),
      ix0 = e ▸ thashStrV c key N p hv hlkI hlkH hlkE hlkR hlkA hlkF hlkD →
      ix0.cntF = some (ThashStr.strG c key).cnt ∧
      ∀ key' m o v, (ix0.S key').Rep m o (ix0.tv key' v) → (ThashStr.strG c key).Rep m o v := by
    intro c0 ix0 e h; subst e; subst h; exact ⟨rfl, fun _ _ _ _ hr => hr⟩
  have hp := haux hc hix
  refine
    { cntField := (ThashStr.strG c key).cnt
      hcnt := hp.1
      N := N
      hsf := hsf
      find_span_callAt := fun m db o kv kstr d hA hown hka => by
        have hfn : (V.ixc k).fn "Find" = c.fn "Find" := congrArg (·.fn "Find") hc
        have harg : argsV (V.ixc k) o.path = argsV c o.path := congrArg (fun x => argsV x o.path) hc
        rw [hfn, harg]
        exact thashStr_find_span_abs hN hA hc hown hsf (hp.2 (V.key db k)) hlkF hlkH hlkE hka d }

/-- Probe-row shim for unique string-keyed `Thash.Find`:
takes `(_inst, own..., key)` where `key` is a live row of `V.elem k`, builds
`amcc_span_of(key->kf, 0u, (uint32_t)key->n_kf)`, and calls `<Owner>_<ix>_Find`. -/
def hashFindStrShim (instTy : Ty) (k : Fin V.ni) (kf : Ident) : FunDef :=
  let w := V.own k
  { name   := hashFindShimName V k
    params := ("_inst", .ptr instTy) :: ownParams V w ++ [("key", .ptr (.strct (V.ixc k).elem))]
    ret    := some (.ptr (.strct (V.ixc k).elem))
    locals := ownLocals V w ++ [ptrL "_r" (V.ixc k).elem]
    body   := .seq
      (.call (some "_r") ((V.ixc k).fn "Find") (ownCallExprs V w ++ [Thash.keySpan kf "key"]))
      (.ret (some (rv "_r"))) }

theorem hashFindStrShim_c17Ok (instTy : Ty) (k : Fin V.ni) (kf : Ident) :
    shimC17Ok (hashFindStrShim V instTy k kf) = true := by
  simp [shimC17Ok, hashFindStrShim, funHasSpan, ownParams_noSpan, ownLocals_noSpan,
    ownLocals_idxOk, stmtLoopOk, stmtIdxOk, exprIdxOk, lvalIdxOk, ownCallExprs_idxOk,
    Thash.keySpan, u32l, rf, fx, ptrL, ptrT, nul, rv]

def hashFindStr_pre (k : Fin V.ni) (db : View.State V.np V.ni)
    (oa : OwnArg) (mkey : Option Nat) : Bool :=
  match ownObj V (V.own k) oa, mkey with
  | some o, some bk => isOwnerB V db (V.own k) o && (V.allLive db (V.elem k)).contains bk
  | _, _            => false

def hashFindStr_run (k : Fin V.ni) (kf : Ident) (st : GState V)
    (oa : OwnArg) (mkey : Option Nat) : Option Nat :=
  match ownObj V (V.own k) oa, mkey with
  | some o, some bk => (st.db.ix k o).find? (fun r => st.db.sval (.row r) kf == st.db.sval (.row bk) kf)
  | _, _            => none

def hashFindStr_spec (k : Fin V.ni) (kf : Ident) (db db' : View.State V.np V.ni)
    (oa : OwnArg) (mkey : Option Nat) (res : Option Nat) : Prop :=
  db' = db ∧ ∃ o bk, ownObj V (V.own k) oa = some o ∧ mkey = some bk ∧
    res = (db.ix k o).find? (fun r => db.sval (.row r) kf == db.sval (.row bk) kf)

def hashFindStr_fp : Slot V → Prop := fun _ => False

theorem hashFindStr_spec_holds (k : Fin V.ni) (kf : Ident) (st : GState V)
    {oa : OwnArg} {mkey : Option Nat}
    (hpre : hashFindStr_pre V k st.db oa mkey = true) :
    hashFindStr_spec V k kf st.db st.db oa mkey (hashFindStr_run V k kf st oa mkey) := by
  unfold hashFindStr_pre at hpre; unfold hashFindStr_run hashFindStr_spec
  cases ho : ownObj V (V.own k) oa with
  | none => simp [ho] at hpre
  | some o =>
    cases mkey with
    | none => simp [ho] at hpre
    | some bk => exact ⟨rfl, o, bk, rfl, rfl, rfl⟩

theorem hashFindStr_frame (st : GState V) : SameOutside V (hashFindStr_fp V) st st := SameOutside.refl _ _

theorem hashFindStr_shim_callAt {q : Program} {instTy : Ty}
    {k : Fin V.ni} {kf : Ident} (hh : HasHashFindStr V k kf) {m : Mem} {st : GState V}
    {oa : OwnArg} {mkey : Option Nat} {instV : Value}
    (hE : ExtOf p q) (hA : GAbs V m st)
    (hgl : ownGlobOk V (V.ixc k) (V.own k) = true)
    (hlkS : lookupFun q (hashFindShimName V k) = .ok (hashFindStrShim V instTy k kf))
    (hpre : hashFindStr_pre V k st.db oa mkey = true) (d : Nat) :
    callAt q (d + 2) m (hashFindShimName V k)
        (instV :: ownArgVals V (V.own k) oa ++ [encR mkey]) =
      .ok (m, some (encR (hashFindStr_run V k kf st oa mkey))) := by
  unfold hashFindStr_pre at hpre
  cases ho : ownObj V (V.own k) oa with
  | none => simp [ho] at hpre
  | some o =>
    cases mkey with
    | none => simp [ho] at hpre
    | some bk =>
      simp only [ho, Bool.and_eq_true, isOwnerB_iff, List.contains_eq_mem, decide_eq_true_eq] at hpre
      obtain ⟨hok, hbk⟩ := hpre
      have hown : V.Owner st.db k o := (owner_eq_ownerK V st.db k o).mpr hok
      simp only [hashFindStr_run, ho]
      let extraE : Env := [("key", .ptr (rowP bk))]
      let baseLoc : Env := ("_inst", instV) :: ownEnv V (V.own k) oa ++ extraE ++ ownLocEnv V (V.own k) oa
      let loc0 : Env := baseLoc ++ [("_r", .null)]
      have hfr : buildFrame m (hashFindStrShim V instTy k kf)
          (instV :: ownArgVals V (V.own k) oa ++ [.ptr (rowP bk)]) = .ok loc0 :=
        buildFrame_own_shim V ho instV
          (extraP := [("key", .ptr (.strct (V.ixc k).elem))]) (extraV := [.ptr (rowP bk)])
          (extraE := extraE) (by rfl)
          (extraL := [ptrL "_r" (V.ixc k).elem]) (extraInit := [("_r", .null)])
          (by simp [ptrL, nul, evalExpr, bind, Except.bind, pure, Except.pure])
      have hkeyGet : loc0.get? "key" = some (.ptr (rowP bk)) := by
        have h1 : Env.get? (("_inst", instV) :: ownEnv V (V.own k) oa) "key" = none := by
          simp only [Env.get?]; exact ownEnv_get?_ne_own_oidx V (by decide) (by decide)
        have h2 : Env.get? (("_inst", instV) :: ownEnv V (V.own k) oa ++ extraE) "key" =
            some (.ptr (rowP bk)) := by
          rw [env_get?_append_right h1]; simp [extraE, Env.get?]
        exact env_get?_append_left (env_get?_append_left h2)
      obtain ⟨F, hAF⟩ := hA.1
      have hsg : ThashStr.strGet kf m (rowP bk) = some (st.db.sval (.row bk) kf) :=
        strGet_of_smallstr_rep (hAF.sval (V.elem k) bk hbk kf hh.N hh.hsf)
      obtain ⟨bs, kk, hksEv, hksArr, hksLe, hksWin⟩ := ThashStr.ev_keySpan hkeyGet hsg
      have hka : ThashStr.KA m (.span (fldPath (rowP bk) kf) 0 kk.toNat) (st.db.sval (.row bk) kf) :=
        ⟨fldPath (rowP bk) kf, bs, 0, kk.toNat, rfl, hksArr, by omega, by have := kk.toNat_lt; omega, hksWin⟩
      have hcQ := callAt_extOf hE (hh.find_span_callAt m st.db o _ (st.db.sval (.row bk) kf) d ⟨F, hAF⟩ hown hka)
      have hownArgs := eval_ownCallExprs_gen V (instV := instV) (extraE := extraE)
        (extraInit := [("_r", .null)]) hgl ho (by rfl) (ix_inl_readable V ⟨F, hAF⟩ hh.hcnt hown)
      have hargs : (ownCallExprs V (V.own k) ++ [Thash.keySpan kf "key"]).mapM (evalExpr (m.toStore loc0)) =
          .ok (argsV (V.ixc k) o.path ++ [.span (fldPath (rowP bk) kf) 0 kk.toNat]) := by
        rw [List.mapM_append, hownArgs]
        simp [hksEv, bind, Except.bind, pure, Except.pure]
      have hrNone : baseLoc.get? "_r" = none := by
        have h1 : Env.get? (("_inst", instV) :: ownEnv V (V.own k) oa) "_r" = none := by
          simp only [Env.get?]; exact ownEnv_get?_ne_own_oidx V (by decide) (by decide)
        have h2 : Env.get? (("_inst", instV) :: ownEnv V (V.own k) oa ++ extraE) "_r" = none := by
          rw [env_get?_append_right h1]; simp [extraE, Env.get?]
        rw [env_get?_append_right h2]; exact ownLocEnv_get?_ne_oi V (by decide)
      have hrGet : loc0.get? "_r" = some .null := by
        rw [env_get?_append_right hrNone]; simp [Env.get?]
      simp only [callAt, hlkS, encR, hfr, bind, Except.bind]
      have hbody : (hashFindStrShim V instTy k kf).body =
          .seq (.call (some "_r") ((V.ixc k).fn "Find") (ownCallExprs V (V.own k) ++ [Thash.keySpan kf "key"]))
               (.ret (some (rv "_r"))) := rfl
      rw [hbody, execStmt, execAt_seq', x_call_some hrGet hargs hcQ, ownEnv_set_last hrNone]
      have hrGet' : Env.get? (baseLoc ++ [("_r",
          encR ((st.db.ix k o).find? (fun r => st.db.sval (.row r) kf == st.db.sval (.row bk) kf)))]) "_r" =
          some (encR ((st.db.ix k o).find? (fun r => st.db.sval (.row r) kf == st.db.sval (.row bk) kf))) := by
        rw [env_get?_append_right hrNone]; simp [Env.get?]
      simp only [bind, Except.bind, execAt, rv, ev_var hrGet']
      rfl

/-! ## 8. Direct CSubset span theorems lifted to `GAbs` -/

/-- **Direct CSubset span write (`<Elem>_<f>_SetStrptr`)** on `GAbs`:
writes `src.take N` (clipping any span longer than `N`), updates only `.sval (.row b) f`,
and preserves `GAbs` and allocator state. -/
theorem strSetSpan_callAt {q : Program} {t : Fin V.np} {f : Ident} {N : Nat}
    (sp : StrProof V t f N) {m : Mem} {st : GState V} {b : Nat}
    {P : Path} {off len : Nat} {src : Templates.Smallstr.Str}
    (hE : ExtOf p q) (hN : V.NamesOk) (hA : GAbs V m st)
    (hb : b ∈ V.allLive st.db t)
    (hok : V.writeStrKeyOkB st.db t f b = true)
    (hS : Smallstr.SpanRep m P off len src) (d : Nat) :
    ∃ m', callAt q d m (Templates.Smallstr.names (V.pool t).elem f).setStrptr
        [.ptr (rowP b), .span P off len] = .ok (m', none) ∧
      GAbs V m' { st with db := st.db.setSVal (.row b) f (Smallstr.setM N src) } ∧
      SameOutside V (fun sl => sl = .sval (.row b) f) st
        { st with db := st.db.setSVal (.row b) f (Smallstr.setM N src) } := by
  obtain ⟨F, hAF⟩ := hA.1
  have hkey := V.writeStrKeyOkB_sound hAF hok
  obtain ⟨m', hcP, hAbs', hal, hah, hnx⟩ :=
    str_setStrptr_abs hN ⟨F, hAF⟩ sp.hN256 hb sp.hsf hkey sp.hlkSetStrptr hS d
  exact ⟨m', callAt_extOf hE hcP,
    ⟨hAbs', hal.trans hA.2.1, hah.trans hA.2.2.1, hnx.trans hA.2.2.2.1,
     aryEmpty_setSVal V hA.2.2.2.2 (.row b) f _⟩,
    sameOutside_setSVal V st (.row b) f _⟩

/-- **Direct CSubset span lookup (`<Owner>_<ix>_Find`)** on `GAbs`:
for any span `kv` holding bytes `kstr` (`ThashStr.KA m kv kstr`), returns the row in
`st.db.ix k o` whose string key equals `kstr` (or `NULL`). -/
theorem hashFindStr_span_callAt {q : Program} {k : Fin V.ni} {kf : Ident}
    (hh : HasHashFindStr V k kf) {m : Mem} {st : GState V} {o : Obj}
    {kv : Value} {kstr : List UInt8}
    (hE : ExtOf p q) (hA : GAbs V m st) (hown : V.Owner st.db k o)
    (hka : ThashStr.KA m kv kstr) (d : Nat) :
    callAt q (d + 1) m ((V.ixc k).fn "Find") (argsV (V.ixc k) o.path ++ [kv]) =
      .ok (m, some (encR ((st.db.ix k o).find? (fun r => st.db.sval (.row r) kf == kstr)))) :=
  callAt_extOf hE (hh.find_span_callAt m st.db o kv kstr d hA.1 hown hka)

end HashFindStr

end Amcc.View.GStore
