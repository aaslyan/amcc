import Amcc.Gen.SsimLoad
import Amcc.Gen.CcmpProof
import Amcc.Gen.SsimProof

/-!
# A ssim line into a new row, proved (card `t6b`, `ssim-load`)

Each function here composes calls that are proved on their own: the pool's
`Alloc` (`Tpool.alloc_ok`, `alloc_trap`), the line reader
(`SsimProof.readStrptr_spec`), the element's `XrefMaybe`
(`Xref.xrefMaybe_spec`) and the pool's `Delete` (`Delete.delete_spec`). As
`Cascdel.getOrCreate_*` do, each theorem takes the callees' results as
hypotheses, so the client discharges them with those specifications from the
memory it holds, and gets what the composite returns.

* `insertStrptr_kept`: the row is read and fits (`XrefRes … true`): the row.
* `insertStrptr_unread`: the line is refused: `Delete`, `NULL`.
* `insertStrptr_refused`: `XrefMaybe` refuses: `Delete`, `NULL`.
* `insertStrptr_noMem`: `Alloc` traps: so does the call.
* `insertMaybe_kept`, `insertMaybe_refused`, `insertMaybe_noMem`: the same
  for `InsertMaybe`, whose row is `rhs`'s fields copied (`Ccmp.wrAll`).
* `dispatch_hit`: the line's first word (`headW`) is table `l`'s tag and no
  earlier table's: the answer is whether `l`'s `InsertStrptrMaybe` made a
  row, in the memory it left. `dispatch_miss`: no table's tag: `false`,
  nothing written.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.SsimLoad

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.SsimLib (isWs findP)
open Amcc.Gen.SsimModel (dropWs)

/-- What `if (_ok) _ok = XrefMaybe(lhs);` leaves: with no `XrefMaybe`, `_ok`
stays `true` and the memory as it was; else `XrefMaybe`'s answer. -/
def XrefRes (p : Program) (d : Nat) (l : Ld) (m : Mem) (r : Path) (b : Bool) (m' : Mem) : Prop :=
  match l.xm with
  | none => b = true ∧ m' = m
  | some x => callAt p d m x [.ptr r] = .ok (m', some (.bool b))

section ins

variable {p : Program} {l : Ld}

theorem ins_frame {m : Mem} {sv : Value} :
    buildFrame m (insDef l) [sv] = .ok [("s", sv), ("lhs", .null), ("_ok", .bool false)] := rfl

theorem ins_body : (insDef l).body = Stmt.block (insSS l) := rfl

/-- The tail of both functions: `_ok` decides. -/
theorem ex_tail {d : Nat} {m : Mem} {loc : Env} {r : Path} {b : Bool} {m4 : Mem}
    (hl : loc.get? "lhs" = some (.ptr r)) (hok : loc.get? "_ok" = some (.bool b))
    (hD : b = false → callAt p d m l.del [.ptr r] = .ok (m4, none)) :
    Ex p (cl p (d + 1)) (tailSS l) (m.toStore loc)
      (fun σ o => σ.toMem = (if b then m else m4) ∧ outV o = some (if b then .ptr r else .null)) := by
  refine ex_whenB (ev_lnot (ev_var hok)) (fun hb => ?_) (fun hb => ?_)
  · have hb' : b = false := by simpa using hb
    subst hb'
    refine ex_call (d := d) (args1 (ev_var hl)) (hD rfl) ?_
    exact ex_ret (x_ret_some (ev_null _)) ⟨by simp, by simp [outV]⟩
  · have hb' : b = true := by simpa using hb
    subst hb'
    exact ex_ret (x_ret_some (ev_var hl)) ⟨by simp, by simp [outV]⟩

/-- `if (_ok) _ok = XrefMaybe(lhs);` when `_ok` is `true`. -/
theorem ex_xref {d : Nat} {m m3 : Mem} {loc : Env} {r : Path} {b : Bool} {as : List Stmt}
    {Q : CSubset.Store → Outcome → Prop}
    (hl : loc.get? "lhs" = some (.ptr r)) (hok : loc.get? "_ok" = some (.bool true))
    (hX : XrefRes p d l m r b m3)
    (k : Ex p (cl p (d + 1)) as (m3.toStore (loc.set "_ok" (.bool b))) Q) :
    Ex p (cl p (d + 1)) (xrefSS l ++ as) (m.toStore loc) Q := by
  unfold xrefSS XrefRes at *
  split at hX
  · next hx =>
    obtain ⟨rfl, rfl⟩ := hX
    simp only [hx, List.nil_append]
    rw [env_set_self _ _ _ hok] at k; exact k
  · next x hx =>
    simp only [hx, List.cons_append, List.nil_append]
    refine ex_whenB (ev_var hok) (fun _ => ?_) (fun h => by cases h)
    exact ex_call_to (d := d) (by rw [hok]; rfl) (args1 (ev_var hl)) hX k

/-- **`InsertStrptrMaybe(s)`, kept**: `Alloc` gives row `r`, the line reads
into it (`readStrptr_spec` answers `true`), and it fits (`XrefRes … true`):
the call returns `r` in the memory `XrefMaybe` left. -/
theorem insertStrptr_kept (hlk : lookupFun p (l.fn "InsertStrptrMaybe") = .ok (insDef l))
    {d : Nat} {m m1 m2 m3 : Mem} {sv : Value} {r : Path}
    (hA : callAt p d m l.al [] = .ok (m1, some (.ptr r)))
    (hR : callAt p d m1 (Templates.Ssim.names l.elem).readStrptr [.ptr r, sv] = .ok (m2, some (.bool true)))
    (hX : XrefRes p d l m2 r true m3) :
    callAt p (d + 1) m (l.fn "InsertStrptrMaybe") [sv] = .ok (m3, some (.ptr r)) := by
  obtain ⟨m', v, hc, rfl, rfl⟩ := callAt_some (P := fun m' v => m' = m3 ∧ v = .ptr r) hlk ins_frame
    ins_body (by
      refine ex_call_to (d := d) rfl rfl hA ?_
      refine ex_call_to (d := d) rfl (args2 (ev_var rfl) (ev_var rfl)) hR ?_
      refine ex_xref (b := true) rfl rfl hX ?_
      refine ex_whenB (ev_lnot (ev_var rfl)) (fun h => by cases h) (fun _ => ?_)
      exact ex_ret (x_ret_some (ev_var rfl)) ⟨_, rfl, rfl, rfl⟩)
  exact hc

/-- **`InsertStrptrMaybe(s)`, unread**: the reader refuses the line; the row
goes back to the pool (`Delete`) and the call returns `NULL`. -/
theorem insertStrptr_unread (hlk : lookupFun p (l.fn "InsertStrptrMaybe") = .ok (insDef l))
    {d : Nat} {m m1 m2 m4 : Mem} {sv : Value} {r : Path}
    (hA : callAt p d m l.al [] = .ok (m1, some (.ptr r)))
    (hR : callAt p d m1 (Templates.Ssim.names l.elem).readStrptr [.ptr r, sv] = .ok (m2, some (.bool false)))
    (hD : callAt p d m2 l.del [.ptr r] = .ok (m4, none)) :
    callAt p (d + 1) m (l.fn "InsertStrptrMaybe") [sv] = .ok (m4, some .null) := by
  obtain ⟨m', v, hc, rfl, rfl⟩ := callAt_some (P := fun m' v => m' = m4 ∧ v = .null) hlk ins_frame
    ins_body (by
      refine ex_call_to (d := d) rfl rfl hA ?_
      refine ex_call_to (d := d) rfl (args2 (ev_var rfl) (ev_var rfl)) hR ?_
      have hskip : ∀ {as : List Stmt}, Ex p (cl p (d + 1)) as
          (m2.toStore [("s", sv), ("lhs", .ptr r), ("_ok", .bool false)])
          (fun σ o => ∃ v, outV o = some v ∧ σ.toMem = m4 ∧ v = .null) →
          Ex p (cl p (d + 1)) (xrefSS l ++ as)
          (m2.toStore [("s", sv), ("lhs", .ptr r), ("_ok", .bool false)])
          (fun σ o => ∃ v, outV o = some v ∧ σ.toMem = m4 ∧ v = .null) := by
        intro as k
        unfold xrefSS
        cases l.xm with
        | none => exact k
        | some _ => exact ex_whenB (ev_var rfl) (fun h => by cases h) (fun _ => k)
      refine hskip ?_
      refine ex_whenB (ev_lnot (ev_var rfl)) (fun _ => ?_) (fun h => by cases h)
      refine ex_call (d := d) (args1 (ev_var rfl)) hD ?_
      exact ex_ret (x_ret_some (ev_null _)) ⟨_, rfl, rfl, rfl⟩)
  exact hc

/-- **`InsertStrptrMaybe(s)`, refused**: the line reads, `XrefMaybe` refuses
the row; it goes back to the pool and the call returns `NULL`. -/
theorem insertStrptr_refused (hlk : lookupFun p (l.fn "InsertStrptrMaybe") = .ok (insDef l))
    {d : Nat} {m m1 m2 m3 m4 : Mem} {sv : Value} {r : Path}
    (hA : callAt p d m l.al [] = .ok (m1, some (.ptr r)))
    (hR : callAt p d m1 (Templates.Ssim.names l.elem).readStrptr [.ptr r, sv] = .ok (m2, some (.bool true)))
    (hX : XrefRes p d l m2 r false m3)
    (hD : callAt p d m3 l.del [.ptr r] = .ok (m4, none)) :
    callAt p (d + 1) m (l.fn "InsertStrptrMaybe") [sv] = .ok (m4, some .null) := by
  obtain ⟨m', v, hc, rfl, rfl⟩ := callAt_some (P := fun m' v => m' = m4 ∧ v = .null) hlk ins_frame
    ins_body (by
      refine ex_call_to (d := d) rfl rfl hA ?_
      refine ex_call_to (d := d) rfl (args2 (ev_var rfl) (ev_var rfl)) hR ?_
      refine ex_xref (b := false) rfl rfl hX ?_
      refine ex_whenB (ev_lnot (ev_var rfl)) (fun _ => ?_) (fun h => by cases h)
      refine ex_call (d := d) (args1 (ev_var rfl)) hD ?_
      exact ex_ret (x_ret_some (ev_null _)) ⟨_, rfl, rfl, rfl⟩)
  exact hc

/-- **`InsertStrptrMaybe(s)`, no memory**: `Alloc` traps, and so does the call. -/
theorem insertStrptr_noMem (hlk : lookupFun p (l.fn "InsertStrptrMaybe") = .ok (insDef l))
    {d k : Nat} {m : Mem} {sv : Value} (hA : callAt p d m l.al [] = .error (.trap k)) :
    callAt p (d + 1) m (l.fn "InsertStrptrMaybe") [sv] = .error (.trap k) := by
  rcases callAt_exk (d := d + 1) (R := fun _ _ => False) (T := (· = k)) hlk ins_frame ins_body
    (exk_head rfl (x_call_trap (d := d) rfl hA)) with ⟨_, _, -, h⟩ | ⟨k', rfl, h⟩
  · exact h.elim
  · exact h

end ins

/-! ## `InsertMaybe` -/

section insM

variable {p : Program} {l : Ld} {fs : List (Ident × ScalarTy)}

theorem insM_frame {m : Mem} {b : Path} :
    buildFrame m (insMDef l fs) [.ptr b] = .ok [("rhs", .ptr b), ("lhs", .null), ("_ok", .bool false)] := rfl

theorem insM_body : (insMDef l fs).body = Stmt.block (insMSS l fs) := rfl

/-- **`InsertMaybe(rhs)`, kept**: `Alloc` gives row `r` apart from `rhs`;
`rhs`'s fields are copied into it (`Ccmp.wrAll`), and it fits: the row. -/
theorem insertMaybe_kept (hv : (fs.map Prod.fst).Nodup)
    (hlk : lookupFun p (l.fn "InsertMaybe") = .ok (insMDef l fs))
    {d : Nat} {m m1 m3 : Mem} {b r : Path} {xs ys : List Nat}
    (hA : callAt p d m l.al [] = .ok (m1, some (.ptr r)))
    (hs : Sep r b) (hr : Ccmp.At m1 r fs xs) (hb : Ccmp.At m1 b fs ys)
    (hX : XrefRes p d l (Ccmp.wrAll m1 r fs ys) r true m3) :
    callAt p (d + 1) m (l.fn "InsertMaybe") [.ptr b] = .ok (m3, some (.ptr r)) := by
  obtain ⟨m', v, hc, rfl, rfl⟩ := callAt_some (P := fun m' v => m' = m3 ∧ v = .ptr r) hlk insM_frame
    insM_body (by
      simp only [insMSS, List.cons_append, List.nil_append, List.append_assoc]
      refine ex_call_to (d := d) rfl rfl hA ?_
      refine Ccmp.ex_copy rfl rfl hs hv hr hb ?_
      refine ex_cons (x_set_var rfl (ev_lit_bool true)) ?_
      refine ex_xref (b := true) rfl rfl hX ?_
      refine ex_whenB (ev_lnot (ev_var rfl)) (fun h => by cases h) (fun _ => ?_)
      exact ex_ret (x_ret_some (ev_var rfl)) ⟨_, rfl, rfl, rfl⟩)
  exact hc

/-- **`InsertMaybe(rhs)`, refused**: the copied row does not fit; it goes
back to the pool and the call returns `NULL`. -/
theorem insertMaybe_refused (hv : (fs.map Prod.fst).Nodup)
    (hlk : lookupFun p (l.fn "InsertMaybe") = .ok (insMDef l fs))
    {d : Nat} {m m1 m3 m4 : Mem} {b r : Path} {xs ys : List Nat}
    (hA : callAt p d m l.al [] = .ok (m1, some (.ptr r)))
    (hs : Sep r b) (hr : Ccmp.At m1 r fs xs) (hb : Ccmp.At m1 b fs ys)
    (hX : XrefRes p d l (Ccmp.wrAll m1 r fs ys) r false m3)
    (hD : callAt p d m3 l.del [.ptr r] = .ok (m4, none)) :
    callAt p (d + 1) m (l.fn "InsertMaybe") [.ptr b] = .ok (m4, some .null) := by
  obtain ⟨m', v, hc, rfl, rfl⟩ := callAt_some (P := fun m' v => m' = m4 ∧ v = .null) hlk insM_frame
    insM_body (by
      simp only [insMSS, List.cons_append, List.nil_append, List.append_assoc]
      refine ex_call_to (d := d) rfl rfl hA ?_
      refine Ccmp.ex_copy rfl rfl hs hv hr hb ?_
      refine ex_cons (x_set_var rfl (ev_lit_bool true)) ?_
      refine ex_xref (b := false) rfl rfl hX ?_
      refine ex_whenB (ev_lnot (ev_var rfl)) (fun _ => ?_) (fun h => by cases h)
      refine ex_call (d := d) (args1 (ev_var rfl)) hD ?_
      exact ex_ret (x_ret_some (ev_null _)) ⟨_, rfl, rfl, rfl⟩)
  exact hc

/-- **`InsertMaybe(rhs)`, no memory**: `Alloc` traps, and so does the call. -/
theorem insertMaybe_noMem (hlk : lookupFun p (l.fn "InsertMaybe") = .ok (insMDef l fs))
    {d k : Nat} {m : Mem} {b : Path} (hA : callAt p d m l.al [] = .error (.trap k)) :
    callAt p (d + 1) m (l.fn "InsertMaybe") [.ptr b] = .error (.trap k) := by
  rcases callAt_exk (d := d + 1) (R := fun _ _ => False) (T := (· = k)) hlk insM_frame insM_body
    (exk_head rfl (x_call_trap (d := d) rfl hA)) with ⟨_, _, -, h⟩ | ⟨k', rfl, h⟩
  · exact h.elim
  · exact h

end insM

/-! ## The dispatch -/

section disp

open Amcc.Gen.MemStep Amcc.Gen.SsimProof
open Amcc.Gen.SpanLib (win)
open Amcc.View.SpanLib (win_length)

variable {q : Program}

/-- A row pointer, not `NULL`. -/
def isRow : Value → Bool
  | .ptr _ => true
  | _ => false

/-- **The line's first word**: blanks skipped, then up to the next blank
(what `readLine` compares with the tag). -/
def headW (w : List UInt8) : List UInt8 := (dropWs w).take (findP isWs (dropWs w))

/-- The tables' row locals, all `NULL`. -/
def rLocs (ls : List Ld) : Env := ls.map (fun l => (l.loc, Value.null))

/-- The frame after the first word is found. -/
def hFrame (sv t a : Value) (i j : Nat) (ls : List Ld) : Env :=
  [("s", sv), ("_i", .u32 (UInt32.ofNat i)), ("_j", .u32 (UInt32.ofNat j)), ("_t", t), ("_a", a)] ++ rLocs ls

theorem foldl_nulls {m : Mem} : ∀ (ls : List Ld) (acc : Env),
    (ls.map (fun l => ptrL l.loc l.elem)).foldlM
      (fun acc ld => do let v ← evalExpr (m.toStore acc) ld.init; Except.ok (acc ++ [(ld.name, v)])) acc
      = .ok (acc ++ rLocs ls)
  | [], acc => by simp [rLocs]; rfl
  | l :: ls, acc => by
    have ih := foldl_nulls (m := m) ls (acc ++ [(l.loc, .null)])
    simp only [List.map_cons, List.foldlM_cons, ptrL, nul, ev_null, bind, Except.bind] at ih ⊢
    rw [ih]; simp [rLocs]

theorem disp_frame {root : Ident} {ls : List Ld} {m : Mem} {sv : Value} :
    buildFrame m (dispDef root ls) [sv] = .ok (hFrame sv sv sv 0 0 ls) := by
  simp only [buildFrame, dispDef, List.foldlM_append]
  have := foldl_nulls (m := m) ls [("s", sv), ("_i", .u32 0), ("_j", .u32 0), ("_t", sv), ("_a", sv)]
  simp only [bindParams, List.foldlM_cons, List.foldlM_nil, bind, Except.bind, pure, Except.pure] at this ⊢
  exact this

theorem loc_ne (l : Ld) {x : Ident} (hx : x.length < 3) : l.loc ≠ x := by
  intro h; have := congrArg String.length h
  simp only [Ld.loc, toString, String.length_append] at this
  have h3 : "_r_".length = 3 := rfl
  omega

theorem rLocs_get {ls : List Ld} {l : Ld} (hl : l ∈ ls) : (rLocs ls).get? l.loc = some .null := by
  induction ls with
  | nil => cases hl
  | cons l' ls ih =>
    simp only [rLocs, List.map_cons, Env.get?]
    split
    · rfl
    · rcases List.mem_cons.mp hl with rfl | h
      · contradiction
      · exact ih h

theorem hFrame_get {sv t a : Value} {i j : Nat} {ls : List Ld} {l : Ld} (hl : l ∈ ls) :
    (hFrame sv t a i j ls).get? l.loc = some .null := by
  simp only [hFrame, List.cons_append, Env.get?]
  rw [if_neg (loc_ne l (by decide)).symm, if_neg (loc_ne l (by decide)).symm, if_neg (loc_ne l (by decide)).symm,
    if_neg (loc_ne l (by decide)).symm, if_neg (loc_ne l (by decide)).symm]
  exact rLocs_get hl

/-- The first word, found: the frame holds it in `_a`, the memory as it was. -/
theorem ex_head (hsk : lookupFun q "ssim_skip_ws" = .ok Amcc.Gen.SsimLib.skipWsDef)
    (hfw : lookupFun q "ssim_find_ws" = .ok Amcc.Gen.SsimLib.findWsDef)
    {d : Nat} {m : Mem} {ls : List Ld} {P : Path} {bs : List UInt8} {a n : Nat}
    (hB : readMem m P = some (.arr (bs.map .u8))) (hin : a + n ≤ bs.length) (hn : n < 4294967296)
    {as : List Stmt} {Q : CSubset.Store → Outcome → Prop}
    (k : ∀ K J, K ≤ n → J ≤ n - K → win bs (a + K) J = headW (win bs a n) →
      Ex q (cl q (d + 1)) as (m.toStore (hFrame (.span P a n) (.span P (a + K) (n - K)) (.span P (a + K) J) K J ls)) Q) :
    Ex q (cl q (d + 1)) (headSS ++ as) (m.toStore (hFrame (.span P a n) (.span P a n) (.span P a n) 0 0 ls)) Q := by
  have hi1 := Amcc.Gen.SsimModel.findP_le (fun c => !isWs c) (win bs a n)
  have htl : (win bs a n).length = n := win_length hin
  simp only [headSS, List.cons_append, List.nil_append]
  refine ex_cons (x_call_some (x := "_i") rfl (mapM_evalExpr_cons (ev_var rfl) mapM_evalExpr_nil)
    (Amcc.Gen.SsimLibProof.skipWs_mspec (d := d) hsk hB hin hn)) ?_
  generalize hK : findP (fun c => !isWs c) (win bs a n) = K at *
  refine ex_cons (x_set_var rfl (me_drop (ev_var rfl) rfl (by omega) hn)) ?_
  have hu : win bs (a + K) (n - K) = dropWs (win bs a n) := by
    rw [win_drop (by omega)]; simp only [dropWs, hK]
  have hin' : a + K + (n - K) ≤ bs.length := by omega
  have hn' : n - K < 4294967296 := by omega
  have hj1 := Amcc.Gen.SsimModel.findP_le isWs (win bs (a + K) (n - K))
  rw [win_length hin'] at hj1
  refine ex_cons (x_call_some (x := "_j") rfl (mapM_evalExpr_cons (ev_var rfl) mapM_evalExpr_nil)
    (Amcc.Gen.SsimLibProof.findWs_mspec (d := d) hfw hB hin' hn')) ?_
  generalize hJ : findP isWs (win bs (a + K) (n - K)) = J at *
  refine ex_cons (x_set_var rfl (me_take (ev_var rfl) rfl (by omega) hn')) ?_
  refine k K J (by omega) (by omega) ?_
  rw [win_take (n := n - K) (by omega), hu, headW, ← hu, hJ]

/-- One table's arm whose tag is not the word: skipped. -/
theorem ex_arm_miss {d : Nat} {m : Mem} {loc : Env} {l : Ld} {P : Path} {bs : List UInt8} {a n : Nat}
    (hB : readMem m P = some (.arr (bs.map .u8))) (hin : a + n ≤ bs.length) (hn : n < 4294967296)
    (ha : loc.get? "_a" = some (.span P a n)) (htag : l.tag.length < 4294967296) (hne : win bs a n ≠ l.tag)
    {as : List Stmt} {Q : CSubset.Store → Outcome → Prop}
    (k : Ex q (cl q (d + 1)) as (m.toStore loc) Q) : Ex q (cl q (d + 1)) (arm l :: as) (m.toStore loc) Q := by
  unfold arm
  refine ex_whenB ((me_isBytes (ev_var ha) hB hin hn l.tag htag).trans (by rw [decide_eq_false hne])) (fun h => by cases h) (fun _ => k)

theorem ex_arms_miss {d : Nat} {m : Mem} {loc : Env} {P : Path} {bs : List UInt8} {a n : Nat}
    (hB : readMem m P = some (.arr (bs.map .u8))) (hin : a + n ≤ bs.length) (hn : n < 4294967296)
    (ha : loc.get? "_a" = some (.span P a n)) {as : List Stmt} {Q : CSubset.Store → Outcome → Prop}
    (k : Ex q (cl q (d + 1)) as (m.toStore loc) Q) :
    ∀ (pre : List Ld), (∀ l ∈ pre, l.tag.length < 4294967296) → (∀ l ∈ pre, win bs a n ≠ l.tag) →
      Ex q (cl q (d + 1)) (pre.map arm ++ as) (m.toStore loc) Q
  | [], _, _ => k
  | l :: pre, ht, hne => by
    simp only [List.map_cons, List.cons_append]
    exact ex_arm_miss hB hin hn ha (ht l (by simp)) (hne l (by simp))
      (ex_arms_miss hB hin hn ha k pre (fun l' h => ht l' (by simp [h])) (fun l' h => hne l' (by simp [h])))

/-- **`<Root>_InsertStrptrMaybe(s)`, a table's line**: the first word of the
line is table `l`'s tag, and no earlier table's; `l`'s `InsertStrptrMaybe`
answers `v` (a row or `NULL`, `insertStrptr_*`) in memory `m'`. The call
answers whether it made a row, in `m'`. -/
theorem dispatch_hit {root : Ident} {pre post : List Ld} {l : Ld}
    (hlk : lookupFun q s!"{root}_InsertStrptrMaybe" = .ok (dispDef root (pre ++ l :: post)))
    (hsk : lookupFun q "ssim_skip_ws" = .ok Amcc.Gen.SsimLib.skipWsDef)
    (hfw : lookupFun q "ssim_find_ws" = .ok Amcc.Gen.SsimLib.findWsDef)
    (htags : ∀ l' ∈ pre ++ l :: post, l'.tag.length < 4294967296)
    {d : Nat} {m m' : Mem} {P : Path} {bs : List UInt8} {a n : Nat} {v : Value}
    (hB : readMem m P = some (.arr (bs.map .u8))) (hin : a + n ≤ bs.length) (hn : n < 4294967296)
    (hpre : ∀ l' ∈ pre, l'.tag ≠ headW (win bs a n)) (hl : l.tag = headW (win bs a n))
    (hI : callAt q d m (l.fn "InsertStrptrMaybe") [.span P a n] = .ok (m', some v))
    (hv : v = .null ∨ ∃ r, v = .ptr r) :
    callAt q (d + 1) m s!"{root}_InsertStrptrMaybe" [.span P a n] = .ok (m', some (.bool (isRow v))) := by
  obtain ⟨m'', w, hc, rfl, rfl⟩ := callAt_some (d := d + 1) (P := fun m'' w => m'' = m' ∧ w = .bool (isRow v))
    hlk disp_frame rfl (by
      refine ex_head (d := d) hsk hfw hB hin hn (fun K J hK hJ hw => ?_)
      have hin2 : a + K + J ≤ bs.length := by omega
      have hn2 : J < 4294967296 := by omega
      simp only [List.append_eq, List.nil_append]
      rw [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
      refine ex_arms_miss (loc := hFrame (.span P a n) (.span P (a + K) (n - K)) (.span P (a + K) J) K J
        (pre ++ l :: post)) hB hin2 hn2 rfl ?_ pre (fun l' h => htags l' (by simp [h]))
        (fun l' h e => hpre l' h (by rw [← e, hw]))
      have hlm : l ∈ pre ++ l :: post := by simp
      unfold arm
      refine ex_whenB ((me_isBytes (ev_var rfl) hB hin2 hn2 l.tag (htags l hlm)).trans
        (by rw [decide_eq_true (hw.trans hl.symm)])) (fun _ => ?_) (fun h => by cases h)
      · simp only [List.cons_append, List.nil_append]
        refine ex_call_to (d := d) (by rw [hFrame_get hlm]; rfl) (args1 (ev_var rfl)) hI ?_
        refine ex_ret (x_ret_some (ev_ne_null (by rw [Env.get?_set_self, hFrame_get hlm]; rfl) _ |>.trans ?_))
          ⟨_, rfl, rfl, rfl⟩
        rcases hv with rfl | ⟨r, rfl⟩ <;> rfl)
  exact hc

/-- **`<Root>_InsertStrptrMaybe(s)`, no table's line**: the first word is
no table's tag: `false`, nothing written. -/
theorem dispatch_miss {root : Ident} {ls : List Ld}
    (hlk : lookupFun q s!"{root}_InsertStrptrMaybe" = .ok (dispDef root ls))
    (hsk : lookupFun q "ssim_skip_ws" = .ok Amcc.Gen.SsimLib.skipWsDef)
    (hfw : lookupFun q "ssim_find_ws" = .ok Amcc.Gen.SsimLib.findWsDef)
    (htags : ∀ l' ∈ ls, l'.tag.length < 4294967296)
    {d : Nat} {m : Mem} {P : Path} {bs : List UInt8} {a n : Nat}
    (hB : readMem m P = some (.arr (bs.map .u8))) (hin : a + n ≤ bs.length) (hn : n < 4294967296)
    (hnone : ∀ l' ∈ ls, l'.tag ≠ headW (win bs a n)) :
    callAt q (d + 1) m s!"{root}_InsertStrptrMaybe" [.span P a n] = .ok (m, some (.bool false)) := by
  refine callAt_val (d := d + 1) hlk disp_frame rfl ?_
  refine ex_head (d := d) hsk hfw hB hin hn (fun K J hK hJ hw => ?_)
  refine ex_arms_miss (loc := hFrame (.span P a n) (.span P (a + K) (n - K)) (.span P (a + K) J) K J ls)
    hB (by omega) (by omega) rfl ?_ ls htags (fun l' h e => hnone l' h (by rw [← e, hw]))
  exact ex_ret (x_ret_some (ev_lit_bool false)) ⟨rfl, rfl⟩

end disp

end Amcc.Gen.SsimLoad
