import Valloc.Refine.Lists

/-!
# Block headers in memory

What the header helpers compute on a size word `s + f` (`s` a multiple of
4, `f` the two flag bits), so symbolic execution yields the model's
values.
-/

namespace Valloc.Refine

open Valloc.C Valloc.C.Dsl Valloc.Model

theorem find_size' : P.find "tlsf_size" = some fSize := by rfl
theorem find_isFree' : P.find "tlsf_is_free" = some fIsFree := by rfl
theorem find_isPrevFree' : P.find "tlsf_is_prev_free" = some fIsPrevFree := by rfl
theorem find_next' : P.find "tlsf_next" = some fNext := by rfl

/-- Reading a size word. -/
theorem eval_size {st : St} {env : Env} {n : Nat} {loc : Nat → Nat} {e : Exp} {b s f : Nat}
    (he : eval P (n + 1) st env e = .ok (pt st loc b)) (hw : HdrOk st loc b)
    (hx : st.word (b + 8) = .int .w64 (s + f)) (hs : s % 4 = 0) (hf : f < 4) (hlt : s < 2 ^ 64) :
    eval P (n + 1) st env (.call "tlsf_size" [e]) = .ok (.int .w64 s) := by
  refine eval_call find_size' rfl (evalArgs_cons he evalArgs_nil) rfl rfl ?_
  have := hw.w8; have := hw.l8; have := hw.base
  apply eval_then
  · crun
  · simp

theorem eval_isFree {st : St} {env : Env} {n : Nat} {loc : Nat → Nat} {e : Exp} {b s f : Nat}
    (he : eval P (n + 1) st env e = .ok (pt st loc b)) (hw : HdrOk st loc b)
    (hx : st.word (b + 8) = .int .w64 (s + f)) (hs : s % 4 = 0) (hf : f < 4) :
    eval P (n + 1) st env (.call "tlsf_is_free" [e]) = .ok (.int .w64 (f &&& 1)) := by
  refine eval_call find_isFree' rfl (evalArgs_cons he evalArgs_nil) rfl rfl ?_
  have := hw.w8; have := hw.l8; have := hw.base
  apply eval_then
  · crun
  · rfl

theorem eval_isPrevFree {st : St} {env : Env} {n : Nat} {loc : Nat → Nat} {e : Exp} {b s f : Nat}
    (he : eval P (n + 1) st env e = .ok (pt st loc b)) (hw : HdrOk st loc b)
    (hx : st.word (b + 8) = .int .w64 (s + f)) (hs : s % 4 = 0) (hf : f < 4) :
    eval P (n + 1) st env (.call "tlsf_is_prev_free" [e]) = .ok (.int .w64 (f &&& 2)) := by
  refine eval_call find_isPrevFree' rfl (evalArgs_cons he evalArgs_nil) rfl rfl ?_
  have := hw.w8; have := hw.l8; have := hw.base
  apply eval_then
  · crun
  · rfl

end Valloc.Refine

namespace Valloc.Refine

open Valloc.C Valloc.C.Dsl Valloc.Model

theorem find_remove : P.find "tlsf_remove" = some fRemove := by rfl
theorem find_insert : P.find "tlsf_insert" = some fInsert := by rfl

/-- `tlsf_remove(h, b)`: unlink `b` from the list of its size class. -/
theorem remove_spec {X : Ext} {n : Nat} {st : St} {hid : Nat} {loc : Nat → Nat}
    {L : Nat → List Nat} {b s f : Nat} {pre post : List Nat}
    (hx : st.word (b + 8) = .int .w64 (s + f)) (hs4 : s % 4 = 0) (hf : f < 4)
    (hslt : s < 2 ^ 30)
    (hL : L (insertClass s) = pre ++ b :: post) (hnd : (L (insertClass s)).Nodup)
    (hsp : ∀ x ∈ L (insertClass s), ∀ y ∈ L (insertClass s), x ≠ y → x + 32 ≤ y ∨ y + 32 ≤ x)
    (hd : st.Disjoint) (hctl : CtlOk st hid loc L) (hlok : LOk st loc none (L (insertClass s)) none)
    (hw : ∀ x ∈ L (insertClass s), WordsOk st loc x) :
    ∃ st', callStmt P X (n + 3) "tlsf_remove" [.obj hid, pt st loc b] st = .ok (.unit, st') ∧
      st'.regions = st.regions ∧
      (∀ a, (∀ x, pre.getLast? = some x → a ≠ x + 16) → (∀ x, post.head? = some x → a ≠ x + 24) →
        st'.word a = st.word a) ∧
      (∀ id f i, (id ≠ hid ∨ (f ≠ .heads ∧ f ≠ .sl_bitmap ∧ f ≠ .fl_bitmap)) →
        st'.obj id f i = st.obj id f i) ∧
      LOk st' loc none (pre ++ post) none ∧
      CtlOk st' hid loc (upd L (insertClass s) (pre ++ post)) := by
  have hc : insertClass s < classes := insertClass_lt_classes (by omega)
  have hbmem : b ∈ L (insertClass s) := by rw [hL]; simp
  have hwb := hw b hbmem
  obtain ⟨st', hcall, rest⟩ := unlink_spec (X := X) (n := n) hc hL hnd hsp hd hctl hlok hw
  refine ⟨st', ?_, rest⟩
  apply callStmt_ok_void find_remove rfl _ rfl
  show exec _ _ _ _ _ fRemove.body = _
  simp only [fRemove]
  cunfold
  crun

/-- `tlsf_insert(h, b)`: push `b` on the list of its size class. -/
theorem insert_spec {X : Ext} {n : Nat} {st : St} {hid : Nat} {loc : Nat → Nat}
    {L : Nat → List Nat} {b s f : Nat}
    (hx : st.word (b + 8) = .int .w64 (s + f)) (hs4 : s % 4 = 0) (hf : f < 4)
    (hslt : s < 2 ^ 30)
    (hbn : b ∉ L (insertClass s)) (hnd : (L (insertClass s)).Nodup)
    (hsp : ∀ x ∈ L (insertClass s), x + 32 ≤ b ∨ b + 32 ≤ x)
    (hspl : ∀ x ∈ L (insertClass s), ∀ y ∈ L (insertClass s), x ≠ y → x + 32 ≤ y ∨ y + 32 ≤ x)
    (hd : st.Disjoint) (hctl : CtlOk st hid loc L) (hlok : LOk st loc none (L (insertClass s)) none)
    (hw : ∀ x ∈ L (insertClass s), WordsOk st loc x) (hwb : WordsOk st loc b) :
    ∃ st', callStmt P X (n + 3) "tlsf_insert" [.obj hid, pt st loc b] st = .ok (.unit, st') ∧
      st'.regions = st.regions ∧
      (∀ a, a ≠ b + 16 → a ≠ b + 24 → (∀ x, (L (insertClass s)).head? = some x → a ≠ x + 24) →
        st'.word a = st.word a) ∧
      (∀ id f i, (id ≠ hid ∨ (f ≠ .heads ∧ f ≠ .sl_bitmap ∧ f ≠ .fl_bitmap)) →
        st'.obj id f i = st.obj id f i) ∧
      LOk st' loc none (b :: L (insertClass s)) none ∧
      CtlOk st' hid loc (upd L (insertClass s) (b :: L (insertClass s))) := by
  have hc : insertClass s < classes := insertClass_lt_classes (by omega)
  obtain ⟨st', hcall, rest⟩ :=
    link_spec (X := X) (n := n) hc hbn hnd hsp hspl hd hctl hlok hw hwb
  refine ⟨st', ?_, rest⟩
  apply callStmt_ok_void find_insert rfl _ rfl
  show exec _ _ _ _ _ fInsert.body = _
  simp only [fInsert]
  cunfold
  crun

end Valloc.Refine
