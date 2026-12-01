import Valloc.Refine.Rep
import Valloc.Refine.Tactic
import Valloc.Refine.Exec

/-!
# Class lists in memory

Unlinking a block from a class list and pushing one on, as the C does it:
which words change and why the result represents the edited list.
-/

namespace Valloc.Refine

open Valloc.C Valloc.Model

theorem LOk.single {st : St} {loc : Nat → Nat} {prev nxt : Option Nat} {y : Nat} :
    LOk st loc prev [y] nxt ↔ st.word (y + 24) = pto st loc prev ∧ st.word (y + 16) = pto st loc nxt := by
  simp [LOk]

/-- Changing only the last element's next word. -/
theorem LOk.set_last {st st' : St} {loc : Nat → Nat} (hr : st'.regions = st.regions)
    {prev nxt nxt' : Option Nat} {ys : List Nat} {y : Nat} (hnd : (ys ++ [y]).Nodup)
    (h : LOk st loc prev (ys ++ [y]) nxt)
    (w24 : ∀ x ∈ ys ++ [y], st'.word (x + 24) = st.word (x + 24))
    (w16 : ∀ x ∈ ys, st'.word (x + 16) = st.word (x + 16))
    (wy : st'.word (y + 16) = pto st loc nxt') :
    LOk st' loc prev (ys ++ [y]) nxt' := by
  rw [LOk_append] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨LOk.frame hr h1 (fun x hx => ⟨w16 x hx, w24 x (by simp [hx])⟩), ?_⟩
  rw [LOk.single] at h2 ⊢
  refine ⟨by rw [w24 y (by simp), h2.1, pto_congr hr], by rw [wy, pto_congr hr]⟩

/-- Changing only the first element's previous word. -/
theorem LOk.set_first {st st' : St} {loc : Nat → Nat} (hr : st'.regions = st.regions)
    {prev prev' nxt : Option Nat} {y : Nat} {ys : List Nat} (hnd : (y :: ys).Nodup)
    (h : LOk st loc prev (y :: ys) nxt)
    (w16 : ∀ x ∈ y :: ys, st'.word (x + 16) = st.word (x + 16))
    (w24 : ∀ x ∈ ys, st'.word (x + 24) = st.word (x + 24))
    (wy : st'.word (y + 24) = pto st loc prev') :
    LOk st' loc prev' (y :: ys) nxt := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [wy, pto_congr hr], by rw [w16 y (by simp), h2, pto_congr hr], ?_⟩
  exact LOk.frame hr h3 (fun x hx => ⟨w16 x (by simp [hx]), w24 x hx⟩)

end Valloc.Refine

namespace Valloc.Refine

open Valloc.C Valloc.Model

/-- Clearing bit `k` of a 32-bit word, as `m & ~(1u << k)`. -/
theorem testBit_clear {m k : Nat} (hm : m < 2 ^ 32) (hk : k < 32) (i : Nat) :
    (m &&& (4294967295 - (1 <<< k) % 4294967296)).testBit i = (m.testBit i && decide (i ≠ k)) := by
  have h1 : (1 <<< k) % 4294967296 = 2 ^ k := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hk)
  rw [h1, Nat.testBit_and, show (4294967295 : Nat) - 2 ^ k = 2 ^ 32 - 1 - 2 ^ k by rfl,
    testBit_compl (Nat.pow_lt_pow_right (by omega) hk), Nat.testBit_two_pow]
  by_cases hi : i < 32
  · by_cases hik : i = k
    · subst hik; simp
    · simp [hi, hik, Ne.symm hik]
  · have : m.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm
      (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hi, this]

/-- Setting bit `k`, as `m | (1u << k)`. -/
theorem testBit_set {m k : Nat} (hk : k < 32) (i : Nat) :
    (m ||| (1 <<< k) % 4294967296).testBit i = (m.testBit i || decide (i = k)) := by
  have h1 : (1 <<< k) % 4294967296 = 2 ^ k := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hk)
  rw [h1, Nat.testBit_or, Nat.testBit_two_pow]
  by_cases hik : i = k
  · subst hik; simp
  · simp [hik, Ne.symm hik]

theorem lt_of_testBit {m : Nat} (h : ∀ i, 32 ≤ i → m.testBit i = false) : m < 2 ^ 32 :=
  Nat.lt_pow_two_of_testBit m (fun i hi => h i hi)

/-- `L` with entry `c` replaced. -/
def upd {β : Type} (L : Nat → β) (c : Nat) (x : β) : Nat → β := fun c' => if c' = c then x else L c'

@[simp] theorem upd_same {β : Type} {L : Nat → β} {c : Nat} {x : β} : upd L c x c = x := by simp [upd]
theorem upd_other {β : Type} {L : Nat → β} {c c' : Nat} {x : β} (h : c' ≠ c) : upd L c x c' = L c' := by
  simp [upd, h]

/-- A list changes but stays (non-)empty: only its head entry changes. -/
theorem CtlOk.set_head {st st' : St} {hid : Nat} {loc : Nat → Nat} {L : Nat → List Nat}
    {c : Nat} {l : List Nat} (h : CtlOk st hid loc L) (hc : c < classes)
    (hr : st'.regions = st.regions) (hl : l.isEmpty = (L c).isEmpty)
    (hobj : ∀ f i, ¬(f = .heads ∧ i = c) → st'.obj hid f i = st.obj hid f i)
    (hhead : st'.obj hid .heads c = pto st loc l.head?) :
    CtlOk st' hid loc (upd L c l) := by
  have hupd : ∀ c', (upd L c l c').isEmpty = (L c').isEmpty := by
    intro c'; by_cases e : c' = c
    · subst e; simp [hl]
    · rw [upd_other e]
  refine ⟨?_, ?_, ?_⟩
  · intro c' hc'
    by_cases e : c' = c
    · subst e; rw [hhead, pto_congr hr]; simp
    · rw [hobj _ _ (by simp [e]), h.heads c' hc', pto_congr hr, upd_other e]
  · intro fl hfl
    obtain ⟨m, hm1, hm2, hm3⟩ := h.slbm fl hfl
    refine ⟨m, by rw [hobj _ _ (by simp)]; exact hm1, hm2, fun i hi => by rw [hm3 i hi, hupd]⟩
  · obtain ⟨m, hm1, hm2, hm3⟩ := h.flbm
    refine ⟨m, by rw [hobj _ _ (by simp)]; exact hm1, hm2, fun i hi => by simp only [hm3 i hi, hupd]⟩

end Valloc.Refine

namespace Valloc.Refine

open Valloc.C Valloc.Model

theorem eq_zero_iff_testBit {x : Nat} (hx : x < 2 ^ 32) : x = 0 ↔ ∀ i < 32, x.testBit i = false := by
  constructor
  · rintro rfl i _; simp
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 32
    · rw [h i hi]; simp
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))]
      simp

theorem clear_lt {m k : Nat} (hm : m < 2 ^ 32) : m &&& (4294967295 - (1 <<< k) % 4294967296) < 2 ^ 32 :=
  Nat.lt_of_le_of_lt Nat.and_le_left hm

/-- A list becomes empty: its head entry is cleared, its second-level bit,
and the first-level bit if its whole row is now empty. -/
theorem CtlOk.clear {st st' : St} {hid : Nat} {loc : Nat → Nat} {L : Nat → List Nat} {c m fm : Nat}
    (h : CtlOk st hid loc L) (hc : c < classes) (hr : st'.regions = st.regions) (hne : L c ≠ [])
    (hm : st.obj hid .sl_bitmap (c / 32) = .int .w32 m) (hfm : st.obj hid .fl_bitmap 0 = .int .w32 fm)
    (hobj : ∀ f i, ¬((f = .heads ∧ i = c) ∨ (f = .sl_bitmap ∧ i = c / 32) ∨ (f = .fl_bitmap ∧ i = 0)) →
      st'.obj hid f i = st.obj hid f i)
    (hhead : st'.obj hid .heads c = .null)
    (hsl : st'.obj hid .sl_bitmap (c / 32) =
      .int .w32 (m &&& (4294967295 - (1 <<< (c % 32)) % 4294967296)))
    (hfl : st'.obj hid .fl_bitmap 0 =
      .int .w32 (if m &&& (4294967295 - (1 <<< (c % 32)) % 4294967296) = 0
        then fm &&& (4294967295 - (1 <<< (c / 32)) % 4294967296) else fm)) :
    CtlOk st' hid loc (upd L c []) := by
  have hc' : c / 32 < 24 := by unfold classes at hc; omega
  obtain ⟨m₀, hm1, hm2, hm3⟩ := h.slbm (c / 32) hc'
  rw [hm] at hm1; cases hm1
  obtain ⟨fm₀, hf1, hf2, hf3⟩ := h.flbm
  rw [hfm] at hf1; cases hf1
  have hcdecomp : c / 32 * 32 + c % 32 = c := by omega
  -- the new second-level word
  let m' := m &&& (4294967295 - (1 <<< (c % 32)) % 4294967296)
  have hm'lt : m' < 2 ^ 32 := clear_lt hm2
  have hm'bit : ∀ i < 32, m'.testBit i = !(upd L c [] (c / 32 * 32 + i)).isEmpty := by
    intro i hi
    show (m &&& _).testBit i = _
    rw [testBit_clear hm2 (by omega), hm3 i hi]
    by_cases e : i = c % 32
    · subst e; rw [hcdecomp]; simp
    · rw [upd_other (by omega)]; simp [e]
  -- rows other than c's are unchanged
  have hrow : ∀ i j, i ≠ c / 32 → j < 32 → upd L c [] (i * 32 + j) = L (i * 32 + j) := by
    intro i j hi hj; exact upd_other (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro c' hc''
    by_cases e : c' = c
    · subst e; rw [hhead]; simp
    · rw [hobj _ _ (by simp [e]), h.heads c' hc'', pto_congr hr, upd_other e]
  · intro fl hfl
    by_cases e : fl = c / 32
    · subst e; exact ⟨m', hsl, hm'lt, hm'bit⟩
    · obtain ⟨k, hk1, hk2, hk3⟩ := h.slbm fl hfl
      refine ⟨k, by rw [hobj _ _ (by simp [e])]; exact hk1, hk2, fun i hi => ?_⟩
      rw [hk3 i hi, hrow fl i e hi]
  · -- the first-level word
    have hrowany : ∀ i, i ≠ c / 32 → ((List.range 32).any fun j => !(upd L c [] (i * 32 + j)).isEmpty) =
        ((List.range 32).any fun j => !(L (i * 32 + j)).isEmpty) := by
      intro i hi
      rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
      constructor
      · rintro ⟨j, hj, h⟩
        exact ⟨j, hj, by rwa [hrow i j hi (List.mem_range.1 hj)] at h⟩
      · rintro ⟨j, hj, h⟩
        exact ⟨j, hj, by rwa [hrow i j hi (List.mem_range.1 hj)]⟩
    have hany : ((List.range 32).any fun j => !(upd L c [] (c / 32 * 32 + j)).isEmpty) = decide (m' ≠ 0) := by
      rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff, ne_eq, eq_zero_iff_testBit hm'lt]
      constructor
      · rintro ⟨j, hj, hj2⟩ hall
        have := hall j (List.mem_range.1 hj)
        rw [hm'bit j (List.mem_range.1 hj), hj2] at this; cases this
      · intro hnot
        apply Classical.byContradiction
        intro hno
        apply hnot
        intro i hi
        rw [hm'bit i hi]
        cases e : (upd L c [] (c / 32 * 32 + i)).isEmpty
        · exact absurd ⟨i, List.mem_range.2 hi, by simp [e]⟩ hno
        · rfl
    by_cases hz : m' = 0
    · refine ⟨fm &&& (4294967295 - (1 <<< (c / 32)) % 4294967296), ?_, clear_lt hf2, ?_⟩
      · rw [hfl]; simp only [m'] at hz; simp [hz]
      · intro i hi
        rw [testBit_clear hf2 (by omega), hf3 i hi]
        by_cases e : i = c / 32
        · subst e; rw [hany]; simp [hz]
        · rw [hrowany i e]; simp [e]
    · refine ⟨fm, ?_, hf2, ?_⟩
      · rw [hfl]; simp only [m'] at hz; simp [hz]
      · intro i hi
        rw [hf3 i hi]
        by_cases e : i = c / 32
        · subst e
          rw [hany]
          -- the row had list c, so it was non-empty before, and it still is
          have h1 : ((List.range 32).any fun j => !(L (c / 32 * 32 + j)).isEmpty) = true := by
            rw [List.any_eq_true]
            exact ⟨c % 32, List.mem_range.2 (by omega), by rw [hcdecomp]; simp [hne]⟩
          simp [h1, hz, hi]
        · rw [hrowany i e]

end Valloc.Refine

namespace Valloc.Refine

open Valloc.C Valloc.Model

/-- After unlinking `b`, the list without `b` is in memory, provided the
predecessor's next word and the successor's previous word were updated
and nothing else in the list changed. -/
theorem LOk_unlink {st st' : St} {loc : Nat → Nat} (hr : st'.regions = st.regions)
    {pre post : List Nat} {b : Nat} (hnd : (pre ++ b :: post).Nodup)
    (h : LOk st loc none (pre ++ b :: post) none)
    (hw16 : ∀ x ∈ pre ++ post, pre.getLast? ≠ some x → st'.word (x + 16) = st.word (x + 16))
    (hw24 : ∀ x ∈ pre ++ post, post.head? ≠ some x → st'.word (x + 24) = st.word (x + 24))
    (hp : ∀ p, pre.getLast? = some p → st'.word (p + 16) = pto st loc post.head?)
    (hq : ∀ q, post.head? = some q → st'.word (q + 24) = pto st loc pre.getLast?) :
    LOk st' loc none (pre ++ post) none := by
  rw [List.nodup_append] at hnd
  obtain ⟨hnpre, hnpost', hdis⟩ := hnd
  rw [List.nodup_cons] at hnpost'
  rw [LOk_append] at h ⊢
  obtain ⟨hpre, hb⟩ := h
  obtain ⟨_, _, hpost⟩ := hb
  constructor
  · -- the part before b, its last next word now the successor
    rcases List.eq_nil_or_concat pre with rfl | ⟨ys, y, rfl⟩
    · trivial
    · rw [List.concat_eq_append] at *
      have hlast : (ys ++ [y]).getLast? = some y := by simp
      have hys : ∀ x ∈ ys, x ≠ y := by
        have := hnpre; rw [List.nodup_append] at this
        exact fun x hx e => this.2.2 x hx y (by simp) e
      apply LOk.set_last hr hnpre (by simpa using hpre)
      · intro x hx
        apply hw24 x (List.mem_append_left _ hx)
        intro hq'
        cases post with
        | nil => simp at hq'
        | cons q qs =>
          simp only [List.head?_cons, Option.some.injEq] at hq'
          exact hdis x hx q (by simp) hq'.symm
      · intro x hx
        apply hw16 x (List.mem_append_left _ (List.mem_append_left _ hx))
        rw [hlast]; intro e; simp only [Option.some.injEq] at e
        exact hys x hx e.symm
      · rw [hp y hlast]; cases post <;> simp
  · -- the part after b, its first previous word now the predecessor
    cases post with
    | nil => trivial
    | cons q qs =>
      have hlo : lastOr none pre = pre.getLast? := by simp [lastOr]
      rw [hlo]
      apply LOk.set_first hr (by simpa using hnpost'.2) hpost
      · intro x hx
        apply hw16 x (by simp [hx])
        intro e
        have hxpre : x ∈ pre := List.mem_of_getLast? e
        exact hdis x hxpre x (by simp [hx]) rfl
      · intro x hx
        apply hw24 x (by simp [hx])
        simp only [List.head?_cons, ne_eq, Option.some.injEq]
        intro e; subst e
        exact (List.nodup_cons.1 hnpost'.2).1 hx
      · exact hq q rfl

end Valloc.Refine

namespace Valloc.Refine

open Valloc.C Valloc.C.Dsl Valloc.Model

theorem find_unlink : P.find "tlsf_unlink" = some fUnlink := by rfl

/-- What `tlsf_unlink(h, b, c)` does: `b` leaves list `c`. -/
theorem unlink_spec {X : Ext} {n : Nat} {st : St} {hid : Nat} {loc : Nat → Nat}
    {L : Nat → List Nat} {c b : Nat} {pre post : List Nat}
    (hc : c < classes) (hL : L c = pre ++ b :: post) (hnd : (L c).Nodup)
    (hsp : ∀ x ∈ L c, ∀ y ∈ L c, x ≠ y → x + 32 ≤ y ∨ y + 32 ≤ x)
    (hd : st.Disjoint) (hctl : CtlOk st hid loc L) (hlok : LOk st loc none (L c) none)
    (hw : ∀ x ∈ L c, WordsOk st loc x) :
    ∃ st', callStmt P X (n + 2) "tlsf_unlink" [.obj hid, pt st loc b, .int .w32 c] st =
        .ok (.unit, st') ∧
      st'.regions = st.regions ∧
      (∀ a, (∀ x, pre.getLast? = some x → a ≠ x + 16) → (∀ x, post.head? = some x → a ≠ x + 24) →
        st'.word a = st.word a) ∧
      (∀ id f i, (id ≠ hid ∨ (f ≠ .heads ∧ f ≠ .sl_bitmap ∧ f ≠ .fl_bitmap)) →
        st'.obj id f i = st.obj id f i) ∧
      LOk st' loc none (pre ++ post) none ∧
      CtlOk st' hid loc (upd L c (pre ++ post)) := by
  have hbmem : b ∈ L c := by rw [hL]; simp
  have hlok' := hlok
  rw [hL, LOk_append] at hlok'
  obtain ⟨hlpre, hb24, hb16, hlpost⟩ := hlok'
  have hwb := hw b hbmem
  have hheadc := hctl.heads c hc
  rw [hL] at hheadc
  have hc32 : c / 32 < 24 := by unfold classes at hc; omega
  obtain ⟨m, hm1, hm2, hm3⟩ := hctl.slbm (c / 32) hc32
  obtain ⟨fm, hf1, hf2, hf3⟩ := hctl.flbm
  have := hwb.w24; have := hwb.w16; have := hwb.l24; have := hwb.l16; have := hwb.base
  have := hwb.w0
  rcases List.eq_nil_or_concat pre with rfl | ⟨pre', p, rfl⟩
  · cases post with
    | nil =>
      -- b is alone: the list becomes empty
      simp only [lastOr, List.getLast?_nil, Option.or_none, pto_none, List.head?_nil,
        List.nil_append, List.head?_cons, pto_some] at hb24 hb16 hheadc
      by_cases hz : m &&& (4294967295 - (1 <<< (c % 32)) % 4294967296) = 0
      · apply Exists.intro
        constructor
        · apply callStmt_ok find_unlink rfl _ rfl
          show exec _ _ _ _ _ fUnlink.body = _
          simp only [fUnlink]
          cunfold
          simp only [seqs, when]
          crun
        · refine ⟨rfl, fun a _ _ => rfl, ?_, trivial, ?_⟩
          · intro id f i h
            simp only [St.setObj_obj]
            rcases h with h | h <;> simp_all
          · simp only [List.nil_append]
            refine CtlOk.clear hctl hc ?_ (by rw [hL]; simp) hm1 hf1 ?_ ?_ ?_ ?_
            · rfl
            · intro f i h
              simp only [St.setObj_obj]
              split <;> (try split) <;> (try split) <;> simp_all
            · simp [St.setObj_obj]
            · simp [St.setObj_obj]
            · simp [St.setObj_obj, hz]
      · apply Exists.intro
        constructor
        · apply callStmt_ok find_unlink rfl _ rfl
          show exec _ _ _ _ _ fUnlink.body = _
          simp only [fUnlink]
          cunfold
          simp only [seqs, when]
          crun
        · refine ⟨rfl, fun a _ _ => rfl, ?_, trivial, ?_⟩
          · intro id f i h
            simp only [St.setObj_obj]
            rcases h with h | h <;> simp_all
          · simp only [List.nil_append]
            refine CtlOk.clear hctl hc ?_ (by rw [hL]; simp) hm1 hf1 ?_ ?_ ?_ ?_
            · rfl
            · intro f i h
              simp only [St.setObj_obj]
              split <;> (try split) <;> simp_all
            · simp [St.setObj_obj]
            · simp [St.setObj_obj]
            · simp [St.setObj_obj, hz, hf1]
    | cons q post' =>
      -- b is first, q follows
      simp only [lastOr, List.getLast?_nil, Option.or_none, pto_none, List.head?_cons,
        Option.or_some, pto_some, List.nil_append] at hb24 hb16 hheadc
      have hq : q ∈ L c := by rw [hL]; simp
      have hwq := hw q hq
      have hqb : q ≠ b := by
        intro e; subst e; rw [hL] at hnd; simp at hnd
      have hsqb := hsp q hq b hbmem hqb
      have := hwq.w24; have := hwq.l24; have := hwq.base; have := hwq.w0
      apply Exists.intro
      constructor
      · apply callStmt_ok find_unlink rfl _ rfl
        show exec _ _ _ _ _ fUnlink.body = _
        simp only [fUnlink]
        cunfold
        simp only [seqs, when]
        crun
      · refine ⟨rfl, ?_, ?_, ?_, ?_⟩
        · intro a _ ha
          have := ha q rfl
          simp [St.setObj_word, this]
        · intro id f i h
          simp only [St.setObj_obj]
          rcases h with h | h <;> simp_all
        · refine LOk_unlink (st := st) ?_ (by rw [← hL]; exact hnd) (by rw [← hL]; exact hlok)
            ?_ ?_ ?_ ?_
          · rfl
          · intro x hx _
            simp only [St.setObj_word, St.write_word]
            have : x + 16 ≠ q + 24 := by
              by_cases e : x = q
              · omega
              · have hxL : x ∈ L c := by
                  rw [hL]; simp only [List.nil_append, List.mem_cons] at hx ⊢
                  rcases hx with h | h <;> simp [h]
                have := hsp x hxL q hq e; omega
            rw [if_neg this]
          · intro x hx hne
            simp only [St.setObj_word, St.write_word]
            have : x ≠ q := fun e => hne (by simp [e])
            simp [this]
          · intro p hp; simp at hp
          · intro q' hq'
            simp only [List.head?_cons, Option.some.injEq] at hq'
            subst hq'
            simp [St.setObj_word]
        · refine CtlOk.set_head hctl hc ?_ (by rw [hL]; simp) ?_ ?_
          · rfl
          · intro f i h
            simp only [St.setObj_obj]
            simp_all
          · simp [St.setObj_obj]
  · -- b has a predecessor p
    simp only [List.concat_eq_append] at *
    simp only [lastOr, List.getLast?_append, List.getLast?_singleton, Option.or_some,
      pto_some] at hb24
    have hp : p ∈ L c := by rw [hL]; simp
    have hwp := hw p hp
    have hpb : p ≠ b := by
      intro e; subst e; rw [hL] at hnd; simp [List.nodup_append] at hnd
    have hspb := hsp p hp b hbmem hpb
    -- the list head is in pre, so it is not b
    obtain ⟨h0, hh0, hh0m⟩ : ∃ h0, (pre' ++ [p] ++ b :: post).head? = some h0 ∧ h0 ∈ pre' ++ [p] := by
      cases pre' with
      | nil => exact ⟨p, rfl, by simp⟩
      | cons x xs => exact ⟨x, rfl, by simp⟩
    have hh0L : h0 ∈ L c := by rw [hL]; exact List.mem_append.2 (Or.inl hh0m)
    have hh0b : h0 ≠ b := by
      intro e; subst e; rw [hL] at hnd
      rw [List.nodup_append] at hnd
      exact hnd.2.2 h0 hh0m h0 (by simp) rfl
    rw [hh0] at hheadc
    simp only [pto_some] at hheadc
    have hwh := hw h0 hh0L
    have := hwp.w16; have := hwp.l16; have := hwp.base; have := hwp.w0; have := hwh.w0
    have hmemL : ∀ x ∈ pre' ++ [p] ++ post, x ∈ L c := by
      intro x hx; rw [hL]
      rcases List.mem_append.1 hx with h | h
      · exact List.mem_append.2 (Or.inl h)
      · exact List.mem_append.2 (Or.inr (List.mem_cons_of_mem _ h))
    cases post with
    | nil =>
      simp only [List.head?_nil, Option.or_none, pto_none] at hb16
      apply Exists.intro
      constructor
      · apply callStmt_ok find_unlink rfl _ rfl
        show exec _ _ _ _ _ fUnlink.body = _
        simp only [fUnlink]
        cunfold
        simp only [seqs, when]
        crun
      · refine ⟨rfl, ?_, fun _ _ _ _ => rfl, ?_, ?_⟩
        · intro a hap _
          have := hap p (by simp)
          simp [this]
        · refine LOk_unlink (st := st) ?_ (by rw [← hL]; exact hnd) (by rw [← hL]; exact hlok)
            ?_ ?_ ?_ ?_
          · rfl
          · intro x hx hne
            simp only [St.write_word]
            have : x ≠ p := fun e => hne (by simp [e])
            rw [if_neg (by omega)]
          · intro x hx _
            simp only [St.write_word]
            have : x + 24 ≠ p + 16 := by
              by_cases e : x = p
              · omega
              · have := hsp x (hmemL x hx) p hp e; omega
            rw [if_neg this]
          · intro p' hp'
            simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
              Option.some.injEq] at hp'
            subst hp'; simp
          · intro q hq; simp at hq
        · refine CtlOk.set_head hctl hc ?_ (by rw [hL]; cases pre' <;> rfl) ?_ ?_
          · rfl
          · intro f i _; rfl
          · show st.obj hid .heads c = _
            rw [hctl.heads c hc, hL]
            cases pre' <;> rfl
    | cons q post' =>
      simp only [List.head?_cons, Option.or_some, pto_some] at hb16
      have hq : q ∈ L c := by rw [hL]; simp
      have hwq := hw q hq
      have hqb : q ≠ b := by
        intro e; subst e; rw [hL] at hnd; simp [List.nodup_append] at hnd
      have hpq : p ≠ q := by
        intro e; subst e; rw [hL] at hnd; simp [List.nodup_append] at hnd
      have hsqp := hsp q hq p hp (Ne.symm hpq)
      have := hwq.w24; have := hwq.l24; have := hwq.base; have := hwq.w0
      apply Exists.intro
      constructor
      · apply callStmt_ok find_unlink rfl _ rfl
        show exec _ _ _ _ _ fUnlink.body = _
        simp only [fUnlink]
        cunfold
        simp only [seqs, when]
        crun
      · refine ⟨rfl, ?_, fun _ _ _ _ => rfl, ?_, ?_⟩
        · intro a hap haq
          have h1 := hap p (by simp)
          have h2 := haq q rfl
          simp [h1, h2]
        · refine LOk_unlink (st := st) ?_ (by rw [← hL]; exact hnd) (by rw [← hL]; exact hlok)
            ?_ ?_ ?_ ?_
          · rfl
          · intro x hx hne
            simp only [St.write_word]
            have h1 : x ≠ p := fun e => hne (by simp [e])
            have h2 : x + 16 ≠ q + 24 := by
              by_cases e : x = q
              · omega
              · have := hsp x (hmemL x hx) q hq e; omega
            rw [if_neg (by omega), if_neg h2]
          · intro x hx hne
            simp only [St.write_word]
            have h1 : x ≠ q := fun e => hne (by simp [e])
            have h2 : x + 24 ≠ p + 16 := by
              by_cases e : x = p
              · omega
              · have := hsp x (hmemL x hx) p hp e; omega
            rw [if_neg h2, if_neg (by omega)]
          · intro p' hp'
            simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
              Option.some.injEq] at hp'
            subst hp'; simp
          · intro q' hq'
            simp only [List.head?_cons, Option.some.injEq] at hq'
            subst hq'
            simp only [St.write_word]
            rw [if_neg (by omega)]
            simp
        · refine CtlOk.set_head hctl hc ?_ (by rw [hL]; cases pre' <;> rfl) ?_ ?_
          · rfl
          · intro f i _; rfl
          · show st.obj hid .heads c = _
            rw [hctl.heads c hc, hL]
            cases pre' <;> rfl

end Valloc.Refine

namespace Valloc.Refine

open Valloc.C Valloc.C.Dsl Valloc.Model

theorem set_lt {m k : Nat} (hm : m < 2 ^ 32) (hk : k < 32) : m ||| (1 <<< k) % 4294967296 < 2 ^ 32 := by
  apply Nat.or_lt_two_pow hm
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hk)]
  exact Nat.pow_lt_pow_right (by omega) hk

/-- A block is pushed on list `c`: its head entry and both bitmap bits are set. -/
theorem CtlOk.push {st st' : St} {hid : Nat} {loc : Nat → Nat} {L : Nat → List Nat} {c m fm b : Nat}
    (h : CtlOk st hid loc L) (hc : c < classes) (hr : st'.regions = st.regions)
    (hm : st.obj hid .sl_bitmap (c / 32) = .int .w32 m) (hfm : st.obj hid .fl_bitmap 0 = .int .w32 fm)
    (hobj : ∀ f i, ¬((f = .heads ∧ i = c) ∨ (f = .sl_bitmap ∧ i = c / 32) ∨ (f = .fl_bitmap ∧ i = 0)) →
      st'.obj hid f i = st.obj hid f i)
    (hhead : st'.obj hid .heads c = pt st loc b)
    (hsl : st'.obj hid .sl_bitmap (c / 32) = .int .w32 (m ||| (1 <<< (c % 32)) % 4294967296))
    (hfl : st'.obj hid .fl_bitmap 0 = .int .w32 (fm ||| (1 <<< (c / 32)) % 4294967296)) :
    CtlOk st' hid loc (upd L c (b :: L c)) := by
  have hc' : c / 32 < 24 := by unfold classes at hc; omega
  obtain ⟨m₀, hm1, hm2, hm3⟩ := h.slbm (c / 32) hc'
  rw [hm] at hm1; cases hm1
  obtain ⟨fm₀, hf1, hf2, hf3⟩ := h.flbm
  rw [hfm] at hf1; cases hf1
  have hcdecomp : c / 32 * 32 + c % 32 = c := by omega
  have hrow : ∀ i j, i ≠ c / 32 → j < 32 → upd L c (b :: L c) (i * 32 + j) = L (i * 32 + j) := by
    intro i j hi hj; exact upd_other (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro c' hc''
    by_cases e : c' = c
    · subst e; rw [hhead]; simp [pt_congr hr]
    · rw [hobj _ _ (by simp [e]), h.heads c' hc'', pto_congr hr, upd_other e]
  · intro fl hfl
    by_cases e : fl = c / 32
    · subst e
      refine ⟨_, hsl, set_lt hm2 (by omega), fun i hi => ?_⟩
      rw [testBit_set (by omega), hm3 i hi]
      by_cases e : i = c % 32
      · subst e; rw [hcdecomp]; simp
      · rw [upd_other (by omega)]; simp [e]
    · obtain ⟨k, hk1, hk2, hk3⟩ := h.slbm fl hfl
      refine ⟨k, by rw [hobj _ _ (by simp [e])]; exact hk1, hk2, fun i hi => ?_⟩
      rw [hk3 i hi, hrow fl i e hi]
  · refine ⟨_, hfl, set_lt hf2 (by omega), fun i hi => ?_⟩
    rw [testBit_set (by omega), hf3 i hi]
    by_cases e : i = c / 32
    · subst e
      have h1 : ((List.range 32).any fun j => !(upd L c (b :: L c) (c / 32 * 32 + j)).isEmpty) = true := by
        rw [List.any_eq_true]
        exact ⟨c % 32, List.mem_range.2 (by omega), by rw [hcdecomp]; simp⟩
      simp [h1, hc']
    · have : ((List.range 32).any fun j => !(upd L c (b :: L c) (i * 32 + j)).isEmpty) =
          ((List.range 32).any fun j => !(L (i * 32 + j)).isEmpty) := by
        rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
        constructor
        · rintro ⟨j, hj, h⟩
          exact ⟨j, hj, by rwa [hrow i j e (List.mem_range.1 hj)] at h⟩
        · rintro ⟨j, hj, h⟩
          exact ⟨j, hj, by rwa [hrow i j e (List.mem_range.1 hj)]⟩
      rw [this]; simp [e]

end Valloc.Refine

namespace Valloc.Refine

open Valloc.C Valloc.C.Dsl Valloc.Model

theorem find_link : P.find "tlsf_link" = some fLink := by rfl

/-- Reading a word after writes. -/
macro "cword" : tactic => `(tactic| simp (disch := omega) only [Valloc.C.St.write_word,
  Valloc.C.St.setObj_word, if_pos, if_neg, ↓reduceIte, pt_write, pt_setObj, pto_write, pto_setObj])

/-- What `tlsf_link(h, b, c)` does: `b` goes on the front of list `c`. -/
theorem link_spec {X : Ext} {n : Nat} {st : St} {hid : Nat} {loc : Nat → Nat}
    {L : Nat → List Nat} {c b : Nat}
    (hc : c < classes) (hbn : b ∉ L c) (hnd : (L c).Nodup)
    (hsp : ∀ x ∈ L c, x + 32 ≤ b ∨ b + 32 ≤ x)
    (hspl : ∀ x ∈ L c, ∀ y ∈ L c, x ≠ y → x + 32 ≤ y ∨ y + 32 ≤ x)
    (hd : st.Disjoint) (hctl : CtlOk st hid loc L) (hlok : LOk st loc none (L c) none)
    (hw : ∀ x ∈ L c, WordsOk st loc x) (hwb : WordsOk st loc b) :
    ∃ st', callStmt P X (n + 2) "tlsf_link" [.obj hid, pt st loc b, .int .w32 c] st =
        .ok (.unit, st') ∧
      st'.regions = st.regions ∧
      (∀ a, a ≠ b + 16 → a ≠ b + 24 → (∀ x, (L c).head? = some x → a ≠ x + 24) →
        st'.word a = st.word a) ∧
      (∀ id f i, (id ≠ hid ∨ (f ≠ .heads ∧ f ≠ .sl_bitmap ∧ f ≠ .fl_bitmap)) →
        st'.obj id f i = st.obj id f i) ∧
      LOk st' loc none (b :: L c) none ∧
      CtlOk st' hid loc (upd L c (b :: L c)) := by
  have hheadc := hctl.heads c hc
  have hc32 : c / 32 < 24 := by unfold classes at hc; omega
  obtain ⟨m, hm1, hm2, hm3⟩ := hctl.slbm (c / 32) hc32
  obtain ⟨fm, hf1, hf2, hf3⟩ := hctl.flbm
  have := hwb.w24; have := hwb.w16; have := hwb.l24; have := hwb.l16; have := hwb.base
  have := hwb.w0
  have hctl' := hctl
  generalize hl : L c = l at *
  cases l with
  | nil =>
    simp only [List.head?_nil, pto_none] at hheadc
    apply Exists.intro
    constructor
    · apply callStmt_ok find_link rfl _ rfl
      show exec _ _ _ _ _ fLink.body = _
      simp only [fLink]
      cunfold
      simp only [seqs, when]
      crun
    · refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · intro a h1 h2 _
        simp [h1, h2]
      · intro id f i h
        simp only [St.setObj_obj, St.write_obj]
        rcases h with h | h <;> simp_all
      · simp [LOk]
      · rw [← hl]
        refine CtlOk.push hctl' hc ?_ hm1 hf1 ?_ ?_ ?_ ?_
        · rfl
        · intro f i h
          simp only [St.setObj_obj, St.write_obj]
          split <;> (try split) <;> (try split) <;> simp_all
        · simp [St.setObj_obj]
        · simp [St.setObj_obj]
        · simp [St.setObj_obj]
  | cons x xs =>
    simp only [List.head?_cons, pto_some] at hheadc
    have hx : x ∈ x :: xs := by simp
    have hwx := hw x hx
    have hsx := hsp x hx
    have := hwx.w24; have := hwx.l24; have := hwx.base; have := hwx.w0
    have hxb : x ≠ b := fun e => hbn (by simp [e])
    apply Exists.intro
    constructor
    · apply callStmt_ok find_link rfl _ rfl
      show exec _ _ _ _ _ fLink.body = _
      simp only [fLink]
      cunfold
      simp only [seqs, when]
      crun
    · refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · intro a h1 h2 h3
        have h4 := h3 x rfl
        cword
      · intro id f i h
        simp only [St.setObj_obj, St.write_obj]
        rcases h with h | h <;> simp_all
      · refine ⟨?_, ?_, ?_⟩
        · cword; simp
        · cword; simp
        · refine LOk.set_first (st := st) ?_ hnd hlok ?_ ?_ ?_
          · rfl
          · intro y hy
            have : y = x ∨ y + 32 ≤ x ∨ x + 32 ≤ y := by
              by_cases e : y = x
              · exact Or.inl e
              · exact Or.inr (hspl y hy x hx e)
            have := hsp y hy
            cword
          · intro y hy
            have hyx : y ≠ x := fun e => (List.nodup_cons.1 hnd).1 (e ▸ hy)
            have := hsp y (List.mem_cons_of_mem _ hy)
            have := hspl y (List.mem_cons_of_mem _ hy) x hx hyx
            cword
          · cword; rfl
      · rw [← hl]
        refine CtlOk.push hctl' hc ?_ hm1 hf1 ?_ ?_ ?_ ?_
        · rfl
        · intro f i h
          simp only [St.setObj_obj, St.write_obj]
          split <;> (try split) <;> (try split) <;> simp_all
        · simp [St.setObj_obj]
        · simp [St.setObj_obj]
        · simp [St.setObj_obj]

end Valloc.Refine
