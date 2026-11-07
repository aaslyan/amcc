import Amcc.Gen.SsimModel

/-!
# A row as one ssim line: the requirement properties (card `ssim-read`)

What the reader and the printer are for, proved of the model
(`Gen/SsimModel.lean`) that the generated functions compute:

- the values, in `Nat`/`Int`: a number field reads one or more decimal
  digits of value below `2^w`, and nothing else (`readVal_num`); `i64`
  likewise in `[-2^63, 2^63)` (`readVal_i64`); a string at most `N` bytes,
  every one quote-safe (`readVal_str`);
- the line is whitespace-separated tokens (`tokens`, defined byte by byte),
  the tag, then `name:value` attributes (`readLine_eq`);
- **the round trip** (`read_print`): a valid row printed and read back is the
  same row, whatever the row held before;
- **the rejections**, each with the state it leaves (the defaults, then the
  attributes before the bad one): an attribute without `:`, an unknown name,
  a value the field rejects — a malformed number, one past the width, a
  string too long or with a byte `amc` would quote (`readAttrs_fail`,
  `readAttr_*`, `read_reject`); a wrong tag leaves the row untouched
  (`read_badtag`);
- **field-order independence** (`read_perm`) and **defaults** for the fields
  no attribute names (`read_missing`).
-/

namespace Amcc.Gen.SsimModel

open Templates.Ssim (Kind Fld)
open Amcc.Gen.SsimLib (isWs isSafe findP decNZ decStr i64Str strOut)
open Amcc.Gen.SpanLib (parseU64 parseI64 findByte toInt64 isDigit decVal decFrom i64Req
  parseU64_eq parseI64_eq)

/-! ## Scans -/

theorem findP_le (P : UInt8 → Bool) (w : List UInt8) : findP P w ≤ w.length := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons c w ih => simp only [findP]; split <;> simp <;> omega

theorem findP_append {P : UInt8 → Bool} {a : List UInt8} (h : ∀ c ∈ a, P c = false)
    (b : List UInt8) : findP P (a ++ b) = a.length + findP P b := by
  induction a with
  | nil => simp
  | cons c a ih =>
    simp only [List.cons_append, findP, h c List.mem_cons_self, List.length_cons]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp; omega

theorem findP_cons_pos {P : UInt8 → Bool} {c : UInt8} (h : P c = true) (w : List UInt8) :
    findP P (c :: w) = 0 := by simp [findP, h]

theorem findP_eq_length {P : UInt8 → Bool} {w : List UInt8} :
    findP P w = w.length ↔ ∀ c ∈ w, P c = false := by
  induction w with
  | nil => simp [findP]
  | cons c w ih =>
    simp only [findP, List.length_cons, List.mem_cons, forall_eq_or_imp]
    by_cases hc : P c = true
    · simp [hc]
    · simp only [hc, if_false, Bool.not_eq_true] at *
      simp [hc, ih]

theorem findByte_eq_findP (c : UInt8) (w : List UInt8) :
    findByte c w = findP (fun x => x == c) w := by
  induction w with
  | nil => rfl
  | cons x w ih => simp only [findByte, findP, ih, beq_iff_eq]

/-! ## Tokens

The requirement's view of a line: maximal runs of non-whitespace bytes,
defined byte by byte (not by the scans the code uses). -/

/-- `cur` is the token being read. -/
def tokAux : List UInt8 → List UInt8 → List (List UInt8)
  | cur, [] => if cur = [] then [] else [cur]
  | cur, c :: w =>
    if isWs c then (if cur = [] then tokAux [] w else cur :: tokAux [] w) else tokAux (cur ++ [c]) w

/-- **The tokens of a line**: its maximal runs of non-whitespace bytes. -/
def tokens (w : List UInt8) : List (List UInt8) := tokAux [] w

theorem tokAux_word {a : List UInt8} (h : ∀ c ∈ a, isWs c = false) (cur w : List UInt8) :
    tokAux cur (a ++ w) = tokAux (cur ++ a) w := by
  induction a generalizing cur with
  | nil => simp
  | cons c a ih =>
    simp only [List.cons_append, tokAux, h c List.mem_cons_self, Bool.false_eq_true, if_false]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp

theorem tokAux_ws {c : UInt8} (hc : isWs c = true) (w : List UInt8) :
    tokAux [] (c :: w) = tokAux [] w := by simp [tokAux, hc]

/-- Leading whitespace does not matter. -/
theorem tokens_ws {s : List UInt8} (h : ∀ c ∈ s, isWs c = true) (w : List UInt8) :
    tokens (s ++ w) = tokens w := by
  induction s with
  | nil => rfl
  | cons c s ih =>
    simp only [List.cons_append, tokens] at *
    rw [tokAux_ws (h c List.mem_cons_self), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- A word, then whitespace or the end. -/
theorem tokens_word {a : List UInt8} (ha : a ≠ []) (h : ∀ c ∈ a, isWs c = false)
    {w : List UInt8} (hw : w = [] ∨ ∃ c t, w = c :: t ∧ isWs c = true) :
    tokens (a ++ w) = a :: tokens w := by
  simp only [tokens]
  rw [tokAux_word h, List.nil_append]
  rcases hw with rfl | ⟨c, t, rfl, hc⟩
  · simp [tokAux, ha]
  · simp [tokAux, hc, ha]

/-- The scans compute the tokens: `dropWs` skips the whitespace, `findP isWs`
ends the word. -/
theorem dropWs_spec (w : List UInt8) :
    ∃ s, (∀ c ∈ s, isWs c = true) ∧ w = s ++ dropWs w ∧
      (dropWs w = [] ∨ ∃ c t, dropWs w = c :: t ∧ isWs c = false) := by
  induction w with
  | nil => exact ⟨[], by simp, rfl, Or.inl rfl⟩
  | cons c w ih =>
    by_cases hc : isWs c = true
    · obtain ⟨s, hs, he, hd⟩ := ih
      have : dropWs (c :: w) = dropWs w := by
        simp [dropWs, findP, hc]
      refine ⟨c :: s, ?_, ?_, ?_⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact hc; exact hs x hx
      · rw [this]; simp only [List.cons_append]; rw [← he]
      · rw [this]; exact hd
    · have : dropWs (c :: w) = c :: w := by simp [dropWs, findP, hc]
      refine ⟨[], by simp, by rw [this]; rfl, Or.inr ⟨c, w, this, by simpa using hc⟩⟩

theorem word_spec (t : List UInt8) :
    (∀ c ∈ t.take (findP isWs t), isWs c = false) ∧
      (t.drop (findP isWs t) = [] ∨ ∃ c u, t.drop (findP isWs t) = c :: u ∧ isWs c = true) := by
  induction t with
  | nil => simp [findP]
  | cons c t ih =>
    by_cases hc : isWs c = true
    · simp [findP, hc]
    · have hc' : isWs c = false := by simpa using hc
      have e : findP isWs (c :: t) = findP isWs t + 1 := by simp [findP, hc']
      rw [e]
      refine ⟨?_, by simpa using ih.2⟩
      intro x hx
      simp only [List.take_succ_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hc'
      · exact ih.1 x hx

theorem tokens_nil_of_ws {w : List UInt8} (h : ∀ c ∈ w, isWs c = true) : tokens w = [] := by
  have := tokens_ws h []
  simpa [tokens, tokAux] using this

/-- **The token loop computes the tokens**, given at least as many rounds as
bytes. -/
theorem tokF_eq (w : List UInt8) (k : Nat) (hk : w.length ≤ k) : tokF k w = tokens w := by
  induction k generalizing w with
  | zero =>
    have : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; rfl
  | succ k ih =>
    obtain ⟨s, hs, he, hd⟩ := dropWs_spec w
    simp only [tokF]
    have e1 : tokens w = tokens (dropWs w) := by
      conv => lhs; rw [he]
      exact tokens_ws hs _
    rw [e1]
    rcases hd with hd | ⟨c, t, hd, hc⟩
    · rw [if_pos hd, hd]; rfl
    · rw [if_neg (by rw [hd]; simp)]
      generalize ht : dropWs w = t' at *
      subst hd
      obtain ⟨hw1, hw2⟩ := word_spec (c :: t)
      have hpos : 0 < findP isWs (c :: t) := by simp [findP, hc]
      conv => rhs; rw [← List.take_append_drop (findP isWs (c :: t)) (c :: t)]
      rw [tokens_word (by
          intro h0; have := congrArg List.length h0
          simp at this; omega) hw1 hw2]
      congr 1
      apply ih
      have h1 := congrArg List.length he
      simp only [List.length_append, List.length_cons] at h1
      simp only [List.length_drop, List.length_cons]
      omega

/-! ## Decimal -/

theorem decFrom_append (a : Nat) (u v : List UInt8) :
    decFrom a (u ++ v) = decFrom (decFrom a u) v := by
  simp [decFrom, List.foldl_append]

theorem decNZ_eq (n : Nat) :
    decNZ n = if n = 0 then [] else decNZ (n / 10) ++ [UInt8.ofNat (n % 10 + 48)] := by
  rw [decNZ]

theorem decNZ_spec (n : Nat) :
    (∀ c ∈ decNZ n, isDigit c = true) ∧ decVal (decNZ n) = n ∧ (decNZ n = [] ↔ n = 0) := by
  refine Nat.strongRecOn n ?_
  intro n ih
  · rw [decNZ_eq]
    by_cases h0 : n = 0
    · simp [h0, decVal, decFrom]
    · rw [if_neg h0]
      obtain ⟨h1, h2, _⟩ := ih (n / 10) (by omega)
      have hd : (UInt8.ofNat (n % 10 + 48)).toNat = n % 10 + 48 := by
        rw [UInt8.toNat_ofNat']; omega
      refine ⟨?_, ?_, by simp [h0]⟩
      · intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · exact h1 c hc
        · simp only [List.mem_singleton] at hc; subst hc
          simp [isDigit, hd]; omega
      · simp only [decVal] at h2 ⊢
        rw [decFrom_append, h2]
        simp [decFrom, hd]; omega

theorem decStr_spec (n : Nat) :
    decStr n ≠ [] ∧ (∀ c ∈ decStr n, isDigit c = true) ∧ decVal (decStr n) = n := by
  unfold decStr
  by_cases h : n = 0
  · subst h; simp [isDigit, decVal, decFrom]
  · rw [if_neg h]
    obtain ⟨h1, h2, h3⟩ := decNZ_spec n
    exact ⟨fun e => h (h3.mp e), h1, h2⟩

/-! ## Values, in `Nat` and `Int` -/

/-- The width of a number field, in bits. -/
def bits : Kind → Nat
  | .u8 => 8 | .u32 => 32 | _ => 64

theorem readNum_eq {lim : Nat} (hl : lim < 2 ^ 64) (w : List UInt8) :
    readNum lim w = if w ≠ [] ∧ (∀ c ∈ w, isDigit c = true) ∧ decVal w ≤ lim
      then some (.num (decVal w)) else none := by
  unfold readNum
  rw [parseU64_eq]
  by_cases h : w ≠ [] ∧ (∀ c ∈ w, isDigit c = true) ∧ decVal w < 2 ^ 64
  · rw [if_pos h]
    simp only
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h.2.2]
    by_cases h2 : decVal w ≤ lim
    · rw [if_pos h2, if_pos ⟨h.1, h.2.1, h2⟩]
    · rw [if_neg h2, if_neg (fun h' => h2 h'.2.2)]
  · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, h'.2.1, by omega⟩)]

/-- **A number field reads one or more decimal digits of value below `2^w`,
and nothing else**, in `Nat`. -/
theorem readVal_num {k : Kind} (hk : k = .u8 ∨ k = .u32 ∨ k = .u64) (w : List UInt8) :
    readVal k w = if w ≠ [] ∧ (∀ c ∈ w, isDigit c = true) ∧ decVal w < 2 ^ bits k
      then some (.num (decVal w)) else none := by
  rcases hk with rfl | rfl | rfl <;>
  · simp only [readVal, bits]
    rw [readNum_eq (by decide)]
    simp only [Nat.lt_iff_add_one_le, Nat.le_sub_iff_add_le]
    congr 1
    apply propext
    constructor
    · rintro ⟨a, b, c⟩; exact ⟨a, b, by omega⟩
    · rintro ⟨a, b, c⟩; exact ⟨a, b, by omega⟩

/-- **An `i64` field reads an optional `-` and one or more digits, of value
in `[-2^63, 2^63)`**, in `Int` (`i64Req`). -/
theorem readVal_i64 (w : List UInt8) : readVal .i64 w = (i64Req w).map .int := by
  simp only [readVal]
  rw [← parseI64_eq]
  cases parseI64 w <;> rfl

theorem readVal_bool (w : List UInt8) (b : Bool) :
    readVal .bool w = some (.bool b) ↔
      (b = true ∧ (w = [89] ∨ w = [49])) ∨ (b = false ∧ (w = [78] ∨ w = [48])) := by
  simp only [readVal]
  by_cases h1 : w = [89] ∨ w = [49]
  · rw [if_pos h1]
    rcases h1 with rfl | rfl <;> cases b <;> simp
  · rw [if_neg h1]
    by_cases h2 : w = [78] ∨ w = [48]
    · rw [if_pos h2]; cases b <;> simp_all
    · rw [if_neg h2]; simp_all

/-- **A string field reads at most `N` bytes, every one quote-safe.** -/
theorem readVal_str (n : Nat) (w : List UInt8) :
    readVal (.str n) w = if w.length ≤ n ∧ ∀ c ∈ w, isSafe c = true then some (.str w) else none := by
  simp only [readVal]
  have : findP (fun c => !isSafe c) w = w.length ↔ ∀ c ∈ w, isSafe c = true := by
    rw [findP_eq_length]; simp
  by_cases h : w.length ≤ n ∧ ∀ c ∈ w, isSafe c = true
  · rw [if_pos ⟨h.1, this.mpr h.2⟩, if_pos h]
  · rw [if_neg (fun h' => h ⟨h'.1, this.mp h'.2⟩), if_neg h]

/-! ## Printed values read back -/

theorem isSafe_not_ws {c : UInt8} (h : isSafe c = true) : isWs c = false := by
  cases hw : isWs c
  · rfl
  · simp only [isWs, Bool.or_eq_true, beq_iff_eq] at hw
    rcases hw with ((rfl | rfl) | rfl) | rfl <;> simp_all [isSafe]

theorem digit_not_ws {c : UInt8} (h : isDigit c = true) : isWs c = false ∧ c ≠ 34 ∧ c ≠ 39 ∧ c ≠ 45 := by
  simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : c.toNat ≠ 32 ∧ c.toNat ≠ 9 ∧ c.toNat ≠ 10 ∧ c.toNat ≠ 13 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [isWs, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> intro e <;> subst e <;> simp_all
  all_goals intro e; subst e; simp_all

theorem unquote_of {w : List UInt8} (h : ∀ c ∈ w, c ≠ 34 ∧ c ≠ 39) : unquote w = w := by
  unfold unquote
  rw [if_neg]
  rintro (rfl | rfl) <;> simp_all

theorem decStr_head (n : Nat) : ∃ d t, decStr n = d :: t ∧ isDigit d = true := by
  obtain ⟨h1, h2, _⟩ := decStr_spec n
  match e : decStr n, h1 with
  | d :: t, _ => exact ⟨d, t, rfl, h2 d (by rw [e]; exact List.mem_cons_self)⟩

theorem i64Req_digits (n : Nat) (hn : n < 2 ^ 63) : i64Req (decStr n) = some (n : Int) := by
  obtain ⟨d, t, e, hd⟩ := decStr_head n
  obtain ⟨h1, h2, h3⟩ := decStr_spec n
  have hd45 : d ≠ 45 := (digit_not_ws hd).2.2.2
  rw [e] at h1 h2 h3 ⊢
  unfold i64Req
  split
  · next t' h => cases h; exact absurd rfl hd45
  · rw [if_pos ⟨h1, h2, by omega, by omega⟩, h3]

theorem i64Req_neg (n : Nat) (h0 : 0 < n) (hn : n ≤ 2 ^ 63) :
    i64Req (45 :: decStr n) = some (-(n : Int)) := by
  obtain ⟨h1, h2, h3⟩ := decStr_spec n
  simp only [i64Req]
  rw [if_pos ⟨h1, h2, by omega, by omega⟩, h3]

theorem i64Str_wordOfInt {i : Int} (h1 : -2 ^ 63 ≤ i) (h2 : i < 2 ^ 63) :
    i64Str (wordOfInt i) = if 0 ≤ i then decStr i.toNat else 45 :: decStr (-i).toNat := by
  unfold wordOfInt i64Str
  by_cases h : 0 ≤ i
  · rw [if_pos h, if_pos h, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
  · rw [if_neg h, if_neg h]
    have hv' : (UInt64.ofNat (-i).toNat).toNat = (-i).toNat := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have e : (0 - UInt64.ofNat (-i).toNat).toNat = 2 ^ 64 - (-i).toNat := by
      simp only [UInt64.toNat_sub, hv', UInt64.toNat_zero]
      omega
    rw [e, if_neg (by omega)]
    congr 2; omega

theorem safe_quotes : isSafe 34 = false ∧ isSafe 39 = false := by decide

theorem dec_bytes {n : Nat} : ∀ c ∈ decStr n, isWs c = false ∧ c ≠ 34 ∧ c ≠ 39 ∧ c ≠ 45 :=
  fun c hc => digit_not_ws ((decStr_spec n).2.1 c hc)

/-- **A valid value, printed, reads back as itself**; the printed bytes are
nonempty and hold no whitespace. -/
theorem printVal_read {k : Kind} {v : Val} (h : ValidV k v) :
    readVal k (unquote (printVal v)) = some v ∧ printVal v ≠ [] ∧
      ∀ c ∈ printVal v, isWs c = false := by
  have numCase : ∀ k, (k = .u8 ∨ k = .u32 ∨ k = .u64) → ∀ n, n < 2 ^ bits k →
      readVal k (unquote (printVal (.num n))) = some (.num n) ∧ printVal (.num n) ≠ [] ∧
      ∀ c ∈ printVal (.num n), isWs c = false := by
    intro k hk n hn
    obtain ⟨h1, h2, h3⟩ := decStr_spec n
    simp only [printVal]
    rw [unquote_of (fun c hc => ⟨(dec_bytes c hc).2.1, (dec_bytes c hc).2.2.1⟩),
      readVal_num hk, if_pos ⟨h1, h2, by rw [h3]; exact hn⟩, h3]
    exact ⟨rfl, h1, fun c hc => (dec_bytes c hc).1⟩
  cases k <;> cases v <;> simp only [ValidV] at h
  · exact numCase .u8 (Or.inl rfl) _ h
  · exact numCase .u32 (Or.inr (Or.inl rfl)) _ h
  · exact numCase .u64 (Or.inr (Or.inr rfl)) _ h
  · next i =>
    simp only [printVal]
    rw [i64Str_wordOfInt h.1 h.2]
    by_cases h0 : 0 ≤ i
    · rw [if_pos h0]
      obtain ⟨h1, _, _⟩ := decStr_spec i.toNat
      rw [unquote_of (fun c hc => ⟨(dec_bytes c hc).2.1, (dec_bytes c hc).2.2.1⟩), readVal_i64,
        i64Req_digits _ (by omega)]
      refine ⟨by simp; omega, h1, fun c hc => (dec_bytes c hc).1⟩
    · rw [if_neg h0]
      have hb : ∀ c ∈ (45 : UInt8) :: decStr (-i).toNat, isWs c = false ∧ c ≠ 34 ∧ c ≠ 39 := by
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · decide
        · exact ⟨(dec_bytes c hc).1, (dec_bytes c hc).2.1, (dec_bytes c hc).2.2.1⟩
      rw [unquote_of (fun c hc => (hb c hc).2), readVal_i64, i64Req_neg _ (by omega) (by omega)]
      exact ⟨by simp; omega, by simp, fun c hc => (hb c hc).1⟩
  · next b => cases b <;> exact ⟨by decide, by simp [printVal], by decide⟩
  · next n w =>
    simp only [printVal, strOut]
    by_cases hw : w = []
    · subst hw
      rw [if_pos rfl]
      refine ⟨?_, by simp, by simp; decide⟩
      simp only [unquote, true_or, if_true]
      rw [readVal_str, if_pos ⟨by simp, by simp⟩]
    · rw [if_neg hw, unquote_of (fun c hc =>
        ⟨fun e => absurd (h.2 c hc) (by rw [e]; decide), fun e => absurd (h.2 c hc) (by rw [e]; decide)⟩),
        readVal_str, if_pos h]
      exact ⟨rfl, hw, fun c hc => isSafe_not_ws (h.2 c hc)⟩
  · next n w =>
    -- card `ssim-arrays`: a tail reads as a string field
    rw [show readVal (.tail n) = readVal (.str n) from rfl]
    simp only [printVal, strOut]
    by_cases hw : w = []
    · subst hw
      rw [if_pos rfl]
      refine ⟨?_, by simp, by simp; decide⟩
      simp only [unquote, true_or, if_true]
      rw [readVal_str, if_pos ⟨by simp, by simp⟩]
    · rw [if_neg hw, unquote_of (fun c hc =>
        ⟨fun e => absurd (h.2 c hc) (by rw [e]; decide), fun e => absurd (h.2 c hc) (by rw [e]; decide)⟩),
        readVal_str, if_pos h]
      exact ⟨rfl, hw, fun c hc => isSafe_not_ws (h.2 c hc)⟩
  · next n w =>
    -- card `ssim-arrays`: a fixed array of exactly its size reads back unpadded
    have hpad : ∀ u : List UInt8, u.length ≤ n → (∀ c ∈ u, isSafe c = true) →
        readVal (.fixed n) u = some (.str (u ++ List.replicate (n - u.length) 0)) := by
      intro u hu hs
      simp only [readVal]
      rw [if_pos ⟨hu, findP_eq_length.mpr (by simpa using hs)⟩]
    simp only [printVal, strOut]
    by_cases hw : w = []
    · subst hw
      rw [if_pos rfl]
      refine ⟨?_, by simp, by simp; decide⟩
      simp only [unquote, true_or, if_true]
      rw [hpad [] (by simp) (by simp)]
      simp only [List.length_nil] at h
      rw [← h.1]; rfl
    · rw [if_neg hw, unquote_of (fun c hc =>
        ⟨fun e => absurd (h.2 c hc) (by rw [e]; decide), fun e => absurd (h.2 c hc) (by rw [e]; decide)⟩),
        hpad w (Nat.le_of_eq h.1) h.2, h.1, Nat.sub_self, List.replicate_zero, List.append_nil]
      exact ⟨rfl, hw, fun c hc => isSafe_not_ws (h.2 c hc)⟩

/-! ## The printed line -/

/-- One printed attribute. -/
def attrTok (f : Fld) (v : Val) : List UInt8 := f.name ++ [58] ++ printVal v

/-- Words joined by two spaces are those words. -/
theorem tokens_seps (as : List (List UInt8)) (h : ∀ a ∈ as, a ≠ [] ∧ ∀ c ∈ a, isWs c = false) :
    tokens (as.flatMap (fun a => [32, 32] ++ a)) = as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons, List.append_assoc]
    rw [tokens_ws (s := [32, 32]) (by decide), tokens_word (h a List.mem_cons_self).1
      (h a List.mem_cons_self).2, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    cases as with
    | nil => exact Or.inl rfl
    | cons b bs => exact Or.inr ⟨32, _, rfl, by decide⟩

theorem attrTok_ok {f : Fld} {v : Val} (hn : f.name ≠ []) (hw : ∀ c ∈ f.name, isWs c = false ∧ c ≠ 58)
    (hv : ValidV f.kind v) : attrTok f v ≠ [] ∧ ∀ c ∈ attrTok f v, isWs c = false := by
  refine ⟨by simp [attrTok, hn], fun c hc => ?_⟩
  simp only [attrTok, List.mem_append, List.mem_singleton] at hc
  rcases hc with (hc | rfl) | hc
  · exact (hw c hc).1
  · decide
  · exact (printVal_read hv).2.2 c hc

/-- **The tokens of a printed line**: the tag, then one `name:value` per
field. -/
theorem printLine_tokens {tag : List UInt8} {fs : List Fld} {r : Row} {l : List UInt8}
    (hF : FmtOk tag fs) (hv : Valid fs r) (h : printLine tag fs r = some l) :
    tokens l = tag :: (fs.zip r).map (fun p => attrTok p.1 p.2) := by
  unfold printLine at h
  split at h
  · cases h
  · cases h
    have e : (fs.zip r).flatMap (fun (p : Fld × Val) => [32, 32] ++ p.1.name ++ [58] ++ printVal p.2)
        = ((fs.zip r).map (fun p => attrTok p.1 p.2)).flatMap (fun a => [32, 32] ++ a) := by
      rw [List.flatMap_map]; simp [attrTok]
    have hall : ∀ a ∈ (fs.zip r).map (fun p => attrTok p.1 p.2), a ≠ [] ∧ ∀ c ∈ a, isWs c = false := by
      intro a ha
      obtain ⟨⟨f, v⟩, hp, rfl⟩ := List.mem_map.mp ha
      exact attrTok_ok (hF.name_ne f (List.of_mem_zip hp).1)
        (hF.name_ws f (List.of_mem_zip hp).1) (hv.2 _ hp)
    rw [e, tokens_word hF.tag_ne hF.tag_ws, tokens_seps _ hall]
    cases (fs.zip r).map (fun p => attrTok p.1 p.2) with
    | nil => exact Or.inl rfl
    | cons b bs => exact Or.inr ⟨32, _, rfl, by decide⟩

/-! ## Reading a line, by its tokens -/

theorem tokens_split {t : List UInt8} {c : UInt8} {u : List UInt8} (ht : t = c :: u)
    (hc : isWs c = false) :
    tokens t = t.take (findP isWs t) :: tokens (t.drop (findP isWs t)) := by
  obtain ⟨hw1, hw2⟩ := word_spec t
  conv => lhs; rw [← List.take_append_drop (findP isWs t) t]
  apply tokens_word _ hw1 hw2
  subst ht
  simp [findP, hc]

/-- **`readLine` by the tokens**: the first token must be the tag; then the
attributes are read from the defaults. -/
theorem readLine_eq {tag : List UInt8} (htag : tag ≠ []) (fs : List Fld) (line : List UInt8)
    (r : Row) :
    readLine tag fs line r = match tokens line with
      | t :: as => if t = tag then readAttrs fs (dflts fs) as else (false, r)
      | [] => (false, r) := by
  obtain ⟨s, hs, he, hd⟩ := dropWs_spec line
  have e1 : tokens line = tokens (dropWs line) := by
    conv => lhs; rw [he]
    exact tokens_ws hs _
  unfold readLine
  simp only
  rw [e1]
  rcases hd with hd | ⟨c, u, hd, hc⟩
  · rw [hd]
    simp [tokens, tokAux, Ne.symm htag]
  · rw [tokens_split hd hc]
    simp only
    split
    · rw [tokF_eq _ _ (Nat.le_refl _)]
    · rfl

/-! ## Attributes -/

/-- An attribute's name: the bytes before its first `:`. -/
def attrName (tok : List UInt8) : List UInt8 := tok.take (findByte 58 tok)

/-- What one attribute sets, if it is read: the field's index and value. -/
def attrOf (fs : List Fld) (tok : List UInt8) : Option (Nat × Val) :=
  let c := findByte 58 tok
  if c = tok.length then none else
  match fs.findIdx? (fun f => f.name == tok.take c) with
  | none => none
  | some i => match fs[i]? with
    | none => none
    | some f => (readVal f.kind (unquote (tok.drop (c + 1)))).map (fun v => (i, v))

def setp (r : Row) (p : Nat × Val) : Row := r.set p.1 p.2

theorem readAttr_eq (fs : List Fld) (r : Row) (tok : List UInt8) :
    readAttr fs r tok = (attrOf fs tok).map (setp r) := by
  unfold readAttr attrOf
  simp only
  by_cases h : findByte 58 tok = tok.length
  · simp [h]
  · rw [if_neg h, if_neg h]
    cases fs.findIdx? (fun f => f.name == tok.take (findByte 58 tok)) with
    | none => rfl
    | some i =>
      simp only
      cases fs[i]? with
      | none => rfl
      | some f => simp only [Option.map_map]; rfl

theorem attrOf_name {fs : List Fld} {tok : List UInt8} {i : Nat} {v : Val}
    (h : attrOf fs tok = some (i, v)) :
    ∃ f, fs[i]? = some f ∧ f.name = attrName tok ∧ readVal f.kind (unquote (tok.drop (findByte 58 tok + 1))) = some v := by
  unfold attrOf at h
  simp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · next j hj =>
      split at h
      · cases h
      · next f hf =>
        obtain ⟨w, hw, he⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨hlt, hp, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hj
        refine ⟨f, hf, ?_, hw⟩
        have : fs[j] = f := by rw [List.getElem?_eq_getElem hlt] at hf; cases hf; rfl
        rw [← this]; simpa [attrName] using hp

/-- **`readAttrs` succeeds exactly when every attribute is read, and then
sets each in order.** -/
theorem readAttrs_true {fs : List Fld} {row r' : Row} {as : List (List UInt8)} :
    readAttrs fs row as = (true, r') ↔
      (∀ tok ∈ as, (attrOf fs tok).isSome) ∧ r' = (as.filterMap (attrOf fs)).foldl setp row := by
  induction as generalizing row with
  | nil =>
    simp only [readAttrs, Prod.mk.injEq, true_and, List.not_mem_nil, false_imp_iff, implies_true,
      List.filterMap_nil, List.foldl_nil]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  | cons a as ih =>
    simp only [readAttrs, readAttr_eq]
    cases h : attrOf fs a with
    | none => simp [h]
    | some p =>
      simp only [Option.map_some, List.mem_cons, forall_eq_or_imp, h, Option.isSome_some,
        true_and, List.filterMap_cons, List.foldl_cons]
      exact ih

/-- **A failing attribute stops the read**: what the attributes before it
set stays, nothing after it is read. -/
theorem readAttrs_fail {fs : List Fld} {row r1 : Row} {pre post : List (List UInt8)}
    {bad : List UInt8} (hpre : readAttrs fs row pre = (true, r1)) (hbad : attrOf fs bad = none) :
    readAttrs fs row (pre ++ bad :: post) = (false, r1) := by
  induction pre generalizing row with
  | nil =>
    simp only [readAttrs] at hpre; cases hpre
    simp [readAttrs, readAttr_eq, hbad]
  | cons a pre ih =>
    simp only [readAttrs, readAttr_eq, List.cons_append] at hpre ⊢
    cases h : attrOf fs a with
    | none => simp [h] at hpre
    | some p => simp only [h, Option.map_some] at hpre ⊢; exact ih hpre

/-- Why an attribute is not read: no `:`, an unknown name, or a value its
field rejects. -/
theorem attrOf_none {fs : List Fld} {tok : List UInt8} :
    attrOf fs tok = none ↔ (58 : UInt8) ∉ tok ∨ (∀ f ∈ fs, f.name ≠ attrName tok) ∨
      ∃ i f, fs.findIdx? (fun f => f.name == attrName tok) = some i ∧ fs[i]? = some f ∧
        readVal f.kind (unquote (tok.drop (findByte 58 tok + 1))) = none := by
  have hc : findByte 58 tok = tok.length ↔ (58 : UInt8) ∉ tok := by
    rw [findByte_eq_findP, findP_eq_length]
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact ⟨fun h hm => h _ hm rfl, fun h c hc e => h (e ▸ hc)⟩
  unfold attrOf
  simp only
  by_cases h1 : findByte 58 tok = tok.length
  · rw [if_pos h1]; simp [hc.mp h1]
  · rw [if_neg h1]
    have h1' : (58 : UInt8) ∈ tok := Classical.byContradiction fun hn => h1 (hc.mpr hn)
    simp only [h1', not_true_eq_false, false_or]
    cases hi : fs.findIdx? (fun f => f.name == tok.take (findByte 58 tok)) with
    | none =>
      simp only [true_iff]
      left
      intro f hf e
      have := List.findIdx?_eq_none_iff.mp hi f hf
      simp [attrName, e] at this
    | some i =>
      obtain ⟨hlt, hp, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
      simp only [List.getElem?_eq_getElem hlt, Option.map_eq_none_iff]
      constructor
      · intro h; right; exact ⟨i, _, by simpa [attrName] using hi, List.getElem?_eq_getElem hlt, h⟩
      · rintro (h | ⟨j, f, hj, hf, h⟩)
        · exact absurd (by simpa [attrName] using hp) (h _ (List.getElem_mem hlt))
        · simp only [attrName] at hj
          rw [hi] at hj; cases hj
          rw [List.getElem?_eq_getElem hlt] at hf; cases hf; exact h

/-! ## The requirement properties -/

theorem findIdx_name {fs : List Fld} (hnd : (fs.map Fld.name).Nodup) {i : Nat} (hi : i < fs.length) :
    fs.findIdx? (fun f => f.name == fs[i].name) = some i := by
  induction fs generalizing i with
  | nil => simp at hi
  | cons a fs ih =>
    rw [List.findIdx?_cons]
    simp only [List.map_cons, List.nodup_cons] at hnd
    cases i with
    | zero => simp
    | succ i =>
      have hne : (a.name == (a :: fs)[i + 1].name) = false := by
        simp only [List.getElem_cons_succ, beq_eq_false_iff_ne]
        intro e; exact hnd.1 (e ▸ List.mem_map_of_mem (List.getElem_mem _))
      rw [hne]
      simp only [Bool.false_eq_true, if_false, List.getElem_cons_succ]
      rw [ih hnd.2 (by simp at hi; omega)]; rfl

theorem attrOf_tok {tag : List UInt8} {fs : List Fld} (hF : FmtOk tag fs) {i : Nat}
    (hi : i < fs.length) {v : Val} (hv : ValidV fs[i].kind v) :
    attrOf fs (attrTok fs[i] v) = some (i, v) := by
  have hw := hF.name_ws _ (List.getElem_mem hi)
  have hc : findByte 58 (attrTok fs[i] v) = fs[i].name.length := by
    rw [findByte_eq_findP, attrTok, List.append_assoc,
      findP_append (fun c hc => by simpa using (hw c hc).2)]
    simp [findP]
  unfold attrOf
  simp only [hc]
  rw [if_neg (by simp [attrTok])]
  have ht : (attrTok fs[i] v).take fs[i].name.length = fs[i].name := by simp [attrTok]
  have hd : (attrTok fs[i] v).drop (fs[i].name.length + 1) = printVal v := by simp [attrTok]
  rw [ht, findIdx_name hF.nodup hi]
  simp only
  rw [List.getElem?_eq_getElem hi]
  simp only
  rw [hd, (printVal_read hv).1]; rfl

theorem foldl_set_range (r : Row) (n : Nat) (hn : n ≤ r.length) (row : Row) (hl : row.length = r.length) :
    ((List.range n).map (fun i => (i, r[i]!))).foldl setp row = r.take n ++ row.drop n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.foldl_append, ih (by omega)]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, setp]
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_set]
    simp only [List.length_append, List.length_take, List.length_drop]
    by_cases hj : n = j
    · subst hj
      rw [if_pos rfl, if_pos (by omega)]
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_take]
      simp only [Nat.lt_add_one, if_true]
      rw [getElem!_pos r n (by omega), List.getElem?_eq_getElem (by omega)]
    · rw [if_neg hj]
      by_cases hj2 : j < n
      · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega)]
        simp [List.getElem?_take, hj2, show j < n + 1 by omega]
      · rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega)]
        simp only [List.length_take, List.getElem?_drop]
        congr 1; omega

theorem filterMap_of_some {α β : Type} {f : α → Option β} {g : α → β} {l : List α}
    (h : ∀ x ∈ l, f x = some (g x)) : l.filterMap f = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filterMap_cons, h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl

/-- **The round trip**: a valid row, printed, reads back as itself, whatever
the row held before. -/
theorem read_print {tag : List UInt8} {fs : List Fld} (hF : FmtOk tag fs) {r : Row}
    (hv : Valid fs r) (r0 : Row) :
    ∃ l, printLine tag fs r = some l ∧ readLine tag fs l r0 = (true, r) := by
  have hlen := hv.1
  have hsafe : ¬ r.any unsafeVal = true := by
    simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true]
    intro v hvr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvr
    have hp : (fs[i]'(by omega), r[i]) ∈ fs.zip r := by
      have := List.getElem_mem (l := fs.zip r) (n := i) (by simp; omega)
      simpa using this
    have := hv.2 _ hp
    cases e : r[i] with
    | str w =>
      rw [e] at this
      cases hk : fs[i].kind <;> simp only [hk, ValidV] at this <;>
      · simp only [unsafeVal, List.any_eq_false, Bool.not_eq_true']
        intro c hc; simpa using this.2 c hc
    | _ => rfl
  refine ⟨_, by unfold printLine; rw [if_neg hsafe], ?_⟩
  rw [readLine_eq hF.tag_ne, printLine_tokens hF hv (by unfold printLine; rw [if_neg hsafe])]
  simp only [if_true]
  have hlen := hv.1
  have hz : (fs.zip r).map (fun p => attrTok p.1 p.2) =
      ((List.range fs.length).map (fun i => (i, r[i]!))).map (fun p => attrTok fs[p.1]! p.2) := by
    apply List.ext_getElem (by simp [hlen])
    intro j h1 h2
    simp only [List.length_map, List.length_zip, hlen, Nat.min_self] at h1
    simp only [List.getElem_map, List.getElem_zip, List.getElem_range]
    rw [getElem!_pos fs j h1, getElem!_pos r j (by omega)]
  rw [hz]
  apply readAttrs_true.mpr
  constructor
  · intro tok ht
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    simp only [List.mem_range] at hi
    rw [getElem!_pos fs i hi]
    have hp' : (fs[i], r[i]'(by omega)) ∈ fs.zip r := by
      have := List.getElem_mem (l := fs.zip r) (n := i) (by simp; omega)
      simpa using this
    rw [getElem!_pos r i (by omega), attrOf_tok hF hi (hv.2 _ hp')]; rfl
  · have : List.filterMap (attrOf fs) (((List.range fs.length).map (fun i => (i, r[i]!))).map
        (fun p => attrTok fs[p.1]! p.2)) = (List.range fs.length).map (fun i => (i, r[i]!)) := by
      rw [List.filterMap_map]
      refine (filterMap_of_some (g := id) ?_).trans (List.map_id _)
      intro p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      simp only [List.mem_range] at hi
      simp only [Function.comp, id, getElem!_pos fs i hi]
      have hp' : (fs[i], r[i]'(by omega)) ∈ fs.zip r := by
        have := List.getElem_mem (l := fs.zip r) (n := i) (by simp; omega)
        simpa using this
      rw [getElem!_pos r i (by omega), attrOf_tok hF hi (hv.2 _ hp')]
    rw [this, foldl_set_range r _ (by omega) _ (by simp [dflts, hlen])]
    rw [← hlen, List.take_length, List.drop_eq_nil_of_le (by simp [dflts, hlen]), List.append_nil]

/-- The tag is the first token: any other first token, or none, returns
`false` and leaves the row as it was. -/
theorem read_badtag {tag : List UInt8} (htag : tag ≠ []) (fs : List Fld) {line : List UInt8}
    (h : ∀ as, tokens line ≠ tag :: as) (r : Row) : readLine tag fs line r = (false, r) := by
  rw [readLine_eq htag]
  cases ht : tokens line with
  | nil => rfl
  | cons t as => simp only; rw [if_neg (fun e => h as (by rw [ht, e]))]

/-- **A rejected line**: an attribute that is not read — no `:`, an unknown
name, a malformed number, a number past the field's width, a string too long
or with a byte `amc` would quote (`attrOf_none`, `readVal_*`) — returns
`false`, with the defaults and the attributes before it. -/
theorem read_reject {tag : List UInt8} (htag : tag ≠ []) (fs : List Fld) {line : List UInt8}
    {pre post : List (List UInt8)} {bad : List UInt8}
    (ht : tokens line = tag :: (pre ++ bad :: post)) {r1 : Row}
    (hpre : readAttrs fs (dflts fs) pre = (true, r1)) (hbad : attrOf fs bad = none) (r : Row) :
    readLine tag fs line r = (false, r1) := by
  rw [readLine_eq htag, ht]
  simp only [if_true]
  exact readAttrs_fail hpre hbad

theorem foldl_setp_perm {l l' : List (Nat × Val)} (hp : l.Perm l') :
    (l.map Prod.fst).Nodup → ∀ row, l.foldl setp row = l'.foldl setp row := by
  induction hp with
  | nil => intro _ _; rfl
  | cons x _ ih =>
    intro hn row
    simp only [List.map_cons, List.nodup_cons] at hn
    exact ih hn.2 _
  | swap x y l =>
    intro hn row
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hn
    simp only [List.foldl_cons, setp]
    rw [List.set_comm _ _ (Ne.symm hn.1.1)]
  | trans h1 _ ih1 ih2 =>
    intro hn row
    rw [ih1 hn, ih2 ((h1.map Prod.fst).nodup_iff.mp hn)]

theorem nodup_idx {fs : List Fld} {as : List (List UInt8)} (hd : (as.map attrName).Nodup) :
    ((as.filterMap (attrOf fs)).map Prod.fst).Nodup := by
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.nodup_cons] at hd
    simp only [List.filterMap_cons]
    cases h : attrOf fs a with
    | none => exact ih hd.2
    | some p =>
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, ih hd.2⟩
      obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hm
      obtain ⟨b, hb, hbq⟩ := List.mem_filterMap.mp hq
      obtain ⟨f, hf, hfn, _⟩ := attrOf_name (v := p.2) (i := p.1) (by rw [h])
      obtain ⟨g, hg, hgn, _⟩ := attrOf_name (v := q.2) (i := q.1) (by rw [hbq])
      rw [hqe, hf] at hg; cases hg
      exact hd.1 (hfn ▸ hgn ▸ List.mem_map_of_mem hb)

/-- **Field-order independence**: two lines with the same tag whose
attributes are the same, in any order, with distinct names, read to the same
row when one of them is read. -/
theorem read_perm {tag : List UInt8} (htag : tag ≠ []) (fs : List Fld) {l1 l2 : List UInt8}
    {as bs : List (List UInt8)} (h1 : tokens l1 = tag :: as) (h2 : tokens l2 = tag :: bs)
    (hp : as.Perm bs) (hd : (as.map attrName).Nodup) {r r' : Row}
    (h : readLine tag fs l1 r = (true, r')) : readLine tag fs l2 r = (true, r') := by
  rw [readLine_eq htag, h1] at h
  rw [readLine_eq htag, h2]
  simp only [if_true] at h ⊢
  obtain ⟨hall, hr⟩ := readAttrs_true.mp h
  apply readAttrs_true.mpr
  refine ⟨fun tok ht => hall tok (hp.mem_iff.mpr ht), ?_⟩
  rw [hr]
  exact foldl_setp_perm (hp.filterMap _) (nodup_idx hd) _

theorem foldl_setp_get {l : List (Nat × Val)} {i : Nat} (h : ∀ p ∈ l, p.1 ≠ i) (row : Row) :
    (l.foldl setp row)[i]? = row[i]? := by
  induction l generalizing row with
  | nil => rfl
  | cons p l ih =>
    simp only [List.foldl_cons]
    rw [ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    simp only [setp, List.getElem?_set, if_neg (h p List.mem_cons_self)]

theorem readAttrs_get {fs : List Fld} {i : Nat} {as : List (List UInt8)} (hi : i < fs.length)
    (h : ∀ a ∈ as, attrName a ≠ fs[i].name) (row : Row) : (readAttrs fs row as).2[i]? = row[i]? := by
  induction as generalizing row with
  | nil => rfl
  | cons a as ih =>
    simp only [readAttrs, readAttr_eq]
    cases e : attrOf fs a with
    | none => rfl
    | some p =>
      simp only [Option.map_some]
      rw [ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]
      obtain ⟨f, hf, hfn, _⟩ := attrOf_name (i := p.1) (v := p.2) (by rw [e])
      have hne : p.1 ≠ i := by
        rintro rfl
        rw [List.getElem?_eq_getElem hi] at hf; cases hf
        exact h a List.mem_cons_self hfn.symm
      simp only [setp, List.getElem?_set, if_neg hne]

/-- **Defaults**: a field no attribute names reads as its default, whether
or not the line is read in full. -/
theorem read_missing {tag : List UInt8} (htag : tag ≠ []) (fs : List Fld) {line : List UInt8}
    {as : List (List UInt8)} (ht : tokens line = tag :: as) {i : Nat} (hi : i < fs.length)
    (h : ∀ a ∈ as, attrName a ≠ fs[i].name) (r : Row) :
    (readLine tag fs line r).2[i]? = some (dflt fs[i].kind) := by
  rw [readLine_eq htag, ht]
  simp only [if_true]
  rw [readAttrs_get hi h]
  simp [dflts, hi]

/-- **The printer refuses exactly the rows holding a string with a byte
`amc` would quote.** -/
theorem print_none_iff (tag : List UInt8) (fs : List Fld) (r : Row) :
    printLine tag fs r = none ↔ ∃ w, Val.str w ∈ r ∧ ∃ c ∈ w, isSafe c = false := by
  unfold printLine
  split
  · next h =>
    simp only [true_iff]
    obtain ⟨v, hv, hu⟩ := List.any_eq_true.mp h
    cases v <;> simp only [unsafeVal, Bool.false_eq_true] at hu
    next w => obtain ⟨c, hc, hs⟩ := List.any_eq_true.mp hu; exact ⟨w, hv, c, hc, by simpa using hs⟩
  · next h =>
    simp only [reduceCtorEq, false_iff, not_exists, not_and]
    intro w hw c hc hs
    apply h
    exact List.any_eq_true.mpr ⟨_, hw, List.any_eq_true.mpr ⟨c, hc, by simp [hs]⟩⟩

/-! ## card `ssim-arrays` -/

/-- **A `Varlen` tail reads at most its capacity of bytes, every one
quote-safe**: what a string field of that capacity reads. -/
theorem readVal_tail (n : Nat) (w : List UInt8) :
    readVal (.tail n) w = if w.length ≤ n ∧ ∀ c ∈ w, isSafe c = true then some (.str w) else none :=
  readVal_str n w

/-- **A fixed byte array reads at most its size of quote-safe bytes**, the
rest of the array zero. -/
theorem readVal_fixed (n : Nat) (w : List UInt8) :
    readVal (.fixed n) w = if w.length ≤ n ∧ ∀ c ∈ w, isSafe c = true
      then some (.str (w ++ List.replicate (n - w.length) 0)) else none := by
  simp only [readVal]
  have : findP (fun c => !isSafe c) w = w.length ↔ ∀ c ∈ w, isSafe c = true := by
    rw [findP_eq_length]; simp
  by_cases h : w.length ≤ n ∧ ∀ c ∈ w, isSafe c = true
  · rw [if_pos ⟨h.1, this.mpr h.2⟩, if_pos h]
  · rw [if_neg (fun h' => h ⟨h'.1, this.mp h'.2⟩), if_neg h]

end Amcc.Gen.SsimModel
