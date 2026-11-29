import Amcc.Codegen.Parse
import Amcc.Codegen.CCompileProof

/-!
# Universal Print-Parse Round-Trip Theorem (`Print.lean` ↔ `Parse.program2`)

This module proves **universally** that for every well-formed `CSubset.Program p`
satisfying the fast pure-AST predicate `PrintableOk p = true`, printing its two
halves (`Parse.headerBody (Codegen.header p)` and `Parse.implBody p.structs (Codegen.impl p)`)
and reading them back via `Parse.program2` recovers `some p`:

```lean
theorem program2_print_roundtrip {p : Program}
    (hwf : p.wf = true) (hpr : PrintableOk p = true) :
    Parse.program2 p.hosts (Parse.headerBody (Codegen.header p))
      (Parse.implBody p.structs (Codegen.impl p)) = some p
```

Why this matters:
- `Parse.program2` builds and lexes full C strings, which is too slow for Lean's
  kernel `decide` on real multi-kilobyte schemas.
- `PrintableOk p` is a pure AST check (no string construction, no lexing, no parsing),
  so the Lean kernel checks `PrintableOk p = true` in milliseconds even for 388-function
  schemas, and `program2_print_roundtrip` immediately yields the kernel-checked
  `Parse.program2 ... = some p` theorem with ONLY standard Lean axioms!

We also provide `normU8Band p` (rewriting `.cast .u8 (.bin .band (.lit (.u32 a)) (.lit (.u32 b)))`
for `a, b < 256` to `.bin .band (.lit (.u8 a)) (.lit (.u8 b))`), proving exact `evalExpr`/
`execStmt`/`callAt` equivalence, identical printed C text, `Wf`/`C17Ok` preservation, and
`Parse.program2 ... = some (normU8Band p)` so even schemas using `Pmask` on a `u8` mask
(such as `tier5_triage.ssim`) verify cleanly in the kernel without editing upstream emitters.
-/

namespace Codegen
namespace PrintParseProof

open CSubset

/-! ## 1. Pure-AST `PrintableOk` Predicate -/

/-- Every keyword or special identifier recognized by `Codegen.Parse`. -/
def reservedIdents : List String :=
  [ "uint8_t", "uint32_t", "uint64_t", "bool", "void", "amcc_span", "struct", "const"
  , "typedef", "static", "inline", "extern", "_Noreturn", "int"
  , "__attribute__"
  , "if", "else", "for", "return", "me_trap"
  , "sizeof", "amcc_alloc", "amcc_alloc_n", "amcc_free", "amcc_free_n"
  , "true", "false", "NULL"
  , "cs_is_neg", "cs_slt", "cs_sle", "cs_add_ovf", "cs_sub_ovf", "cs_mul_ovf"
  , "amcc_span_of", "amcc_span_sub" ]

/-- Valid C identifier in the AMCC dialect that does not collide with any parser keyword. -/
def identOk (s : Ident) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => Parse.isIdStart c && cs.all Parse.isIdChar && !reservedIdents.contains s

def tyIdentsOk : Ty → Bool
  | .scalar _ => true
  | .strct n => identOk n
  | .arr t _ => tyIdentsOk t
  | .ptr t => tyIdentsOk t
  | .span => true

def valTyIdentsOk : ValTy → Bool
  | .scalar _ => true
  | .ptr t => tyIdentsOk t
  | .cptr t => tyIdentsOk t
  | .span => true

/-- Types without `.arr`, which `Parse.pSizeof` can read directly (`baseTy` + stars). -/
def noArrTy : Ty → Bool
  | .scalar _ => true
  | .strct _ => true
  | .ptr t => noArrTy t
  | .span => true
  | .arr _ _ => false

def starsStr : Nat → String
  | 0 => ""
  | n + 1 => "*" ++ starsStr n

def tyNameDirectAux (stars : Nat) : Ty → String
  | .scalar t => Print.scalarTy t ++ (if stars == 0 then "" else " " ++ starsStr stars)
  | .strct n  => "struct " ++ n ++ (if stars == 0 then "" else " " ++ starsStr stars)
  | .span     => "amcc_span" ++ (if stars == 0 then "" else " " ++ starsStr stars)
  | .ptr t    => tyNameDirectAux (stars + 1) t
  | .arr _ _  => ""

def tyNameDirect (t : Ty) : String := tyNameDirectAux 0 t

def tyNameOk (t : Ty) : Bool :=
  noArrTy t && tyIdentsOk t

def indexOkP : Index → Bool
  | .lit _ => true
  | .var x => identOk x

def lvalPrintableOk (scope : List Ident) : LVal → Bool
  | .var x => identOk x
  | .glob g => identOk g && !scope.contains g
  | .deref p => identOk p
  | .fld l f => lvalPrintableOk scope l && identOk f
  | .idx l i => lvalPrintableOk scope l && indexOkP i

/-- Expressions that parse as flexible (`NULL` or `Nu`) in `Parse.PExpr.flex`. -/
def exprFlex : Expr → Bool
  | .null _ | .lit (.u8 _) | .lit (.u32 _) => true
  | _ => false

/-- Conservative check: could `Parse.resolveE` read this non-`u8` expression as `u8`
when given `u8Ty` inside `((uint8_t)(...))`? -/
def canReadAsU8 : Expr → Bool
  | .lit (.u8 _) => true
  | .lit (.u32 v) => v.toNat < 256
  | .un .bnot e => canReadAsU8 e
  | .bin o a b =>
    Print.arithOp o && (if exprFlex a && !exprFlex b then canReadAsU8 b else canReadAsU8 a)
  | .cond _ a b =>
    if exprFlex a && !exprFlex b then canReadAsU8 b else canReadAsU8 a
  | _ => false

/-- Pure-AST check ensuring `Print.expr` → `Parse.pExpr` → `Parse.resolveE` recovers `e` exactly. -/
def exprPrintableOk (scope : List Ident) (expKnown : Bool) : Expr → Bool
  | .lit (.u8 _) => expKnown
  | .lit _ => true
  | .null t => expKnown && tyIdentsOk t
  | .rd l => lvalPrintableOk scope l
  | .addr l => lvalPrintableOk scope l
  | .un .lnot e => exprPrintableOk scope true e
  | .un .isNeg e => exprPrintableOk scope true e
  | .un .bnot e => exprPrintableOk scope expKnown e
  | .bin o a b =>
    if o == .land || o == .lor || Parse.isSignedBin o then
      exprPrintableOk scope true a && exprPrintableOk scope true b
    else
      let hintKnown := !Parse.isCmp o && expKnown
      if exprFlex a && !exprFlex b then
        exprPrintableOk scope hintKnown b && exprPrintableOk scope true a
      else
        exprPrintableOk scope hintKnown a && exprPrintableOk scope true b
  | .cast .u8 (.bin o a b) =>
    (if Print.arithOp o then
      !(if exprFlex a && !exprFlex b then canReadAsU8 b else canReadAsU8 a)
     else true) &&
    exprPrintableOk scope false (.bin o a b)
  | .cast .u8 (.un .bnot e) =>
    !canReadAsU8 e && exprPrintableOk scope false (.un .bnot e)
  | .cast _ e => exprPrintableOk scope false e
  | .cond c a b =>
    exprPrintableOk scope true c &&
    if exprFlex a && !exprFlex b then
      exprPrintableOk scope expKnown b && exprPrintableOk scope true a
    else
      exprPrintableOk scope expKnown a && exprPrintableOk scope true b
  | .spanOf l o n =>
    lvalPrintableOk scope l && exprPrintableOk scope true o && exprPrintableOk scope true n
  | .spanLen e => exprPrintableOk scope true e
  | .spanAt e i => exprPrintableOk scope true e && exprPrintableOk scope true i
  | .spanSub e o n =>
    exprPrintableOk scope true e && exprPrintableOk scope true o && exprPrintableOk scope true n

/-- Pure-AST check ensuring `Print.stmt` → `Parse.pStmt` → `Parse.resolveS` recovers `s` exactly. -/
def stmtPrintableOk (scope : List Ident) : Stmt → Bool
  | .skip => true
  | .assign l e => lvalPrintableOk scope l && exprPrintableOk scope true e
  | .seq (.seq _ _) _ => false
  | .seq a b => stmtPrintableOk scope a && stmtPrintableOk scope b
  | .cond c a b => exprPrintableOk scope true c && stmtPrintableOk scope a && stmtPrintableOk scope b
  | .forN x b body => identOk x && indexOkP b && stmtPrintableOk scope body
  | .forW x b g body =>
    identOk x && indexOkP b && exprPrintableOk scope true g && stmtPrintableOk scope body
  | .call dst f args =>
    (match dst with | none => true | some x => identOk x) && identOk f &&
    args.all (exprPrintableOk scope true)
  | .host dst f args =>
    (match dst with | none => true | some x => identOk x) && identOk f &&
    args.all (exprPrintableOk scope true)
  | .ret none => true
  | .ret (some e) => exprPrintableOk scope true e
  | .trap _ => true
  | .alloc x (.arr e _) (some i) => identOk x && tyNameOk e && indexOkP i
  | .alloc _ (.arr _ _) none => false
  | .alloc x t none => identOk x && tyNameOk t
  | .alloc _ _ (some _) => false
  | .free x (.arr _ _) => identOk x
  | .free x t => identOk x && tyNameOk t

def funPrintableOk (fd : FunDef) : Bool :=
  let scope := fd.params.map Prod.fst ++ fd.locals.map LocalDef.name
  identOk fd.name &&
  fd.params.all (fun p => identOk p.1 && valTyIdentsOk p.2) &&
  (match fd.ret with | none => true | some vt => valTyIdentsOk vt) &&
  fd.locals.all (fun ld => identOk ld.name && valTyIdentsOk ld.ty && exprPrintableOk scope true ld.init) &&
  stmtPrintableOk scope fd.body

def PrintableOk (p : Program) : Bool :=
  p.structs.all (fun sd => identOk sd.name && sd.fields.all (fun fv => identOk fv.1 && tyIdentsOk fv.2)) &&
  p.consts.all (fun c => identOk c.name) &&
  p.globals.all (fun g => identOk g.name && tyIdentsOk g.ty) &&
  p.ro.all (fun g => identOk g.name && tyIdentsOk g.ty) &&
  p.funs.all (fun fd => !p.hosts.any (·.name == fd.name) && funPrintableOk fd)

/-! ## 2. Layer 0: Decimal Digits (`Nat.toDigits 10`) and `Parse.digitsVal` -/

theorem digitChar_lt_10 (d : Nat) (h : d < 10) :
    (Nat.digitChar d).isDigit = true ∧
    (Nat.digitChar d).toNat - '0'.toNat = d ∧
    (Nat.digitChar d == '0') = (d == 0) := by
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem digitChar_not_idStart (d : Nat) (h : d < 10) :
    Parse.isIdStart (Nat.digitChar d) = false := by
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem digitsVal_foldl_eq (acc : Nat) (ds : List Char) :
    ds.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) acc =
    acc * 10 ^ ds.length + Parse.digitsVal ds := by
  induction ds generalizing acc with
  | nil => simp [Parse.digitsVal]
  | cons d ds ih =>
    simp only [List.foldl_cons, Parse.digitsVal, List.length_cons]
    rw [ih (10 * acc + (d.toNat - '0'.toNat)), ih (10 * 0 + (d.toNat - '0'.toNat))]
    simp only [Nat.mul_zero, Nat.zero_add, Nat.pow_succ]
    rw [Nat.add_mul, Nat.mul_comm 10 acc, Nat.mul_assoc, Nat.mul_comm 10 (10 ^ ds.length), Nat.add_assoc]

theorem digitsVal_append (xs ys : List Char) :
    Parse.digitsVal (xs ++ ys) = Parse.digitsVal xs * 10 ^ ys.length + Parse.digitsVal ys := by
  unfold Parse.digitsVal
  rw [List.foldl_append]
  exact digitsVal_foldl_eq _ ys

theorem toDigitsCore_props : ∀ (fuel n : Nat) (ds : List Char),
    n < fuel →
    ds.all Char.isDigit = true →
    (∃ c cs, Nat.toDigitsCore 10 fuel n ds = c :: cs ∧
      (c :: cs).all Char.isDigit = true ∧
      (n > 0 → c ≠ '0') ∧
      (n = 0 → Nat.toDigitsCore 10 fuel n ds = '0' :: ds) ∧
      Parse.digitsVal (c :: cs) = n * 10 ^ ds.length + Parse.digitsVal ds)
  | 0, n, _, hlt, _ => by omega
  | fuel + 1, n, ds, hlt, hds => by
    unfold Nat.toDigitsCore
    dsimp only
    have hmod : n % 10 < 10 := Nat.mod_lt n (by omega)
    have ⟨hdDig, hdVal, hdZero⟩ := digitChar_lt_10 (n % 10) hmod
    by_cases hdiv : n / 10 = 0
    · rw [if_pos hdiv]
      refine ⟨(n % 10).digitChar, ds, rfl, by simp [hdDig, hds], ?_, ?_, ?_⟩
      · intro hpos heq
        have h1 : (n % 10 == 0) = true := by rw [← hdZero, heq]; rfl
        have h2 : n % 10 = 0 := eq_of_beq h1
        omega
      · intro hn0
        subst hn0; rfl
      · change Parse.digitsVal ([(n % 10).digitChar] ++ ds) = _
        rw [digitsVal_append]
        have hsingle : Parse.digitsVal [(n % 10).digitChar] = n % 10 := by
          unfold Parse.digitsVal; simp only [List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add]; exact hdVal
        rw [hsingle]
        have hneq : n % 10 = n := by omega
        rw [hneq]
    · rw [if_neg hdiv]
      have hdivLt : n / 10 < fuel := by omega
      have hdivPos : n / 10 > 0 := by omega
      obtain ⟨c, cs, heq, hall, hne0, _, hval⟩ :=
        toDigitsCore_props fuel (n / 10) ((n % 10).digitChar :: ds) hdivLt (by simp [hdDig, hds])
      refine ⟨c, cs, heq, hall, fun _ => hne0 hdivPos, fun hn0 => by omega, ?_⟩
      rw [hval]
      simp only [List.length_cons, Nat.pow_succ]
      have hcons : Parse.digitsVal ((n % 10).digitChar :: ds) =
          (n % 10) * 10 ^ ds.length + Parse.digitsVal ds := by
        change Parse.digitsVal ([(n % 10).digitChar] ++ ds) = _
        rw [digitsVal_append]
        have hsingle : Parse.digitsVal [(n % 10).digitChar] = n % 10 := by
          unfold Parse.digitsVal; simp only [List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add]; exact hdVal
        rw [hsingle]
      rw [hcons, ← Nat.add_assoc, Nat.mul_comm (10 ^ ds.length) 10, ← Nat.mul_assoc, ← Nat.add_mul]
      have hdivmod : n / 10 * 10 + n % 10 = n := by omega
      rw [hdivmod]

theorem nat_toDigits_props (n : Nat) :
    ∃ c cs, Nat.toDigits 10 n = c :: cs ∧
      (c :: cs).all Char.isDigit = true ∧
      (c == '0' && !cs.isEmpty) = false ∧
      Parse.digitsVal (c :: cs) = n := by
  obtain ⟨c, cs, heq, hall, hne0, h0, hval⟩ :=
    toDigitsCore_props (n + 1) n [] (Nat.lt_succ_self n) rfl
  refine ⟨c, cs, heq, hall, ?_, ?_⟩
  · cases n with
    | zero =>
      have h' := h0 rfl
      rw [heq] at h'; cases h'; rfl
    | succ k =>
      have hc : c ≠ '0' := hne0 (Nat.succ_pos k)
      simp [beq_false_of_ne hc]
  · simpa [Parse.digitsVal] using hval

/-! ## 3. Layer 1: Compositional Lexing (`LexSeg`) and Exact Token Streams -/

/-- `LexSeg s ts sep` means: whenever `s` is prefixed to `rest` whose leading character
(if any) satisfies `sep`, `Parse.lexF` consumes `s`, appends `ts` to the token stream,
and leaves `rest` with at least `n - s.length` fuel remaining. -/
def LexSeg (s : List Char) (ts : List Parse.Tok) (sep : Char → Bool) : Prop :=
  ∀ (n : Nat) (rest : List Char) (acc : List Parse.Tok),
    s.length ≤ n →
    (∀ c r, rest = c :: r → sep c = true) →
    ∃ m, n - s.length ≤ m ∧ m ≤ n ∧
      Parse.lexF n (s ++ rest) acc = Parse.lexF m rest (ts.reverse ++ acc)

def sepAny : Char → Bool := fun _ => true
def sepNonId : Char → Bool := fun c => !Parse.isIdChar c
def sepWs : Char → Bool := Parse.isWs

theorem lexSeg_weaken {s ts} {sep₁ sep₂ : Char → Bool}
    (h : LexSeg s ts sep₁) (himp : ∀ c, sep₂ c = true → sep₁ c = true) :
    LexSeg s ts sep₂ := fun n rest acc hle hsep =>
  h n rest acc hle fun c r hr => himp c (hsep c r hr)

theorem lexSeg_nil (sep : Char → Bool) : LexSeg [] [] sep := by
  intro n rest acc _ _
  exact ⟨n, by omega, Nat.le_refl n, rfl⟩

theorem lexSeg_append {s₁ s₂ : List Char} {ts₁ ts₂ : List Parse.Tok} {sep₁ sep₂ : Char → Bool}
    (h₁ : LexSeg s₁ ts₁ sep₁) (h₂ : LexSeg s₂ ts₂ sep₂)
    (hmid : match s₂ with
      | c :: _ => sep₁ c = true
      | [] => ∀ c, sep₂ c = true → sep₁ c = true) :
    LexSeg (s₁ ++ s₂) (ts₁ ++ ts₂) sep₂ := by
  intro n rest acc hle hsep
  rw [List.length_append] at hle
  rw [List.append_assoc]
  have hsep₁ : ∀ c r, s₂ ++ rest = c :: r → sep₁ c = true := by
    intro c r hr
    cases s₂ with
    | nil => exact hmid c (hsep c r hr)
    | cons c₂ cs₂ =>
      simp only [List.cons_append, List.cons.injEq] at hr
      rw [← hr.1]; exact hmid
  obtain ⟨m₁, hm₁Lo, hm₁Hi, heq₁⟩ := h₁ n (s₂ ++ rest) acc (by omega) hsep₁
  obtain ⟨m₂, hm₂Lo, hm₂Hi, heq₂⟩ := h₂ m₁ rest (ts₁.reverse ++ acc) (by omega) hsep
  refine ⟨m₂, ?_, by omega, ?_⟩
  · rw [List.length_append]; omega
  · rw [heq₁, heq₂, List.reverse_append, List.append_assoc]

theorem lexSeg_append_any {s₁ s₂ : List Char} {ts₁ ts₂ : List Parse.Tok} {sep₂ : Char → Bool}
    (h₁ : LexSeg s₁ ts₁ sepAny) (h₂ : LexSeg s₂ ts₂ sep₂) :
    LexSeg (s₁ ++ s₂) (ts₁ ++ ts₂) sep₂ :=
  lexSeg_append h₁ h₂ (by cases s₂ <;> simp [sepAny])

theorem lexSeg_append_head {s₁ s₂ : List Char} {ts₁ ts₂ : List Parse.Tok} {sep₁ sep₂ : Char → Bool}
    (h₁ : LexSeg s₁ ts₁ sep₁) (h₂ : LexSeg s₂ ts₂ sep₂)
    (hhead : ∀ c, s₂.head? = some c → sep₁ c = true)
    (hnil : s₂ = [] → ∀ c, sep₂ c = true → sep₁ c = true) :
    LexSeg (s₁ ++ s₂) (ts₁ ++ ts₂) sep₂ := by
  refine lexSeg_append h₁ h₂ ?_
  cases s₂ with
  | nil => exact hnil rfl
  | cons c cs => exact hhead c rfl

theorem lexSeg_append_cons {s₁ : List Char} {c : Char} {cs : List Char} {ts₁ ts₂ : List Parse.Tok}
    {sep₁ sep₂ : Char → Bool}
    (h₁ : LexSeg s₁ ts₁ sep₁) (h₂ : LexSeg (c :: cs) ts₂ sep₂)
    (hmid : sep₁ c = true) :
    LexSeg (s₁ ++ (c :: cs)) (ts₁ ++ ts₂) sep₂ :=
  lexSeg_append h₁ h₂ hmid

theorem lexSeg_append_prefix {s₁ s₂ : List Char} {c : Char} {cs : List Char}
    {ts₁ ts₂ : List Parse.Tok} {sep₁ sep₂ : Char → Bool}
    (h₁ : LexSeg s₁ ts₁ sep₁) (h₂ : LexSeg s₂ ts₂ sep₂)
    (hpref : s₂ = c :: cs) (hmid : sep₁ c = true) :
    LexSeg (s₁ ++ s₂) (ts₁ ++ ts₂) sep₂ := by
  subst hpref; exact lexSeg_append h₁ h₂ hmid

theorem lexSeg_str_append_any {s₁ s₂ : String} {ts₁ ts₂ : List Parse.Tok} {sep₂ : Char → Bool}
    (h₁ : LexSeg s₁.toList ts₁ sepAny) (h₂ : LexSeg s₂.toList ts₂ sep₂) :
    LexSeg (s₁ ++ s₂).toList (ts₁ ++ ts₂) sep₂ := by
  rw [String.toList_append]; exact lexSeg_append_any h₁ h₂

theorem lexSeg_str_append_nonId {s₁ s₂ : String} {ts₁ ts₂ : List Parse.Tok} {sep₂ : Char → Bool}
    (h₁ : LexSeg s₁.toList ts₁ sepNonId) (h₂ : LexSeg s₂.toList ts₂ sep₂)
    (hhead : ∀ c, s₂.toList.head? = some c → sepNonId c = true)
    (hnil : s₂.toList = [] → ∀ c, sep₂ c = true → sepNonId c = true) :
    LexSeg (s₁ ++ s₂).toList (ts₁ ++ ts₂) sep₂ := by
  rw [String.toList_append]; exact lexSeg_append_head h₁ h₂ hhead hnil

theorem lexSeg_to_lex {s : String} {ts : List Parse.Tok} {sep : Char → Bool}
    (h : LexSeg s.toList ts sep) : Parse.lex s = some ts := by
  unfold Parse.lex
  obtain ⟨m, _, _, heq⟩ := h (s.toList.length + 1) [] [] (by omega) (fun _ _ hr => by cases hr)
  rw [List.append_nil] at heq
  rw [heq]
  simp [Parse.lexF]

/-- Single whitespace character. -/
theorem lexSeg_ws_char {c : Char} (hc : Parse.isWs c = true) : LexSeg [c] [] sepAny := by
  intro n rest acc hle _
  cases n with
  | zero => simp at hle
  | succ k =>
    refine ⟨k, by simp, by omega, ?_⟩
    simp [Parse.lexF, hc]

theorem lexSeg_ws {s : List Char} (hs : s.all Parse.isWs = true) : LexSeg s [] sepAny := by
  induction s with
  | nil => exact lexSeg_nil sepAny
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hs
    exact lexSeg_append_any (lexSeg_ws_char hs.1) (ih hs.2)

theorem lexSeg_sp : LexSeg [' '] [] sepAny := lexSeg_ws (by decide)
theorem lexSeg_nl : LexSeg ['\n'] [] sepAny := lexSeg_ws (by decide)

theorem lexSeg_indent (k : Nat) : LexSeg (Print.indent k).toList [] sepAny := by
  apply lexSeg_ws
  unfold Print.indent
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [List.replicate_succ, String.join, List.foldl_cons]
    have hfold : ∀ (a : String) (xs : List String),
        a.toList.all Parse.isWs = true →
        xs.all (fun x => x.toList.all Parse.isWs) = true →
        (xs.foldl (· ++ ·) a).toList.all Parse.isWs = true := by
      intro a xs
      induction xs generalizing a with
      | nil => intro ha _; exact ha
      | cons x xs ihx =>
        intro ha hxs
        simp only [List.all_cons, Bool.and_eq_true] at hxs
        exact ihx (a ++ x) (by simp [String.toList_append, ha, hxs.1]) hxs.2
    exact hfold "  " (List.replicate k "  ") (by decide) (by
      rw [List.all_eq_true]; intro x hx
      have := List.eq_of_mem_replicate hx; subst this; decide)

/-- Helper: `spanId` over valid identifier chars followed by a non-id char. -/
theorem spanId_append {cs rest : List Char}
    (hcs : cs.all Parse.isIdChar = true)
    (hrest : ∀ c r, rest = c :: r → Parse.isIdChar c = false) :
    Parse.spanId (cs ++ rest) = (cs, rest) := by
  induction cs with
  | nil =>
    cases rest with
    | nil => rfl
    | cons c r => simp [Parse.spanId, hrest c r rfl]
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hcs
    simp [Parse.spanId, hcs.1, ih hcs.2]

/-- Helper: `spanDigits` over decimal digits followed by a non-digit char. -/
theorem spanDigits_append {cs rest : List Char}
    (hcs : cs.all Char.isDigit = true)
    (hrest : ∀ c r, rest = c :: r → c.isDigit = false) :
    Parse.spanDigits (cs ++ rest) = (cs, rest) := by
  induction cs with
  | nil =>
    cases rest with
    | nil => rfl
    | cons c r => simp [Parse.spanDigits, hrest c r rfl]
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hcs
    simp [Parse.spanDigits, hcs.1, ih hcs.2]

theorem isIdStart_not_special (c : Char) (h : Parse.isIdStart c = true) :
    Parse.isWs c = false ∧ c ≠ '/' ∧ c ≠ '#' := by
  have h1 : c.isAlpha = true ∨ c = '_' := by
    simp only [Parse.isIdStart, Bool.or_eq_true, beq_iff_eq] at h; exact h
  refine ⟨?_, ?_, ?_⟩
  · cases h1 with
    | inl ha =>
      simp only [Parse.isWs, Char.isAlpha, Char.isUpper, Char.isLower, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq] at ha ⊢
      cases hws : (c == ' ' || c == '\n' || c == '\t' || c == '\r') with
      | false => rfl
      | true =>
        simp only [Bool.or_eq_true, beq_iff_eq] at hws
        rcases hws with ((rfl | rfl) | rfl) | rfl <;> simp at ha
    | inr heq => subst heq; decide
  · intro heq; subst heq; simp [Parse.isIdStart, Char.isAlpha, Char.isUpper, Char.isLower] at h
  · intro heq; subst heq; simp [Parse.isIdStart, Char.isAlpha, Char.isUpper, Char.isLower] at h

/-- Fast 16-char prefix decomposition of `Parse.spanHdrChars` (unfolds only the 60-char first line). -/
theorem spanHdrChars_prefix :
    ∃ rest, Parse.spanHdrChars =
      ['t','y','p','e','d','e','f',' ','s','t','r','u','c','t',' ','{'] ++ rest := by
  simp only [Parse.spanHdrChars, Print.spanHeaderText, String.toList_append, List.append_assoc]
  have h1 : ("typedef struct { const uint8_t *p; uint32_t n; } amcc_span;\n").toList =
      ['t','y','p','e','d','e','f',' ','s','t','r','u','c','t',' ','{'] ++
      (" const uint8_t *p; uint32_t n; } amcc_span;\n").toList := rfl
  rw [h1, List.append_assoc]
  exact ⟨_, rfl⟩

theorem isPrefixOf_append_left {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {xs ys zs : List α}, (xs ++ ys).isPrefixOf zs = true → xs.isPrefixOf zs = true
  | [], _, _, _ => rfl
  | x :: xs, ys, [], h => by cases h
  | x :: xs, ys, z :: zs, h => by
    simp only [List.cons_append, List.isPrefixOf, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, isPrefixOf_append_left h.2⟩

/-- Any identifier `s` not equal to `"typedef"` lexes cleanly to `[.id s.toList]`! -/
theorem lexSeg_ident_not_typedef {s : Ident}
    (hs : (match s.toList with | [] => false | c :: cs => Parse.isIdStart c && cs.all Parse.isIdChar) = true)
    (hnt : s ≠ "typedef") :
    LexSeg s.toList [.id s.toList] sepNonId := by
  cases hlist : s.toList with
  | nil => rw [hlist] at hs; cases hs
  | cons c cs =>
    rw [hlist] at hs
    simp only [Bool.and_eq_true] at hs
    intro n rest acc hle hsep
    cases n with
    | zero => simp at hle
    | succ k =>
      have ⟨hws, hnsl, hnsh⟩ := isIdStart_not_special c hs.1
      have hspan : Parse.spanId (cs ++ rest) = (cs, rest) :=
        spanId_append hs.2 fun d r hr => by simpa [sepNonId] using hsep d r hr
      have hnspan : (c == 't' && Parse.spanHdrChars.isPrefixOf (c :: (cs ++ rest))) = false := by
        cases hct : (c == 't') with
        | false => rfl
        | true =>
          have hceq : c = 't' := eq_of_beq hct
          subst hceq
          simp only [Bool.true_and]
          cases hpref : Parse.spanHdrChars.isPrefixOf ('t' :: (cs ++ rest)) with
          | false => rfl
          | true =>
            exfalso
            obtain ⟨spanRest, hspanEq⟩ := spanHdrChars_prefix
            rw [hspanEq] at hpref
            have hp8 : (['t','y','p','e','d','e','f',' ']).isPrefixOf ('t' :: (cs ++ rest)) = true :=
              isPrefixOf_append_left (xs := ['t','y','p','e','d','e','f',' '])
                (ys := ['s','t','r','u','c','t',' ','{'] ++ spanRest) hpref
            rw [List.isPrefixOf_iff_prefix] at hp8
            rcases hp8 with ⟨tail, htail⟩
            have hspanT : Parse.spanId (['y','p','e','d','e','f'] ++ (' ' :: tail)) =
                (['y','p','e','d','e','f'], ' ' :: tail) :=
              spanId_append (by decide) (by intro d r hr; cases hr; decide)
            have heq1 : cs ++ rest = ['y','p','e','d','e','f'] ++ (' ' :: tail) := by
              simp only [List.cons_append, List.nil_append] at htail
              exact (List.cons.inj htail).2.symm
            rw [heq1] at hspan
            rw [hspanT] at hspan
            injection hspan with hcsEq _
            have hseq : s = "typedef" := String.ext (by rw [hlist, ← hcsEq]; rfl)
            exact hnt hseq
      refine ⟨k, by simp only [List.length_cons] at hle ⊢; omega, by omega, ?_⟩
      simp only [List.cons_append, Parse.lexF, hws, Bool.false_eq_true, ite_false,
        beq_false_of_ne hnsl, Bool.false_and, hnspan, beq_false_of_ne hnsh, hs.1, ite_true,
        hspan, List.reverse_cons, List.reverse_nil, List.nil_append]

theorem lexSeg_identOk {s : Ident} (h : identOk s = true) :
    LexSeg s.toList [.id s.toList] sepNonId := by
  refine lexSeg_ident_not_typedef ?_ ?_
  · unfold identOk at h
    cases hlist : s.toList with
    | nil => rw [hlist] at h; cases h
    | cons c cs => rw [hlist] at h; exact (Bool.and_eq_true _ _ |>.mp h).1
  · intro heq; subst heq; exact absurd h (by decide)

/-- Fixed keyword string (other than `"typedef"`) lexes to `[.id kw.toList]`. -/
theorem lexSeg_kw {s : String}
    (hs : (match s.toList with | [] => false | c :: cs => Parse.isIdStart c && cs.all Parse.isIdChar) = true := by decide)
    (hnt : s ≠ "typedef" := by decide) :
    LexSeg s.toList [.id s.toList] sepNonId :=
  lexSeg_ident_not_typedef hs hnt

/-- `"typedef struct "` followed by an identifier (not `'{'`) never triggers `spanHdrChars`! -/
theorem lexSeg_typedef_struct_id {nm : Ident} (hnm : identOk nm = true) :
    LexSeg ("typedef struct " ++ nm).toList
      [.id Parse.kwTypedef, .id Parse.kwStruct, .id nm.toList] sepNonId := by
  cases hlist : nm.toList with
  | nil => unfold identOk at hnm; rw [hlist] at hnm; cases hnm
  | cons c cs =>
    have hcId : Parse.isIdStart c = true := by
      unfold identOk at hnm; rw [hlist] at hnm; simp only [Bool.and_eq_true] at hnm; exact hnm.1.1
    have hcNeBrace : c ≠ '{' := by
      intro heq; subst heq; simp [Parse.isIdStart, Char.isAlpha, Char.isUpper, Char.isLower] at hcId
    intro n rest acc hle hsep
    have hts : "typedef struct ".toList = ['t','y','p','e','d','e','f',' ','s','t','r','u','c','t',' '] := rfl
    have hss : " struct ".toList = [' ','s','t','r','u','c','t',' '] := rfl
    simp only [String.toList_append, hlist, hts] at hle ⊢
    cases n with
    | zero => simp at hle
    | succ k =>
      have hnspan : Parse.spanHdrChars.isPrefixOf (['t','y','p','e','d','e','f',' ','s','t','r','u','c','t',' '] ++ c :: cs ++ rest) = false := by
        obtain ⟨spanRest, hspanEq⟩ := spanHdrChars_prefix
        rw [hspanEq]
        simp [List.isPrefixOf, beq_false_of_ne hcNeBrace.symm]
      have hstep1 : Parse.lexF (k + 1) (['t','y','p','e','d','e','f',' ','s','t','r','u','c','t',' '] ++ c :: cs ++ rest) acc =
          Parse.lexF k ([' ','s','t','r','u','c','t',' '] ++ (c :: cs ++ rest)) (.id Parse.kwTypedef :: acc) := by
        simp only [List.cons_append, List.nil_append] at hnspan ⊢
        simp only [Parse.lexF, hnspan, Bool.and_false, Bool.false_eq_true, ite_false]
        rfl
      rw [hstep1]
      have hrestSeg : LexSeg (" struct " ++ nm).toList [.id Parse.kwStruct, .id nm.toList] sepNonId := by
        rw [String.toList_append]
        have h1 : LexSeg [' '] [] sepAny := lexSeg_sp
        have h2 : LexSeg "struct".toList [.id Parse.kwStruct] sepNonId := lexSeg_kw
        have h3 : LexSeg [' '] [] sepAny := lexSeg_sp
        have h4 : LexSeg nm.toList [.id nm.toList] sepNonId := lexSeg_identOk hnm
        have h34 : LexSeg (' ' :: nm.toList) [.id nm.toList] sepNonId := lexSeg_append_any h3 h4
        have h234 := lexSeg_append_cons h2 h34 (by decide)
        have h1234 := lexSeg_append_any h1 h234
        have heq : " struct ".toList ++ nm.toList = [' '] ++ ("struct".toList ++ (' ' :: nm.toList)) := rfl
        rw [heq]; exact h1234
      have hle2 : (" struct " ++ nm).toList.length ≤ k := by
        simp only [String.toList_append, hlist, hss, List.length_append, List.length_cons, List.length_nil] at hle ⊢
        omega
      have heq2 : [' ','s','t','r','u','c','t',' '] ++ (c :: cs ++ rest) = (" struct " ++ nm).toList ++ rest := by
        simp [String.toList_append, hlist, hss]
      rw [heq2]
      obtain ⟨m, hmLo, hmHi, hmEq⟩ := hrestSeg k rest (.id Parse.kwTypedef :: acc) hle2 hsep
      refine ⟨m, ?_, by omega, ?_⟩
      · simp only [String.toList_append, hlist, hss, List.length_append, List.length_cons, List.length_nil] at hmLo ⊢
        omega
      · rw [hmEq]; simp [hlist, List.reverse_cons]

/-- Decimal natural number with suffix `""` (`.none`), `"u"` (`.u`), or `"ull"` (`.ull`). -/
theorem lexSeg_nat_sfx (v : Nat) (sfx : Parse.Sfx) :
    let sfxStr : String := match sfx with | .none => "" | .u => "u" | .ull => "ull"
    LexSeg (Nat.repr v ++ sfxStr).toList [.num v sfx] sepNonId := by
  intro sfxStr
  obtain ⟨c, cs, hdig, hall, hno0, hval⟩ := nat_toDigits_props v
  have hrepr : (Nat.repr v).toList = c :: cs := by
    simp [Nat.repr, String.toList_ofList, hdig]
  simp only [String.toList_append, hrepr]
  simp only [List.all_cons, Bool.and_eq_true] at hall
  intro n rest acc hle hsep
  cases n with
  | zero => simp at hle
  | succ k =>
    have hcDig : c.isDigit = true := hall.1
    have hnotWs : Parse.isWs c = false := by
      cases h : Parse.isWs c with
      | false => rfl
      | true =>
        simp only [Parse.isWs, Bool.or_eq_true, beq_iff_eq] at h
        rcases h with ((rfl | rfl) | rfl) | rfl <;> simp [Char.isDigit] at hcDig
    have hnotSl : c ≠ '/' := fun heq => by subst heq; simp [Char.isDigit] at hcDig
    have hnotT : c ≠ 't' := fun heq => by subst heq; simp [Char.isDigit] at hcDig
    have hnotSh : c ≠ '#' := fun heq => by subst heq; simp [Char.isDigit] at hcDig
    have hnotId : Parse.isIdStart c = false := by
      cases h : Parse.isIdStart c with
      | false => rfl
      | true =>
        simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at hcDig
        simp only [Parse.isIdStart, Char.isAlpha, Char.isUpper, Char.isLower,
          Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | rfl
        · have hA : 'A'.toNat = 65 := rfl
          have h9 : '9'.toNat = 57 := rfl
          have hge : c.toNat ≥ 'A'.toNat := h1
          have hle9 : c.toNat ≤ '9'.toNat := hcDig.2
          omega
        · have ha : 'a'.toNat = 97 := rfl
          have h9 : '9'.toNat = 57 := rfl
          have hge : c.toNat ≥ 'a'.toNat := h1
          have hle9 : c.toNat ≤ '9'.toNat := hcDig.2
          omega
        · simp at hcDig
    have hsfxList : sfxStr.toList = match sfx with | .none => [] | .u => ['u'] | .ull => ['u','l','l'] := by
      cases sfx <;> dsimp [sfxStr] <;> rfl
    have hnotHex : (c == '0' && ((cs ++ (sfxStr.toList ++ rest)).head? == some 'x')) = false := by
      cases h0 : (c == '0') with
      | false => rfl
      | true =>
        simp only [h0, Bool.true_and] at hno0
        have hcsNil : cs = [] := by cases cs with | nil => rfl | cons _ _ => simp at hno0
        subst hcsNil
        rw [hsfxList]
        cases sfx with
        | none =>
          simp only [List.nil_append]
          cases rest with
          | nil => rfl
          | cons d r =>
            have hnid := hsep d r rfl
            have hnx : d ≠ 'x' := fun heq => by subst heq; simp [sepNonId, Parse.isIdChar] at hnid
            simp [beq_false_of_ne hnx]
        | u => rfl
        | ull => rfl
    have hnotDigRest : ∀ d r, sfxStr.toList ++ rest = d :: r → d.isDigit = false := by
      intro d r hr
      rw [hsfxList] at hr
      cases sfx with
      | none =>
        simp only [List.nil_append] at hr
        have hnid := hsep d r hr
        cases hd : d.isDigit with
        | false => rfl
        | true =>
          have : Parse.isIdChar d = true := by simp [Parse.isIdChar, Char.isAlphanum, hd]
          simp [sepNonId, this] at hnid
      | u => simp only [List.cons_append, List.nil_append, List.cons.injEq] at hr; rcases hr with ⟨rfl, _⟩; decide
      | ull => simp only [List.cons_append, List.nil_append, List.cons.injEq] at hr; rcases hr with ⟨rfl, _⟩; decide
    have hspan : Parse.spanDigits (cs ++ (sfxStr.toList ++ rest)) = (cs, sfxStr.toList ++ rest) :=
      spanDigits_append hall.2 hnotDigRest
    have hsfx : Parse.numSfx (sfxStr.toList ++ rest) = some (sfx, rest) := by
      rw [hsfxList]
      cases sfx with
      | none =>
        simp only [List.nil_append]
        unfold Parse.numSfx
        cases rest with
        | nil => rfl
        | cons d r =>
          have hdF : Parse.isIdChar d = false := by simpa [sepNonId] using hsep d r rfl
          have hnu : d ≠ 'u' := fun heq => by subst heq; simp [Parse.isIdChar] at hdF
          split
          rename_i _ s' r' heq
          split at heq
          · rename_i r2 h2; injection h2 with h2'; exact absurd h2' hnu
          · rename_i r2 h2; injection h2 with h2'; exact absurd h2' hnu
          · cases heq; simp [hdF]
      | u =>
        simp only [List.cons_append, List.nil_append]
        unfold Parse.numSfx
        cases rest with
        | nil => rfl
        | cons d r =>
          have hdF : Parse.isIdChar d = false := by simpa [sepNonId] using hsep d r rfl
          have hnl : d ≠ 'l' := fun heq => by subst heq; simp [Parse.isIdChar] at hdF
          split
          rename_i _ s' r' heq
          split at heq
          · rename_i r2 h2; injection h2 with _ h2b; injection h2b with h2'; exact absurd h2' hnl
          · rename_i r2 _ h2; injection h2 with _ h2'; cases heq; rw [← h2']; simp [hdF]
          · rename_i _ h2; exact absurd rfl (h2 (d :: r))
      | ull =>
        simp only [List.cons_append, List.nil_append, Parse.numSfx]
        cases rest with
        | nil => rfl
        | cons d r =>
          have hdF : Parse.isIdChar d = false := by simpa [sepNonId] using hsep d r rfl
          simp only [hdF, Bool.false_eq_true, ite_false]
    refine ⟨k, by simp only [List.length_append, List.length_cons] at hle ⊢; omega, by omega, ?_⟩
    have hlhs : ((c :: cs) ++ sfxStr.toList) ++ rest = c :: (cs ++ (sfxStr.toList ++ rest)) := by
      simp [List.cons_append, List.append_assoc]
    rw [hlhs]
    simp only [Parse.lexF, hnotWs, Bool.false_eq_true, ite_false,
      beq_false_of_ne hnotSl, Bool.false_and, beq_false_of_ne hnotT, beq_false_of_ne hnotSh,
      hnotId, hnotHex, hcDig, ite_true, hspan, hno0, hsfx, hval,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]

theorem spanHex_append {cs rest : List Char}
    (hcs : cs.all Parse.isHex = true)
    (hrest : ∀ c r, rest = c :: r → Parse.isHex c = false) :
    Parse.spanHex (cs ++ rest) = (cs, rest) := by
  induction cs with
  | nil =>
    cases rest with
    | nil => rfl
    | cons c r => simp [Parse.spanHex, hrest c r rfl]
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hcs
    simp [Parse.spanHex, hcs.1, ih hcs.2]

/-- Special hex literals in `Print.lit` (`0x8000000000000000ull` and `0x7fffffffffffffffull`). -/
theorem lexSeg_hex_u64 (s : String) (v : Nat)
    (hs : s = "0x8000000000000000ull" ∧ v = 0x8000000000000000 ∨
          s = "0x7fffffffffffffffull" ∧ v = 0x7FFFFFFFFFFFFFFF) :
    LexSeg s.toList [.num v .ull] sepNonId := by
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    intro n rest acc hle hsep
    cases n with
    | zero => exact absurd hle (by decide)
    | succ k =>
      refine ⟨k, by first | (have : "0x8000000000000000ull".toList.length = 21 := rfl; omega) | (have : "0x7fffffffffffffffull".toList.length = 21 := rfl; omega), by omega, ?_⟩
      have hsfx : Parse.numSfx (['u','l','l'] ++ rest) = some (.ull, rest) := by
        simp only [List.cons_append, List.nil_append, Parse.numSfx]
        cases rest with
        | nil => rfl
        | cons d r =>
          have hdF : Parse.isIdChar d = false := by simpa [sepNonId] using hsep d r rfl
          simp only [hdF, Bool.false_eq_true, ite_false]
      first
      | (have h1 : "0x8000000000000000ull".toList ++ rest =
            '0' :: 'x' :: (['8','0','0','0','0','0','0','0','0','0','0','0','0','0','0','0'] ++ (['u','l','l'] ++ rest)) := rfl
         have hhex := spanHex_append (cs := ['8','0','0','0','0','0','0','0','0','0','0','0','0','0','0','0'])
           (rest := ['u','l','l'] ++ rest) (by decide) (by intro d r hr; cases hr; decide)
         rw [h1]
         simp only [Parse.lexF, List.drop_succ_cons, List.drop_zero, List.head?_cons,
           beq_self_eq_true, Bool.true_and, ite_true, hhex, hsfx]
         rfl)
      | (have h1 : "0x7fffffffffffffffull".toList ++ rest =
            '0' :: 'x' :: (['7','f','f','f','f','f','f','f','f','f','f','f','f','f','f','f'] ++ (['u','l','l'] ++ rest)) := rfl
         have hhex := spanHex_append (cs := ['7','f','f','f','f','f','f','f','f','f','f','f','f','f','f','f'])
           (rest := ['u','l','l'] ++ rest) (by decide) (by intro d r hr; cases hr; decide)
         rw [h1]
         simp only [Parse.lexF, List.drop_succ_cons, List.drop_zero, List.head?_cons,
           beq_self_eq_true, Bool.true_and, ite_true, hhex, hsfx]
         rfl)

/-- Single-character punctuator that is NEVER the prefix of a 2-char punctuator or comment/macro. -/
theorem lexSeg_p1_any {c : Char} {p : Parse.Punct}
    (hp : Parse.punct1 c = some p)
    (hnotWs : Parse.isWs c = false := by decide)
    (hnotSl : c ≠ '/' := by decide)
    (hnotT : c ≠ 't' := by decide)
    (hnotSh : c ≠ '#' := by decide)
    (hnotId : Parse.isIdStart c = false := by decide)
    (hnotDig : c.isDigit = false := by decide)
    (hnotP2 : ∀ d, Parse.punct2 c d = none) :
    LexSeg [c] [.p p] sepAny := by
  have hnot0 : c ≠ '0' := fun heq => by subst heq; simp at hnotDig
  intro n rest acc hle _
  cases n with
  | zero => simp at hle
  | succ k =>
    refine ⟨k, by simp, by omega, ?_⟩
    simp only [List.singleton_append, Parse.lexF, hnotWs, Bool.false_eq_true, ite_false,
      beq_false_of_ne hnotSl, Bool.false_and, beq_false_of_ne hnotT, beq_false_of_ne hnotSh,
      beq_false_of_ne hnot0, hnotId, hnotDig]
    cases rest with
    | nil => simp [hp, Parse.lexF]
    | cons d r => simp [hnotP2 d, hp]

/-- Single-character punctuator guarded by `sep` (e.g., `!` not followed by `=`, `&` not followed by `&`,
`/` not followed by `/` or `*`). -/
theorem lexSeg_p1_sep {c : Char} {p : Parse.Punct} {sep : Char → Bool}
    (hp : Parse.punct1 c = some p)
    (hnotWs : Parse.isWs c = false := by decide)
    (hnotT : c ≠ 't' := by decide)
    (hnotSh : c ≠ '#' := by decide)
    (hnotId : Parse.isIdStart c = false := by decide)
    (hnotDig : c.isDigit = false := by decide)
    (hnotSl : ∀ d, sep d = true → c = '/' → d ≠ '/' ∧ d ≠ '*')
    (hnotP2 : ∀ d, sep d = true → Parse.punct2 c d = none) :
    LexSeg [c] [.p p] sep := by
  have hnot0 : c ≠ '0' := fun heq => by subst heq; simp at hnotDig
  intro n rest acc hle hsep
  cases n with
  | zero => simp at hle
  | succ k =>
    refine ⟨k, by simp, by omega, ?_⟩
    cases rest with
    | nil =>
      simp only [List.singleton_append, Parse.lexF, hnotWs, Bool.false_eq_true, ite_false,
        beq_false_of_ne hnotT, Bool.false_and, beq_false_of_ne hnotSh, beq_false_of_ne hnot0,
        hnotId, hnotDig, List.head?_nil, Option.none_beq_some, Bool.and_false]
      have hro : Parse.roMarkChars.isPrefixOf [] = false := rfl
      simp [hro, hp]
    | cons d r =>
      have hd := hsep d r rfl
      have hro : (c == '/' && Parse.roMarkChars.isPrefixOf (d :: r)) = false := by
        cases hc : (c == '/') with
        | false => rfl
        | true =>
          have hne := (hnotSl d hd (eq_of_beq hc)).1
          have hro1 : Parse.roMarkChars = ['/', ' ', 'r', 'o', '\n'] := rfl
          rw [hro1]
          simp only [List.isPrefixOf, beq_false_of_ne hne.symm, Bool.false_and, Bool.true_and]
      have hsl1 : (c == '/' && ((d :: r).head? == some '/')) = false := by
        cases hc : (c == '/') with
        | false => rfl
        | true => simp [beq_false_of_ne (hnotSl d hd (eq_of_beq hc)).1]
      have hsl2 : (c == '/' && ((d :: r).head? == some '*')) = false := by
        cases hc : (c == '/') with
        | false => rfl
        | true => simp [beq_false_of_ne (hnotSl d hd (eq_of_beq hc)).2]
      simp only [List.singleton_append, Parse.lexF, hnotWs, Bool.false_eq_true, ite_false,
        hro, hsl1, hsl2, beq_false_of_ne hnotT, Bool.false_and, beq_false_of_ne hnotSh,
        beq_false_of_ne hnot0, hnotId, hnotDig, hnotP2 d hd, hp, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.singleton_append]

/-- Two-character punctuator (`->`, `==`, `!=`, `<=`, `>>`, `&&`, `||`, `++`) always lexes unconditionally. -/
theorem lexSeg_p2 {c₁ c₂ : Char} {p : Parse.Punct}
    (hp : Parse.punct2 c₁ c₂ = some p)
    (hnotWs : Parse.isWs c₁ = false := by decide)
    (hnotSl : c₁ ≠ '/' := by decide)
    (hnotT : c₁ ≠ 't' := by decide)
    (hnotSh : c₁ ≠ '#' := by decide)
    (hnotId : Parse.isIdStart c₁ = false := by decide)
    (hnotDig : c₁.isDigit = false := by decide) :
    LexSeg [c₁, c₂] [.p p] sepAny := by
  have hnot0 : c₁ ≠ '0' := fun heq => by subst heq; simp at hnotDig
  intro n rest acc hle _
  cases n with
  | zero => simp at hle
  | succ k =>
    refine ⟨k, by simp, by omega, ?_⟩
    simp only [List.cons_append, List.nil_append, Parse.lexF, hnotWs, Bool.false_eq_true, ite_false,
      beq_false_of_ne hnotSl, Bool.false_and, beq_false_of_ne hnotT, beq_false_of_ne hnotSh,
      beq_false_of_ne hnot0, hnotId, hnotDig, hp, List.reverse_cons, List.reverse_nil, List.nil_append]

-- Concrete punctuator instances
theorem lexSeg_lp : LexSeg ['('] [.p .lp] sepAny := lexSeg_p1_any rfl (hnotP2 := fun d => by cases d; rfl)
theorem lexSeg_rp : LexSeg [')'] [.p .rp] sepAny := lexSeg_p1_any rfl (hnotP2 := fun d => by cases d; rfl)
theorem lexSeg_lb : LexSeg ['{'] [.p .lb] sepAny := lexSeg_p1_any rfl (hnotP2 := fun d => by cases d; rfl)
theorem lexSeg_rb : LexSeg ['}'] [.p .rb] sepAny := lexSeg_p1_any rfl (hnotP2 := fun d => by cases d; rfl)
theorem lexSeg_ls : LexSeg ['['] [.p .ls] sepAny := lexSeg_p1_any rfl (hnotP2 := fun d => by cases d; rfl)
theorem lexSeg_rs : LexSeg [']'] [.p .rs] sepAny := lexSeg_p1_any rfl (hnotP2 := fun d => by cases d; rfl)
theorem lexSeg_semi : LexSeg [';'] [.p .semi] sepAny := lexSeg_p1_any rfl (hnotP2 := fun d => by cases d; rfl)
theorem lexSeg_comma : LexSeg [','] [.p .comma] sepAny := lexSeg_p1_any rfl (hnotP2 := fun d => by cases d; rfl)
theorem lexSeg_tilde : LexSeg ['~'] [.p .tilde] sepAny := lexSeg_p1_any rfl (hnotP2 := fun d => by cases d; rfl)
theorem lexSeg_caret : LexSeg ['^'] [.p .caret] sepAny := lexSeg_p1_any rfl (hnotP2 := fun d => by cases d; rfl)
theorem lexSeg_star : LexSeg ['*'] [.p .star] sepAny := lexSeg_p1_any rfl (hnotP2 := fun d => by cases d; rfl)
theorem lexSeg_pct : LexSeg ['%'] [.p .pct] sepAny := lexSeg_p1_any rfl (hnotP2 := fun d => by cases d; rfl)
theorem lexSeg_dot : LexSeg ['.'] [.p .dot] sepAny := lexSeg_p1_any rfl (hnotP2 := fun d => by cases d; rfl)
theorem lexSeg_qmark : LexSeg ['?'] [.p .qmark] sepAny := lexSeg_p1_any rfl (hnotP2 := fun d => by cases d; rfl)
theorem lexSeg_colon : LexSeg [':'] [.p .colon] sepAny := lexSeg_p1_any rfl (hnotP2 := fun d => by cases d; rfl)

theorem lexSeg_arrow : LexSeg ['-', '>'] [.p .arrow] sepAny := lexSeg_p2 rfl
theorem lexSeg_eq : LexSeg ['=', '='] [.p .eq] sepAny := lexSeg_p2 rfl
theorem lexSeg_ne : LexSeg ['!', '='] [.p .ne] sepAny := lexSeg_p2 rfl
theorem lexSeg_le : LexSeg ['<', '='] [.p .le] sepAny := lexSeg_p2 rfl
theorem lexSeg_shl : LexSeg ['<', '<'] [.p .shl] sepAny := lexSeg_p2 rfl
theorem lexSeg_shr : LexSeg ['>', '>'] [.p .shr] sepAny := lexSeg_p2 rfl
theorem lexSeg_land : LexSeg ['&', '&'] [.p .land] sepAny := lexSeg_p2 rfl
theorem lexSeg_lor : LexSeg ['|', '|'] [.p .lor] sepAny := lexSeg_p2 rfl
theorem lexSeg_incr : LexSeg ['+', '+'] [.p .incr] sepAny := lexSeg_p2 rfl

theorem lexSeg_bang : LexSeg ['!'] [.p .bang] (fun c => c != '=') :=
  lexSeg_p1_sep rfl (hnotSl := fun _ _ h => by cases h)
    (hnotP2 := fun d hd => by
      have hne : d ≠ '=' := by simpa using hd
      unfold Parse.punct2; split <;> simp_all)

theorem lexSeg_amp : LexSeg ['&'] [.p .amp] (fun c => c != '&') :=
  lexSeg_p1_sep rfl (hnotSl := fun _ _ h => by cases h)
    (hnotP2 := fun d hd => by
      have hne : d ≠ '&' := by simpa using hd
      unfold Parse.punct2; split <;> simp_all)

theorem lexSeg_p1_sp {c : Char} {p : Parse.Punct}
    (hp : Parse.punct1 c = some p)
    (hnotWs : Parse.isWs c = false := by decide)
    (hnotT : c ≠ 't' := by decide)
    (hnotSh : c ≠ '#' := by decide)
    (hnotId : Parse.isIdStart c = false := by decide)
    (hnotDig : c.isDigit = false := by decide)
    (hnotP2Sp : Parse.punct2 c ' ' = none := by decide) :
    LexSeg [c, ' '] [.p p] sepAny := by
  have h1 : LexSeg [c] [.p p] (fun d => d == ' ') :=
    lexSeg_p1_sep hp hnotWs hnotT hnotSh hnotId hnotDig
      (fun d hd _ => by have := eq_of_beq hd; subst this; exact ⟨by decide, by decide⟩)
      (fun d hd => by have := eq_of_beq hd; subst this; exact hnotP2Sp)
  simpa using lexSeg_append h1 lexSeg_sp (by decide)

theorem lexSeg_roMark : LexSeg "// ro\n".toList [.roMark] sepAny := by
  intro n rest acc hle _
  cases n with
  | zero => exact absurd hle (by decide)
  | succ k =>
    refine ⟨k, by have : "// ro\n".toList.length = 6 := rfl; omega, by omega, ?_⟩
    have h1 : "// ro\n".toList ++ rest = '/' :: ('/' :: ' ' :: 'r' :: 'o' :: '\n' :: rest) := rfl
    have hws : Parse.isWs '/' = false := rfl
    have hro1 : Parse.roMarkChars = ['/', ' ', 'r', 'o', '\n'] := rfl
    rw [h1]
    simp [Parse.lexF, hws, hro1]

theorem lexSeg_allocInc : LexSeg "#include \"amcc_alloc.h\"\n\n".toList [.allocInc] sepAny := by
  have h1 : LexSeg "#include \"amcc_alloc.h\"".toList [.allocInc] sepAny := by
    intro n rest acc hle _
    cases n with
    | zero => exact absurd hle (by decide)
    | succ k =>
      refine ⟨k, by have : "#include \"amcc_alloc.h\"".toList.length = 23 := rfl; omega, by omega, ?_⟩
      change Parse.lexF (k + 1) ('#' :: (Parse.allocIncChars ++ rest)) acc = _
      have hpre : Parse.allocIncChars.isPrefixOf (Parse.allocIncChars ++ rest) = true :=
        List.isPrefixOf_iff_prefix.mpr ⟨rest, rfl⟩
      simp only [Parse.lexF, hpre, ite_true, List.drop_left,
        List.reverse_cons, List.reverse_nil, List.nil_append]
      rfl
  have h2 : LexSeg "\n\n".toList [] sepAny := lexSeg_ws (by decide)
  simpa [String.toList_append] using lexSeg_append_any h1 h2

theorem lexSeg_spanHdr : LexSeg (Print.spanHeaderText ++ "\n").toList [.spanHdr] sepAny := by
  have h1 : LexSeg Print.spanHeaderText.toList [.spanHdr] sepAny := by
    obtain ⟨spanRest, hspanEq⟩ := spanHdrChars_prefix
    have hhd : ∃ tl, Parse.spanHdrChars = 't' :: tl := ⟨_, hspanEq⟩
    rcases hhd with ⟨tl, htl⟩
    intro n rest acc hle _
    cases n with
    | zero =>
      change Parse.spanHdrChars.length ≤ 0 at hle
      rw [htl] at hle; cases hle
    | succ k =>
      have hlen : Parse.spanHdrChars.length - 1 = tl.length := by
        rw [htl]; simp
      have hlenPos : 1 ≤ Print.spanHeaderText.toList.length := by
        change 1 ≤ Parse.spanHdrChars.length; rw [htl]; simp
      refine ⟨k, by omega, by omega, ?_⟩
      have hcs : Print.spanHeaderText.toList ++ rest = 't' :: (tl ++ rest) := by
        change Parse.spanHdrChars ++ rest = _
        rw [htl]; rfl
      rw [hcs]
      have hpre : Parse.spanHdrChars.isPrefixOf ('t' :: (tl ++ rest)) = true := by
        rw [htl]
        exact List.isPrefixOf_iff_prefix.mpr ⟨rest, rfl⟩
      simp only [Parse.lexF, hpre, hlen, List.drop_left, Bool.and_true, beq_self_eq_true,
        ite_true, List.reverse_cons, List.reverse_nil, List.nil_append]
      rfl
  have h2 : LexSeg "\n".toList [] sepAny := lexSeg_ws (by decide)
  simpa [String.toList_append] using lexSeg_append_any h1 h2

/-- Single-line comment `// <tag><nm>\n` (where `tag` does NOT start with `" ro"` and `nm` has no `'\n'`). -/
theorem lexSeg_lineComment {tag : String} {nm : Ident}
    (htag : tag = " func:" ∨ tag = " --- ")
    (hnm : identOk nm = true) :
    LexSeg ("//" ++ tag ++ nm ++ "\n").toList [] sepAny := by
  have hnoNl : ∀ c ∈ nm.toList, c ≠ '\n' := by
    intro c hc heq; subst heq
    unfold identOk at hnm
    cases hlist : nm.toList with
    | nil => rw [hlist] at hc; cases hc
    | cons a as =>
      rw [hlist] at hnm hc
      simp only [Bool.and_eq_true] at hnm
      rcases List.mem_cons.mp hc with rfl | hmem
      · simp [Parse.isIdStart, Char.isAlpha, Char.isUpper, Char.isLower] at hnm
      · have := List.all_eq_true.mp hnm.1.2 '\n' hmem
        simp [Parse.isIdChar, Char.isAlphanum, Char.isAlpha, Char.isUpper, Char.isLower, Char.isDigit] at this
  have hdrop : ∀ (xs : List Char) (rest : List Char),
      (∀ c ∈ xs, c ≠ '\n') → Parse.dropLine (xs ++ '\n' :: rest) = rest := by
    intro xs rest hxs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have hne := hxs x (List.mem_cons_self ..)
      simp only [List.cons_append, Parse.dropLine]
      exact ih fun c hc => hxs c (List.mem_cons_of_mem _ hc)
  have hlenPos : 2 ≤ ("//" ++ tag ++ nm ++ "\n").toList.length := by
    have hss : "//".toList = ['/', '/'] := rfl
    simp [String.toList_append, hss]
  intro n rest acc hle _
  cases n with
  | zero => omega
  | succ k =>
    refine ⟨k, by omega, by omega, ?_⟩
    have hss : "//".toList = ['/', '/'] := rfl
    have hnl : "\n".toList = ['\n'] := rfl
    have hro1 : Parse.roMarkChars = ['/', ' ', 'r', 'o', '\n'] := rfl
    have hws : Parse.isWs '/' = false := rfl
    rcases htag with rfl | rfl
    · have ht1 : " func:".toList = [' ', 'f', 'u', 'n', 'c', ':'] := rfl
      simp only [String.toList_append, hss, ht1, hnl, List.append_assoc, List.cons_append, List.nil_append]
      have hnotRo : Parse.roMarkChars.isPrefixOf ('/' :: ' ' :: 'f' :: 'u' :: 'n' :: 'c' :: ':' :: (nm.toList ++ '\n' :: rest)) = false := by
        rw [hro1]; rfl
      simp only [Parse.lexF, hws, hnotRo, Bool.true_and, Bool.false_eq_true, ite_false,
        beq_self_eq_true, List.head?_cons, ite_true]
      have hd1 : Parse.dropLine ('/' :: ' ' :: 'f' :: 'u' :: 'n' :: 'c' :: ':' :: (nm.toList ++ '\n' :: rest)) = rest := by
        have hall : ∀ c ∈ (['/', ' ', 'f', 'u', 'n', 'c', ':'] ++ nm.toList), c ≠ '\n' := by
          intro c hc
          simp only [List.mem_append] at hc
          rcases hc with h1 | h2
          · exact (by decide : ∀ x ∈ ['/', ' ', 'f', 'u', 'n', 'c', ':'], x ≠ '\n') c h1
          · exact hnoNl c h2
        simpa [List.cons_append] using hdrop (['/', ' ', 'f', 'u', 'n', 'c', ':'] ++ nm.toList) rest hall
      rw [hd1]; rfl
    · have ht2 : " --- ".toList = [' ', '-', '-', '-', ' '] := rfl
      simp only [String.toList_append, hss, ht2, hnl, List.append_assoc, List.cons_append, List.nil_append]
      have hnotRo : Parse.roMarkChars.isPrefixOf ('/' :: ' ' :: '-' :: '-' :: '-' :: ' ' :: (nm.toList ++ '\n' :: rest)) = false := by
        rw [hro1]; rfl
      simp only [Parse.lexF, hws, hnotRo, Bool.true_and, Bool.false_eq_true, ite_false,
        beq_self_eq_true, List.head?_cons, ite_true]
      have hd1 : Parse.dropLine ('/' :: ' ' :: '-' :: '-' :: '-' :: ' ' :: (nm.toList ++ '\n' :: rest)) = rest := by
        have hall : ∀ c ∈ (['/', ' ', '-', '-', '-', ' '] ++ nm.toList), c ≠ '\n' := by
          intro c hc
          simp only [List.mem_append] at hc
          rcases hc with h1 | h2
          · exact (by decide : ∀ x ∈ ['/', ' ', '-', '-', '-', ' '], x ≠ '\n') c h1
          · exact hnoNl c h2
        simpa [List.cons_append] using hdrop (['/', ' ', '-', '-', '-', ' '] ++ nm.toList) rest hall
      rw [hd1]; rfl

/-! ### Exact Token Streams for Printed Syntax -/

def scalarTyTok : ScalarTy → Parse.Tok
  | .u8 => .id "uint8_t".toList
  | .u32 => .id "uint32_t".toList
  | .u64 => .id "uint64_t".toList
  | .bool => .id "bool".toList

theorem lexSeg_scalarTy (t : ScalarTy) :
    LexSeg (Print.scalarTy t).toList [scalarTyTok t] sepNonId := by
  cases t <;> exact lexSeg_kw

def litTok : Lit → Parse.Tok
  | .u8 v => .num v.toNat .u
  | .u32 v => .num v.toNat .u
  | .u64 v => .num v.toNat .ull
  | .bool true => .id Parse.kwTrue
  | .bool false => .id Parse.kwFalse

theorem lexSeg_lit (l : Lit) : LexSeg (Print.lit l).toList [litTok l] sepNonId := by
  cases l with
  | u8 v => exact lexSeg_nat_sfx v.toNat .u
  | u32 v => exact lexSeg_nat_sfx v.toNat .u
  | u64 v =>
    dsimp only [Print.lit]
    by_cases h1 : (v == 0x8000000000000000) = true
    · rw [if_pos h1]
      have hv : v = 0x8000000000000000 := eq_of_beq h1
      subst hv; exact lexSeg_hex_u64 _ _ (Or.inl ⟨rfl, rfl⟩)
    · rw [if_neg h1]
      by_cases h2 : (v == 0x7FFFFFFFFFFFFFFF) = true
      · rw [if_pos h2]
        have hv : v = 0x7FFFFFFFFFFFFFFF := eq_of_beq h2
        subst hv; exact lexSeg_hex_u64 _ _ (Or.inr ⟨rfl, rfl⟩)
      · rw [if_neg h2]
        exact lexSeg_nat_sfx v.toNat .ull
  | bool b => cases b <;> exact lexSeg_kw

def indexTok : Index → Parse.Tok
  | .lit n => .num n .u
  | .var x => .id x.toList

theorem lexSeg_index {i : Index} (hi : indexOkP i = true) :
    LexSeg (Print.index i).toList [indexTok i] sepNonId := by
  cases i with
  | lit n => exact lexSeg_nat_sfx n .u
  | var x => exact lexSeg_identOk hi

/-- Exact token stream for `Print.declare t x` given the token stream `xt` of `x`. -/
def declareToks : Ty → List Parse.Tok → List Parse.Tok
  | .scalar t, xt => scalarTyTok t :: xt
  | .strct n, xt => .id Parse.kwStruct :: .id n.toList :: xt
  | .arr t k, xt => declareToks t (xt ++ [.p .ls, .num k .none, .p .rs])
  | .ptr (.arr t k), xt => declareToks (.arr t k) ([.p .lp, .p .star] ++ xt ++ [.p .rp])
  | .ptr t, xt => declareToks t (.p .star :: xt)
  | .span, xt => .id Parse.kwSpan :: xt

theorem lexSeg_declare : ∀ (t : Ty) (x : String) (xt : List Parse.Tok),
    tyIdentsOk t = true →
    LexSeg x.toList xt sepNonId →
    LexSeg (Print.declare t x).toList (declareToks t xt) sepNonId
  | .scalar s, x, xt, _, hx => by
    unfold Print.declare declareToks
    have h1 : LexSeg (Print.scalarTy s ++ " ").toList [scalarTyTok s] sepAny := by
      have hsp : " ".toList = [' '] := rfl
      rw [String.toList_append, hsp]
      exact lexSeg_append_cons (lexSeg_scalarTy s) lexSeg_sp (by decide)
    simpa [String.toList_append, List.append_assoc] using lexSeg_append_any h1 hx
  | .strct n, x, xt, hty, hx => by
    unfold Print.declare declareToks
    have h1 : LexSeg "struct ".toList [.id Parse.kwStruct] sepAny := by
      have hst : "struct ".toList = "struct".toList ++ [' '] := rfl
      rw [hst]
      exact lexSeg_append_cons (lexSeg_kw (s := "struct")) lexSeg_sp (by decide)
    have h2 : LexSeg (n ++ " ").toList [.id n.toList] sepAny := by
      have hsp : " ".toList = [' '] := rfl
      rw [String.toList_append, hsp]
      exact lexSeg_append_cons (lexSeg_identOk hty) lexSeg_sp (by decide)
    have h12 := lexSeg_append_any h1 h2
    simpa [String.toList_append, List.append_assoc] using lexSeg_append_any h12 hx
  | .span, x, xt, _, hx => by
    unfold Print.declare declareToks
    have h1 : LexSeg "amcc_span ".toList [.id Parse.kwSpan] sepAny := by
      have hst : "amcc_span ".toList = "amcc_span".toList ++ [' '] := rfl
      rw [hst]
      exact lexSeg_append_cons (lexSeg_kw (s := "amcc_span")) lexSeg_sp (by decide)
    simpa [String.toList_append, List.append_assoc] using lexSeg_append_any h1 hx
  | .arr t k, x, xt, hty, hx => by
    unfold Print.declare declareToks
    have hbr : LexSeg ('[' :: ((Nat.repr k).toList ++ [']'])) [.p .ls, .num k .none, .p .rs] sepAny := by
      have h1 : LexSeg ('[' :: (Nat.repr k).toList) [.p .ls, .num k .none] sepNonId := by
        simpa [String.toList_append] using lexSeg_append_any lexSeg_ls (lexSeg_nat_sfx k .none)
      simpa [List.cons_append] using lexSeg_append_cons h1 lexSeg_rs (by decide)
    have hbrEq : s!"{x}[{k}]".toList = x.toList ++ ('[' :: ((Nat.repr k).toList ++ [']'])) := by
      change (x ++ "[" ++ Nat.repr k ++ "]").toList = _
      have hlb : "[".toList = ['['] := rfl
      have hrb : "]".toList = [']'] := rfl
      simp [String.toList_append, hlb, hrb, List.append_assoc]
    have hx' : LexSeg s!"{x}[{k}]".toList (xt ++ [.p .ls, .num k .none, .p .rs]) sepNonId := by
      rw [hbrEq]
      exact lexSeg_append_cons hx (lexSeg_weaken hbr fun _ _ => rfl) (by decide)
    exact lexSeg_declare t s!"{x}[{k}]" _ hty hx'
  | .ptr (.arr t k), x, xt, hty, hx => by
    unfold Print.declare declareToks
    have hwrapEq : s!"(*{x})".toList = (['(', '*'] ++ x.toList) ++ [')'] := by
      change ("(*" ++ x ++ ")").toList = _
      have hlp : "(*".toList = ['(', '*'] := rfl
      have hrp : ")".toList = [')'] := rfl
      simp [String.toList_append, hlp, hrp]
    have hwrap : LexSeg s!"(*{x})".toList ([.p .lp, .p .star] ++ xt ++ [.p .rp]) sepNonId := by
      rw [hwrapEq]
      have h1 := lexSeg_append_any (lexSeg_append_any lexSeg_lp lexSeg_star) hx
      exact lexSeg_append_cons h1 (lexSeg_weaken lexSeg_rp fun _ _ => rfl) (by decide)
    exact lexSeg_declare (.arr t k) s!"(*{x})" _ hty hwrap
  | .ptr (.scalar s), x, xt, hty, hx => by
    unfold Print.declare declareToks
    have hst : LexSeg s!"*{x}".toList (.p .star :: xt) sepNonId := by
      change LexSeg ("*" ++ x).toList _ _
      have hsp : "*".toList = ['*'] := rfl
      rw [String.toList_append, hsp]
      exact lexSeg_append_any lexSeg_star hx
    exact lexSeg_declare (.scalar s) s!"*{x}" _ hty hst
  | .ptr (.strct n), x, xt, hty, hx => by
    unfold Print.declare declareToks
    have hst : LexSeg s!"*{x}".toList (.p .star :: xt) sepNonId := by
      change LexSeg ("*" ++ x).toList _ _
      have hsp : "*".toList = ['*'] := rfl
      rw [String.toList_append, hsp]
      exact lexSeg_append_any lexSeg_star hx
    exact lexSeg_declare (.strct n) s!"*{x}" _ hty hst
  | .ptr (.ptr t), x, xt, hty, hx => by
    unfold Print.declare declareToks
    have hst : LexSeg s!"*{x}".toList (.p .star :: xt) sepNonId := by
      change LexSeg ("*" ++ x).toList _ _
      have hsp : "*".toList = ['*'] := rfl
      rw [String.toList_append, hsp]
      exact lexSeg_append_any lexSeg_star hx
    exact lexSeg_declare (.ptr t) s!"*{x}" _ hty hst
  | .ptr .span, x, xt, hty, hx => by
    unfold Print.declare declareToks
    have hst : LexSeg s!"*{x}".toList (.p .star :: xt) sepNonId := by
      change LexSeg ("*" ++ x).toList _ _
      have hsp : "*".toList = ['*'] := rfl
      rw [String.toList_append, hsp]
      exact lexSeg_append_any lexSeg_star hx
    exact lexSeg_declare .span s!"*{x}" _ hty hst

/-! ### String Join / Intercalate and Remaining Layer-1 LexSeg Lemmas -/

theorem toList_join (ss : List String) :
    (String.join ss).toList = ss.flatMap String.toList := by
  have hfold : ∀ (acc : String) (xs : List String),
      (xs.foldl (· ++ ·) acc).toList = acc.toList ++ xs.flatMap String.toList := by
    intro acc xs
    induction xs generalizing acc with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, List.flatMap_cons, ih, String.toList_append, List.append_assoc]
  simpa [String.join] using hfold "" ss

theorem lexSeg_join {α : Type} {f : α → String} {g : α → List Parse.Tok} :
    ∀ (xs : List α),
    (∀ a ∈ xs, LexSeg (f a).toList (g a) sepAny) →
    LexSeg (String.join (xs.map f)).toList (xs.flatMap g) sepAny
  | [], _ => by
    have hnil : (String.join []).toList = [] := rfl
    rw [List.map_nil, hnil, List.flatMap_nil]
    exact lexSeg_nil sepAny
  | x :: xs, hall => by
    rw [toList_join, List.map_cons, List.flatMap_cons, List.flatMap_cons]
    have hx := hall x (List.mem_cons_self ..)
    have hxs := lexSeg_join xs (fun a ha => hall a (List.mem_cons_of_mem _ ha))
    rw [toList_join] at hxs
    exact lexSeg_append_any hx hxs

theorem intercalate_singleton (sep x : String) :
    String.intercalate sep [x] = x := rfl

theorem intercalate_nil (sep : String) :
    String.intercalate sep [] = "" := rfl

theorem intercalate_cons_cons (sep x y : String) (ys : List String) :
    String.intercalate sep (x :: y :: ys) = x ++ sep ++ String.intercalate sep (y :: ys) := by
  induction ys generalizing x y with
  | nil => rfl
  | cons z zs ih =>
    have hstep : String.intercalate sep (x :: y :: z :: zs) =
        String.intercalate sep ((x ++ sep ++ y) :: z :: zs) := rfl
    rw [hstep, ih (x ++ sep ++ y) z, ih y z]
    simp only [String.append_assoc]

theorem lexSeg_intercalate_nl {α : Type} {f : α → String} {g : α → List Parse.Tok} :
    ∀ (xs : List α),
    (∀ a ∈ xs, LexSeg (f a).toList (g a) sepAny) →
    LexSeg (String.intercalate "\n" (xs.map f)).toList (xs.flatMap g) sepAny
  | [], _ => by
    rw [List.map_nil, intercalate_nil, List.flatMap_nil]
    exact lexSeg_nil sepAny
  | [x], hall => by
    rw [List.map_singleton, intercalate_singleton, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact hall x (List.mem_cons_self ..)
  | x :: y :: ys, hall => by
    rw [List.map_cons, List.map_cons, intercalate_cons_cons, List.flatMap_cons]
    have hx := hall x (List.mem_cons_self ..)
    have hnl : LexSeg "\n".toList [] sepAny := lexSeg_nl
    have hrest := lexSeg_intercalate_nl (y :: ys) (fun a ha => hall a (List.mem_cons_of_mem _ ha))
    rw [List.map_cons] at hrest
    simpa [List.append_nil] using lexSeg_str_append_any (lexSeg_str_append_any hx hnl) hrest

def intercalateToks (sep : List Parse.Tok) : List (List Parse.Tok) → List Parse.Tok
  | [] => []
  | [xs] => xs
  | xs :: y :: ys => xs ++ sep ++ intercalateToks sep (y :: ys)

theorem lexSeg_intercalate_comma {α : Type} {f : α → String} {g : α → List Parse.Tok} :
    ∀ (xs : List α),
    (∀ a ∈ xs, LexSeg (f a).toList (g a) sepNonId) →
    LexSeg (String.intercalate ", " (xs.map f)).toList (intercalateToks [.p .comma] (xs.map g)) sepNonId
  | [], _ => by
    rw [List.map_nil, intercalate_nil]
    exact lexSeg_nil sepNonId
  | [x], hall => by
    rw [List.map_singleton, intercalate_singleton, List.map_singleton]
    exact hall x (List.mem_cons_self ..)
  | x :: y :: ys, hall => by
    rw [List.map_cons, List.map_cons, intercalate_cons_cons, List.map_cons, List.map_cons]
    dsimp only [intercalateToks]
    have hx := hall x (List.mem_cons_self ..)
    have hcs : LexSeg ", ".toList [.p .comma] sepAny := by
      have h1 : ", ".toList = [','] ++ [' '] := rfl
      rw [h1]
      exact lexSeg_append_any lexSeg_comma lexSeg_sp
    have hxc : LexSeg (f x ++ ", ").toList (g x ++ [.p .comma]) sepAny := by
      have h1 : ", ".toList = ',' :: [' '] := rfl
      rw [String.toList_append, h1]
      exact lexSeg_append_cons hx (by simpa [h1] using hcs) (by decide)
    have hrest := lexSeg_intercalate_comma (y :: ys) (fun a ha => hall a (List.mem_cons_of_mem _ ha))
    rw [List.map_cons, List.map_cons] at hrest
    exact lexSeg_str_append_any hxc hrest

def declareValToks : ValTy → List Parse.Tok → List Parse.Tok
  | .cptr t, xt => .id Parse.kwConst :: declareToks (.ptr t) xt
  | vt, xt => declareToks vt.toTy xt

theorem lexSeg_declareVal (vt : ValTy) (x : String) (xt : List Parse.Tok)
    (hvt : valTyIdentsOk vt = true)
    (hx : LexSeg x.toList xt sepNonId) :
    LexSeg (Print.declareVal vt x).toList (declareValToks vt xt) sepNonId := by
  cases vt with
  | cptr t =>
    unfold Print.declareVal declareValToks
    have hc : LexSeg "const ".toList [.id Parse.kwConst] sepAny := by
      have h1 : "const ".toList = "const".toList ++ [' '] := rfl
      rw [h1]
      exact lexSeg_append_cons (lexSeg_kw (s := "const")) lexSeg_sp (by decide)
    exact lexSeg_str_append_any hc (lexSeg_declare (.ptr t) x xt hvt hx)
  | scalar s => exact lexSeg_declare (.scalar s) x xt hvt hx
  | ptr t => exact lexSeg_declare (.ptr t) x xt hvt hx
  | span => exact lexSeg_declare .span x xt hvt hx

def tyNameToksAux (stars : Nat) : Ty → List Parse.Tok
  | .scalar t => scalarTyTok t :: List.replicate stars (.p .star)
  | .strct n => .id Parse.kwStruct :: .id n.toList :: List.replicate stars (.p .star)
  | .span => .id Parse.kwSpan :: List.replicate stars (.p .star)
  | .ptr t => tyNameToksAux (stars + 1) t
  | .arr _ _ => []

def tyNameToks (t : Ty) : List Parse.Tok := tyNameToksAux 0 t

theorem lexSeg_starsStr : ∀ k : Nat,
    LexSeg (starsStr k).toList (List.replicate k (.p .star)) sepAny
  | 0 => lexSeg_nil sepAny
  | k + 1 => by
    unfold starsStr
    have hs : "*".toList = ['*'] := rfl
    rw [String.toList_append, hs, List.replicate_succ]
    exact lexSeg_append_any lexSeg_star (lexSeg_starsStr k)

theorem lexSeg_tyNameDirectAux : ∀ (stars : Nat) (t : Ty),
    noArrTy t = true → tyIdentsOk t = true →
    LexSeg (tyNameDirectAux stars t).toList (tyNameToksAux stars t) sepNonId
  | stars, .scalar s, _, _ => by
    unfold tyNameDirectAux tyNameToksAux
    cases stars with
    | zero => simpa using lexSeg_scalarTy s
    | succ k =>
      have hsp : (" " ++ starsStr (k + 1)).toList = ' ' :: (starsStr (k + 1)).toList := by
        have h1 : " ".toList = [' '] := rfl
        rw [String.toList_append, h1]; rfl
      have htail : LexSeg (' ' :: (starsStr (k + 1)).toList) (List.replicate (k + 1) (.p .star)) sepNonId :=
        lexSeg_weaken (lexSeg_append_any lexSeg_sp (lexSeg_starsStr (k + 1))) (fun _ _ => rfl)
      have hcomb := lexSeg_append_cons (lexSeg_scalarTy s) htail (by decide)
      simpa [String.toList_append, hsp] using hcomb
  | stars, .strct n, _, hty => by
    unfold tyNameDirectAux tyNameToksAux
    have hbase : LexSeg ("struct " ++ n).toList [.id Parse.kwStruct, .id n.toList] sepNonId := by
      have hs : "struct ".toList = "struct".toList ++ [' '] := rfl
      have h1 : LexSeg "struct ".toList [.id Parse.kwStruct] sepAny := by
        rw [hs]; exact lexSeg_append_cons (lexSeg_kw (s := "struct")) lexSeg_sp (by decide)
      exact lexSeg_str_append_any h1 (lexSeg_identOk hty)
    cases stars with
    | zero => simpa using hbase
    | succ k =>
      have hsp : (" " ++ starsStr (k + 1)).toList = ' ' :: (starsStr (k + 1)).toList := by
        have h1 : " ".toList = [' '] := rfl
        rw [String.toList_append, h1]; rfl
      have htail : LexSeg (' ' :: (starsStr (k + 1)).toList) (List.replicate (k + 1) (.p .star)) sepNonId :=
        lexSeg_weaken (lexSeg_append_any lexSeg_sp (lexSeg_starsStr (k + 1))) (fun _ _ => rfl)
      have hcomb := lexSeg_append_cons hbase htail (by decide)
      simpa [String.toList_append, hsp] using hcomb
  | stars, .span, _, _ => by
    unfold tyNameDirectAux tyNameToksAux
    have hbase : LexSeg "amcc_span".toList [.id Parse.kwSpan] sepNonId := lexSeg_kw
    cases stars with
    | zero => simpa using hbase
    | succ k =>
      have hsp : (" " ++ starsStr (k + 1)).toList = ' ' :: (starsStr (k + 1)).toList := by
        have h1 : " ".toList = [' '] := rfl
        rw [String.toList_append, h1]; rfl
      have htail : LexSeg (' ' :: (starsStr (k + 1)).toList) (List.replicate (k + 1) (.p .star)) sepNonId :=
        lexSeg_weaken (lexSeg_append_any lexSeg_sp (lexSeg_starsStr (k + 1))) (fun _ _ => rfl)
      have hcomb := lexSeg_append_cons hbase htail (by decide)
      simpa [String.toList_append, hsp] using hcomb
  | stars, .ptr t, hna, hty => lexSeg_tyNameDirectAux (stars + 1) t hna hty
  | _, .arr _ _, hna, _ => by cases hna

def charsUtf8Size : List Char → Nat
  | [] => 0
  | c :: cs => c.utf8Size + charsUtf8Size cs

theorem charsUtf8Size_append (xs ys : List Char) :
    charsUtf8Size (xs ++ ys) = charsUtf8Size xs + charsUtf8Size ys := by
  induction xs with
  | nil => simp [charsUtf8Size]
  | cons c cs ih => simp [charsUtf8Size, ih, Nat.add_assoc]

theorem utf8ByteSize_eq_charsUtf8Size (s : String) :
    s.utf8ByteSize = charsUtf8Size s.toList := by
  have h : ∀ cs : List Char, (String.ofList cs).utf8ByteSize = charsUtf8Size cs := by
    intro cs; induction cs with
    | nil => rfl
    | cons c cs ih =>
      have heq : String.ofList (c :: cs) = String.singleton c ++ String.ofList cs := by
        apply String.toList_inj.mp; simp
      rw [heq, String.utf8ByteSize_append, String.utf8ByteSize_singleton, ih]; rfl
  simpa using h s.toList

theorem utf8PrevAux_snoc (cs : List Char) (c : Char) (i : String.Pos.Raw) :
    String.Pos.Raw.utf8PrevAux (cs ++ [c]) i ⟨i.byteIdx + charsUtf8Size cs + c.utf8Size⟩ =
      ⟨i.byteIdx + charsUtf8Size cs⟩ := by
  induction cs generalizing i with
  | nil =>
    have hle : (⟨i.byteIdx + c.utf8Size⟩ : String.Pos.Raw) ≤ i + c := by
      show i.byteIdx + c.utf8Size ≤ i.byteIdx + c.utf8Size; omega
    simp [String.Pos.Raw.utf8PrevAux, charsUtf8Size, hle]
  | cons x xs ih =>
    have hlt : ¬((⟨i.byteIdx + charsUtf8Size (x :: xs) + c.utf8Size⟩ : String.Pos.Raw) ≤ i + x) := by
      show ¬(i.byteIdx + (x.utf8Size + charsUtf8Size xs) + c.utf8Size ≤ i.byteIdx + x.utf8Size)
      have := Char.utf8Size_pos c; omega
    simp only [List.cons_append, String.Pos.Raw.utf8PrevAux, hlt, ite_false]
    have heq : (⟨i.byteIdx + charsUtf8Size (x :: xs) + c.utf8Size⟩ : String.Pos.Raw) =
        ⟨(i + x).byteIdx + charsUtf8Size xs + c.utf8Size⟩ := by
      cases i; apply congrArg String.Pos.Raw.mk; show _ = _ + x.utf8Size + _ + _; simp [charsUtf8Size]; omega
    have hrhs : (⟨i.byteIdx + charsUtf8Size (x :: xs)⟩ : String.Pos.Raw) =
        ⟨(i + x).byteIdx + charsUtf8Size xs⟩ := by
      cases i; apply congrArg String.Pos.Raw.mk; show _ = _ + x.utf8Size + _; simp [charsUtf8Size]; omega
    rw [heq, hrhs]
    exact ih (i + x)

theorem utf8GetAux_snoc_append (pre : List Char) (c : Char) (suf : List Char) (i : String.Pos.Raw) :
    String.Pos.Raw.utf8GetAux (pre ++ c :: suf) i ⟨i.byteIdx + charsUtf8Size pre⟩ = c := by
  induction pre generalizing i with
  | nil => simp [String.Pos.Raw.utf8GetAux, charsUtf8Size]
  | cons x xs ih =>
    have hne : i ≠ ⟨i.byteIdx + charsUtf8Size (x :: xs)⟩ := by
      intro h; have h2 := congrArg String.Pos.Raw.byteIdx h
      have := Char.utf8Size_pos x; simp [charsUtf8Size] at h2; omega
    simp only [List.cons_append, String.Pos.Raw.utf8GetAux, hne, ite_false]
    have heq : (⟨i.byteIdx + charsUtf8Size (x :: xs)⟩ : String.Pos.Raw) =
        ⟨(i + x).byteIdx + charsUtf8Size xs⟩ := by
      cases i; apply congrArg String.Pos.Raw.mk; show _ = _ + x.utf8Size + _; simp [charsUtf8Size]; omega
    rw [heq]; exact ih (i + x)

theorem utf8PrevAux_append (cs ds : List Char) (i : String.Pos.Raw) (p : String.Pos.Raw)
    (hp : p.byteIdx ≤ i.byteIdx + charsUtf8Size cs) (hcs : cs ≠ []) :
    String.Pos.Raw.utf8PrevAux (cs ++ ds) i p = String.Pos.Raw.utf8PrevAux cs i p := by
  induction cs generalizing i with
  | nil => exact absurd rfl hcs
  | cons x xs ih =>
    simp only [List.cons_append, String.Pos.Raw.utf8PrevAux]
    by_cases hle : p ≤ i + x
    · simp [hle]
    · simp only [hle, ite_false]
      have hxs : xs ≠ [] := by
        intro h; subst h; apply hle; show p.byteIdx ≤ i.byteIdx + x.utf8Size
        simpa [charsUtf8Size] using hp
      exact ih (i + x) (by
        show p.byteIdx ≤ i.byteIdx + x.utf8Size + charsUtf8Size xs
        simp only [charsUtf8Size] at hp; omega) hxs

theorem extract_go2_prefix (cs ds : List Char) (i : String.Pos.Raw) :
    String.Pos.Raw.extract.go₂ (cs ++ ds) i ⟨i.byteIdx + charsUtf8Size cs⟩ = cs := by
  induction cs generalizing i with
  | nil =>
    cases ds with
    | nil => rfl
    | cons d ds => simp [String.Pos.Raw.extract.go₂, charsUtf8Size]
  | cons x xs ih =>
    have hne : i ≠ ⟨i.byteIdx + charsUtf8Size (x :: xs)⟩ := by
      intro h; have h2 := congrArg String.Pos.Raw.byteIdx h
      have := Char.utf8Size_pos x; simp [charsUtf8Size] at h2; omega
    simp only [List.cons_append, String.Pos.Raw.extract.go₂, hne, ite_false]
    have heq : (⟨i.byteIdx + charsUtf8Size (x :: xs)⟩ : String.Pos.Raw) =
        ⟨(i + x).byteIdx + charsUtf8Size xs⟩ := by
      cases i; apply congrArg String.Pos.Raw.mk; show _ = _ + x.utf8Size + _; simp [charsUtf8Size]; omega
    rw [heq, ih (i + x)]

theorem trimRight_of_last_not_ws {s : String} {pre : List Char} {c : Char}
    (hs : s.toList = pre ++ [c]) (hnc : c.isWhitespace = false) :
    s.trimRight = s := by
  have hsz : s.utf8ByteSize = charsUtf8Size pre + c.utf8Size := by
    rw [utf8ByteSize_eq_charsUtf8Size, hs, charsUtf8Size_append]; simp [charsUtf8Size]
  have hpos : ({} : String.Pos.Raw) < s.rawEndPos := by
    show 0 < s.utf8ByteSize; rw [hsz]; have := Char.utf8Size_pos c; omega
  have hprev : String.Pos.Raw.prev s s.rawEndPos = ⟨charsUtf8Size pre⟩ := by
    unfold String.Pos.Raw.prev String.rawEndPos; dsimp only
    rw [hs, hsz]; simpa using utf8PrevAux_snoc pre c 0
  have hget : String.Pos.Raw.get s ⟨charsUtf8Size pre⟩ = c := by
    unfold String.Pos.Raw.get; rw [hs]; simpa using utf8GetAux_snoc_append pre c [] 0
  unfold String.trimRight Substring.Raw.trimRight Substring.Raw.dropRightWhile Substring.Raw.toString
  dsimp only [String.toRawSubstring]
  rw [Substring.Raw.takeRightWhileAux.eq_def]
  simp only [hpos, dite_true, hprev, hget, hnc, Bool.not_false, ite_true]
  unfold String.Pos.Raw.extract
  have hnge : ¬(s.rawEndPos.byteIdx ≤ ({} : String.Pos.Raw).byteIdx) := by
    show ¬(s.utf8ByteSize ≤ 0); rw [hsz]; have := Char.utf8Size_pos c; omega
  simp only [ge_iff_le, hnge, ite_false]
  cases hl : s.toList with
  | nil => rw [hs] at hl; simp at hl
  | cons x xs =>
    have hgo : String.Pos.Raw.extract.go₁ (x :: xs) 0 {} s.rawEndPos = x :: xs := by
      have h0 : (0 : String.Pos.Raw) = {} := rfl
      simp only [String.Pos.Raw.extract.go₁, h0, ite_true]
      have hlen : s.rawEndPos = ⟨({} : String.Pos.Raw).byteIdx + charsUtf8Size (x :: xs)⟩ := by
        show (⟨s.utf8ByteSize⟩ : String.Pos.Raw) = ⟨0 + charsUtf8Size (x :: xs)⟩
        rw [utf8ByteSize_eq_charsUtf8Size, hl]; simp
      rw [hlen]; simpa using extract_go2_prefix (x :: xs) [] {}
    rw [hgo, ← hl, String.ofList_toList]

theorem trimRight_append_space {s : String} {pre : List Char} {c : Char}
    (hs : s.toList = pre ++ [c]) (hnc : c.isWhitespace = false) :
    (s ++ " ").trimRight = s := by
  have hszS : s.utf8ByteSize = charsUtf8Size pre + c.utf8Size := by
    rw [utf8ByteSize_eq_charsUtf8Size, hs, charsUtf8Size_append]; simp [charsUtf8Size]
  have hsz : (s ++ " ").utf8ByteSize = s.utf8ByteSize + (' ').utf8Size := by
    rw [String.utf8ByteSize_append]; rfl
  have hlist : (s ++ " ").toList = s.toList ++ [' '] := by
    rw [String.toList_append]; rfl
  have hpos1 : ({} : String.Pos.Raw) < (s ++ " ").rawEndPos := by
    show 0 < (s ++ " ").utf8ByteSize; rw [hsz]; have := Char.utf8Size_pos ' '; omega
  have hprev1 : String.Pos.Raw.prev (s ++ " ") (s ++ " ").rawEndPos = s.rawEndPos := by
    unfold String.Pos.Raw.prev String.rawEndPos; dsimp only
    rw [hlist, hsz, utf8ByteSize_eq_charsUtf8Size]; simpa using utf8PrevAux_snoc s.toList ' ' 0
  have hget1 : String.Pos.Raw.get (s ++ " ") s.rawEndPos = ' ' := by
    unfold String.Pos.Raw.get String.rawEndPos
    rw [hlist, utf8ByteSize_eq_charsUtf8Size]; simpa using utf8GetAux_snoc_append s.toList ' ' [] 0
  have hpos2 : ({} : String.Pos.Raw) < s.rawEndPos := by
    show 0 < s.utf8ByteSize; rw [hszS]; have := Char.utf8Size_pos c; omega
  have hprev2 : String.Pos.Raw.prev (s ++ " ") s.rawEndPos = ⟨charsUtf8Size pre⟩ := by
    unfold String.Pos.Raw.prev String.rawEndPos; dsimp only
    rw [hlist, utf8PrevAux_append s.toList [' '] 0 ⟨s.utf8ByteSize⟩
        (by rw [utf8ByteSize_eq_charsUtf8Size]; simp) (by rw [hs]; simp)]
    rw [hs, hszS]; simpa using utf8PrevAux_snoc pre c 0
  have hget2 : String.Pos.Raw.get (s ++ " ") ⟨charsUtf8Size pre⟩ = c := by
    unfold String.Pos.Raw.get
    have hlist2 : (s ++ " ").toList = pre ++ c :: [' '] := by rw [hlist, hs, List.append_assoc]; rfl
    rw [hlist2]; simpa using utf8GetAux_snoc_append pre c [' '] 0
  unfold String.trimRight Substring.Raw.trimRight Substring.Raw.dropRightWhile Substring.Raw.toString
  dsimp only [String.toRawSubstring]
  rw [Substring.Raw.takeRightWhileAux.eq_def]
  simp only [hpos1, dite_true, hprev1, hget1, show (' ').isWhitespace = true by decide,
             Bool.not_true, Bool.false_eq_true, ite_false]
  rw [Substring.Raw.takeRightWhileAux.eq_def]
  simp only [hpos2, dite_true, hprev2, hget2, hnc, Bool.not_false, ite_true]
  unfold String.Pos.Raw.extract
  have hnge : ¬(s.rawEndPos.byteIdx ≤ ({} : String.Pos.Raw).byteIdx) := by
    show ¬(s.utf8ByteSize ≤ 0); rw [hszS]; have := Char.utf8Size_pos c; omega
  simp only [ge_iff_le, hnge, ite_false, hlist]
  cases hl : s.toList with
  | nil => rw [hs] at hl; simp at hl
  | cons x xs =>
    have hgo : String.Pos.Raw.extract.go₁ ((x :: xs) ++ [' ']) 0 {} s.rawEndPos = x :: xs := by
      have h0 : (0 : String.Pos.Raw) = {} := rfl
      simp only [List.cons_append, String.Pos.Raw.extract.go₁, h0, ite_true]
      have hlen : s.rawEndPos = ⟨({} : String.Pos.Raw).byteIdx + charsUtf8Size (x :: xs)⟩ := by
        show (⟨s.utf8ByteSize⟩ : String.Pos.Raw) = ⟨0 + charsUtf8Size (x :: xs)⟩
        rw [utf8ByteSize_eq_charsUtf8Size, hl]; simp
      rw [hlen]; simpa [List.cons_append] using extract_go2_prefix (x :: xs) [' '] {}
    rw [hgo, ← hl, String.ofList_toList]

theorem starsStr_toList : ∀ n, (starsStr n).toList = List.replicate n '*'
  | 0 => rfl
  | n + 1 => by
    simp only [starsStr, String.toList_append, starsStr_toList n, List.replicate_succ]
    rfl

theorem isIdStart_not_ws {c : Char} (h : Parse.isIdStart c = true) : c.isWhitespace = false := by
  have h' : (c.isAlpha || c == '_') = true := h
  simp only [Bool.or_eq_true, beq_iff_eq] at h'
  rcases h' with ha | rfl
  · cases hw : c.isWhitespace with
    | false => rfl
    | true =>
      unfold Char.isWhitespace at hw
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hw
      rcases hw with ((rfl | rfl) | rfl) | rfl <;> simp at ha
  · rfl

theorem isIdChar_not_ws {c : Char} (h : Parse.isIdChar c = true) : c.isWhitespace = false := by
  have h' : (c.isAlphanum || c == '_') = true := h
  simp only [Bool.or_eq_true, beq_iff_eq] at h'
  rcases h' with ha | rfl
  · cases hw : c.isWhitespace with
    | false => rfl
    | true =>
      unfold Char.isWhitespace at hw
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hw
      rcases hw with ((rfl | rfl) | rfl) | rfl <;> simp at ha
  · rfl

theorem list_snoc_of_ne_nil {α : Type} : ∀ (xs : List α), xs ≠ [] → ∃ pre a, xs = pre ++ [a]
  | [], h => absurd rfl h
  | [a], _ => ⟨[], a, rfl⟩
  | a :: b :: rest, _ => by
    obtain ⟨pre, x, hx⟩ := list_snoc_of_ne_nil (b :: rest) (List.cons_ne_nil _ _)
    exact ⟨a :: pre, x, by rw [List.cons_append, ← hx]⟩

theorem identOk_last_not_ws {s : Ident} (h : identOk s = true) :
    ∃ pre c, s.toList = pre ++ [c] ∧ c.isWhitespace = false := by
  unfold identOk at h
  cases hl : s.toList with
  | nil => rw [hl] at h; cases h
  | cons c0 cs =>
    rw [hl] at h; simp only [Bool.and_eq_true] at h
    have h1 := h.1.1; have h2 := h.1.2
    cases cs with
    | nil => exact ⟨[], c0, rfl, isIdStart_not_ws h1⟩
    | cons c1 cs' =>
      obtain ⟨pre, c, hc⟩ := list_snoc_of_ne_nil (c1 :: cs') (List.cons_ne_nil _ _)
      have hmem : c ∈ c1 :: cs' := by rw [hc]; simp
      have hid := List.all_eq_true.mp h2 c hmem
      exact ⟨c0 :: pre, c, by rw [List.cons_append, ← hc], isIdChar_not_ws hid⟩

theorem declare_starsStr_trimRight : ∀ (stars : Nat) (t : Ty),
    noArrTy t = true → tyIdentsOk t = true →
    (Print.declare t (starsStr stars)).trimRight = tyNameDirectAux stars t
  | 0, .scalar s, _, _ => by
    cases s with
    | u8 =>
      change ("uint8_t" ++ " ").trimRight = "uint8_t"
      exact trimRight_append_space (pre := ['u','i','n','t','8','_']) (c := 't') rfl rfl
    | u32 =>
      change ("uint32_t" ++ " ").trimRight = "uint32_t"
      exact trimRight_append_space (pre := ['u','i','n','t','3','2','_']) (c := 't') rfl rfl
    | u64 =>
      change ("uint64_t" ++ " ").trimRight = "uint64_t"
      exact trimRight_append_space (pre := ['u','i','n','t','6','4','_']) (c := 't') rfl rfl
    | bool =>
      change ("bool" ++ " ").trimRight = "bool"
      exact trimRight_append_space (pre := ['b','o','o']) (c := 'l') rfl rfl
  | 0, .span, _, _ => by
    change ("amcc_span" ++ " ").trimRight = "amcc_span"
    exact trimRight_append_space (pre := ['a','m','c','c','_','s','p','a']) (c := 'n') rfl rfl
  | 0, .strct n, _, hid => by
    obtain ⟨pre, c, hl, hnc⟩ := identOk_last_not_ws hid
    have hdecl : Print.declare (.strct n) (starsStr 0) = ("struct " ++ n) ++ " " := by
      change "struct " ++ n ++ " " ++ "" = ("struct " ++ n) ++ " "
      simp [String.append_assoc]
    rw [hdecl]
    have hsn : ("struct " ++ n).toList = ("struct ".toList ++ pre) ++ [c] := by
      rw [String.toList_append, hl, List.append_assoc]
    simpa [tyNameDirectAux] using trimRight_append_space hsn hnc
  | k + 1, .scalar s, _, _ => by
    have hdecl : Print.declare (.scalar s) (starsStr (k + 1)) = tyNameDirectAux (k + 1) (.scalar s) := by
      change Print.scalarTy s ++ " " ++ starsStr (k + 1) = Print.scalarTy s ++ (" " ++ starsStr (k + 1))
      simp [String.append_assoc]
    rw [hdecl]
    have htl : (tyNameDirectAux (k + 1) (.scalar s)).toList =
        ((Print.scalarTy s ++ " ").toList ++ List.replicate k '*') ++ ['*'] := by
      simp [tyNameDirectAux, String.toList_append, starsStr_toList, List.replicate_succ', List.append_assoc]
    exact trimRight_of_last_not_ws htl rfl
  | k + 1, .span, _, _ => by
    have hdecl : Print.declare .span (starsStr (k + 1)) = tyNameDirectAux (k + 1) .span := by
      change "amcc_span " ++ starsStr (k + 1) = "amcc_span" ++ (" " ++ starsStr (k + 1))
      simp [← String.append_assoc]
    rw [hdecl]
    have htl : (tyNameDirectAux (k + 1) .span).toList =
        (("amcc_span".toList ++ " ".toList) ++ List.replicate k '*') ++ ['*'] := by
      simp [tyNameDirectAux, String.toList_append, starsStr_toList, List.replicate_succ', List.append_assoc]
    exact trimRight_of_last_not_ws htl rfl
  | k + 1, .strct n, _, _ => by
    have hdecl : Print.declare (.strct n) (starsStr (k + 1)) = tyNameDirectAux (k + 1) (.strct n) := by
      change "struct " ++ n ++ " " ++ starsStr (k + 1) = "struct " ++ n ++ (" " ++ starsStr (k + 1))
      simp [String.append_assoc]
    rw [hdecl]
    have htl : (tyNameDirectAux (k + 1) (.strct n)).toList =
        (("struct " ++ n ++ " ").toList ++ List.replicate k '*') ++ ['*'] := by
      simp [tyNameDirectAux, String.toList_append, starsStr_toList, List.replicate_succ', List.append_assoc]
    exact trimRight_of_last_not_ws htl rfl
  | stars, .ptr t, hna, hid => by
    cases t with
    | arr _ _ => cases hna
    | scalar s => exact declare_starsStr_trimRight (stars + 1) (.scalar s) hna hid
    | strct n => exact declare_starsStr_trimRight (stars + 1) (.strct n) hna hid
    | ptr u => exact declare_starsStr_trimRight (stars + 1) (.ptr u) hna hid
    | span => exact declare_starsStr_trimRight (stars + 1) .span hna hid
  | _, .arr _ _, hna, _ => by cases hna

theorem tyName_eq_tyNameDirect {t : Ty} (hna : noArrTy t = true) (hid : tyIdentsOk t = true) :
    Print.tyName t = tyNameDirect t :=
  declare_starsStr_trimRight 0 t hna hid

theorem lexSeg_tyName {t : Ty} (ht : tyNameOk t = true) :
    LexSeg (Print.tyName t).toList (tyNameToks t) sepNonId := by
  unfold tyNameOk at ht
  simp only [Bool.and_eq_true] at ht
  rw [tyName_eq_tyNameDirect ht.1 ht.2]
  exact lexSeg_tyNameDirectAux 0 t ht.1 ht.2

/-- Exact token stream for `Print.lval l`. -/
def lvalToks : LVal → List Parse.Tok
  | .var x => [.id x.toList]
  | .glob g => [.id g.toList]
  | .deref p => [.p .lp, .p .star, .id p.toList, .p .rp]
  | .fld (.deref p) f => [.id p.toList, .p .arrow, .id f.toList]
  | .fld l f => lvalToks l ++ [.p .dot, .id f.toList]
  | .idx l i => lvalToks l ++ [.p .ls, indexTok i, .p .rs]

theorem identOk_head_ok {s : Ident} (h : identOk s = true) :
    ∃ c cs, s.toList = c :: cs ∧ Parse.isIdStart c = true := by
  unfold identOk at h
  cases hlist : s.toList with
  | nil => rw [hlist] at h; cases h
  | cons c cs =>
    rw [hlist] at h
    simp only [Bool.and_eq_true] at h
    exact ⟨c, cs, rfl, h.1.1⟩

theorem lval_head_ok {scope : List Ident} : ∀ {l : LVal},
    lvalPrintableOk scope l = true →
    ∃ c cs, (Print.lval l).toList = c :: cs ∧ (Parse.isIdStart c = true ∨ c = '(')
  | .var x, h => by
    obtain ⟨c, cs, h1, h2⟩ := identOk_head_ok h
    exact ⟨c, cs, h1, Or.inl h2⟩
  | .glob g, h => by
    simp only [lvalPrintableOk, Bool.and_eq_true] at h
    obtain ⟨c, cs, h1, h2⟩ := identOk_head_ok h.1
    exact ⟨c, cs, h1, Or.inl h2⟩
  | .deref p, _ => by
    refine ⟨'(', ('*' :: p.toList) ++ [')'], ?_, Or.inr rfl⟩
    change ("(*" ++ p ++ ")").toList = _
    have h1 : "(*".toList = ['(', '*'] := rfl
    have h2 : ")".toList = [')'] := rfl
    simp [String.toList_append, h1, h2]
  | .fld (.deref p) f, h => by
    simp only [lvalPrintableOk, Bool.and_eq_true] at h
    obtain ⟨c, cs, h1, h2⟩ := identOk_head_ok h.1
    refine ⟨c, cs ++ ("->" ++ f).toList, ?_, Or.inl h2⟩
    change (p ++ "->" ++ f).toList = _
    simp [String.toList_append, h1, List.append_assoc]
  | .fld (.var x) f, h => by
    simp only [lvalPrintableOk, Bool.and_eq_true] at h
    obtain ⟨c, cs, h1, h2⟩ := identOk_head_ok h.1
    refine ⟨c, cs ++ ("." ++ f).toList, ?_, Or.inl h2⟩
    change (x ++ "." ++ f).toList = _
    simp [String.toList_append, h1, List.append_assoc]
  | .fld (.glob g) f, h => by
    simp only [lvalPrintableOk, Bool.and_eq_true] at h
    obtain ⟨c, cs, h1, h2⟩ := identOk_head_ok h.1.1
    refine ⟨c, cs ++ ("." ++ f).toList, ?_, Or.inl h2⟩
    change (g ++ "." ++ f).toList = _
    simp [String.toList_append, h1, List.append_assoc]
  | .fld (.fld l f') f, h => by
    unfold lvalPrintableOk at h; simp only [Bool.and_eq_true] at h
    obtain ⟨c, cs, h1, h2⟩ := lval_head_ok h.1
    refine ⟨c, cs ++ ("." ++ f).toList, ?_, h2⟩
    change (Print.lval (.fld l f') ++ "." ++ f).toList = _
    simp [String.toList_append, h1, List.append_assoc]
  | .fld (.idx l i) f, h => by
    unfold lvalPrintableOk at h; simp only [Bool.and_eq_true] at h
    obtain ⟨c, cs, h1, h2⟩ := lval_head_ok h.1
    refine ⟨c, cs ++ ("." ++ f).toList, ?_, h2⟩
    change (Print.lval (.idx l i) ++ "." ++ f).toList = _
    simp [String.toList_append, h1, List.append_assoc]
  | .idx l i, h => by
    unfold lvalPrintableOk at h; simp only [Bool.and_eq_true] at h
    obtain ⟨c, cs, h1, h2⟩ := lval_head_ok h.1
    refine ⟨c, cs ++ ("[" ++ Print.index i ++ "]").toList, ?_, h2⟩
    change (Print.lval l ++ "[" ++ Print.index i ++ "]").toList = _
    simp [String.toList_append, h1, List.append_assoc]

theorem lexSeg_lval {scope : List Ident} : ∀ {l : LVal},
    lvalPrintableOk scope l = true →
    LexSeg (Print.lval l).toList (lvalToks l) sepNonId
  | .var x, h => lexSeg_identOk h
  | .glob g, h => by
    simp only [lvalPrintableOk, Bool.and_eq_true] at h
    exact lexSeg_identOk h.1
  | .deref p, h => by
    have heq : (Print.lval (.deref p)).toList = (['(', '*'] ++ p.toList) ++ [')'] := by
      change ("(*" ++ p ++ ")").toList = _
      have h1 : "(*".toList = ['(', '*'] := rfl
      have h2 : ")".toList = [')'] := rfl
      simp [String.toList_append, h1, h2]
    rw [heq]; unfold lvalToks
    have h1 := lexSeg_append_any (lexSeg_append_any lexSeg_lp lexSeg_star) (lexSeg_identOk h)
    exact lexSeg_append_cons h1 (lexSeg_weaken lexSeg_rp fun _ _ => rfl) (by decide)
  | .fld (.deref p) f, h => by
    simp only [lvalPrintableOk, Bool.and_eq_true] at h
    have heq : (Print.lval (.fld (.deref p) f)).toList = p.toList ++ ('-' :: '>' :: f.toList) := by
      change (p ++ "->" ++ f).toList = _
      have h1 : "->".toList = ['-', '>'] := rfl
      simp [String.toList_append, h1]
    rw [heq]; unfold lvalToks
    have h2 : LexSeg ('-' :: '>' :: f.toList) [.p .arrow, .id f.toList] sepNonId :=
      lexSeg_append_any lexSeg_arrow (lexSeg_identOk h.2)
    exact lexSeg_append_cons (lexSeg_identOk h.1) h2 (by decide)
  | .fld (.var x) f, h => by
    simp only [lvalPrintableOk, Bool.and_eq_true] at h
    have heq : (Print.lval (.fld (.var x) f)).toList = x.toList ++ ('.' :: f.toList) := by
      change (x ++ "." ++ f).toList = _
      have h1 : ".".toList = ['.'] := rfl
      simp [String.toList_append, h1]
    rw [heq]; unfold lvalToks
    have h2 : LexSeg ('.' :: f.toList) [.p .dot, .id f.toList] sepNonId :=
      lexSeg_append_any lexSeg_dot (lexSeg_identOk h.2)
    exact lexSeg_append_cons (lexSeg_identOk h.1) h2 (by decide)
  | .fld (.glob g) f, h => by
    simp only [lvalPrintableOk, Bool.and_eq_true] at h
    have heq : (Print.lval (.fld (.glob g) f)).toList = g.toList ++ ('.' :: f.toList) := by
      change (g ++ "." ++ f).toList = _
      have h1 : ".".toList = ['.'] := rfl
      simp [String.toList_append, h1]
    rw [heq]; unfold lvalToks
    have h2 : LexSeg ('.' :: f.toList) [.p .dot, .id f.toList] sepNonId :=
      lexSeg_append_any lexSeg_dot (lexSeg_identOk h.2)
    exact lexSeg_append_cons (lexSeg_identOk h.1.1) h2 (by decide)
  | .fld (.fld l f') f, h => by
    unfold lvalPrintableOk at h; simp only [Bool.and_eq_true] at h
    have heq : (Print.lval (.fld (.fld l f') f)).toList = (Print.lval (.fld l f')).toList ++ ('.' :: f.toList) := by
      change (Print.lval (.fld l f') ++ "." ++ f).toList = _
      have h1 : ".".toList = ['.'] := rfl
      simp [String.toList_append, h1]
    rw [heq]; unfold lvalToks
    have h2 : LexSeg ('.' :: f.toList) [.p .dot, .id f.toList] sepNonId :=
      lexSeg_append_any lexSeg_dot (lexSeg_identOk h.2)
    exact lexSeg_append_cons (lexSeg_lval h.1) h2 (by decide)
  | .fld (.idx l i) f, h => by
    unfold lvalPrintableOk at h; simp only [Bool.and_eq_true] at h
    have heq : (Print.lval (.fld (.idx l i) f)).toList = (Print.lval (.idx l i)).toList ++ ('.' :: f.toList) := by
      change (Print.lval (.idx l i) ++ "." ++ f).toList = _
      have h1 : ".".toList = ['.'] := rfl
      simp [String.toList_append, h1]
    rw [heq]; unfold lvalToks
    have h2 : LexSeg ('.' :: f.toList) [.p .dot, .id f.toList] sepNonId :=
      lexSeg_append_any lexSeg_dot (lexSeg_identOk h.2)
    exact lexSeg_append_cons (lexSeg_lval h.1) h2 (by decide)
  | .idx l i, h => by
    unfold lvalPrintableOk at h; simp only [Bool.and_eq_true] at h
    have heq : (Print.lval (.idx l i)).toList = (Print.lval l).toList ++ ('[' :: ((Print.index i).toList ++ [']'])) := by
      change (Print.lval l ++ "[" ++ Print.index i ++ "]").toList = _
      have h1 : "[".toList = ['['] := rfl
      have h2 : "]".toList = [']'] := rfl
      simp [String.toList_append, h1, h2, List.append_assoc]
    rw [heq]; unfold lvalToks
    have hidx : LexSeg ('[' :: ((Print.index i).toList ++ [']'])) [.p .ls, indexTok i, .p .rs] sepNonId := by
      have h1 : LexSeg ('[' :: (Print.index i).toList) [.p .ls, indexTok i] sepNonId :=
        lexSeg_append_any lexSeg_ls (lexSeg_index h.2)
      simpa [List.cons_append] using lexSeg_append_cons h1 (lexSeg_weaken lexSeg_rs fun _ _ => rfl) (by decide)
    exact lexSeg_append_cons (lexSeg_lval h.1) hidx (by decide)

def binOpPunct : BinOp → Parse.Punct
  | .add => .plus | .sub => .minus | .mul => .star | .band => .amp | .bor => .bar
  | .bxor => .caret | .eq => .eq | .ne => .ne | .lt => .lt | .le => .le
  | .land => .land | .lor => .lor | .div => .slash | .mod => .pct | .shr => .shr | .shl => .shl
  | _ => .plus

theorem lexSeg_binOp_sp {o : BinOp} (ho : Print.isParenBin o = true) :
    LexSeg (" " ++ Print.binOp o ++ " ").toList [.p (binOpPunct o)] sepAny := by
  cases o <;> try cases ho
  all_goals
    unfold Print.binOp binOpPunct
    first
    | exact lexSeg_append_any lexSeg_sp (lexSeg_p1_sp rfl)
    | exact lexSeg_append_any lexSeg_sp (lexSeg_append_any lexSeg_eq lexSeg_sp)
    | exact lexSeg_append_any lexSeg_sp (lexSeg_append_any lexSeg_ne lexSeg_sp)
    | exact lexSeg_append_any lexSeg_sp (lexSeg_append_any lexSeg_le lexSeg_sp)
    | exact lexSeg_append_any lexSeg_sp (lexSeg_append_any lexSeg_land lexSeg_sp)
    | exact lexSeg_append_any lexSeg_sp (lexSeg_append_any lexSeg_lor lexSeg_sp)
    | exact lexSeg_append_any lexSeg_sp (lexSeg_append_any lexSeg_shr lexSeg_sp)
    | exact lexSeg_append_any lexSeg_sp (lexSeg_append_any lexSeg_shl lexSeg_sp)

def u8CastToks (ts : List Parse.Tok) : List Parse.Tok :=
  [.p .lp, .p .lp, .id "uint8_t".toList, .p .rp] ++ ts ++ [.p .rp]

theorem lexSeg_u8Cast {s : String} {ts : List Parse.Tok}
    (hs : LexSeg s.toList ts sepNonId) :
    LexSeg (Print.u8Cast s).toList (u8CastToks ts) sepNonId := by
  have heq : (Print.u8Cast s).toList = ("((uint8_t)".toList ++ s.toList) ++ [')'] := by
    change ("((uint8_t)" ++ s ++ ")").toList = _
    have h1 : ")".toList = [')'] := rfl
    simp [String.toList_append, h1]
  rw [heq]; unfold u8CastToks
  have hpre : LexSeg "((uint8_t)".toList [.p .lp, .p .lp, .id "uint8_t".toList, .p .rp] sepAny := by
    have h1 : "((uint8_t)".toList = ['(', '('] ++ ("uint8_t".toList ++ [')']) := rfl
    rw [h1]
    have hu : LexSeg ("uint8_t".toList ++ [')']) [.id "uint8_t".toList, .p .rp] sepAny :=
      lexSeg_append_cons (lexSeg_kw (s := "uint8_t")) lexSeg_rp (by decide)
    exact lexSeg_append_any (lexSeg_append_any lexSeg_lp lexSeg_lp) hu
  have h1 := lexSeg_append_any hpre hs
  exact lexSeg_append_cons h1 (lexSeg_weaken lexSeg_rp fun _ _ => rfl) (by decide)

def exprToks (env : Print.Env) : Expr → List Parse.Tok
  | .lit l => [litTok l]
  | .rd l => lvalToks l
  | .un .isNeg e => [.id Parse.kwCsIsNeg, .p .lp] ++ exprToks env e ++ [.p .rp]
  | .un .lnot e =>
    let s := [.p .lp, .p .bang] ++ exprToks env e ++ [.p .rp]
    if Print.wrapU8 env (.un .lnot e) then u8CastToks s else s
  | .un .bnot e =>
    let s := [.p .lp, .p .tilde] ++ exprToks env e ++ [.p .rp]
    if Print.wrapU8 env (.un .bnot e) then u8CastToks s else s
  | .bin .slt a b => [.id Parse.kwCsSlt, .p .lp] ++ exprToks env a ++ [.p .comma] ++ exprToks env b ++ [.p .rp]
  | .bin .sle a b => [.id Parse.kwCsSle, .p .lp] ++ exprToks env a ++ [.p .comma] ++ exprToks env b ++ [.p .rp]
  | .bin .addOvf a b => [.id Parse.kwCsAddOvf, .p .lp] ++ exprToks env a ++ [.p .comma] ++ exprToks env b ++ [.p .rp]
  | .bin .subOvf a b => [.id Parse.kwCsSubOvf, .p .lp] ++ exprToks env a ++ [.p .comma] ++ exprToks env b ++ [.p .rp]
  | .bin .mulOvf a b => [.id Parse.kwCsMulOvf, .p .lp] ++ exprToks env a ++ [.p .comma] ++ exprToks env b ++ [.p .rp]
  | .bin o a b =>
    let s := [.p .lp] ++ exprToks env a ++ [.p (binOpPunct o)] ++ exprToks env b ++ [.p .rp]
    if Print.wrapU8 env (.bin o a b) then u8CastToks s else s
  | .cast t e => [.p .lp, .p .lp, scalarTyTok t, .p .rp] ++ exprToks env e ++ [.p .rp]
  | .addr l => [.p .lp, .p .amp] ++ lvalToks l ++ [.p .rp]
  | .cond c a b => [.p .lp] ++ exprToks env c ++ [.p .qmark] ++ exprToks env a ++ [.p .colon] ++ exprToks env b ++ [.p .rp]
  | .null _ => [.id Parse.kwNull]
  | .spanOf l o n => [.id Parse.kwSpanOf, .p .lp] ++ lvalToks l ++ [.p .comma] ++ exprToks env o ++ [.p .comma] ++ exprToks env n ++ [.p .rp]
  | .spanLen e => [.p .lp] ++ exprToks env e ++ [.p .rp, .p .dot, .id ['n']]
  | .spanAt e i => [.p .lp] ++ exprToks env e ++ [.p .rp, .p .dot, .id ['p'], .p .ls] ++ exprToks env i ++ [.p .rs]
  | .spanSub e o n => [.id Parse.kwSpanSub, .p .lp] ++ exprToks env e ++ [.p .comma] ++ exprToks env o ++ [.p .comma] ++ exprToks env n ++ [.p .rp]

theorem lit_head_ne_eq (l : Lit) :
    ∃ c cs, (Print.lit l).toList = c :: cs ∧ c ≠ '=' := by
  cases l with
  | u8 v =>
    obtain ⟨c, cs, hdig, hall, _, _⟩ := nat_toDigits_props v.toNat
    have hc : c.isDigit = true := by simp only [List.all_cons, Bool.and_eq_true] at hall; exact hall.1
    refine ⟨c, cs ++ ['u'], ?_, fun heq => by subst heq; simp at hc⟩
    change (Nat.repr v.toNat ++ "u").toList = _
    have hrepr : (Nat.repr v.toNat).toList = c :: cs := by simp [Nat.repr, String.toList_ofList, hdig]
    have hu : "u".toList = ['u'] := rfl
    simp [String.toList_append, hrepr, hu]
  | u32 v =>
    obtain ⟨c, cs, hdig, hall, _, _⟩ := nat_toDigits_props v.toNat
    have hc : c.isDigit = true := by simp only [List.all_cons, Bool.and_eq_true] at hall; exact hall.1
    refine ⟨c, cs ++ ['u'], ?_, fun heq => by subst heq; simp at hc⟩
    change (Nat.repr v.toNat ++ "u").toList = _
    have hrepr : (Nat.repr v.toNat).toList = c :: cs := by simp [Nat.repr, String.toList_ofList, hdig]
    have hu : "u".toList = ['u'] := rfl
    simp [String.toList_append, hrepr, hu]
  | u64 v =>
    dsimp only [Print.lit]
    by_cases h1 : (v == 0x8000000000000000) = true
    · rw [if_pos h1]; exact ⟨'0', "x8000000000000000ull".toList, rfl, by decide⟩
    · rw [if_neg h1]
      by_cases h2 : (v == 0x7FFFFFFFFFFFFFFF) = true
      · rw [if_pos h2]; exact ⟨'0', "x7fffffffffffffffull".toList, rfl, by decide⟩
      · rw [if_neg h2]
        obtain ⟨c, cs, hdig, hall, _, _⟩ := nat_toDigits_props v.toNat
        have hc : c.isDigit = true := by simp only [List.all_cons, Bool.and_eq_true] at hall; exact hall.1
        refine ⟨c, cs ++ ['u', 'l', 'l'], ?_, fun heq => by subst heq; simp at hc⟩
        change (Nat.repr v.toNat ++ "ull").toList = _
        have hrepr : (Nat.repr v.toNat).toList = c :: cs := by simp [Nat.repr, String.toList_ofList, hdig]
        have hu : "ull".toList = ['u', 'l', 'l'] := rfl
        simp [String.toList_append, hrepr, hu]
  | bool b =>
    cases b with
    | false => exact ⟨'f', ['a','l','s','e'], rfl, by decide⟩
    | true => exact ⟨'t', ['r','u','e'], rfl, by decide⟩

theorem toList_append_head_ne {a b : String} {c : Char} {cs : List Char}
    (ha : a.toList = c :: cs) (hne : c ≠ '=') :
    ∃ c' cs', (a ++ b).toList = c' :: cs' ∧ c' ≠ '=' :=
  ⟨c, cs ++ b.toList, by rw [String.toList_append, ha]; rfl, hne⟩

theorem toList_append3_head_ne {a b d : String} {c : Char} {cs : List Char}
    (ha : a.toList = c :: cs) (hne : c ≠ '=') :
    ∃ c' cs', (a ++ b ++ d).toList = c' :: cs' ∧ c' ≠ '=' := by
  rw [String.append_assoc]; exact toList_append_head_ne ha hne

theorem toList_u8Cast_head_ne (s : String) :
    ∃ c cs, (Print.u8Cast s).toList = c :: cs ∧ c ≠ '=' :=
  toList_append3_head_ne (a := "((uint8_t)") (c := '(') (cs := "(uint8_t)".toList) rfl (by decide)

theorem expr_head_ne_eq {scope : List Ident} {env : Print.Env} {k : Bool} : ∀ {e : Expr},
    exprPrintableOk scope k e = true →
    ∃ c cs, (Print.expr env e).toList = c :: cs ∧ c ≠ '='
  | .lit l, _ => lit_head_ne_eq l
  | .rd l, h => by
    obtain ⟨c, cs, h1, h2⟩ := lval_head_ok h
    refine ⟨c, cs, h1, fun heq => by subst heq; rcases h2 with h2 | h2 <;> simp [Parse.isIdStart, Char.isAlpha, Char.isUpper, Char.isLower] at h2⟩
  | .un .isNeg e, _ =>
    toList_append3_head_ne (a := "cs_is_neg(") (c := 'c') (cs := "s_is_neg(".toList) rfl (by decide)
  | .un .lnot e, _ => by
    dsimp only [Print.expr]; split
    · exact toList_u8Cast_head_ne _
    · exact toList_append3_head_ne (a := "(") (b := Print.unOp .lnot ++ Print.expr env e) (d := ")") (c := '(') (cs := []) rfl (by decide)
  | .un .bnot e, _ => by
    dsimp only [Print.expr]; split
    · exact toList_u8Cast_head_ne _
    · exact toList_append3_head_ne (a := "(") (b := Print.unOp .bnot ++ Print.expr env e) (d := ")") (c := '(') (cs := []) rfl (by decide)
  | .bin o a b, _ => by
    cases o with
    | slt => exact toList_append_head_ne (a := "cs_slt(") (b := Print.expr env a ++ ", " ++ Print.expr env b ++ ")") (c := 'c') (cs := "s_slt(".toList) rfl (by decide)
    | sle => exact toList_append_head_ne (a := "cs_sle(") (b := Print.expr env a ++ ", " ++ Print.expr env b ++ ")") (c := 'c') (cs := "s_sle(".toList) rfl (by decide)
    | addOvf => exact toList_append_head_ne (a := "cs_add_ovf(") (b := Print.expr env a ++ ", " ++ Print.expr env b ++ ")") (c := 'c') (cs := "s_add_ovf(".toList) rfl (by decide)
    | subOvf => exact toList_append_head_ne (a := "cs_sub_ovf(") (b := Print.expr env a ++ ", " ++ Print.expr env b ++ ")") (c := 'c') (cs := "s_sub_ovf(".toList) rfl (by decide)
    | mulOvf => exact toList_append_head_ne (a := "cs_mul_ovf(") (b := Print.expr env a ++ ", " ++ Print.expr env b ++ ")") (c := 'c') (cs := "s_mul_ovf(".toList) rfl (by decide)
    | add | sub | mul | band | bor | bxor | eq | ne | lt | le | land | lor | div | mod | shr | shl =>
      dsimp only [Print.expr]; split
      · exact toList_u8Cast_head_ne _
      · change ∃ c cs, ("(" ++ (Print.expr env a ++ " " ++ Print.binOp _ ++ " " ++ Print.expr env b ++ ")")).toList = c :: cs ∧ c ≠ '='
        exact toList_append_head_ne (a := "(") (c := '(') (cs := []) rfl (by decide)
  | .cast t e, _ =>
    toList_append_head_ne (a := "((") (b := Print.scalarTy t ++ ")" ++ Print.expr env e ++ ")") (c := '(') (cs := ['(']) rfl (by decide)
  | .addr l, _ =>
    toList_append_head_ne (a := "(&") (b := Print.lval l ++ ")") (c := '(') (cs := ['&']) rfl (by decide)
  | .cond c a b, _ =>
    toList_append_head_ne (a := "(") (b := Print.expr env c ++ " ? " ++ Print.expr env a ++ " : " ++ Print.expr env b ++ ")") (c := '(') (cs := []) rfl (by decide)
  | .null _, _ => by unfold Print.expr; exact ⟨'N', ['U', 'L', 'L'], rfl, by decide⟩
  | .spanOf l o n, _ =>
    toList_append_head_ne (a := "amcc_span_of(") (b := Print.lval l ++ ", " ++ Print.expr env o ++ ", " ++ Print.expr env n ++ ")") (c := 'a') (cs := "mcc_span_of(".toList) rfl (by decide)
  | .spanLen e, _ =>
    toList_append_head_ne (a := "(") (b := Print.expr env e ++ ").n") (c := '(') (cs := []) rfl (by decide)
  | .spanAt e i, _ =>
    toList_append_head_ne (a := "(") (b := Print.expr env e ++ ").p[" ++ Print.expr env i ++ "]") (c := '(') (cs := []) rfl (by decide)
  | .spanSub e o n, _ =>
    toList_append_head_ne (a := "amcc_span_sub(") (b := Print.expr env e ++ ", " ++ Print.expr env o ++ ", " ++ Print.expr env n ++ ")") (c := 'a') (cs := "mcc_span_sub(".toList) rfl (by decide)

theorem lexSeg_call2 {kw : String} {a b : String} {ta tb : List Parse.Tok}
    (hkw : LexSeg kw.toList [.id kw.toList] sepNonId)
    (ha : LexSeg a.toList ta sepNonId)
    (hb : LexSeg b.toList tb sepNonId) :
    LexSeg (kw ++ "(" ++ a ++ ", " ++ b ++ ")").toList
      ([.id kw.toList, .p .lp] ++ ta ++ [.p .comma] ++ tb ++ [.p .rp]) sepNonId := by
  have h1 : LexSeg (kw ++ "(").toList [.id kw.toList, .p .lp] sepAny := by
    have hlp : "(".toList = ['('] := rfl
    rw [String.toList_append, hlp]
    exact lexSeg_append_cons hkw lexSeg_lp (by decide)
  have hcm : LexSeg ", ".toList [.p .comma] sepAny := by
    have hc : ", ".toList = [','] ++ [' '] := rfl
    rw [hc]; exact lexSeg_append_any lexSeg_comma lexSeg_sp
  have ha2 : LexSeg (a ++ ", ").toList (ta ++ [.p .comma]) sepAny := by
    have hc : ", ".toList = ',' :: [' '] := rfl
    rw [String.toList_append, hc]
    exact lexSeg_append_cons ha (by simpa [hc] using hcm) (by decide)
  have hb2 : LexSeg (b ++ ")").toList (tb ++ [.p .rp]) sepNonId := by
    have hrp : ")".toList = [')'] := rfl
    rw [String.toList_append, hrp]
    exact lexSeg_append_cons hb (lexSeg_weaken lexSeg_rp fun _ _ => rfl) (by decide)
  have hall := lexSeg_str_append_any h1 (lexSeg_str_append_any ha2 hb2)
  simpa [String.append_assoc, List.append_assoc] using hall

theorem lexSeg_call3 {kw : String} {a b c : String} {ta tb tc : List Parse.Tok}
    (hkw : LexSeg kw.toList [.id kw.toList] sepNonId)
    (ha : LexSeg a.toList ta sepNonId)
    (hb : LexSeg b.toList tb sepNonId)
    (hc : LexSeg c.toList tc sepNonId) :
    LexSeg (kw ++ "(" ++ a ++ ", " ++ b ++ ", " ++ c ++ ")").toList
      ([.id kw.toList, .p .lp] ++ ta ++ [.p .comma] ++ tb ++ [.p .comma] ++ tc ++ [.p .rp]) sepNonId := by
  have h1 : LexSeg (kw ++ "(").toList [.id kw.toList, .p .lp] sepAny := by
    have hlp : "(".toList = ['('] := rfl
    rw [String.toList_append, hlp]
    exact lexSeg_append_cons hkw lexSeg_lp (by decide)
  have hcm : LexSeg ", ".toList [.p .comma] sepAny := by
    have h1 : ", ".toList = [','] ++ [' '] := rfl
    rw [h1]; exact lexSeg_append_any lexSeg_comma lexSeg_sp
  have ha2 : LexSeg (a ++ ", ").toList (ta ++ [.p .comma]) sepAny := by
    have h1 : ", ".toList = ',' :: [' '] := rfl
    rw [String.toList_append, h1]
    exact lexSeg_append_cons ha (by simpa [h1] using hcm) (by decide)
  have hb2 : LexSeg (b ++ ", ").toList (tb ++ [.p .comma]) sepAny := by
    have h1 : ", ".toList = ',' :: [' '] := rfl
    rw [String.toList_append, h1]
    exact lexSeg_append_cons hb (by simpa [h1] using hcm) (by decide)
  have hc2 : LexSeg (c ++ ")").toList (tc ++ [.p .rp]) sepNonId := by
    have hrp : ")".toList = [')'] := rfl
    rw [String.toList_append, hrp]
    exact lexSeg_append_cons hc (lexSeg_weaken lexSeg_rp fun _ _ => rfl) (by decide)
  have hall := lexSeg_str_append_any h1 (lexSeg_str_append_any ha2 (lexSeg_str_append_any hb2 hc2))
  simpa [String.append_assoc, List.append_assoc] using hall

theorem lexSeg_expr {scope : List Ident} {env : Print.Env} : ∀ {k : Bool} {e : Expr},
    exprPrintableOk scope k e = true →
    LexSeg (Print.expr env e).toList (exprToks env e) sepNonId
  | _, .lit l, _ => lexSeg_lit l
  | _, .rd l, h => lexSeg_lval h
  | _, .un .isNeg e, h => by
    unfold exprPrintableOk at h
    unfold Print.expr exprToks
    have h1 : LexSeg "cs_is_neg(".toList [.id Parse.kwCsIsNeg, .p .lp] sepAny := by
      have hlp : "cs_is_neg(".toList = "cs_is_neg".toList ++ ['('] := rfl
      rw [hlp]; exact lexSeg_append_cons (lexSeg_kw (s := "cs_is_neg")) lexSeg_lp (by decide)
    have he := lexSeg_expr (env := env) h
    have h2 : LexSeg (Print.expr env e ++ ")").toList (exprToks env e ++ [.p .rp]) sepNonId := by
      have hrp : ")".toList = [')'] := rfl
      rw [String.toList_append, hrp]
      exact lexSeg_append_cons he (lexSeg_weaken lexSeg_rp fun _ _ => rfl) (by decide)
    simpa [toString, String.append_assoc, List.append_assoc] using lexSeg_str_append_any h1 h2
  | _, .un .lnot e, h => by
    unfold exprPrintableOk at h
    have hinner : LexSeg s!"(!{Print.expr env e})".toList ([.p .lp, .p .bang] ++ exprToks env e ++ [.p .rp]) sepNonId := by
      obtain ⟨c, cs, hhd, hne⟩ := expr_head_ne_eq (env := env) h
      have he := lexSeg_expr (env := env) h
      have hbe : LexSeg ('!' :: (Print.expr env e).toList) (.p .bang :: exprToks env e) sepNonId := by
        rw [hhd]
        exact lexSeg_append_cons lexSeg_bang (by simpa [hhd] using he) (by simpa using hne)
      have h1 : LexSeg ('(' :: '!' :: (Print.expr env e).toList) ([.p .lp, .p .bang] ++ exprToks env e) sepNonId :=
        lexSeg_append_any lexSeg_lp hbe
      have h2 : LexSeg (('(' :: '!' :: (Print.expr env e).toList) ++ [')'])
          ([.p .lp, .p .bang] ++ exprToks env e ++ [.p .rp]) sepNonId :=
        lexSeg_append_cons h1 (lexSeg_weaken (sep₂ := sepNonId) lexSeg_rp fun _ _ => rfl) (by decide)
      have heq : s!"(!{Print.expr env e})".toList = ('(' :: '!' :: (Print.expr env e).toList) ++ [')'] := by
        change ("(!" ++ Print.expr env e ++ ")").toList = _
        have hlp : "(!".toList = ['(', '!'] := rfl
        have hrp : ")".toList = [')'] := rfl
        simp [String.toList_append, hlp, hrp]
      rw [heq]; exact h2
    dsimp only [Print.expr, exprToks]
    split
    · exact lexSeg_u8Cast hinner
    · exact hinner
  | _, .un .bnot e, h => by
    unfold exprPrintableOk at h
    have hinner : LexSeg s!"(~{Print.expr env e})".toList ([.p .lp, .p .tilde] ++ exprToks env e ++ [.p .rp]) sepNonId := by
      have he := lexSeg_expr (env := env) h
      have h1 := lexSeg_append_any (lexSeg_append_any lexSeg_lp lexSeg_tilde) he
      have h2 : LexSeg ((['(', '~'] ++ (Print.expr env e).toList) ++ [')'])
          ([.p .lp, .p .tilde] ++ exprToks env e ++ [.p .rp]) sepNonId :=
        lexSeg_append_cons h1 (lexSeg_weaken (sep₂ := sepNonId) lexSeg_rp fun _ _ => rfl) (by decide)
      have heq : s!"(~{Print.expr env e})".toList = (['(', '~'] ++ (Print.expr env e).toList) ++ [')'] := by
        change ("(~" ++ Print.expr env e ++ ")").toList = _
        have hlp : "(~".toList = ['(', '~'] := rfl
        have hrp : ")".toList = [')'] := rfl
        simp [String.toList_append, hlp, hrp]
      rw [heq]; exact h2
    dsimp only [Print.expr, exprToks]
    split
    · exact lexSeg_u8Cast hinner
    · exact hinner
  | k, .bin o a b, h => by
    have hab : (∃ ka, exprPrintableOk scope ka a = true) ∧ (∃ kb, exprPrintableOk scope kb b = true) := by
      unfold exprPrintableOk at h
      split at h
      · simp only [Bool.and_eq_true] at h; exact ⟨⟨true, h.1⟩, ⟨true, h.2⟩⟩
      · split at h
        · simp only [Bool.and_eq_true] at h; exact ⟨⟨true, h.2⟩, ⟨_, h.1⟩⟩
        · simp only [Bool.and_eq_true] at h; exact ⟨⟨_, h.1⟩, ⟨true, h.2⟩⟩
    rcases hab with ⟨⟨ka, ha⟩, ⟨kb, hb⟩⟩
    have hla := lexSeg_expr (env := env) ha
    have hlb := lexSeg_expr (env := env) hb
    have hbinParen : ∀ (op : BinOp), Print.isParenBin op = true →
        LexSeg s!"({Print.expr env a} {Print.binOp op} {Print.expr env b})".toList
          ([.p .lp] ++ exprToks env a ++ [.p (binOpPunct op)] ++ exprToks env b ++ [.p .rp]) sepNonId := by
      intro op hopB
      have hop : LexSeg (" " ++ Print.binOp op ++ " ").toList [.p (binOpPunct op)] sepAny :=
        lexSeg_binOp_sp hopB
      have hsp1 : (" " ++ Print.binOp op ++ " ").toList = ' ' :: (Print.binOp op ++ " ").toList := by
        have h1 : " ".toList = [' '] := rfl
        simp [String.toList_append, h1]
      have h1 : LexSeg ("(" ++ Print.expr env a).toList ([.p .lp] ++ exprToks env a) sepNonId := by
        have hlp : "(".toList = ['('] := rfl
        rw [String.toList_append, hlp]; exact lexSeg_append_any lexSeg_lp hla
      have h2 : LexSeg ("(" ++ Print.expr env a ++ (" " ++ Print.binOp op ++ " ")).toList
          ([.p .lp] ++ exprToks env a ++ [.p (binOpPunct op)]) sepAny := by
        rw [String.toList_append, hsp1]
        exact lexSeg_append_cons h1 (by simpa [hsp1] using hop) (by decide)
      have h3 : LexSeg (Print.expr env b ++ ")").toList (exprToks env b ++ [.p .rp]) sepNonId := by
        have hrp : ")".toList = [')'] := rfl
        rw [String.toList_append, hrp]
        exact lexSeg_append_cons hlb (lexSeg_weaken lexSeg_rp fun _ _ => rfl) (by decide)
      simpa [toString, String.append_assoc, List.append_assoc] using lexSeg_str_append_any h2 h3
    cases o with
    | slt => exact lexSeg_call2 (kw := "cs_slt") lexSeg_kw hla hlb
    | sle => exact lexSeg_call2 (kw := "cs_sle") lexSeg_kw hla hlb
    | addOvf => exact lexSeg_call2 (kw := "cs_add_ovf") lexSeg_kw hla hlb
    | subOvf => exact lexSeg_call2 (kw := "cs_sub_ovf") lexSeg_kw hla hlb
    | mulOvf => exact lexSeg_call2 (kw := "cs_mul_ovf") lexSeg_kw hla hlb
    | add | sub | mul | band | bor | bxor | eq | ne | lt | le | land | lor | div | mod | shr | shl =>
      dsimp only [Print.expr, exprToks]
      split
      · exact lexSeg_u8Cast (hbinParen _ rfl)
      · exact hbinParen _ rfl
  | _, .cast t e, h => by
    have he : ∃ ke, exprPrintableOk scope ke e = true := by
      cases t with
      | u8 =>
        cases e with
        | bin o a b =>
          unfold exprPrintableOk at h; simp only [Bool.and_eq_true] at h; exact ⟨false, h.2⟩
        | un o e' =>
          cases o
          · exact ⟨false, h⟩
          · unfold exprPrintableOk at h; simp only [Bool.and_eq_true] at h; exact ⟨false, h.2⟩
          · exact ⟨false, h⟩
        | _ => exact ⟨false, h⟩
      | u32 | u64 | bool => exact ⟨false, h⟩
    rcases he with ⟨ke, he⟩
    have hle := lexSeg_expr (env := env) he
    have hpre : LexSeg ("((" ++ Print.scalarTy t ++ ")").toList [.p .lp, .p .lp, scalarTyTok t, .p .rp] sepAny := by
      have h1 : "((".toList = ['(', '('] := rfl
      have h2 : ")".toList = [')'] := rfl
      rw [String.toList_append, String.toList_append, h1, h2]
      have hst : LexSeg ((Print.scalarTy t).toList ++ [')']) [scalarTyTok t, .p .rp] sepAny :=
        lexSeg_append_cons (lexSeg_scalarTy t) lexSeg_rp (by decide)
      simpa [List.append_assoc] using lexSeg_append_any (lexSeg_append_any lexSeg_lp lexSeg_lp) hst
    have hpost : LexSeg (Print.expr env e ++ ")").toList (exprToks env e ++ [.p .rp]) sepNonId := by
      have hrp : ")".toList = [')'] := rfl
      rw [String.toList_append, hrp]
      exact lexSeg_append_cons hle (lexSeg_weaken lexSeg_rp fun _ _ => rfl) (by decide)
    unfold Print.expr exprToks
    simpa [toString, String.append_assoc, List.append_assoc] using lexSeg_str_append_any hpre hpost
  | _, .addr l, h => by
    unfold exprPrintableOk at h
    obtain ⟨c, cs, hhd, hok⟩ := lval_head_ok h
    have hne : c ≠ '&' := fun heq => by
      subst heq; rcases hok with hok | hok <;> simp [Parse.isIdStart, Char.isAlpha, Char.isUpper, Char.isLower] at hok
    have hll := lexSeg_lval h
    have ham : LexSeg ('&' :: (Print.lval l).toList) (.p .amp :: lvalToks l) sepNonId := by
      rw [hhd]
      exact lexSeg_append_cons lexSeg_amp (by simpa [hhd] using hll) (by simpa using hne)
    have h1 := lexSeg_append_any lexSeg_lp ham
    have h2 : LexSeg (('(' :: '&' :: (Print.lval l).toList) ++ [')'])
        ([.p .lp, .p .amp] ++ lvalToks l ++ [.p .rp]) sepNonId :=
      lexSeg_append_cons h1 (lexSeg_weaken (sep₂ := sepNonId) lexSeg_rp fun _ _ => rfl) (by decide)
    have heq : (Print.expr env (.addr l)).toList = ('(' :: '&' :: (Print.lval l).toList) ++ [')'] := by
      change ("(&" ++ Print.lval l ++ ")").toList = _
      have h1 : "(&".toList = ['(', '&'] := rfl
      have h2 : ")".toList = [')'] := rfl
      simp [String.toList_append, h1, h2]
    unfold exprToks; rw [heq]; exact h2
  | _, .cond c a b, h => by
    unfold exprPrintableOk at h
    simp only [Bool.and_eq_true] at h
    have hlc := lexSeg_expr (env := env) h.1
    have hab : (∃ ka, exprPrintableOk scope ka a = true) ∧ (∃ kb, exprPrintableOk scope kb b = true) := by
      split at h
      · simp only [Bool.and_eq_true] at h; exact ⟨⟨true, h.2.2⟩, ⟨_, h.2.1⟩⟩
      · simp only [Bool.and_eq_true] at h; exact ⟨⟨_, h.2.1⟩, ⟨true, h.2.2⟩⟩
    rcases hab with ⟨⟨ka, ha⟩, ⟨kb, hb⟩⟩
    have hla := lexSeg_expr (env := env) ha
    have hlb := lexSeg_expr (env := env) hb
    have hqm : LexSeg " ? ".toList [.p .qmark] sepAny := by
      have h1 : " ? ".toList = [' '] ++ (['?'] ++ [' ']) := rfl
      rw [h1]; exact lexSeg_append_any lexSeg_sp (lexSeg_append_any lexSeg_qmark lexSeg_sp)
    have hcl : LexSeg " : ".toList [.p .colon] sepAny := by
      have h1 : " : ".toList = [' '] ++ ([':'] ++ [' ']) := rfl
      rw [h1]; exact lexSeg_append_any lexSeg_sp (lexSeg_append_any lexSeg_colon lexSeg_sp)
    have h1 : LexSeg ("(" ++ Print.expr env c).toList ([.p .lp] ++ exprToks env c) sepNonId := by
      have hlp : "(".toList = ['('] := rfl
      rw [String.toList_append, hlp]; exact lexSeg_append_any lexSeg_lp hlc
    have h2 : LexSeg ("(" ++ Print.expr env c ++ " ? ").toList ([.p .lp] ++ exprToks env c ++ [.p .qmark]) sepAny := by
      have hq : " ? ".toList = ' ' :: ['?', ' '] := rfl
      rw [String.toList_append, hq]
      exact lexSeg_append_cons h1 (by simpa [hq] using hqm) (by decide)
    have h3 : LexSeg (Print.expr env a ++ " : ").toList (exprToks env a ++ [.p .colon]) sepAny := by
      have hc : " : ".toList = ' ' :: [':', ' '] := rfl
      rw [String.toList_append, hc]
      exact lexSeg_append_cons hla (by simpa [hc] using hcl) (by decide)
    have h4 : LexSeg (Print.expr env b ++ ")").toList (exprToks env b ++ [.p .rp]) sepNonId := by
      have hrp : ")".toList = [')'] := rfl
      rw [String.toList_append, hrp]
      exact lexSeg_append_cons hlb (lexSeg_weaken lexSeg_rp fun _ _ => rfl) (by decide)
    unfold Print.expr exprToks
    simpa [toString, String.append_assoc, List.append_assoc] using lexSeg_str_append_any h2 (lexSeg_str_append_any h3 h4)
  | _, .null _, _ => lexSeg_kw (s := "NULL")
  | _, .spanOf l o n, h => by
    unfold exprPrintableOk at h; simp only [Bool.and_eq_true] at h
    exact lexSeg_call3 (kw := "amcc_span_of") lexSeg_kw (lexSeg_lval h.1.1) (lexSeg_expr h.1.2) (lexSeg_expr h.2)
  | _, .spanLen e, h => by
    unfold exprPrintableOk at h
    have hle := lexSeg_expr (env := env) h
    have h1 : LexSeg ("(" ++ Print.expr env e).toList ([.p .lp] ++ exprToks env e) sepNonId := by
      have hlp : "(".toList = ['('] := rfl
      rw [String.toList_append, hlp]; exact lexSeg_append_any lexSeg_lp hle
    have htail : LexSeg ").n".toList [.p .rp, .p .dot, .id ['n']] sepNonId := by
      have ht : ").n".toList = [')'] ++ (['.'] ++ "n".toList) := rfl
      rw [ht]; exact lexSeg_append_any lexSeg_rp (lexSeg_append_any lexSeg_dot (lexSeg_kw (s := "n")))
    have htr : ").n".toList = ')' :: ['.', 'n'] := rfl
    unfold Print.expr exprToks
    change LexSeg (("(" ++ Print.expr env e) ++ ").n").toList _ _
    rw [String.toList_append, htr]
    exact lexSeg_append_cons h1 (by simpa [htr] using htail) (by decide)
  | _, .spanAt e i, h => by
    unfold exprPrintableOk at h; simp only [Bool.and_eq_true] at h
    have hle := lexSeg_expr (env := env) h.1
    have hli := lexSeg_expr (env := env) h.2
    have h1 : LexSeg ("(" ++ Print.expr env e).toList ([.p .lp] ++ exprToks env e) sepNonId := by
      have hlp : "(".toList = ['('] := rfl
      rw [String.toList_append, hlp]; exact lexSeg_append_any lexSeg_lp hle
    have hmid : LexSeg ").p[".toList [.p .rp, .p .dot, .id ['p'], .p .ls] sepAny := by
      have hm : ").p[".toList = [')'] ++ (['.'] ++ ("p".toList ++ ['['])) := rfl
      rw [hm]
      have hp : LexSeg ("p".toList ++ ['[']) [.id ['p'], .p .ls] sepAny :=
        lexSeg_append_cons (lexSeg_kw (s := "p")) lexSeg_ls (by decide)
      exact lexSeg_append_any lexSeg_rp (lexSeg_append_any lexSeg_dot hp)
    have h12 : LexSeg ("(" ++ Print.expr env e ++ ").p[").toList
        ([.p .lp] ++ exprToks env e ++ [.p .rp, .p .dot, .id ['p'], .p .ls]) sepAny := by
      have hm : ").p[".toList = ')' :: ['.', 'p', '['] := rfl
      rw [String.toList_append, hm]
      exact lexSeg_append_cons h1 (by simpa [hm] using hmid) (by decide)
    have h3 : LexSeg (Print.expr env i ++ "]").toList (exprToks env i ++ [.p .rs]) sepNonId := by
      have hrs : "]".toList = [']'] := rfl
      rw [String.toList_append, hrs]
      exact lexSeg_append_cons hli (lexSeg_weaken lexSeg_rs fun _ _ => rfl) (by decide)
    unfold Print.expr exprToks
    simpa [toString, String.append_assoc, List.append_assoc] using lexSeg_str_append_any h12 h3
  | _, .spanSub e o n, h => by
    unfold exprPrintableOk at h; simp only [Bool.and_eq_true] at h
    exact lexSeg_call3 (kw := "amcc_span_sub") lexSeg_kw (lexSeg_expr h.1.1) (lexSeg_expr h.1.2) (lexSeg_expr h.2)

def condExprToks (env : Print.Env) : Expr → List Parse.Tok
  | e@(.un .lnot e') =>
    if Print.isParenUn .lnot && !Print.wrapU8 env e then .p .bang :: exprToks env e' else exprToks env e
  | e@(.un .bnot e') =>
    if Print.isParenUn .bnot && !Print.wrapU8 env e then .p .tilde :: exprToks env e' else exprToks env e
  | e@(.bin o a b) =>
    if Print.isParenBin o && !Print.wrapU8 env e then exprToks env a ++ [.p (binOpPunct o)] ++ exprToks env b
    else exprToks env e
  | e => exprToks env e

theorem lexSeg_condExpr {scope : List Ident} {env : Print.Env} {k : Bool} {e : Expr}
    (he : exprPrintableOk scope k e = true) :
    LexSeg (Print.condExpr env e).toList (condExprToks env e) sepNonId := by
  cases e with
  | un o e' =>
    cases o with
    | isNeg => exact lexSeg_expr he
    | lnot =>
      dsimp only [Print.condExpr, condExprToks]
      split
      · unfold exprPrintableOk at he
        obtain ⟨c, cs, hhd, hne⟩ := expr_head_ne_eq (env := env) he
        have hle := lexSeg_expr (env := env) he
        have h1 : ("!" ++ Print.expr env e').toList = '!' :: (Print.expr env e').toList := by
          have hb : "!".toList = ['!'] := rfl; rw [String.toList_append, hb]; rfl
        change LexSeg ("!" ++ Print.expr env e').toList _ _
        rw [h1, hhd]
        exact lexSeg_append_cons lexSeg_bang (by simpa [hhd] using hle) (by simpa using hne)
      · exact lexSeg_expr he
    | bnot =>
      dsimp only [Print.condExpr, condExprToks]
      split
      · unfold exprPrintableOk at he
        have hle := lexSeg_expr (env := env) he
        have h1 : ("~" ++ Print.expr env e').toList = '~' :: (Print.expr env e').toList := by
          have hb : "~".toList = ['~'] := rfl; rw [String.toList_append, hb]; rfl
        change LexSeg ("~" ++ Print.expr env e').toList _ _
        rw [h1]; exact lexSeg_append_any lexSeg_tilde hle
      · exact lexSeg_expr he
  | bin o a b =>
    dsimp only [Print.condExpr, condExprToks]
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      have hab : (∃ ka, exprPrintableOk scope ka a = true) ∧ (∃ kb, exprPrintableOk scope kb b = true) := by
        unfold exprPrintableOk at he
        split at he
        · simp only [Bool.and_eq_true] at he; exact ⟨⟨true, he.1⟩, ⟨true, he.2⟩⟩
        · split at he
          · simp only [Bool.and_eq_true] at he; exact ⟨⟨true, he.2⟩, ⟨_, he.1⟩⟩
          · simp only [Bool.and_eq_true] at he; exact ⟨⟨_, he.1⟩, ⟨true, he.2⟩⟩
      rcases hab with ⟨⟨ka, ha⟩, ⟨kb, hb⟩⟩
      have hla := lexSeg_expr (env := env) ha
      have hlb := lexSeg_expr (env := env) hb
      have hop := lexSeg_binOp_sp hcond.1
      have hsp : (" " ++ Print.binOp o ++ " ").toList = ' ' :: (Print.binOp o ++ " ").toList := by
        have h1 : " ".toList = [' '] := rfl; simp [String.toList_append, h1]
      have h1 : LexSeg (Print.expr env a ++ (" " ++ Print.binOp o ++ " ")).toList
          (exprToks env a ++ [.p (binOpPunct o)]) sepAny := by
        rw [String.toList_append, hsp]
        exact lexSeg_append_cons hla (by simpa [hsp] using hop) (by decide)
      simpa [String.append_assoc, List.append_assoc] using lexSeg_str_append_any h1 hlb
    · exact lexSeg_expr he
  | lit _ | rd _ | cast _ _ | addr _ | cond _ _ _ | null _ | spanOf _ _ _ | spanLen _ | spanAt _ _ | spanSub _ _ _ =>
    exact lexSeg_expr he

def stmtToks (env : Print.Env) : Stmt → List Parse.Tok
  | .skip => [.p .semi]
  | .assign l e => lvalToks l ++ [.p .assign] ++ exprToks env e ++ [.p .semi]
  | .seq a b => stmtToks env a ++ stmtToks env b
  | .cond c a .skip =>
    [.id Parse.kwIf, .p .lp] ++ condExprToks env c ++ [.p .rp, .p .lb] ++ stmtToks env a ++ [.p .rb]
  | .cond c a b =>
    [.id Parse.kwIf, .p .lp] ++ condExprToks env c ++ [.p .rp, .p .lb] ++ stmtToks env a ++
    [.p .rb, .id Parse.kwElse, .p .lb] ++ stmtToks env b ++ [.p .rb]
  | .forN x b body =>
    [.id Parse.kwFor, .p .lp, .id x.toList, .p .assign, .num 0 .u, .p .semi,
     .id x.toList, .p .lt, indexTok b, .p .semi, .p .incr, .id x.toList, .p .rp, .p .lb] ++
    stmtToks env body ++ [.p .rb]
  | .forW x b g body =>
    [.id Parse.kwFor, .p .lp, .id x.toList, .p .assign, .num 0 .u, .p .semi,
     .p .lp, .id x.toList, .p .lt, indexTok b, .p .rp, .p .land] ++ exprToks env g ++
    [.p .semi, .p .incr, .id x.toList, .p .rp, .p .lb] ++ stmtToks env body ++ [.p .rb]
  | .call none f args | .host none f args =>
    [.id f.toList, .p .lp] ++ intercalateToks [.p .comma] (args.map (exprToks env)) ++ [.p .rp, .p .semi]
  | .call (some d) f args | .host (some d) f args =>
    [.id d.toList, .p .assign, .id f.toList, .p .lp] ++ intercalateToks [.p .comma] (args.map (exprToks env)) ++ [.p .rp, .p .semi]
  | .ret none => [.id Parse.kwReturn, .p .semi]
  | .ret (some e) => [.id Parse.kwReturn] ++ exprToks env e ++ [.p .semi]
  | .trap k => [.id Parse.kwTrap, .p .lp, .num k .none, .p .rp, .p .semi]
  | .alloc x (.arr e _) (some i) =>
    [.id x.toList, .p .assign, .id Parse.kwAllocN, .p .lp, indexTok i, .p .comma,
     .id Parse.kwSizeof, .p .lp] ++ tyNameToks e ++ [.p .rp, .p .rp, .p .semi]
  | .alloc x t _ =>
    [.id x.toList, .p .assign, .id Parse.kwAlloc, .p .lp,
     .id Parse.kwSizeof, .p .lp] ++ tyNameToks t ++ [.p .rp, .p .rp, .p .semi]
  | .free x (.arr _ _) =>
    [.id Parse.kwFreeN, .p .lp, .id x.toList, .p .rp, .p .semi]
  | .free x t =>
    [.id Parse.kwFree, .p .lp, .id x.toList, .p .comma,
     .id Parse.kwSizeof, .p .lp] ++ tyNameToks t ++ [.p .rp, .p .rp, .p .semi]

theorem lexSeg_semiNl : LexSeg ";\n".toList [.p .semi] sepAny := by
  have h1 : ";\n".toList = [';'] ++ ['\n'] := rfl
  rw [h1]; exact lexSeg_append_any lexSeg_semi lexSeg_nl

theorem lexSeg_rbNl : LexSeg "}\n".toList [.p .rb] sepAny := by
  have h1 : "}\n".toList = ['}'] ++ ['\n'] := rfl
  rw [h1]; exact lexSeg_append_any lexSeg_rb lexSeg_nl

theorem lexSeg_assignSp : LexSeg " = ".toList [.p .assign] sepAny := by
  have h1 : " = ".toList = [' '] ++ ['=', ' '] := rfl
  rw [h1]; exact lexSeg_append_any lexSeg_sp (lexSeg_p1_sp rfl)

theorem lexSeg_rpSemiNl : LexSeg ");\n".toList [.p .rp, .p .semi] sepAny := by
  have h1 : ");\n".toList = [')'] ++ ";\n".toList := rfl
  rw [h1]; exact lexSeg_append_any lexSeg_rp lexSeg_semiNl

theorem lexSeg_rpRpSemiNl : LexSeg "));\n".toList [.p .rp, .p .rp, .p .semi] sepAny := by
  have h1 : "));\n".toList = [')'] ++ ");\n".toList := rfl
  rw [h1]; exact lexSeg_append_any lexSeg_rp lexSeg_rpSemiNl

theorem lexSeg_stmt {scope : List Ident} {env : Print.Env} : ∀ {ind : Nat} {s : Stmt},
    stmtPrintableOk scope s = true →
    LexSeg (Print.stmt env ind s).toList (stmtToks env s) sepAny
  | ind, .skip, _ => by
    unfold Print.stmt stmtToks
    simpa [String.append_assoc] using lexSeg_str_append_any (lexSeg_indent ind) lexSeg_semiNl
  | ind, .assign l e, h => by
    unfold stmtPrintableOk at h; simp only [Bool.and_eq_true] at h
    unfold Print.stmt stmtToks
    have h1 : LexSeg (Print.lval l ++ " = ").toList (lvalToks l ++ [.p .assign]) sepAny := by
      have ha : " = ".toList = ' ' :: ['=', ' '] := rfl
      rw [String.toList_append, ha]
      exact lexSeg_append_cons (lexSeg_lval h.1) (by simpa [ha] using lexSeg_assignSp) (by decide)
    have h2 : LexSeg (Print.expr env e ++ ";\n").toList (exprToks env e ++ [.p .semi]) sepAny := by
      have hs : ";\n".toList = ';' :: ['\n'] := rfl
      rw [String.toList_append, hs]
      exact lexSeg_append_cons (lexSeg_expr h.2) (by simpa [hs] using lexSeg_semiNl) (by decide)
    simpa [String.append_assoc, List.append_assoc] using
      lexSeg_str_append_any (lexSeg_indent ind) (lexSeg_str_append_any h1 h2)
  | ind, .seq a b, h => by
    have hab : stmtPrintableOk scope a = true ∧ stmtPrintableOk scope b = true := by
      cases a <;> (unfold stmtPrintableOk at h; try cases h)
      all_goals (simp only [Bool.and_eq_true] at h; exact h)
    unfold Print.stmt stmtToks
    exact lexSeg_str_append_any (lexSeg_stmt hab.1) (lexSeg_stmt hab.2)
  | ind, .cond c a b, h => by
    unfold stmtPrintableOk at h; simp only [Bool.and_eq_true] at h
    have hif : LexSeg "if (".toList [.id Parse.kwIf, .p .lp] sepAny := by
      have h1 : "if (".toList = "if".toList ++ ([' '] ++ ['(']) := rfl
      rw [h1]
      have h2 := lexSeg_append_any lexSeg_sp lexSeg_lp
      exact lexSeg_append_cons (lexSeg_kw (s := "if")) h2 (by decide)
    have hopen : LexSeg ") {\n".toList [.p .rp, .p .lb] sepAny := by
      have h1 : ") {\n".toList = [')'] ++ ([' '] ++ (['{'] ++ ['\n'])) := rfl
      rw [h1]
      exact lexSeg_append_any lexSeg_rp (lexSeg_append_any lexSeg_sp (lexSeg_append_any lexSeg_lb lexSeg_nl))
    have hcond : LexSeg ("if (" ++ Print.condExpr env c ++ ") {\n").toList
        ([.id Parse.kwIf, .p .lp] ++ condExprToks env c ++ [.p .rp, .p .lb]) sepAny := by
      have ho : ") {\n".toList = ')' :: [' ', '{', '\n'] := rfl
      have h1 := lexSeg_str_append_any hif (lexSeg_condExpr (env := env) h.1.1)
      rw [String.toList_append, ho]
      exact lexSeg_append_cons h1 (by simpa [ho] using hopen) (by decide)
    have hhd := lexSeg_str_append_any (lexSeg_indent ind) hcond
    have hbodyA := lexSeg_stmt (env := env) (ind := ind + 1) h.1.2
    have hclose := lexSeg_str_append_any (lexSeg_indent ind) lexSeg_rbNl
    cases b with
    | skip =>
      unfold Print.stmt stmtToks
      simpa [String.append_assoc, List.append_assoc] using
        lexSeg_str_append_any hhd (lexSeg_str_append_any hbodyA hclose)
    | assign _ _ | seq _ _ | cond _ _ _ | forN _ _ _ | forW _ _ _ _ | call _ _ _ | host _ _ _ | ret _ | trap _ | alloc _ _ _ | free _ _ =>
      have helse : LexSeg "} else {\n".toList [.p .rb, .id Parse.kwElse, .p .lb] sepAny := by
        have h1 : "} else {\n".toList = ['}'] ++ ([' '] ++ ("else".toList ++ ([' '] ++ (['{'] ++ ['\n'])))) := rfl
        rw [h1]
        have h2 := lexSeg_append_any lexSeg_sp (lexSeg_append_any lexSeg_lb lexSeg_nl)
        have h3 := lexSeg_append_cons (lexSeg_kw (s := "else")) h2 (by decide)
        exact lexSeg_append_any lexSeg_rb (lexSeg_append_any lexSeg_sp h3)
      have hmid := lexSeg_str_append_any (lexSeg_indent ind) helse
      have hbodyB := lexSeg_stmt (env := env) (ind := ind + 1) h.2
      unfold Print.stmt stmtToks
      simpa [String.append_assoc, List.append_assoc] using
        lexSeg_str_append_any hhd (lexSeg_str_append_any hbodyA (lexSeg_str_append_any hmid (lexSeg_str_append_any hbodyB hclose)))
  | ind, .forN x b body, h => by
    unfold stmtPrintableOk at h; simp only [Bool.and_eq_true] at h
    have hx := lexSeg_identOk h.1.1
    have hb := lexSeg_index h.1.2
    have hfor : LexSeg "for (".toList [.id Parse.kwFor, .p .lp] sepAny := by
      have h1 : "for (".toList = "for".toList ++ ([' '] ++ ['(']) := rfl
      rw [h1]
      exact lexSeg_append_cons (lexSeg_kw (s := "for")) (lexSeg_append_any lexSeg_sp lexSeg_lp) (by decide)
    have hinit : LexSeg " = 0u; ".toList [.p .assign, .num 0 .u, .p .semi] sepAny := by
      have h1 : " = 0u; ".toList = " = ".toList ++ ("0u".toList ++ ([';'] ++ [' '])) := rfl
      rw [h1]
      have h0 : LexSeg "0u".toList [.num 0 .u] sepNonId := lexSeg_nat_sfx 0 .u
      have h2 := lexSeg_append_cons h0 (lexSeg_append_any lexSeg_semi lexSeg_sp) (by decide)
      exact lexSeg_append_any lexSeg_assignSp h2
    have hlt : LexSeg " < ".toList [.p .lt] sepAny := by
      have h1 : " < ".toList = [' '] ++ ['<', ' '] := rfl
      rw [h1]; exact lexSeg_append_any lexSeg_sp (lexSeg_p1_sp rfl)
    have hinc : LexSeg "; ++".toList [.p .semi, .p .incr] sepAny := by
      have h1 : "; ++".toList = [';'] ++ ([' '] ++ ['+', '+']) := rfl
      rw [h1]; exact lexSeg_append_any lexSeg_semi (lexSeg_append_any lexSeg_sp lexSeg_incr)
    have hopen : LexSeg ") {\n".toList [.p .rp, .p .lb] sepAny := by
      have h1 : ") {\n".toList = [')'] ++ ([' '] ++ (['{'] ++ ['\n'])) := rfl
      rw [h1]
      exact lexSeg_append_any lexSeg_rp (lexSeg_append_any lexSeg_sp (lexSeg_append_any lexSeg_lb lexSeg_nl))
    have hxInit : LexSeg (x ++ " = 0u; ").toList [.id x.toList, .p .assign, .num 0 .u, .p .semi] sepAny := by
      have h1 : " = 0u; ".toList = ' ' :: "= 0u; ".toList := rfl
      rw [String.toList_append, h1]; exact lexSeg_append_cons hx (by simpa [h1] using hinit) (by decide)
    have hxLt : LexSeg (x ++ " < ").toList [.id x.toList, .p .lt] sepAny := by
      have h1 : " < ".toList = ' ' :: ['<', ' '] := rfl
      rw [String.toList_append, h1]; exact lexSeg_append_cons hx (by simpa [h1] using hlt) (by decide)
    have hbInc : LexSeg (Print.index b ++ "; ++").toList [indexTok b, .p .semi, .p .incr] sepAny := by
      have h1 : "; ++".toList = ';' :: [' ', '+', '+'] := rfl
      rw [String.toList_append, h1]; exact lexSeg_append_cons hb (by simpa [h1] using hinc) (by decide)
    have hxOpen : LexSeg (x ++ ") {\n").toList [.id x.toList, .p .rp, .p .lb] sepAny := by
      have h1 : ") {\n".toList = ')' :: [' ', '{', '\n'] := rfl
      rw [String.toList_append, h1]; exact lexSeg_append_cons hx (by simpa [h1] using hopen) (by decide)
    have hhdr := lexSeg_str_append_any (lexSeg_indent ind)
      (lexSeg_str_append_any hfor (lexSeg_str_append_any hxInit
        (lexSeg_str_append_any hxLt (lexSeg_str_append_any hbInc hxOpen))))
    have hbody := lexSeg_stmt (env := env) (ind := ind + 1) h.2
    have hclose := lexSeg_str_append_any (lexSeg_indent ind) lexSeg_rbNl
    unfold Print.stmt stmtToks
    simpa [String.append_assoc, List.append_assoc] using lexSeg_str_append_any hhdr (lexSeg_str_append_any hbody hclose)
  | ind, .forW x b g body, h => by
    unfold stmtPrintableOk at h; simp only [Bool.and_eq_true] at h
    have hx := lexSeg_identOk h.1.1.1
    have hb := lexSeg_index h.1.1.2
    have hg := lexSeg_expr (env := env) h.1.2
    have hfor : LexSeg "for (".toList [.id Parse.kwFor, .p .lp] sepAny := by
      have h1 : "for (".toList = "for".toList ++ ([' '] ++ ['(']) := rfl
      rw [h1]
      exact lexSeg_append_cons (lexSeg_kw (s := "for")) (lexSeg_append_any lexSeg_sp lexSeg_lp) (by decide)
    have hinit : LexSeg " = 0u; (".toList [.p .assign, .num 0 .u, .p .semi, .p .lp] sepAny := by
      have h1 : " = 0u; (".toList = " = ".toList ++ ("0u".toList ++ ([';'] ++ ([' '] ++ ['(']))) := rfl
      rw [h1]
      have h0 : LexSeg "0u".toList [.num 0 .u] sepNonId := lexSeg_nat_sfx 0 .u
      have h2 := lexSeg_append_cons h0 (lexSeg_append_any lexSeg_semi (lexSeg_append_any lexSeg_sp lexSeg_lp)) (by decide)
      exact lexSeg_append_any lexSeg_assignSp h2
    have hlt : LexSeg " < ".toList [.p .lt] sepAny := by
      have h1 : " < ".toList = [' '] ++ ['<', ' '] := rfl
      rw [h1]; exact lexSeg_append_any lexSeg_sp (lexSeg_p1_sp rfl)
    have hland : LexSeg ") && ".toList [.p .rp, .p .land] sepAny := by
      have h1 : ") && ".toList = [')'] ++ ([' '] ++ (['&', '&'] ++ [' '])) := rfl
      rw [h1]; exact lexSeg_append_any lexSeg_rp (lexSeg_append_any lexSeg_sp (lexSeg_append_any lexSeg_land lexSeg_sp))
    have hinc : LexSeg "; ++".toList [.p .semi, .p .incr] sepAny := by
      have h1 : "; ++".toList = [';'] ++ ([' '] ++ ['+', '+']) := rfl
      rw [h1]; exact lexSeg_append_any lexSeg_semi (lexSeg_append_any lexSeg_sp lexSeg_incr)
    have hopen : LexSeg ") {\n".toList [.p .rp, .p .lb] sepAny := by
      have h1 : ") {\n".toList = [')'] ++ ([' '] ++ (['{'] ++ ['\n'])) := rfl
      rw [h1]
      exact lexSeg_append_any lexSeg_rp (lexSeg_append_any lexSeg_sp (lexSeg_append_any lexSeg_lb lexSeg_nl))
    have hxInit : LexSeg (x ++ " = 0u; (").toList [.id x.toList, .p .assign, .num 0 .u, .p .semi, .p .lp] sepAny := by
      have h1 : " = 0u; (".toList = ' ' :: "= 0u; (".toList := rfl
      rw [String.toList_append, h1]; exact lexSeg_append_cons hx (by simpa [h1] using hinit) (by decide)
    have hxLt : LexSeg (x ++ " < ").toList [.id x.toList, .p .lt] sepAny := by
      have h1 : " < ".toList = ' ' :: ['<', ' '] := rfl
      rw [String.toList_append, h1]; exact lexSeg_append_cons hx (by simpa [h1] using hlt) (by decide)
    have hbAnd : LexSeg (Print.index b ++ ") && ").toList [indexTok b, .p .rp, .p .land] sepAny := by
      have h1 : ") && ".toList = ')' :: [' ', '&', '&', ' '] := rfl
      rw [String.toList_append, h1]; exact lexSeg_append_cons hb (by simpa [h1] using hland) (by decide)
    have hgInc : LexSeg (Print.expr env g ++ "; ++").toList (exprToks env g ++ [.p .semi, .p .incr]) sepAny := by
      have h1 : "; ++".toList = ';' :: [' ', '+', '+'] := rfl
      rw [String.toList_append, h1]; exact lexSeg_append_cons hg (by simpa [h1] using hinc) (by decide)
    have hxOpen : LexSeg (x ++ ") {\n").toList [.id x.toList, .p .rp, .p .lb] sepAny := by
      have h1 : ") {\n".toList = ')' :: [' ', '{', '\n'] := rfl
      rw [String.toList_append, h1]; exact lexSeg_append_cons hx (by simpa [h1] using hopen) (by decide)
    have hhdr := lexSeg_str_append_any (lexSeg_indent ind)
      (lexSeg_str_append_any hfor (lexSeg_str_append_any hxInit
        (lexSeg_str_append_any hxLt (lexSeg_str_append_any hbAnd (lexSeg_str_append_any hgInc hxOpen)))))
    have hbody := lexSeg_stmt (env := env) (ind := ind + 1) h.2
    have hclose := lexSeg_str_append_any (lexSeg_indent ind) lexSeg_rbNl
    unfold Print.stmt stmtToks
    simpa [String.append_assoc, List.append_assoc] using lexSeg_str_append_any hhdr (lexSeg_str_append_any hbody hclose)
  | ind, .call dst f args, h | ind, .host dst f args, h => by
    unfold stmtPrintableOk at h; simp only [Bool.and_eq_true, List.all_eq_true] at h
    have hargs : LexSeg (String.intercalate ", " (args.map (Print.expr env))).toList
        (intercalateToks [.p .comma] (args.map (exprToks env))) sepNonId :=
      lexSeg_intercalate_comma args (fun a ha => lexSeg_expr (h.2 a ha))
    have hargsEnd : LexSeg (String.intercalate ", " (args.map (Print.expr env)) ++ ");\n").toList
        (intercalateToks [.p .comma] (args.map (exprToks env)) ++ [.p .rp, .p .semi]) sepAny := by
      have h1 : ");\n".toList = ')' :: [';', '\n'] := rfl
      rw [String.toList_append, h1]
      exact lexSeg_append_cons hargs (by simpa [h1] using lexSeg_rpSemiNl) (by decide)
    have hf : LexSeg (f ++ "(").toList [.id f.toList, .p .lp] sepAny := by
      have h1 : "(".toList = ['('] := rfl
      rw [String.toList_append, h1]
      exact lexSeg_append_cons (lexSeg_identOk h.1.2) lexSeg_lp (by decide)
    cases dst with
    | none =>
      unfold Print.stmt stmtToks
      simpa [String.append_assoc, List.append_assoc] using
        lexSeg_str_append_any (lexSeg_indent ind) (lexSeg_str_append_any hf hargsEnd)
    | some d =>
      have hd : LexSeg (d ++ " = ").toList [.id d.toList, .p .assign] sepAny := by
        have h1 : " = ".toList = ' ' :: ['=', ' '] := rfl
        rw [String.toList_append, h1]
        exact lexSeg_append_cons (lexSeg_identOk h.1.1) (by simpa [h1] using lexSeg_assignSp) (by decide)
      unfold Print.stmt stmtToks
      simpa [String.append_assoc, List.append_assoc] using
        lexSeg_str_append_any (lexSeg_indent ind) (lexSeg_str_append_any hd (lexSeg_str_append_any hf hargsEnd))
  | ind, .ret none, _ => by
    unfold Print.stmt stmtToks
    have hr : LexSeg "return;\n".toList [.id Parse.kwReturn, .p .semi] sepAny := by
      have h1 : "return;\n".toList = "return".toList ++ (';' :: ['\n']) := rfl
      rw [h1]; exact lexSeg_append_cons (lexSeg_kw (s := "return")) lexSeg_semiNl (by decide)
    simpa [String.append_assoc] using lexSeg_str_append_any (lexSeg_indent ind) hr
  | ind, .ret (some e), h => by
    unfold Print.stmt stmtToks
    have hr : LexSeg "return ".toList [.id Parse.kwReturn] sepAny := by
      have h1 : "return ".toList = "return".toList ++ [' '] := rfl
      rw [h1]; exact lexSeg_append_cons (lexSeg_kw (s := "return")) lexSeg_sp (by decide)
    have he : LexSeg (Print.expr env e ++ ";\n").toList (exprToks env e ++ [.p .semi]) sepAny := by
      have hs : ";\n".toList = ';' :: ['\n'] := rfl
      rw [String.toList_append, hs]
      exact lexSeg_append_cons (lexSeg_expr h) (by simpa [hs] using lexSeg_semiNl) (by decide)
    simpa [String.append_assoc, List.append_assoc] using
      lexSeg_str_append_any (lexSeg_indent ind) (lexSeg_str_append_any hr he)
  | ind, .trap k, _ => by
    unfold Print.stmt stmtToks
    have ht : LexSeg "me_trap(".toList [.id Parse.kwTrap, .p .lp] sepAny := by
      have h1 : "me_trap(".toList = "me_trap".toList ++ ['('] := rfl
      rw [h1]; exact lexSeg_append_cons (lexSeg_kw (s := "me_trap")) lexSeg_lp (by decide)
    have hk : LexSeg (Nat.repr k ++ ");\n").toList [.num k .none, .p .rp, .p .semi] sepAny := by
      have h1 : ");\n".toList = ')' :: [';', '\n'] := rfl
      rw [String.toList_append, h1]
      exact lexSeg_append_cons (by simpa using lexSeg_nat_sfx k .none) (by simpa [h1] using lexSeg_rpSemiNl) (by decide)
    simpa [String.append_assoc, List.append_assoc] using
      lexSeg_str_append_any (lexSeg_indent ind) (lexSeg_str_append_any ht hk)
  | ind, .alloc x t o, h => by
    cases t with
    | arr e k =>
      cases o with
      | none => cases h
      | some i =>
        unfold stmtPrintableOk at h; simp only [Bool.and_eq_true] at h
        unfold Print.stmt stmtToks
        have hx : LexSeg (x ++ " = ").toList [.id x.toList, .p .assign] sepAny := by
          have h1 : " = ".toList = ' ' :: ['=', ' '] := rfl
          rw [String.toList_append, h1]
          exact lexSeg_append_cons (lexSeg_identOk h.1.1) (by simpa [h1] using lexSeg_assignSp) (by decide)
        have han : LexSeg "amcc_alloc_n(".toList [.id Parse.kwAllocN, .p .lp] sepAny := by
          have h1 : "amcc_alloc_n(".toList = "amcc_alloc_n".toList ++ ['('] := rfl
          rw [h1]; exact lexSeg_append_cons (lexSeg_kw (s := "amcc_alloc_n")) lexSeg_lp (by decide)
        have hcs : LexSeg ", sizeof(".toList [.p .comma, .id Parse.kwSizeof, .p .lp] sepAny := by
          have h1 : ", sizeof(".toList = [','] ++ ([' '] ++ ("sizeof".toList ++ ['('])) := rfl
          rw [h1]
          exact lexSeg_append_any lexSeg_comma (lexSeg_append_any lexSeg_sp
            (lexSeg_append_cons (lexSeg_kw (s := "sizeof")) lexSeg_lp (by decide)))
        have hi : LexSeg (Print.index i ++ ", sizeof(").toList [indexTok i, .p .comma, .id Parse.kwSizeof, .p .lp] sepAny := by
          have h1 : ", sizeof(".toList = ',' :: " sizeof(".toList := rfl
          rw [String.toList_append, h1]
          exact lexSeg_append_cons (lexSeg_index h.2) (by simpa [h1] using hcs) (by decide)
        have htn : LexSeg (Print.tyName e ++ "));\n").toList (tyNameToks e ++ [.p .rp, .p .rp, .p .semi]) sepAny := by
          have h1 : "));\n".toList = ')' :: ");\n".toList := rfl
          rw [String.toList_append, h1]
          exact lexSeg_append_cons (lexSeg_tyName h.1.2) (by simpa [h1] using lexSeg_rpRpSemiNl) (by decide)
        simpa [String.append_assoc, List.append_assoc] using
          lexSeg_str_append_any (lexSeg_indent ind)
            (lexSeg_str_append_any hx (lexSeg_str_append_any han (lexSeg_str_append_any hi htn)))
    | scalar _ | strct _ | ptr _ | span =>
      cases o with
      | some _ => cases h
      | none =>
        unfold stmtPrintableOk at h; simp only [Bool.and_eq_true] at h
        unfold Print.stmt stmtToks
        have hx : LexSeg (x ++ " = ").toList [.id x.toList, .p .assign] sepAny := by
          have h1 : " = ".toList = ' ' :: ['=', ' '] := rfl
          rw [String.toList_append, h1]
          exact lexSeg_append_cons (lexSeg_identOk h.1) (by simpa [h1] using lexSeg_assignSp) (by decide)
        have ha : LexSeg "amcc_alloc(sizeof(".toList [.id Parse.kwAlloc, .p .lp, .id Parse.kwSizeof, .p .lp] sepAny := by
          have h1 : "amcc_alloc(sizeof(".toList = ("amcc_alloc".toList ++ ['(']) ++ ("sizeof".toList ++ ['(']) := rfl
          rw [h1]
          exact lexSeg_append_any (lexSeg_append_cons (lexSeg_kw (s := "amcc_alloc")) lexSeg_lp (by decide))
            (lexSeg_append_cons (lexSeg_kw (s := "sizeof")) lexSeg_lp (by decide))
        have h1 : "));\n".toList = ')' :: ");\n".toList := rfl
        have htn := lexSeg_append_cons (lexSeg_tyName h.2) (by simpa [h1] using lexSeg_rpRpSemiNl) (by decide)
        rw [← h1, ← String.toList_append] at htn
        simpa [toString, String.append_assoc, List.append_assoc] using
          lexSeg_str_append_any (lexSeg_indent ind) (lexSeg_str_append_any hx (lexSeg_str_append_any ha htn))
  | ind, .free x t, h => by
    cases t with
    | arr _ _ =>
      unfold Print.stmt stmtToks
      have hf : LexSeg "amcc_free_n(".toList [.id Parse.kwFreeN, .p .lp] sepAny := by
        have h1 : "amcc_free_n(".toList = "amcc_free_n".toList ++ ['('] := rfl
        rw [h1]; exact lexSeg_append_cons (lexSeg_kw (s := "amcc_free_n")) lexSeg_lp (by decide)
      have hx : LexSeg (x ++ ");\n").toList [.id x.toList, .p .rp, .p .semi] sepAny := by
        have h1 : ");\n".toList = ')' :: [';', '\n'] := rfl
        rw [String.toList_append, h1]
        exact lexSeg_append_cons (lexSeg_identOk h) (by simpa [h1] using lexSeg_rpSemiNl) (by decide)
      simpa [toString, String.append_assoc, List.append_assoc] using
        lexSeg_str_append_any (lexSeg_indent ind) (lexSeg_str_append_any hf hx)
    | scalar _ | strct _ | ptr _ | span =>
      unfold stmtPrintableOk at h; simp only [Bool.and_eq_true] at h
      unfold Print.stmt stmtToks
      have hf : LexSeg "amcc_free(".toList [.id Parse.kwFree, .p .lp] sepAny := by
        have h1 : "amcc_free(".toList = "amcc_free".toList ++ ['('] := rfl
        rw [h1]; exact lexSeg_append_cons (lexSeg_kw (s := "amcc_free")) lexSeg_lp (by decide)
      have hcs : LexSeg ", sizeof(".toList [.p .comma, .id Parse.kwSizeof, .p .lp] sepAny := by
        have h1 : ", sizeof(".toList = [','] ++ ([' '] ++ ("sizeof".toList ++ ['('])) := rfl
        rw [h1]
        exact lexSeg_append_any lexSeg_comma (lexSeg_append_any lexSeg_sp
          (lexSeg_append_cons (lexSeg_kw (s := "sizeof")) lexSeg_lp (by decide)))
      have hx : LexSeg (x ++ ", sizeof(").toList [.id x.toList, .p .comma, .id Parse.kwSizeof, .p .lp] sepAny := by
        have h1 : ", sizeof(".toList = ',' :: " sizeof(".toList := rfl
        rw [String.toList_append, h1]
        exact lexSeg_append_cons (lexSeg_identOk h.1) (by simpa [h1] using hcs) (by decide)
      have h1 : "));\n".toList = ')' :: ");\n".toList := rfl
      have htn := lexSeg_append_cons (lexSeg_tyName h.2) (by simpa [h1] using lexSeg_rpRpSemiNl) (by decide)
      rw [← h1, ← String.toList_append] at htn
      simpa [toString, String.append_assoc, List.append_assoc] using
        lexSeg_str_append_any (lexSeg_indent ind) (lexSeg_str_append_any hf (lexSeg_str_append_any hx htn))

/-! ### Top-Level Declarations, `headerBody`, and `implBody` Token Streams -/

def structDefToks (sd : StructDef) : List Parse.Tok :=
  [.id Parse.kwTypedef, .id Parse.kwStruct, .id sd.name.toList, .p .lb] ++
  sd.fields.flatMap (fun fv => declareToks fv.2 [.id fv.1.toList] ++ [.p .semi]) ++
  [.p .rb, .id sd.name.toList, .p .semi]

theorem lexSeg_structDef (sd : StructDef)
    (hnm : identOk sd.name = true)
    (hfs : sd.fields.all (fun fv => identOk fv.1 && tyIdentsOk fv.2) = true) :
    LexSeg (Print.structDef sd ++ "\n").toList (structDefToks sd) sepAny := by
  simp only [List.all_eq_true, Bool.and_eq_true] at hfs
  have h1 : LexSeg ("typedef struct " ++ sd.name ++ " {\n").toList
      [.id Parse.kwTypedef, .id Parse.kwStruct, .id sd.name.toList, .p .lb] sepAny := by
    have hlb : LexSeg " {\n".toList [.p .lb] sepAny := by
      have h : " {\n".toList = [' '] ++ (['{'] ++ ['\n']) := rfl
      rw [h]; exact lexSeg_append_any lexSeg_sp (lexSeg_append_any lexSeg_lb lexSeg_nl)
    have hlb1 : " {\n".toList = ' ' :: ['{', '\n'] := rfl
    rw [String.toList_append, hlb1]
    exact lexSeg_append_cons (lexSeg_typedef_struct_id hnm) (by simpa [hlb1] using hlb) (by decide)
  have h2 : LexSeg (String.join (sd.fields.map (fun fv => s!"  {Print.declare fv.2 fv.1};\n"))).toList
      (sd.fields.flatMap (fun fv => declareToks fv.2 [.id fv.1.toList] ++ [.p .semi])) sepAny := by
    refine lexSeg_join sd.fields fun fv hmem => ?_
    have ⟨hf1, hf2⟩ := hfs fv hmem
    have hsp : LexSeg "  ".toList [] sepAny := lexSeg_ws (by decide)
    have hd := lexSeg_declare fv.2 fv.1 [.id fv.1.toList] hf2 (lexSeg_identOk hf1)
    have hds : LexSeg (Print.declare fv.2 fv.1 ++ ";\n").toList (declareToks fv.2 [.id fv.1.toList] ++ [.p .semi]) sepAny := by
      have hs : ";\n".toList = ';' :: ['\n'] := rfl
      rw [String.toList_append, hs]
      exact lexSeg_append_cons hd (by simpa [hs] using lexSeg_semiNl) (by decide)
    simpa [String.append_assoc] using lexSeg_str_append_any hsp hds
  have h3 : LexSeg ("} " ++ sd.name ++ ";\n\n").toList [.p .rb, .id sd.name.toList, .p .semi] sepAny := by
    have hrb : LexSeg "} ".toList [.p .rb] sepAny := by
      have h : "} ".toList = ['}'] ++ [' '] := rfl
      rw [h]; exact lexSeg_append_any lexSeg_rb lexSeg_sp
    have hsn : LexSeg ";\n\n".toList [.p .semi] sepAny := by
      have h : ";\n\n".toList = ";\n".toList ++ ['\n'] := rfl
      rw [h]; exact lexSeg_append_any lexSeg_semiNl lexSeg_nl
    have hns : LexSeg (sd.name ++ ";\n\n").toList [.id sd.name.toList, .p .semi] sepAny := by
      have h : ";\n\n".toList = ';' :: ['\n', '\n'] := rfl
      rw [String.toList_append, h]
      exact lexSeg_append_cons (lexSeg_identOk hnm) (by simpa [h] using hsn) (by decide)
    simpa [String.append_assoc] using lexSeg_str_append_any hrb hns
  unfold Print.structDef structDefToks
  simpa [String.append_assoc, List.append_assoc] using
    lexSeg_str_append_any h1 (lexSeg_str_append_any h2 h3)

def constDefToks (c : ConstDef) : List Parse.Tok :=
  let t : ScalarTy := match c.val with
    | .u8 _ => .u8 | .u32 _ => .u32 | .u64 _ => .u64 | .bool _ => .bool
  [.id Parse.kwStatic, .id Parse.kwConst, scalarTyTok t, .id c.name.toList, .p .assign, litTok c.val, .p .semi]

theorem lexSeg_constDef (c : ConstDef) (hnm : identOk c.name = true) :
    LexSeg (Print.constDef c ++ "\n").toList (constDefToks c) sepAny := by
  let t : ScalarTy := match c.val with
    | .u8 _ => .u8 | .u32 _ => .u32 | .u64 _ => .u64 | .bool _ => .bool
  have hsc : LexSeg "static const ".toList [.id Parse.kwStatic, .id Parse.kwConst] sepAny := by
    have h1 : "static const ".toList = ("static".toList ++ [' ']) ++ ("const".toList ++ [' ']) := rfl
    rw [h1]
    exact lexSeg_append_any (lexSeg_append_cons (lexSeg_kw (s := "static")) lexSeg_sp (by decide))
      (lexSeg_append_cons (lexSeg_kw (s := "const")) lexSeg_sp (by decide))
  have ht : LexSeg (Print.scalarTy t ++ " ").toList [scalarTyTok t] sepAny := by
    have h1 : " ".toList = [' '] := rfl
    rw [String.toList_append, h1]; exact lexSeg_append_cons (lexSeg_scalarTy t) lexSeg_sp (by decide)
  have hn : LexSeg (c.name ++ " = ").toList [.id c.name.toList, .p .assign] sepAny := by
    have h1 : " = ".toList = ' ' :: ['=', ' '] := rfl
    rw [String.toList_append, h1]
    exact lexSeg_append_cons (lexSeg_identOk hnm) (by simpa [h1] using lexSeg_assignSp) (by decide)
  have hv : LexSeg (Print.lit c.val ++ ";\n").toList [litTok c.val, .p .semi] sepAny := by
    have h1 : ";\n".toList = ';' :: ['\n'] := rfl
    rw [String.toList_append, h1]
    exact lexSeg_append_cons (lexSeg_lit c.val) (by simpa [h1] using lexSeg_semiNl) (by decide)
  unfold Print.constDef constDefToks
  simpa [String.append_assoc, List.append_assoc] using
    lexSeg_str_append_any hsc (lexSeg_str_append_any ht (lexSeg_str_append_any hn hv))

def globalExternToks (g : GlobalDef) : List Parse.Tok :=
  .id Parse.kwExtern :: declareToks g.ty [.id g.name.toList] ++ [.p .semi]

def globalExtDefToks (g : GlobalDef) : List Parse.Tok :=
  declareToks g.ty [.id g.name.toList] ++ [.p .semi]

def roGlobalExternToks (g : GlobalDef) : List Parse.Tok :=
  .roMark :: globalExternToks g

def roGlobalExtDefToks (g : GlobalDef) : List Parse.Tok :=
  .roMark :: globalExtDefToks g

theorem lexSeg_globalExtDef (g : GlobalDef) (hn : identOk g.name = true) (ht : tyIdentsOk g.ty = true) :
    LexSeg (Print.globalExtDef g ++ "\n").toList (globalExtDefToks g) sepAny := by
  have hsn : LexSeg ";\n\n".toList [.p .semi] sepAny := by
    have h : ";\n\n".toList = ";\n".toList ++ ['\n'] := rfl
    rw [h]; exact lexSeg_append_any lexSeg_semiNl lexSeg_nl
  have hd := lexSeg_declare g.ty g.name [.id g.name.toList] ht (lexSeg_identOk hn)
  have h1 : ";\n\n".toList = ';' :: ['\n', '\n'] := rfl
  unfold Print.globalExtDef globalExtDefToks
  change LexSeg (Print.declare g.ty g.name ++ ";\n" ++ "\n").toList _ _
  rw [String.append_assoc]
  change LexSeg (Print.declare g.ty g.name ++ ";\n\n").toList _ _
  rw [String.toList_append, h1]
  exact lexSeg_append_cons hd (by simpa [h1] using hsn) (by decide)

theorem lexSeg_globalExtern (g : GlobalDef) (hn : identOk g.name = true) (ht : tyIdentsOk g.ty = true) :
    LexSeg (Print.globalExtern g ++ "\n").toList (globalExternToks g) sepAny := by
  have he : LexSeg "extern ".toList [.id Parse.kwExtern] sepAny := by
    have h : "extern ".toList = "extern".toList ++ [' '] := rfl
    rw [h]; exact lexSeg_append_cons (lexSeg_kw (s := "extern")) lexSeg_sp (by decide)
  have hcomb := lexSeg_str_append_any he (lexSeg_globalExtDef g hn ht)
  have hstr : Print.globalExtern g ++ "\n" = "extern " ++ (Print.globalExtDef g ++ "\n") := by
    unfold Print.globalExtern Print.globalExtDef; dsimp only [toString]; simp [String.append_assoc]
  rw [hstr]
  simpa [globalExternToks, globalExtDefToks, List.cons_append] using hcomb

theorem lexSeg_roGlobalExtern (g : GlobalDef) (hn : identOk g.name = true) (ht : tyIdentsOk g.ty = true) :
    LexSeg (Print.roGlobalExtern g ++ "\n").toList (roGlobalExternToks g) sepAny := by
  have hcomb := lexSeg_str_append_any lexSeg_roMark (lexSeg_globalExtern g hn ht)
  have hstr : Print.roGlobalExtern g ++ "\n" = "// ro\n" ++ (Print.globalExtern g ++ "\n") := by
    unfold Print.roGlobalExtern Print.globalExtern; dsimp only [toString]
    have hpre : "// ro\nextern " = "// ro\n" ++ "extern " := rfl
    rw [hpre]; simp only [String.append_assoc]
  rw [hstr]
  simpa [roGlobalExternToks, List.cons_append] using hcomb

theorem lexSeg_roGlobalExtDef (g : GlobalDef) (hn : identOk g.name = true) (ht : tyIdentsOk g.ty = true) :
    LexSeg (Print.roGlobalExtDef g ++ "\n").toList (roGlobalExtDefToks g) sepAny := by
  have hcomb := lexSeg_str_append_any lexSeg_roMark (lexSeg_globalExtDef g hn ht)
  have hstr : Print.roGlobalExtDef g ++ "\n" = "// ro\n" ++ (Print.globalExtDef g ++ "\n") := by
    unfold Print.roGlobalExtDef Print.globalExtDef; dsimp only [toString]; simp [String.append_assoc]
  rw [hstr]
  simpa [roGlobalExtDefToks, List.cons_append] using hcomb

def paramsToks : List (Ident × ValTy) → List Parse.Tok
  | [] => [.id Parse.kwVoid]
  | ps => intercalateToks [.p .comma] (ps.map fun p => declareValToks p.2 [.id p.1.toList])

def funSigToks (fd : FunDef) : List Parse.Tok :=
  let inner := [.id fd.name.toList, .p .lp] ++ paramsToks fd.params ++ [.p .rp]
  match fd.ret with
  | none => .id Parse.kwVoid :: inner
  | some vt => declareValToks vt inner

theorem lexSeg_funSig (fd : FunDef)
    (hnm : identOk fd.name = true)
    (hps : fd.params.all (fun p => identOk p.1 && valTyIdentsOk p.2) = true)
    (hret : (match fd.ret with | none => true | some vt => valTyIdentsOk vt) = true) :
    LexSeg (Print.funSig fd).toList (funSigToks fd) sepNonId := by
  simp only [List.all_eq_true, Bool.and_eq_true] at hps
  let paramsStr : String := match fd.params with
    | [] => "void"
    | ps => String.intercalate ", " (ps.map fun p => Print.declareVal p.2 p.1)
  have hparams : LexSeg paramsStr.toList (paramsToks fd.params) sepNonId := by
    cases hpsEq : fd.params with
    | nil =>
      dsimp only [paramsStr, paramsToks]; rw [hpsEq]
      exact lexSeg_kw (s := "void")
    | cons p ps =>
      dsimp only [paramsStr, paramsToks]
      rw [hpsEq]
      exact lexSeg_intercalate_comma (p :: ps) fun q hq => by
        rw [hpsEq] at hps
        have ⟨hq1, hq2⟩ := hps q hq
        exact lexSeg_declareVal q.2 q.1 [.id q.1.toList] hq2 (lexSeg_identOk hq1)
  have hinner : LexSeg s!"{fd.name}({paramsStr})".toList
      ([.id fd.name.toList, .p .lp] ++ paramsToks fd.params ++ [.p .rp]) sepNonId := by
    have h1 : LexSeg (fd.name ++ "(").toList [.id fd.name.toList, .p .lp] sepAny := by
      have hlp : "(".toList = ['('] := rfl
      rw [String.toList_append, hlp]; exact lexSeg_append_cons (lexSeg_identOk hnm) lexSeg_lp (by decide)
    have h2 : LexSeg (paramsStr ++ ")").toList (paramsToks fd.params ++ [.p .rp]) sepNonId := by
      have hrp : ")".toList = [')'] := rfl
      rw [String.toList_append, hrp]
      exact lexSeg_append_cons hparams (lexSeg_weaken lexSeg_rp fun _ _ => rfl) (by decide)
    simpa [toString, String.append_assoc, List.append_assoc] using lexSeg_str_append_any h1 h2
  cases hretEq : fd.ret with
  | none =>
    unfold Print.funSig funSigToks
    rw [hretEq]
    have hv : LexSeg "void ".toList [.id Parse.kwVoid] sepAny := by
      have h1 : "void ".toList = "void".toList ++ [' '] := rfl
      rw [h1]; exact lexSeg_append_cons (lexSeg_kw (s := "void")) lexSeg_sp (by decide)
    have hres := lexSeg_str_append_any hv hinner
    simpa [toString, paramsStr, String.append_assoc, List.append_assoc] using hres
  | some vt =>
    rw [hretEq] at hret
    unfold Print.funSig funSigToks
    rw [hretEq]
    exact lexSeg_declareVal vt s!"{fd.name}({paramsStr})" _ hret hinner

def funProtoToks (fd : FunDef) : List Parse.Tok :=
  funSigToks fd ++ [.p .semi]

theorem lexSeg_funProto (fd : FunDef) (hfd : funPrintableOk fd = true) :
    LexSeg (Print.funProto fd).toList (funProtoToks fd) sepAny := by
  unfold funPrintableOk at hfd; simp only [Bool.and_eq_true] at hfd
  have hcm : LexSeg ("//" ++ " func:" ++ fd.name ++ "\n").toList [] sepAny :=
    lexSeg_lineComment (Or.inl rfl) hfd.1.1.1.1
  have hsig := lexSeg_funSig fd hfd.1.1.1.1 hfd.1.1.1.2 hfd.1.1.2
  have hsigS : LexSeg (Print.funSig fd ++ ";\n").toList (funSigToks fd ++ [.p .semi]) sepAny := by
    have hs : ";\n".toList = ';' :: ['\n'] := rfl
    rw [String.toList_append, hs]
    exact lexSeg_append_cons hsig (by simpa [hs] using lexSeg_semiNl) (by decide)
  unfold Print.funProto funProtoToks
  have hjoin := lexSeg_str_append_any hcm hsigS
  have heq : ("//" ++ " func:" ++ fd.name ++ "\n" ++ (Print.funSig fd ++ ";\n")) =
      s!"// func:{fd.name}\n{Print.funSig fd};\n" := by
    dsimp only [toString]
    have h1 : "//" ++ " func:" = "// func:" := rfl
    rw [h1]; simp only [String.append_assoc]
  rw [← heq]; exact hjoin

def unusedAttrToks : List Parse.Tok :=
  [.id "__attribute__".toList, .p .lp, .p .lp, .id "unused".toList, .p .rp, .p .rp]

theorem lexSeg_unusedAttr : LexSeg " __attribute__((unused))".toList unusedAttrToks sepAny := by
  have h1 : " __attribute__((unused))".toList =
      [' '] ++ ("__attribute__".toList ++ (['(', '('] ++ ("unused".toList ++ [')', ')']))) := rfl
  rw [h1]; unfold unusedAttrToks
  have hu : LexSeg ("unused".toList ++ [')', ')']) [.id "unused".toList, .p .rp, .p .rp] sepAny :=
    lexSeg_append_cons (lexSeg_kw (s := "unused")) (lexSeg_append_any lexSeg_rp lexSeg_rp) (by decide)
  have h2 := lexSeg_append_any (lexSeg_append_any lexSeg_lp lexSeg_lp) hu
  have h3 := lexSeg_append_cons (lexSeg_kw (s := "__attribute__")) h2 (by decide)
  exact lexSeg_append_any lexSeg_sp h3

def localToks (env : Print.Env) (unused : Ident → Bool) (ld : LocalDef) : List Parse.Tok :=
  declareValToks ld.ty [.id ld.name.toList] ++
  (if unused ld.name then unusedAttrToks else []) ++
  [.p .assign] ++ exprToks env ld.init ++ [.p .semi]

def funDefToks (env : Print.Env) (unused : Ident → Bool) (fd : FunDef) : List Parse.Tok :=
  let env' := env.forFun fd
  funSigToks fd ++ [.p .lb] ++ fd.locals.flatMap (localToks env' unused) ++ stmtToks env' fd.body ++ [.p .rb]

theorem lexSeg_funDef (env : Print.Env) (fd : FunDef) (hfd : funPrintableOk fd = true) :
    let env' := env.forFun fd
    let unused : Ident → Bool := fun x => !(Print.occursId x.toList (Print.stmt env' 1 fd.body).toList)
    LexSeg (Print.funDef env fd).toList (funDefToks env unused fd) sepAny := by
  intro env' unused
  unfold funPrintableOk at hfd; simp only [Bool.and_eq_true] at hfd
  have hsig := lexSeg_funSig fd hfd.1.1.1.1 hfd.1.1.1.2 hfd.1.1.2
  have hopen : LexSeg " {\n".toList [.p .lb] sepAny := by
    have h : " {\n".toList = [' '] ++ (['{'] ++ ['\n']) := rfl
    rw [h]; exact lexSeg_append_any lexSeg_sp (lexSeg_append_any lexSeg_lb lexSeg_nl)
  have hhd : LexSeg (Print.funSig fd ++ " {\n").toList (funSigToks fd ++ [.p .lb]) sepAny := by
    have h : " {\n".toList = ' ' :: ['{', '\n'] := rfl
    rw [String.toList_append, h]
    exact lexSeg_append_cons hsig (by simpa [h] using hopen) (by decide)
  have hlocs : LexSeg (String.join (fd.locals.map fun ld =>
      s!"  {Print.declareVal ld.ty ld.name}{if unused ld.name then " __attribute__((unused))" else ""} = {Print.expr env' ld.init};\n")).toList
      (fd.locals.flatMap (localToks env' unused)) sepAny := by
    refine lexSeg_join fd.locals fun ld hmem => ?_
    have hld := List.all_eq_true.mp hfd.1.2 ld hmem
    simp only [Bool.and_eq_true] at hld
    have hsp : LexSeg "  ".toList [] sepAny := lexSeg_ws (by decide)
    have hdv := lexSeg_declareVal ld.ty ld.name [.id ld.name.toList] hld.1.2 (lexSeg_identOk hld.1.1)
    have hattr : LexSeg (Print.declareVal ld.ty ld.name ++
        (if unused ld.name then " __attribute__((unused))" else "") ++ " = ").toList
        (declareValToks ld.ty [.id ld.name.toList] ++ (if unused ld.name then unusedAttrToks else []) ++ [.p .assign]) sepAny := by
      cases hu : unused ld.name with
      | false =>
        have h1 : " = ".toList = ' ' :: ['=', ' '] := rfl
        simp only [Bool.false_eq_true, ite_false, String.append_empty, List.append_nil]
        rw [String.toList_append, h1]
        exact lexSeg_append_cons hdv (by simpa [h1] using lexSeg_assignSp) (by decide)
      | true =>
        have h1 : " __attribute__((unused))".toList = ' ' :: "__attribute__((unused))".toList := rfl
        simp only [ite_true]
        have hda : LexSeg (Print.declareVal ld.ty ld.name ++ " __attribute__((unused))").toList
            (declareValToks ld.ty [.id ld.name.toList] ++ unusedAttrToks) sepAny := by
          rw [String.toList_append, h1]
          exact lexSeg_append_cons hdv (by simpa [h1] using lexSeg_unusedAttr) (by decide)
        exact lexSeg_str_append_any hda lexSeg_assignSp
    have hinit : LexSeg (Print.expr env' ld.init ++ ";\n").toList (exprToks env' ld.init ++ [.p .semi]) sepAny := by
      have hs : ";\n".toList = ';' :: ['\n'] := rfl
      rw [String.toList_append, hs]
      exact lexSeg_append_cons (lexSeg_expr hld.2) (by simpa [hs] using lexSeg_semiNl) (by decide)
    unfold localToks
    simpa [String.append_assoc, List.append_assoc] using
      lexSeg_str_append_any hsp (lexSeg_str_append_any hattr hinit)
  have hbody := lexSeg_stmt (env := env') (ind := 1) hfd.2
  have hcomb := lexSeg_str_append_any hhd (lexSeg_str_append_any hlocs (lexSeg_str_append_any hbody lexSeg_rbNl))
  unfold Print.funDef funDefToks
  dsimp only [toString, env', unused] at hcomb ⊢
  simpa [String.append_assoc, List.append_assoc] using hcomb

def trapProtoToks : List Parse.Tok :=
  [.id Parse.kwNoreturn, .id Parse.kwVoid, .id Parse.kwTrap, .p .lp,
   .id Parse.kwInt, .id Parse.kwCode, .p .rp, .p .semi]

theorem lexSeg_trapProtoText :
    LexSeg "_Noreturn void me_trap(int code);\n\n".toList trapProtoToks sepAny := by
  have h1 : "_Noreturn void me_trap(int code);\n\n".toList =
      ("_Noreturn".toList ++ [' ']) ++ (("void".toList ++ [' ']) ++
      (("me_trap".toList ++ ['(']) ++ (("int".toList ++ [' ']) ++
      ("code".toList ++ (");\n".toList ++ ['\n']))))) := rfl
  rw [h1]; unfold trapProtoToks
  have ha := lexSeg_append_cons (lexSeg_kw (s := "_Noreturn")) lexSeg_sp (by decide)
  have hb := lexSeg_append_cons (lexSeg_kw (s := "void")) lexSeg_sp (by decide)
  have hc := lexSeg_append_cons (lexSeg_kw (s := "me_trap")) lexSeg_lp (by decide)
  have hd := lexSeg_append_cons (lexSeg_kw (s := "int")) lexSeg_sp (by decide)
  have he := lexSeg_append_cons (lexSeg_kw (s := "code")) (lexSeg_append_any lexSeg_rpSemiNl lexSeg_nl) (by decide)
  exact lexSeg_append_any ha (lexSeg_append_any hb (lexSeg_append_any hc (lexSeg_append_any hd he)))

def headerBodyToks (p : Program) : List Parse.Tok :=
  (if p.funs.any (fun fd => Print.Stmt.hasAlloc fd.body) then [.allocInc] else []) ++
  (if Print.usesSpan p then [.spanHdr] else []) ++
  (if p.funs.any (fun fd => Print.Stmt.hasTrap fd.body) then trapProtoToks else []) ++
  p.structs.flatMap structDefToks ++
  p.consts.flatMap constDefToks ++
  p.globals.flatMap globalExternToks ++
  p.ro.flatMap roGlobalExternToks ++
  p.funs.flatMap funProtoToks

theorem lex_headerBody (p : Program) (hpr : PrintableOk p = true) :
    Parse.lex (Parse.headerBody p) = some (headerBodyToks p) := by
  unfold PrintableOk at hpr; simp only [Bool.and_eq_true, List.all_eq_true] at hpr
  apply lexSeg_to_lex
  have h1 : LexSeg (Print.allocInclude p).toList
      (if p.funs.any (fun fd => Print.Stmt.hasAlloc fd.body) then [.allocInc] else []) sepAny := by
    unfold Print.allocInclude; split
    · exact lexSeg_allocInc
    · exact lexSeg_nil sepAny
  have h2 : LexSeg (Print.spanHeader p).toList (if Print.usesSpan p then [.spanHdr] else []) sepAny := by
    unfold Print.spanHeader; split
    · exact lexSeg_spanHdr
    · exact lexSeg_nil sepAny
  have h3 : LexSeg (Print.trapProto p).toList
      (if p.funs.any (fun fd => Print.Stmt.hasTrap fd.body) then trapProtoToks else []) sepAny := by
    unfold Print.trapProto; split
    · exact lexSeg_trapProtoText
    · exact lexSeg_nil sepAny
  have h4 : LexSeg (String.join (p.structs.map (fun sd => Print.structDef sd ++ "\n"))).toList
      (p.structs.flatMap structDefToks) sepAny :=
    lexSeg_join p.structs fun sd hmem => by
      have hs := hpr.1.1.1.1 sd hmem
      exact lexSeg_structDef sd hs.1 (List.all_eq_true.mpr fun fv hfv =>
        Bool.and_eq_true _ _ |>.mpr (hs.2 fv hfv))
  have h5 : LexSeg (String.join (p.consts.map (fun c => Print.constDef c ++ "\n"))).toList
      (p.consts.flatMap constDefToks) sepAny :=
    lexSeg_join p.consts fun c hmem => lexSeg_constDef c (hpr.1.1.1.2 c hmem)
  have h6 : LexSeg (String.join (p.globals.map (fun g => Print.globalExtern g ++ "\n"))).toList
      (p.globals.flatMap globalExternToks) sepAny :=
    lexSeg_join p.globals fun g hmem => by
      have hg := hpr.1.1.2 g hmem
      exact lexSeg_globalExtern g hg.1 hg.2
  have h7 : LexSeg (String.join (p.ro.map (fun g => Print.roGlobalExtern g ++ "\n"))).toList
      (p.ro.flatMap roGlobalExternToks) sepAny :=
    lexSeg_join p.ro fun g hmem => by
      have hg := hpr.1.2 g hmem
      exact lexSeg_roGlobalExtern g hg.1 hg.2
  have h8 : LexSeg (String.intercalate "\n" (p.funs.map Print.funProto)).toList
      (p.funs.flatMap funProtoToks) sepAny :=
    lexSeg_intercalate_nl p.funs fun fd hmem =>
      lexSeg_funProto fd (hpr.2 fd hmem).2
  unfold Parse.headerBody headerBodyToks
  simpa [String.append_assoc, List.append_assoc] using
    lexSeg_str_append_any h1 (lexSeg_str_append_any h2 (lexSeg_str_append_any h3
      (lexSeg_str_append_any h4 (lexSeg_str_append_any h5
        (lexSeg_str_append_any h6 (lexSeg_str_append_any h7 h8))))))

def implBodyToks (ss : List StructDef) (p : Program) : List Parse.Tok :=
  let env : Print.Env := { structs := ss, globals := Wf.allGlobals p.globals p.ro }
  p.globals.flatMap globalExtDefToks ++
  p.ro.flatMap roGlobalExtDefToks ++
  p.funs.flatMap fun fd =>
    let env' := env.forFun fd
    let unused : Ident → Bool := fun x => !(Print.occursId x.toList (Print.stmt env' 1 fd.body).toList)
    funDefToks env unused fd

theorem lex_implBody (ss : List StructDef) (p : Program) (hpr : PrintableOk p = true) :
    Parse.lex (Parse.implBody ss p) = some (implBodyToks ss p) := by
  unfold PrintableOk at hpr; simp only [Bool.and_eq_true, List.all_eq_true] at hpr
  apply lexSeg_to_lex
  have h1 : LexSeg (String.join (p.globals.map (fun g => Print.globalExtDef g ++ "\n"))).toList
      (p.globals.flatMap globalExtDefToks) sepAny :=
    lexSeg_join p.globals fun g hmem => by
      have hg := hpr.1.1.2 g hmem
      exact lexSeg_globalExtDef g hg.1 hg.2
  have h2 : LexSeg (String.join (p.ro.map (fun g => Print.roGlobalExtDef g ++ "\n"))).toList
      (p.ro.flatMap roGlobalExtDefToks) sepAny :=
    lexSeg_join p.ro fun g hmem => by
      have hg := hpr.1.2 g hmem
      exact lexSeg_roGlobalExtDef g hg.1 hg.2
  have h3 : LexSeg (String.intercalate "\n" (p.funs.map fun fd =>
      s!"// --- {fd.name}\n" ++ Print.funDef { structs := ss, globals := Wf.allGlobals p.globals p.ro } fd)).toList
      (p.funs.flatMap fun fd =>
        let env : Print.Env := { structs := ss, globals := Wf.allGlobals p.globals p.ro }
        let env' := env.forFun fd
        let unused : Ident → Bool := fun x => !(Print.occursId x.toList (Print.stmt env' 1 fd.body).toList)
        funDefToks env unused fd) sepAny :=
    lexSeg_intercalate_nl p.funs fun fd hmem => by
      have hfd := (hpr.2 fd hmem).2
      have hnm : identOk fd.name = true := by
        unfold funPrintableOk at hfd; simp only [Bool.and_eq_true] at hfd; exact hfd.1.1.1.1
      have hcm : LexSeg ("//" ++ " --- " ++ fd.name ++ "\n").toList [] sepAny :=
        lexSeg_lineComment (Or.inr rfl) hnm
      have hdef := lexSeg_funDef { structs := ss, globals := Wf.allGlobals p.globals p.ro } fd hfd
      have hcomb := lexSeg_str_append_any hcm hdef
      have heq : "//" ++ " --- " ++ fd.name ++ "\n" = s!"// --- {fd.name}\n" := by
        dsimp only [toString]
        have h1 : "//" ++ " --- " = "// --- " := rfl
        rw [h1]
      rw [heq] at hcomb
      exact hcomb
  unfold Parse.implBody implBodyToks
  simpa [String.append_assoc, List.append_assoc] using
    lexSeg_str_append_any h1 (lexSeg_str_append_any h2 h3)

/-! ## 4. Layer 2: Fuel-Bounded Exact Token-Stream Parsing -/

/-! ### 4A. Declarators, `sizeof`, LValues, Expressions, and Conditions -/

theorem str_toList (s : Ident) : Parse.str s.toList = s := by
  simp [Parse.str]

theorem identOk_not_reserved {s : Ident} (h : identOk s = true) (kw : String)
    (hmem : reservedIdents.contains kw = true := by decide) : s ≠ kw := by
  intro heq; subst heq
  unfold identOk at h
  cases hlist : s.toList with
  | nil => rw [hlist] at h; cases h
  | cons c cs => rw [hlist] at h; simp at h hmem; exact h.2 hmem

theorem identOk_toList_ne {s : Ident} (h : identOk s = true) (kw : String)
    (hmem : reservedIdents.contains kw = true := by decide) : s.toList ≠ kw.toList :=
  fun heq => identOk_not_reserved h kw hmem (String.ext heq)

theorem identOk_scalarKw_none {s : Ident} (h : identOk s = true) :
    Parse.scalarKw s.toList = none := by
  have h1 := identOk_toList_ne h "uint8_t"
  have h2 := identOk_toList_ne h "uint32_t"
  have h3 := identOk_toList_ne h "uint64_t"
  have h4 := identOk_toList_ne h "bool"
  have e1 : "uint8_t".toList = ['u','i','n','t','8','_','t'] := rfl
  have e2 : "uint32_t".toList = ['u','i','n','t','3','2','_','t'] := rfl
  have e3 : "uint64_t".toList = ['u','i','n','t','6','4','_','t'] := rfl
  have e4 : "bool".toList = ['b','o','o','l'] := rfl
  rw [e1] at h1; rw [e2] at h2; rw [e3] at h3; rw [e4] at h4
  cases hsk : Parse.scalarKw s.toList with
  | none => rfl
  | some st =>
    unfold Parse.scalarKw at hsk
    split at hsk <;> simp_all

theorem identOk_csBinOpOf_none {s : Ident} (h : identOk s = true) :
    Parse.csBinOpOf s.toList = none := by
  unfold Parse.csBinOpOf
  have h1 : s.toList ≠ Parse.kwCsSlt := by simpa [Parse.kwCsSlt] using identOk_toList_ne h "cs_slt"
  have h2 : s.toList ≠ Parse.kwCsSle := by simpa [Parse.kwCsSle] using identOk_toList_ne h "cs_sle"
  have h3 : s.toList ≠ Parse.kwCsAddOvf := by simpa [Parse.kwCsAddOvf] using identOk_toList_ne h "cs_add_ovf"
  have h4 : s.toList ≠ Parse.kwCsSubOvf := by simpa [Parse.kwCsSubOvf] using identOk_toList_ne h "cs_sub_ovf"
  have h5 : s.toList ≠ Parse.kwCsMulOvf := by simpa [Parse.kwCsMulOvf] using identOk_toList_ne h "cs_mul_ovf"
  simp [h1, h2, h3, h4, h5]

def baseOfTy : Ty → Ty
  | .scalar s => .scalar s
  | .strct n => .strct n
  | .span => .span
  | .arr t _ => baseOfTy t
  | .ptr t => baseOfTy t

def dclOfTy : Ty → Parse.Dcl → Parse.Dcl
  | .scalar _, d => d
  | .strct _, d => d
  | .span, d => d
  | .arr t k, d => dclOfTy t (.arr d k)
  | .ptr t, d => dclOfTy t (.ptr d)

theorem tyOf_dclOfTy : ∀ (t : Ty) (d : Parse.Dcl),
    Parse.tyOf (baseOfTy t) (dclOfTy t d) = Parse.tyOf t d
  | .scalar _, _ | .strct _, _ | .span, _ => rfl
  | .arr t k, d => by simp [baseOfTy, dclOfTy, tyOf_dclOfTy t (.arr d k), Parse.tyOf]
  | .ptr t, d => by simp [baseOfTy, dclOfTy, tyOf_dclOfTy t (.ptr d), Parse.tyOf]

theorem funOf_dclOfTy : ∀ (isC : Bool) (t : Ty) (d : Parse.Dcl),
    Parse.funOf isC (some (baseOfTy t)) (dclOfTy t d) = Parse.funOf isC (some t) d
  | _, .scalar _, _ | _, .strct _, _ | _, .span, _ => rfl
  | isC, .arr t k, d => by simp [baseOfTy, dclOfTy, funOf_dclOfTy isC t (.arr d k), Parse.funOf]
  | isC, .ptr t, d => by simp [baseOfTy, dclOfTy, funOf_dclOfTy isC t (.ptr d), Parse.funOf]

theorem isFunDcl_dclOfTy : ∀ (t : Ty) (d : Parse.Dcl),
    Parse.isFunDcl (dclOfTy t d) = Parse.isFunDcl d
  | .scalar _, _ | .strct _, _ | .span, _ => rfl
  | .arr t k, d => by simp [dclOfTy, isFunDcl_dclOfTy t (.arr d k), Parse.isFunDcl]
  | .ptr t, d => by simp [dclOfTy, isFunDcl_dclOfTy t (.ptr d), Parse.isFunDcl]

def arrToks : List Nat → List Parse.Tok
  | [] => []
  | k :: ks => [.p .ls, .num k .none, .p .rs] ++ arrToks ks

def wrapArrs : Parse.Dcl → List Nat → Parse.Dcl
  | d, [] => d
  | d, k :: ks => wrapArrs (.arr d k) ks

theorem arrToks_length : ∀ ks : List Nat, (arrToks ks).length = 3 * ks.length
  | [] => rfl
  | _ :: ks => by simp [arrToks, arrToks_length ks]; omega

theorem pSuffix_arrToks : ∀ (ks : List Nat) (n : Nat) (d : Parse.Dcl) (rest : List Parse.Tok),
    ks.length + 1 ≤ n →
    rest.head? ≠ some (.p .ls) →
    rest.head? ≠ some (.p .lp) →
    Parse.pSuffix n d (arrToks ks ++ rest) = some (wrapArrs d ks, rest)
  | [], n, d, rest, hn, hns, hnp => by
    cases n with
    | zero => omega
    | succ k =>
      cases rest with
      | nil => rfl
      | cons t r =>
        unfold arrToks wrapArrs; simp only [List.nil_append]
        unfold Parse.pSuffix
        cases t with
        | id _ | num _ _ | allocInc | spanHdr | roMark => rfl
        | p pk =>
          cases pk with
          | ls => exact absurd rfl hns
          | lp => exact absurd rfl hnp
          | _ => rfl
  | k :: ks, n, d, rest, hn, hns, hnp => by
    cases n with
    | zero => simp at hn
    | succ m =>
      simp only [arrToks, wrapArrs, List.cons_append, List.nil_append, Parse.pSuffix]
      exact pSuffix_arrToks ks m (.arr d k) rest (by simp at hn; omega) hns hnp

def DirectDcl (xt : List Parse.Tok) (d : Parse.Dcl) : Prop :=
  ∀ (n : Nat) (ks : List Nat) (rest : List Parse.Tok),
    4 * (xt.length + 3 * ks.length) + 1 ≤ n →
    rest.head? ≠ some (.p .ls) →
    rest.head? ≠ some (.p .lp) →
    Parse.pDcl n (xt ++ arrToks ks ++ rest) = some (wrapArrs d ks, rest)

def AnyDcl (xt : List Parse.Tok) (d : Parse.Dcl) : Prop :=
  ∀ (n : Nat) (rest : List Parse.Tok),
    4 * xt.length + 1 ≤ n →
    rest.head? ≠ some (.p .ls) →
    rest.head? ≠ some (.p .lp) →
    Parse.pDcl n (xt ++ rest) = some (d, rest)

theorem DirectDcl.toAny {xt d} (h : DirectDcl xt d) : AnyDcl xt d := by
  intro n rest hn hns hnp
  simpa [arrToks, wrapArrs] using h n [] rest (by simpa using hn) hns hnp

theorem directDcl_name (x : Ident) : DirectDcl [.id x.toList] (.name x) := by
  intro n ks rest hn hns hnp
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => simp at hn; omega
    | succ k =>
      simp only [List.cons_append, Parse.pDcl, Parse.pDirect, str_toList]
      exact pSuffix_arrToks ks (k + 1) (.name x) rest (by simp at hn; omega) hns hnp

theorem directDcl_arr {xt d} (h : DirectDcl xt d) (k : Nat) :
    DirectDcl (xt ++ [.p .ls, .num k .none, .p .rs]) (.arr d k) := by
  intro n ks rest hn hns hnp
  have h1 := h n (k :: ks) rest (by simp at hn ⊢; omega) hns hnp
  simpa [arrToks, wrapArrs, List.append_assoc] using h1

theorem directDcl_ptrWrap {xt d} (h : AnyDcl xt d) :
    DirectDcl ([.p .lp, .p .star] ++ xt ++ [.p .rp]) (.ptr d) := by
  intro n ks rest hn hns hnp
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by simp at hn; omega⟩
  have hinner := h (k + 1) (.p .rp :: (arrToks ks ++ rest)) (by simp at hn; omega)
    (by simp) (by simp)
  have hstep1 : Parse.pDcl (k + 2) (.p .star :: (xt ++ .p .rp :: (arrToks ks ++ rest))) =
      some (.ptr d, .p .rp :: (arrToks ks ++ rest)) := by
    unfold Parse.pDcl; dsimp only; rw [hinner]; rfl
  have hstep2 : Parse.pDirect (k + 3) (.p .lp :: .p .star :: (xt ++ .p .rp :: (arrToks ks ++ rest))) =
      some (.ptr d, arrToks ks ++ rest) := by
    unfold Parse.pDirect; dsimp only; rw [hstep1]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  unfold Parse.pDcl
  rw [hstep2]
  exact pSuffix_arrToks ks (k + 3) (.ptr d) rest (by simp at hn; omega) hns hnp

theorem anyDcl_ptr {xt d} (h : AnyDcl xt d) : AnyDcl (.p .star :: xt) (.ptr d) := by
  intro n rest hn hns hnp
  cases n with
  | zero => omega
  | succ k =>
    have hinner := h k rest (by simp at hn; omega) hns hnp
    simp only [List.cons_append, Parse.pDcl, hinner, Option.map_some]

theorem baseTy_scalar (s : ScalarTy) (rest : List Parse.Tok) :
    Parse.baseTy (scalarTyTok s :: rest) = some (some (.scalar s), rest) := by
  cases s <;> rfl

theorem baseTy_strct (n : Ident) (rest : List Parse.Tok) :
    Parse.baseTy (.id Parse.kwStruct :: .id n.toList :: rest) = some (some (.strct n), rest) := by
  have hsp : Parse.kwSpan = ['a','m','c','c','_','s','p','a','n'] := rfl
  simp [Parse.baseTy, Parse.scalarKw, Parse.kwStruct, Parse.kwVoid, hsp, str_toList]

theorem baseTy_span (rest : List Parse.Tok) :
    Parse.baseTy (.id Parse.kwSpan :: rest) = some (some .span, rest) := by
  have hsp : Parse.kwSpan = ['a','m','c','c','_','s','p','a','n'] := rfl
  simp [Parse.baseTy, Parse.scalarKw, hsp, Parse.kwVoid]

theorem cBaseTy_of_baseTy {ts rest : List Parse.Tok} {b : Option Ty}
    (hnc : ts.head? ≠ some (.id Parse.kwConst))
    (hb : Parse.baseTy ts = some (b, rest)) :
    Parse.cBaseTy ts = some ((false, b), rest) := by
  cases ts with
  | nil => cases hb
  | cons t r =>
    cases t with
    | id x =>
      have hne : x ≠ Parse.kwConst := fun heq => hnc (by rw [heq]; rfl)
      simp [Parse.cBaseTy, hne, hb]
    | _ => cases hb

def dclSpec (t : Ty) (xt : List Parse.Tok) (d : Parse.Dcl) : Prop :=
  match t with | .arr _ _ => DirectDcl xt d | _ => AnyDcl xt d

theorem DirectDcl.toSpec {t : Ty} {xt : List Parse.Tok} {d : Parse.Dcl} (h : DirectDcl xt d) :
    dclSpec t xt d := by
  cases t <;> first | exact h | exact h.toAny

theorem declareToks_parse : ∀ (t : Ty) (xt : List Parse.Tok) (d : Parse.Dcl),
    dclSpec t xt d →
    ∀ (n : Nat) (rest : List Parse.Tok),
      4 * (declareToks t xt).length + 1 ≤ n →
      rest.head? ≠ some (.p .ls) →
      rest.head? ≠ some (.p .lp) →
      ∃ r, Parse.baseTy (declareToks t xt ++ rest) = some (some (baseOfTy t), r) ∧
           Parse.pDcl n r = some (dclOfTy t d, rest)
  | .scalar s, xt, d, hdcl, n, rest, hn, hns, hnp => by
    refine ⟨xt ++ rest, baseTy_scalar s _, ?_⟩
    exact hdcl n rest (by simp [declareToks] at hn; omega) hns hnp
  | .strct nm, xt, d, hdcl, n, rest, hn, hns, hnp => by
    refine ⟨xt ++ rest, baseTy_strct nm _, ?_⟩
    exact hdcl n rest (by simp [declareToks] at hn; omega) hns hnp
  | .span, xt, d, hdcl, n, rest, hn, hns, hnp => by
    refine ⟨xt ++ rest, baseTy_span _, ?_⟩
    exact hdcl n rest (by simp [declareToks] at hn; omega) hns hnp
  | .arr t k, xt, d, hdcl, n, rest, hn, hns, hnp => by
    have hd' : DirectDcl (xt ++ [.p .ls, .num k .none, .p .rs]) (.arr d k) := directDcl_arr hdcl k
    unfold declareToks at hn
    simpa [declareToks, baseOfTy, dclOfTy] using
      declareToks_parse t (xt ++ [.p .ls, .num k .none, .p .rs]) (.arr d k) hd'.toSpec n rest hn hns hnp
  | .ptr (.arr t k), xt, d, hdcl, n, rest, hn, hns, hnp => by
    have hd' : DirectDcl ([.p .lp, .p .star] ++ xt ++ [.p .rp]) (.ptr d) := directDcl_ptrWrap hdcl
    have hrec := declareToks_parse (.arr t k) ([.p .lp, .p .star] ++ xt ++ [.p .rp]) (.ptr d) hd'.toSpec n rest
      (by simpa [declareToks] using hn) hns hnp
    simpa [declareToks, baseOfTy, dclOfTy, List.append_assoc] using hrec
  | .ptr (.scalar s), xt, d, hdcl, n, rest, hn, hns, hnp => by
    unfold declareToks at hn
    simpa [declareToks, baseOfTy, dclOfTy] using
      declareToks_parse (.scalar s) (.p .star :: xt) (.ptr d) (anyDcl_ptr hdcl) n rest hn hns hnp
  | .ptr (.strct nm), xt, d, hdcl, n, rest, hn, hns, hnp => by
    unfold declareToks at hn
    simpa [declareToks, baseOfTy, dclOfTy] using
      declareToks_parse (.strct nm) (.p .star :: xt) (.ptr d) (anyDcl_ptr hdcl) n rest hn hns hnp
  | .ptr (.ptr t), xt, d, hdcl, n, rest, hn, hns, hnp => by
    unfold declareToks at hn
    simpa [declareToks, baseOfTy, dclOfTy] using
      declareToks_parse (.ptr t) (.p .star :: xt) (.ptr d) (anyDcl_ptr hdcl) n rest hn hns hnp
  | .ptr .span, xt, d, hdcl, n, rest, hn, hns, hnp => by
    unfold declareToks at hn
    simpa [declareToks, baseOfTy, dclOfTy] using
      declareToks_parse .span (.p .star :: xt) (.ptr d) (anyDcl_ptr hdcl) n rest hn hns hnp

theorem declareToks_head_ne_const : ∀ (t : Ty) (xt : List Parse.Tok),
    (declareToks t xt).head? ≠ some (.id Parse.kwConst)
  | .scalar s, _ => by cases s <;> (simp only [declareToks, scalarTyTok, List.head?_cons]; decide)
  | .strct _, _ => by simp only [declareToks, List.head?_cons]; decide
  | .span, _ => by simp only [declareToks, List.head?_cons]; decide
  | .arr t k, xt => declareToks_head_ne_const t _
  | .ptr (.arr t k), xt => declareToks_head_ne_const (.arr t k) _
  | .ptr (.scalar s), xt => declareToks_head_ne_const (.scalar s) _
  | .ptr (.strct nm), xt => declareToks_head_ne_const (.strct nm) _
  | .ptr (.ptr t), xt => declareToks_head_ne_const (.ptr t) _
  | .ptr .span, xt => declareToks_head_ne_const .span _

theorem declareToks_ne_nil : ∀ (t : Ty) (xt : List Parse.Tok), declareToks t xt ≠ []
  | .scalar _, _ => by simp [declareToks]
  | .strct _, _ => by simp [declareToks]
  | .span, _ => by simp [declareToks]
  | .arr t k, xt => declareToks_ne_nil t _
  | .ptr (.arr t k), xt => declareToks_ne_nil (.arr t k) _
  | .ptr (.scalar s), xt => declareToks_ne_nil (.scalar s) _
  | .ptr (.strct nm), xt => declareToks_ne_nil (.strct nm) _
  | .ptr (.ptr t), xt => declareToks_ne_nil (.ptr t) _
  | .ptr .span, xt => declareToks_ne_nil .span _

theorem declareToks_second_ne_rp : ∀ (t : Ty) (xt : List Parse.Tok),
    xt ≠ [] → xt.head? ≠ some (.p .rp) →
    (declareToks t xt)[1]? ≠ some (.p .rp)
  | .scalar _, xt, hne, hnrp => by cases xt with | nil => exact absurd rfl hne | cons c _ => simpa [declareToks] using hnrp
  | .strct n, _, _, _ => by simp [declareToks]
  | .span, xt, hne, hnrp => by cases xt with | nil => exact absurd rfl hne | cons c _ => simpa [declareToks] using hnrp
  | .arr t k, xt, hne, hnrp => by
    unfold declareToks
    exact declareToks_second_ne_rp t (xt ++ [.p .ls, .num k .none, .p .rs]) (by simp)
      (by cases xt with | nil => exact absurd rfl hne | cons _ _ => simpa using hnrp)
  | .ptr (.arr t k), xt, _, _ => by
    unfold declareToks
    exact declareToks_second_ne_rp (.arr t k) ([.p .lp, .p .star] ++ xt ++ [.p .rp]) (by simp) (by simp)
  | .ptr (.scalar s), xt, _, _ => declareToks_second_ne_rp (.scalar s) (.p .star :: xt) (by simp) (by simp)
  | .ptr (.strct n), xt, _, _ => declareToks_second_ne_rp (.strct n) (.p .star :: xt) (by simp) (by simp)
  | .ptr (.ptr t), xt, _, _ => declareToks_second_ne_rp (.ptr t) (.p .star :: xt) (by simp) (by simp)
  | .ptr .span, xt, _, _ => declareToks_second_ne_rp .span (.p .star :: xt) (by simp) (by simp)

theorem declareValToks_second_ne_rp (vt : ValTy) (x : Ident) (rest : List Parse.Tok) :
    (declareValToks vt [.id x.toList] ++ rest)[1]? ≠ some (.p .rp) := by
  have hget : ∀ (xs : List Parse.Tok), 2 ≤ xs.length → xs[1]? ≠ some (.p .rp) → (xs ++ rest)[1]? ≠ some (.p .rp) := by
    intro xs hlen hne
    cases xs with
    | nil => simp at hlen
    | cons a bs =>
      cases bs with
      | nil => simp at hlen
      | cons b cs => simpa using hne
  have hlenDec : ∀ (t : Ty) (xt : List Parse.Tok), 1 ≤ xt.length → 2 ≤ (declareToks t xt).length := by
    intro t
    induction t with
    | scalar _ | strct _ | span => intro xt h; simp [declareToks]; try omega
    | arr t k ih => intro xt h; unfold declareToks; exact ih _ (by simp)
    | ptr t ih =>
      intro xt h
      cases t with
      | arr t' k => unfold declareToks; exact ih _ (by simp)
      | _ => unfold declareToks; exact ih _ (by simp)
  cases vt with
  | cptr t =>
    have hne := declareToks_ne_nil (.ptr t) [.id x.toList]
    cases hd : declareToks (.ptr t) [.id x.toList] with
    | nil => exact absurd hd hne
    | cons tk tks =>
      have : tk ≠ .p .rp := by
        have hst : Parse.startsTy (declareToks (.ptr t) [.id x.toList] ++ []) = true := by
          have : ∀ (u : Ty) (yt : List Parse.Tok), Parse.startsTy (declareToks u yt) = true := by
            intro u; induction u with
            | scalar s => intro _; cases s <;> rfl
            | strct _ | span => intro _; simp [declareToks, Parse.startsTy]
            | arr u _ ih => intro _; exact ih _
            | ptr u ih => intro _; cases u <;> exact ih _
          simpa using this (.ptr t) [.id x.toList]
        rw [hd] at hst; cases tk with | p _ => cases hst | _ => simp
      simpa [declareValToks, hd] using this
  | scalar s =>
    exact hget _ (hlenDec _ _ (by simp)) (declareToks_second_ne_rp _ _ (by simp) (by simp))
  | ptr t =>
    exact hget _ (hlenDec _ _ (by simp)) (declareToks_second_ne_rp _ _ (by simp) (by simp))
  | span =>
    exact hget _ (hlenDec _ _ (by simp)) (declareToks_second_ne_rp _ _ (by simp) (by simp))

theorem declareValToks_startsTy (vt : ValTy) (xt rest : List Parse.Tok) :
    Parse.startsTy (declareValToks vt xt ++ rest) = true := by
  have hdec : ∀ (t : Ty) (yt : List Parse.Tok), Parse.startsTy (declareToks t yt ++ rest) = true := by
    intro t
    induction t with
    | scalar s => intro yt; cases s <;> rfl
    | strct n => intro yt; simp [declareToks, Parse.startsTy]
    | span => intro yt; simp [declareToks, Parse.startsTy]
    | arr t k ih => intro yt; exact ih _
    | ptr t ih =>
      intro yt
      cases t with
      | arr t' k => exact ih _
      | _ => exact ih _
  cases vt with
  | cptr t => simp [declareValToks, Parse.startsTy]
  | scalar s => exact hdec (.scalar s) xt
  | ptr t => exact hdec (.ptr t) xt
  | span => exact hdec .span xt

def isCptr : ValTy → Bool
  | .cptr _ => true
  | _ => false

theorem declareValToks_parse (vt : ValTy) (xt : List Parse.Tok) (d : Parse.Dcl)
    (hdcl : AnyDcl xt d) (n : Nat) (rest : List Parse.Tok)
    (hn : 4 * (declareValToks vt xt).length + 1 ≤ n)
    (hns : rest.head? ≠ some (.p .ls))
    (hnp : rest.head? ≠ some (.p .lp)) :
    ∃ r, Parse.cBaseTy (declareValToks vt xt ++ rest) = some ((isCptr vt, some (baseOfTy vt.toTy)), r) ∧
         Parse.pDcl n r = some (dclOfTy vt.toTy d, rest) := by
  have hnonC : ∀ (t : Ty), (declareToks t xt ++ rest).head? ≠ some (.id Parse.kwConst) := by
    intro t
    have hne := declareToks_ne_nil t xt
    have hnc := declareToks_head_ne_const t xt
    cases h : declareToks t xt with
    | nil => exact absurd h hne
    | cons c cs => rw [h] at hnc; simpa using hnc
  cases vt with
  | cptr t =>
    obtain ⟨r, hb, hp⟩ := declareToks_parse (.ptr t) xt d hdcl n rest
      (by simp [declareValToks] at hn; omega) hns hnp
    refine ⟨r, ?_, hp⟩
    simp [declareValToks, isCptr, Parse.cBaseTy, hb, ValTy.toTy]
  | scalar s =>
    obtain ⟨r, hb, hp⟩ := declareToks_parse (.scalar s) xt d hdcl n rest hn hns hnp
    exact ⟨r, cBaseTy_of_baseTy (hnonC (.scalar s)) hb, hp⟩
  | ptr t =>
    obtain ⟨r, hb, hp⟩ := declareToks_parse (.ptr t) xt d hdcl n rest hn hns hnp
    exact ⟨r, cBaseTy_of_baseTy (hnonC (.ptr t)) hb, hp⟩
  | span =>
    obtain ⟨r, hb, hp⟩ := declareToks_parse .span xt d hdcl n rest hn hns hnp
    exact ⟨r, cBaseTy_of_baseTy (hnonC .span) hb, hp⟩

theorem toValTy_valTy : ∀ (vt : ValTy),
    Parse.toValTy (isCptr vt) vt.toTy = some vt
  | .scalar _ => rfl
  | .ptr _ => rfl
  | .cptr _ => rfl
  | .span => rfl

def paramDcl (p : Ident × ValTy) : Bool × Ty × Parse.Dcl :=
  (isCptr p.2, baseOfTy p.2.toTy, dclOfTy p.2.toTy (.name p.1))

theorem param_paramDcl (p : Ident × ValTy) : Parse.param (paramDcl p) = some p := by
  simp [Parse.param, paramDcl, tyOf_dclOfTy, Parse.tyOf, toValTy_valTy]

theorem declareValToks_pos (vt : ValTy) (xt : List Parse.Tok) : 1 ≤ (declareValToks vt xt).length := by
  have hdec : ∀ t, 1 ≤ (declareToks t xt).length := fun t => by
    cases h : declareToks t xt with
    | nil => exact absurd h (declareToks_ne_nil t xt)
    | cons _ _ => simp
  cases vt with
  | cptr _ => simp [declareValToks]
  | scalar s => exact hdec (.scalar s)
  | ptr t => exact hdec (.ptr t)
  | span => exact hdec .span

theorem pParams_parse : ∀ (p : Ident × ValTy) (ps : List (Ident × ValTy)) (n : Nat) (rest : List Parse.Tok),
    4 * (intercalateToks [.p .comma] ((p :: ps).map fun q => declareValToks q.2 [.id q.1.toList])).length + 4 ≤ n →
    Parse.pParams n (intercalateToks [.p .comma] ((p :: ps).map fun q => declareValToks q.2 [.id q.1.toList]) ++ .p .rp :: rest) =
      some ((p :: ps).map paramDcl, rest)
  | p, [], n, rest, hn => by
    cases n with
    | zero => omega
    | succ k =>
      simp only [List.map_singleton, intercalateToks] at hn ⊢
      obtain ⟨r, hcb, hp⟩ := declareValToks_parse p.2 [.id p.1.toList] (.name p.1)
        (directDcl_name p.1).toAny k (.p .rp :: rest) (by omega) (by simp) (by simp)
      simp only [Parse.pParams, hcb, hp]
      rfl
  | p, q :: qs, n, rest, hn => by
    cases n with
    | zero => omega
    | succ k =>
      simp only [List.map_cons, intercalateToks, List.append_assoc, List.cons_append, List.nil_append] at hn ⊢
      obtain ⟨r, hcb, hp⟩ := declareValToks_parse p.2 [.id p.1.toList] (.name p.1)
        (directDcl_name p.1).toAny k
        (.p .comma :: (intercalateToks [.p .comma] (declareValToks q.2 [.id q.1.toList] :: qs.map fun x => declareValToks x.2 [.id x.1.toList]) ++ .p .rp :: rest))
        (by simp at hn; omega) (by simp) (by simp)
      have hlenP := declareValToks_pos p.2 [.id p.1.toList]
      have hrec := pParams_parse q qs k rest (by
        simp only [List.map_cons]
        simp only [List.length_append, List.length_cons] at hn
        omega)
      simp only [List.map_cons] at hrec
      simp only [Parse.pParams, hcb, hp, hrec, Option.map_some]
      rfl

theorem directDcl_funInner (fd : FunDef) :
    DirectDcl ([.id fd.name.toList, .p .lp] ++ paramsToks fd.params ++ [.p .rp])
      (.fn (.name fd.name) (fd.params.map paramDcl)) := by
  intro n ks rest hn hns hnp
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by simp at hn; omega⟩
  cases hps : fd.params with
  | nil =>
    simp only [paramsToks, List.map_nil, List.cons_append, List.nil_append,
      Parse.pDcl, Parse.pDirect, Parse.pSuffix, str_toList, ite_true]
    exact pSuffix_arrToks ks (k + 2) (.fn (.name fd.name) []) rest (by simp [paramsToks, hps] at hn; omega) hns hnp
  | cons p ps =>
    simp only [paramsToks, List.append_assoc, List.cons_append, List.nil_append,
      Parse.pDcl, Parse.pDirect, str_toList]
    have hhn : 4 * (intercalateToks [.p .comma] ((p :: ps).map fun q => declareValToks q.2 [.id q.1.toList])).length + 4 ≤ k + 2 := by
      simp only [hps, paramsToks, List.length_append, List.length_cons, List.length_nil] at hn; omega
    have hpp := pParams_parse p ps (k + 2) (arrToks ks ++ rest) hhn
    have hnotIdRp : ∀ v r',
        intercalateToks [.p .comma] ((p :: ps).map fun q => declareValToks q.2 [.id q.1.toList]) ++ .p .rp :: (arrToks ks ++ rest) ≠
        .id v :: .p .rp :: r' := by
      intro v r' heq
      have h2 := declareValToks_second_ne_rp p.2 p.1
        (match ps with
         | [] => .p .rp :: (arrToks ks ++ rest)
         | q :: qs => .p .comma :: (intercalateToks [.p .comma] ((q :: qs).map fun x => declareValToks x.2 [.id x.1.toList]) ++ .p .rp :: (arrToks ks ++ rest)))
      have heq' : declareValToks p.2 [.id p.1.toList] ++
          (match ps with
           | [] => .p .rp :: (arrToks ks ++ rest)
           | q :: qs => .p .comma :: (intercalateToks [.p .comma] ((q :: qs).map fun x => declareValToks x.2 [.id x.1.toList]) ++ .p .rp :: (arrToks ks ++ rest))) =
          .id v :: .p .rp :: r' := by
        cases ps with
        | nil => simpa [intercalateToks] using heq
        | cons q qs => simpa [intercalateToks, List.append_assoc] using heq
      rw [heq'] at h2; exact h2 rfl
    unfold Parse.pSuffix
    split
    · rename_i k' r' heq; cases heq
    · rename_i v r' heq
      injection heq with _ hr
      exact absurd hr (hnotIdRp v r')
    · rename_i r' _ heq
      have hr : r' = intercalateToks [.p .comma] ((p :: ps).map fun q => declareValToks q.2 [.id q.1.toList]) ++ .p .rp :: (arrToks ks ++ rest) := by
        injection heq with _ htl; exact htl.symm
      rw [hr, hpp]
      exact pSuffix_arrToks ks (k + 2) (.fn (.name fd.name) ((p :: ps).map paramDcl)) rest (by simp [paramsToks, hps] at hn; omega) hns hnp
    · rename_i _ _ h3; exact absurd rfl (h3 _)

theorem funSigToks_parse (fd : FunDef) (n : Nat) (rest : List Parse.Tok)
    (hn : 4 * (funSigToks fd).length + 1 ≤ n)
    (hns : rest.head? ≠ some (.p .ls))
    (hnp : rest.head? ≠ some (.p .lp)) :
    ∃ isC b d r,
      Parse.cBaseTy (funSigToks fd ++ rest) = some ((isC, b), r) ∧
      Parse.pDcl n r = some (d, rest) ∧
      Parse.isFunDcl d = true ∧
      Parse.funOf isC b d = some (Parse.FunDef.sig fd) := by
  have hmap : (fd.params.map paramDcl).mapM Parse.param = some fd.params := by
    induction fd.params with
    | nil => rfl
    | cons p ps ih => simp [param_paramDcl, ih]
  cases hret : fd.ret with
  | none =>
    refine ⟨false, none, .fn (.name fd.name) (fd.params.map paramDcl),
      ([.id fd.name.toList, .p .lp] ++ paramsToks fd.params ++ [.p .rp]) ++ rest, ?_, ?_, rfl, ?_⟩
    · simp [funSigToks, hret, Parse.cBaseTy, Parse.baseTy, Parse.scalarKw, Parse.kwConst, Parse.kwVoid, List.append_assoc]
    · exact (directDcl_funInner fd).toAny n rest (by simp [funSigToks, hret] at hn ⊢; omega) hns hnp
    · simp [Parse.funOf, hmap, Parse.FunDef.sig, hret]
  | some vt =>
    have hn' : 4 * (declareValToks vt ([.id fd.name.toList, .p .lp] ++ paramsToks fd.params ++ [.p .rp])).length + 1 ≤ n := by
      simpa [funSigToks, hret] using hn
    obtain ⟨r, hcb, hp⟩ := declareValToks_parse vt _ _ (directDcl_funInner fd).toAny n rest hn' hns hnp
    refine ⟨isCptr vt, some (baseOfTy vt.toTy), dclOfTy vt.toTy (.fn (.name fd.name) (fd.params.map paramDcl)), r, ?_, hp, ?_, ?_⟩
    · simpa [funSigToks, hret] using hcb
    · rw [isFunDcl_dclOfTy]; rfl
    · rw [funOf_dclOfTy]; simp [Parse.funOf, hmap, toValTy_valTy, Parse.FunDef.sig, hret]

/-! ### `sizeof(T)` Parsing -/

def wrapPtrs : Nat → Ty → Ty
  | 0, t => t
  | k + 1, t => wrapPtrs k (.ptr t)

theorem pStars_replicate : ∀ (k n : Nat) (b : Ty) (rest : List Parse.Tok),
    k + 1 ≤ n → rest.head? ≠ some (.p .star) →
    Parse.pStars n b (List.replicate k (.p .star) ++ rest) = some (wrapPtrs k b, rest)
  | 0, n, b, rest, hn, hns => by
    cases n with
    | zero => omega
    | succ m =>
      cases rest with
      | nil => rfl
      | cons t r =>
        simp only [List.replicate_zero, List.nil_append, wrapPtrs, Parse.pStars]
        cases t with
        | p pk => cases pk <;> first | exact absurd rfl hns | rfl
        | _ => rfl
  | k + 1, n, b, rest, hn, hns => by
    cases n with
    | zero => omega
    | succ m =>
      simp only [List.replicate_succ, List.cons_append, wrapPtrs, Parse.pStars]
      exact pStars_replicate k m (.ptr b) rest (by omega) hns

theorem pSizeof_aux : ∀ (stars : Nat) (t : Ty) (rest : List Parse.Tok),
    noArrTy t = true →
    ∃ b r,
      Parse.baseTy (tyNameToksAux stars t ++ .p .rp :: rest) = some (some b, r) ∧
      Parse.pStars (r.length + 1) b r = some (wrapPtrs stars t, .p .rp :: rest)
  | stars, .scalar s, rest, _ => by
    refine ⟨.scalar s, List.replicate stars (.p .star) ++ .p .rp :: rest, ?_, ?_⟩
    · simpa [tyNameToksAux] using baseTy_scalar s _
    · exact pStars_replicate stars _ (.scalar s) (.p .rp :: rest) (by simp) (by simp)
  | stars, .strct n, rest, _ => by
    refine ⟨.strct n, List.replicate stars (.p .star) ++ .p .rp :: rest, ?_, ?_⟩
    · simpa [tyNameToksAux] using baseTy_strct n _
    · exact pStars_replicate stars _ (.strct n) (.p .rp :: rest) (by simp) (by simp)
  | stars, .span, rest, _ => by
    refine ⟨.span, List.replicate stars (.p .star) ++ .p .rp :: rest, ?_, ?_⟩
    · simpa [tyNameToksAux] using baseTy_span _
    · exact pStars_replicate stars _ .span (.p .rp :: rest) (by simp) (by simp)
  | stars, .ptr t, rest, hna => by
    simpa [tyNameToksAux, wrapPtrs] using pSizeof_aux (stars + 1) t rest hna
  | _, .arr _ _, _, hna => by cases hna

theorem pSizeof_parse {t : Ty} (hna : noArrTy t = true) (rest : List Parse.Tok) :
    Parse.pSizeof ([.id Parse.kwSizeof, .p .lp] ++ tyNameToks t ++ .p .rp :: rest) = some (t, rest) := by
  obtain ⟨b, r, hb, hs⟩ := pSizeof_aux 0 t rest hna
  simp only [List.cons_append, List.nil_append, Parse.pSizeof, ite_true, tyNameToks, hb, hs, wrapPtrs]

/-! ### LValues, Expressions, Args, and Conditions -/

def toPLVal : LVal → Parse.PLVal
  | .var x => .name x
  | .glob g => .name g
  | .deref p => .deref p
  | .fld (.deref p) f => .arrow p f
  | .fld l f => .fld (toPLVal l) f
  | .idx l i => .idx (toPLVal l) i

def exprEndTok : Option Parse.Tok → Bool
  | some (.p .dot) | some (.p .ls) | some (.p .arrow) | some (.p .lp) => false
  | _ => true

theorem pIndex_parse (i : Index) (rest : List Parse.Tok) :
    Parse.pIndex (indexTok i :: rest) = some (i, rest) := by
  cases i <;> simp [indexTok, Parse.pIndex, str_toList]

theorem pPost_stop {n : Nat} {pl : Parse.PLVal} {rest : List Parse.Tok}
    (hn : 1 ≤ n) (hend : exprEndTok rest.head? = true) :
    Parse.pPost n pl rest = some (pl, rest) := by
  cases n with
  | zero => omega
  | succ k =>
    cases rest with
    | nil => rfl
    | cons t r =>
      unfold Parse.pPost
      cases t with
      | p pk =>
        cases pk with
        | dot => cases hend
        | ls => cases hend
        | _ => rfl
      | _ => rfl

/-- Generalized `pLVal` invariant: any base `LVal` followed by postfix chain `(postToks, postFn)`. -/
def postToks : List (Sum Ident Index) → List Parse.Tok
  | [] => []
  | .inl f :: ps => [.p .dot, .id f.toList] ++ postToks ps
  | .inr i :: ps => [.p .ls, indexTok i, .p .rs] ++ postToks ps

def applyPosts : Parse.PLVal → List (Sum Ident Index) → Parse.PLVal
  | l, [] => l
  | l, .inl f :: ps => applyPosts (.fld l f) ps
  | l, .inr i :: ps => applyPosts (.idx l i) ps

theorem pPost_chain : ∀ (ps : List (Sum Ident Index)) (n : Nat) (l : Parse.PLVal) (rest : List Parse.Tok),
    (postToks ps).length + 1 ≤ n →
    exprEndTok rest.head? = true →
    Parse.pPost n l (postToks ps ++ rest) = some (applyPosts l ps, rest)
  | [], n, l, rest, hn, hend => pPost_stop hn hend
  | .inl f :: ps, n, l, rest, hn, hend => by
    cases n with
    | zero => omega
    | succ k =>
      simp only [postToks, applyPosts, List.cons_append, List.nil_append, Parse.pPost, str_toList]
      exact pPost_chain ps k (.fld l f) rest (by simp [postToks] at hn; omega) hend
  | .inr i :: ps, n, l, rest, hn, hend => by
    cases n with
    | zero => omega
    | succ k =>
      simp only [postToks, applyPosts, List.cons_append, List.nil_append, Parse.pPost, pIndex_parse]
      exact pPost_chain ps k (.idx l i) rest (by simp [postToks] at hn; omega) hend

theorem pLVal_chain : ∀ (l : LVal) (ps : List (Sum Ident Index)) (n : Nat) (rest : List Parse.Tok),
    (lvalToks l).length + (postToks ps).length + 1 ≤ n →
    exprEndTok rest.head? = true →
    Parse.pLVal n (lvalToks l ++ postToks ps ++ rest) = some (applyPosts (toPLVal l) ps, rest)
  | .var x, ps, n, rest, hn, hend => by
    have hnotArrow : (postToks ps ++ rest).head? ≠ some (.p .arrow) := by
      cases ps with
      | nil => cases rest with | nil => simp [postToks] | cons t r => intro h; rw [show t = .p .arrow by simpa [postToks] using h] at hend; cases hend
      | cons p _ => cases p <;> simp [postToks]
    unfold lvalToks toPLVal Parse.pLVal
    simp only [List.cons_append, List.nil_append]
    split
    · rename_i x' f r' heq
      injection heq with _ h2
      have : (postToks ps ++ rest).head? = some (.p .arrow) := by rw [h2]; rfl
      exact absurd this hnotArrow
    · rename_i x' r' _ heq
      injection heq with hx hr
      injection hx with hx'
      rw [← hx', ← hr, str_toList]
      exact pPost_chain ps n (.name x) rest (by simp [lvalToks] at hn; omega) hend
    · rename_i p r' heq; cases heq
    · rename_i _ _ h2 _; exact absurd rfl (h2 _ _)
  | .glob g, ps, n, rest, hn, hend => by
    have hnotArrow : (postToks ps ++ rest).head? ≠ some (.p .arrow) := by
      cases ps with
      | nil => cases rest with | nil => simp [postToks] | cons t r => intro h; rw [show t = .p .arrow by simpa [postToks] using h] at hend; cases hend
      | cons p _ => cases p <;> simp [postToks]
    unfold lvalToks toPLVal Parse.pLVal
    simp only [List.cons_append, List.nil_append]
    split
    · rename_i x' f r' heq
      injection heq with _ h2
      have : (postToks ps ++ rest).head? = some (.p .arrow) := by rw [h2]; rfl
      exact absurd this hnotArrow
    · rename_i x' r' _ heq
      injection heq with hx hr
      injection hx with hx'
      rw [← hx', ← hr, str_toList]
      exact pPost_chain ps n (.name g) rest (by simp [lvalToks] at hn; omega) hend
    · rename_i p r' heq; cases heq
    · rename_i _ _ h2 _; exact absurd rfl (h2 _ _)
  | .deref p, ps, n, rest, hn, hend => by
    simp only [lvalToks, toPLVal, List.cons_append, List.nil_append, Parse.pLVal, str_toList]
    exact pPost_chain ps n (.deref p) rest (by simp [lvalToks] at hn; omega) hend
  | .fld (.deref p) f, ps, n, rest, hn, hend => by
    simp only [lvalToks, toPLVal, List.cons_append, List.nil_append, Parse.pLVal, str_toList]
    exact pPost_chain ps n (.arrow p f) rest (by simp [lvalToks] at hn; omega) hend
  | .fld (.var x) f, ps, n, rest, hn, hend => by
    simpa [lvalToks, toPLVal, postToks, applyPosts, List.append_assoc] using
      pLVal_chain (.var x) (.inl f :: ps) n rest (by simp [lvalToks, postToks] at hn ⊢; omega) hend
  | .fld (.glob g) f, ps, n, rest, hn, hend => by
    simpa [lvalToks, toPLVal, postToks, applyPosts, List.append_assoc] using
      pLVal_chain (.glob g) (.inl f :: ps) n rest (by simp [lvalToks, postToks] at hn ⊢; omega) hend
  | .fld (.fld l f') f, ps, n, rest, hn, hend => by
    simpa [lvalToks, toPLVal, postToks, applyPosts, List.append_assoc] using
      pLVal_chain (.fld l f') (.inl f :: ps) n rest (by simp [lvalToks, postToks] at hn ⊢; omega) hend
  | .fld (.idx l i) f, ps, n, rest, hn, hend => by
    simpa [lvalToks, toPLVal, postToks, applyPosts, List.append_assoc] using
      pLVal_chain (.idx l i) (.inl f :: ps) n rest (by simp [lvalToks, postToks] at hn ⊢; omega) hend
  | .idx l i, ps, n, rest, hn, hend => by
    simpa [lvalToks, toPLVal, postToks, applyPosts, List.append_assoc] using
      pLVal_chain l (.inr i :: ps) n rest (by simp [lvalToks, postToks] at hn ⊢; omega) hend

theorem pLVal_parse (l : LVal) (n : Nat) (rest : List Parse.Tok)
    (hn : (lvalToks l).length + 1 ≤ n)
    (hend : exprEndTok rest.head? = true) :
    Parse.pLVal n (lvalToks l ++ rest) = some (toPLVal l, rest) := by
  simpa [postToks, applyPosts] using pLVal_chain l [] n rest (by simpa [postToks] using hn) hend

def toPExpr (env : Print.Env) : Expr → Parse.PExpr
  | .lit (.u8 v) => .numU v.toNat
  | .lit (.u32 v) => .numU v.toNat
  | .lit (.u64 v) => .numULL v.toNat
  | .lit (.bool b) => .bool b
  | .rd l => .rd (toPLVal l)
  | .un .isNeg e => .un .isNeg (toPExpr env e)
  | .un o e =>
    let pe := .un o (toPExpr env e)
    if Print.wrapU8 env (.un o e) then .cast .u8 pe else pe
  | .bin o a b =>
    let pe := .bin o (toPExpr env a) (toPExpr env b)
    if Print.wrapU8 env (.bin o a b) then .cast .u8 pe else pe
  | .cast t e => .cast t (toPExpr env e)
  | .addr l => .addr (toPLVal l)
  | .cond c a b => .cond (toPExpr env c) (toPExpr env a) (toPExpr env b)
  | .null _ => .null
  | .spanOf l o n => .spanOf (toPLVal l) (toPExpr env o) (toPExpr env n)
  | .spanLen e => .spanLen (toPExpr env e)
  | .spanAt e i => .spanAt (toPExpr env e) (toPExpr env i)
  | .spanSub e o n => .spanSub (toPExpr env e) (toPExpr env o) (toPExpr env n)

theorem binOpOf_binOpPunct {o : BinOp} (ho : Print.isParenBin o = true) :
    Parse.binOpOf (binOpPunct o) = some o := by
  cases o <;> first | exact absurd ho (by decide) | rfl

theorem lvalToks_head_ok {scope : List Ident} : ∀ {l : LVal},
    lvalPrintableOk scope l = true →
    (∃ x r, lvalToks l = .id x.toList :: r ∧ identOk x = true ∧ r.head? ≠ some (.p .lp)) ∨
    (∃ p r, lvalToks l = .p .lp :: .p .star :: .id p.toList :: .p .rp :: r ∧ identOk p = true)
  | .var x, h => Or.inl ⟨x, [], rfl, h, by simp⟩
  | .glob g, h => by unfold lvalPrintableOk at h; simp only [Bool.and_eq_true] at h; exact Or.inl ⟨g, [], rfl, h.1, by simp⟩
  | .deref p, h => Or.inr ⟨p, [], rfl, h⟩
  | .fld (.deref p) f, h => by unfold lvalPrintableOk at h; simp only [Bool.and_eq_true] at h; exact Or.inl ⟨p, _, rfl, h.1, by simp⟩
  | .fld (.var x) f, h => by unfold lvalPrintableOk at h; simp only [Bool.and_eq_true] at h; exact Or.inl ⟨x, _, rfl, h.1, by simp⟩
  | .fld (.glob g) f, h => by
    unfold lvalPrintableOk at h; simp only [Bool.and_eq_true] at h
    have hg := h.1; unfold lvalPrintableOk at hg; simp only [Bool.and_eq_true] at hg
    exact Or.inl ⟨g, _, rfl, hg.1, by simp⟩
  | .fld (.fld l f') f, h => by
    unfold lvalPrintableOk at h; simp only [Bool.and_eq_true] at h
    rcases lvalToks_head_ok h.1 with ⟨x, r, heq, hx, hnlp⟩ | ⟨p, r, heq, hp⟩
    · exact Or.inl ⟨x, r ++ [.p .dot, .id f.toList], by unfold lvalToks; rw [heq]; rfl, hx,
        by cases r with | nil => simp | cons _ _ => simpa using hnlp⟩
    · exact Or.inr ⟨p, r ++ [.p .dot, .id f.toList], by unfold lvalToks; rw [heq]; rfl, hp⟩
  | .fld (.idx l i) f, h => by
    unfold lvalPrintableOk at h; simp only [Bool.and_eq_true] at h
    rcases lvalToks_head_ok h.1 with ⟨x, r, heq, hx, hnlp⟩ | ⟨p, r, heq, hp⟩
    · exact Or.inl ⟨x, r ++ [.p .dot, .id f.toList], by unfold lvalToks; rw [heq]; rfl, hx,
        by cases r with | nil => simp | cons _ _ => simpa using hnlp⟩
    · exact Or.inr ⟨p, r ++ [.p .dot, .id f.toList], by unfold lvalToks; rw [heq]; rfl, hp⟩
  | .idx l i, h => by
    unfold lvalPrintableOk at h; simp only [Bool.and_eq_true] at h
    rcases lvalToks_head_ok h.1 with ⟨x, r, heq, hx, hnlp⟩ | ⟨p, r, heq, hp⟩
    · exact Or.inl ⟨x, r ++ [.p .ls, indexTok i, .p .rs], by unfold lvalToks; rw [heq]; rfl, hx,
        by cases r with | nil => simp | cons _ _ => simpa using hnlp⟩
    · exact Or.inr ⟨p, r ++ [.p .ls, indexTok i, .p .rs], by unfold lvalToks; rw [heq]; rfl, hp⟩

theorem lvalToks_pos : ∀ (l : LVal), 1 ≤ (lvalToks l).length
  | .var _ | .glob _ | .deref _ => by simp [lvalToks]
  | .fld (.deref _) _ | .fld (.var _) _ | .fld (.glob _) _ | .fld (.fld _ _) _ | .fld (.idx _ _) _ => by simp [lvalToks]
  | .idx _ _ => by simp [lvalToks]

theorem exprToks_pos : ∀ (env : Print.Env) (e : Expr), 1 ≤ (exprToks env e).length
  | _, .lit _ => by simp [exprToks]
  | _, .rd l => lvalToks_pos l
  | _, .un .isNeg _ => by simp [exprToks]
  | env, .un .lnot _ => by dsimp [exprToks]; split <;> (simp [u8CastToks]; try omega)
  | env, .un .bnot _ => by dsimp [exprToks]; split <;> (simp [u8CastToks]; try omega)
  | env, .bin o _ _ => by
    cases o with
    | slt | sle | addOvf | subOvf | mulOvf => simp [exprToks]
    | _ => dsimp [exprToks]; split <;> (simp [u8CastToks]; try omega)
  | _, .cast _ _ => by simp [exprToks]
  | _, .addr _ => by simp [exprToks]
  | _, .cond _ _ _ => by simp [exprToks]
  | _, .null _ => by simp [exprToks]
  | _, .spanOf _ _ _ => by simp [exprToks]
  | _, .spanLen _ => by simp [exprToks]
  | _, .spanAt _ _ => by simp [exprToks]
  | _, .spanSub _ _ _ => by simp [exprToks]

theorem exprToks_ne_lp_id (env : Print.Env) (e : Expr) (t : List Char) :
    exprToks env e ≠ [.p .lp, .id t] := by
  intro h
  have hlen : (exprToks env e).length = 2 := by rw [h]; rfl
  cases e with
  | lit l => cases l <;> simp [exprToks, litTok] at h
  | rd l =>
    have : ∀ l', lvalToks l' ≠ [.p .lp, .id t] := by
      intro l'
      cases l' with
      | var _ | glob _ | deref _ => simp [lvalToks]
      | fld a b =>
        cases a with
        | deref _ => simp [lvalToks]
        | var _ | glob _ => simp [lvalToks]
        | fld l'' f' =>
          intro hc
          have hpos := lvalToks_pos (.fld l'' f')
          have hlen2 : (lvalToks (.fld l'' f')).length + 2 = 2 := by
            have := congrArg List.length hc; unfold lvalToks at this; simpa using this
          omega
        | idx l'' i' =>
          intro hc
          have hpos := lvalToks_pos (.idx l'' i')
          have hlen2 : (lvalToks (.idx l'' i')).length + 2 = 2 := by
            have := congrArg List.length hc; unfold lvalToks at this; simpa using this
          omega
      | idx a i =>
        intro hc
        have hlen2 : (lvalToks (.idx a i)).length = 2 := by rw [hc]; rfl
        simp [lvalToks] at hlen2
    exact this l h
  | un o e' =>
    cases o with
    | isNeg => simp [exprToks] at h
    | lnot | bnot =>
      dsimp only [exprToks] at hlen; split at hlen
      · simp [u8CastToks] at hlen
      · have := exprToks_pos env e'; simp at hlen; try omega
  | bin o a b =>
    cases o with
    | slt | sle | addOvf | subOvf | mulOvf => simp [exprToks] at h
    | _ =>
      dsimp only [exprToks] at hlen; split at hlen
      · simp [u8CastToks] at hlen
      · have := exprToks_pos env a; have := exprToks_pos env b; simp at hlen; try omega
  | cast _ e' => have := exprToks_pos env e'; simp [exprToks] at hlen
  | addr l => have := lvalToks_pos l; simp [exprToks] at hlen
  | cond c _ _ => have := exprToks_pos env c; simp [exprToks] at hlen; omega
  | null _ => simp [exprToks] at h
  | spanOf _ _ _ | spanSub _ _ _ => simp [exprToks] at h
  | spanLen e' => have := exprToks_pos env e'; simp [exprToks] at hlen
  | spanAt e' _ => have := exprToks_pos env e'; simp [exprToks] at hlen; omega

theorem exprToks_not_special_head {scope : List Ident} {env : Print.Env} : ∀ {k : Bool} {e : Expr},
    exprPrintableOk scope k e = true →
    (exprToks env e).head? ≠ some (.p .star) ∧
    (exprToks env e).head? ≠ some (.p .bang) ∧
    (exprToks env e).head? ≠ some (.p .tilde) ∧
    (exprToks env e).head? ≠ some (.p .amp) ∧
    (∀ t, (exprToks env e).head? = some (.id t) → Parse.scalarKw t = none) ∧
    (∀ t r, exprToks env e = .p .lp :: .id t :: .p .rp :: r → Parse.scalarKw t = none)
  | _, .lit l, _ => by
    cases l with
    | u8 _ | u32 _ | u64 _ => simp [exprToks, litTok]
    | bool b =>
      cases b <;>
      · simp only [exprToks, litTok, List.head?_cons]
        exact ⟨by simp, by simp, by simp, by simp,
          (fun t ht => by cases ht; rfl), (fun _ _ hc => by cases hc)⟩
  | _, .rd l, h => by
    rcases lvalToks_head_ok h with ⟨x, r, heq, hx, _⟩ | ⟨p, r, heq, hp⟩
    · simp only [exprToks, heq, List.head?_cons]
      exact ⟨by simp, by simp, by simp, by simp,
        (fun t ht => by cases ht; exact identOk_scalarKw_none hx),
        (fun _ _ hc => by cases hc)⟩
    · simp only [exprToks, heq, List.head?_cons]
      exact ⟨by simp, by simp, by simp, by simp,
        (fun _ hc => by cases hc),
        (fun _ _ hc => by cases hc)⟩
  | _, .un .isNeg _, _ => by
    simp only [exprToks, List.cons_append, List.head?_cons]
    exact ⟨by decide, by decide, by decide, by decide,
      (fun t ht => by cases ht; rfl), (fun _ _ hc => by cases hc)⟩
  | _, .un .lnot _, _ => by
    dsimp only [exprToks]; split
    · simp [u8CastToks]
    · simp
  | _, .un .bnot _, _ => by
    dsimp only [exprToks]; split
    · simp [u8CastToks]
    · simp
  | _, .bin o a b, h => by
    have ha : ∃ ka, exprPrintableOk scope ka a = true := by
      unfold exprPrintableOk at h
      split at h
      · simp only [Bool.and_eq_true] at h; exact ⟨true, h.1⟩
      · split at h
        · simp only [Bool.and_eq_true] at h; exact ⟨true, h.2⟩
        · simp only [Bool.and_eq_true] at h; exact ⟨_, h.1⟩
    rcases ha with ⟨ka, ha⟩
    have iha := exprToks_not_special_head (env := env) ha
    cases o with
    | slt | sle | addOvf | subOvf | mulOvf =>
      simp only [exprToks, List.cons_append, List.head?_cons]
      exact ⟨by decide, by decide, by decide, by decide,
        (fun t ht => by cases ht; rfl), (fun _ _ hc => by cases hc)⟩
    | add | sub | mul | band | bor | bxor | eq | ne | lt | le | land | lor | div | mod | shr | shl =>
      dsimp only [exprToks]; split
      · simp [u8CastToks]
      · refine ⟨by simp, by simp, by simp, by simp, by simp, ?_⟩
        intro t r hEq
        cases hta : exprToks env a with
        | nil => simp [hta] at hEq
        | cons tk tks =>
          simp [hta] at hEq
          have : tk = .id t := hEq.1
          subst this
          exact iha.2.2.2.2.1 t (by simp [hta])
  | _, .cast _ _, _ => by simp [exprToks]
  | _, .addr _, _ => by simp [exprToks]
  | _, .cond c _ _, h => by
    unfold exprPrintableOk at h; simp only [Bool.and_eq_true] at h
    have ihc := exprToks_not_special_head (env := env) h.1
    refine ⟨by simp [exprToks], by simp [exprToks], by simp [exprToks], by simp [exprToks], by simp [exprToks], ?_⟩
    intro t r hEq
    cases htc : exprToks env c with
    | nil => simp [exprToks, htc] at hEq
    | cons tk tks =>
      simp [exprToks, htc] at hEq
      have : tk = .id t := hEq.1
      subst this
      exact ihc.2.2.2.2.1 t (by simp [htc])
  | _, .null _, _ => by
    simp only [exprToks, List.head?_cons]
    exact ⟨by decide, by decide, by decide, by decide,
      (fun t ht => by cases ht; rfl), (fun _ _ hc => by cases hc)⟩
  | _, .spanOf _ _ _, _ => by
    simp only [exprToks, List.cons_append, List.head?_cons]
    exact ⟨by decide, by decide, by decide, by decide,
      (fun t ht => by cases ht; rfl), (fun _ _ hc => by cases hc)⟩
  | _, .spanLen e, h => by
    unfold exprPrintableOk at h
    have ihe := exprToks_not_special_head (env := env) h
    refine ⟨by simp [exprToks], by simp [exprToks], by simp [exprToks], by simp [exprToks], by simp [exprToks], ?_⟩
    intro t r hEq
    cases hte : exprToks env e with
    | nil => simp [exprToks, hte] at hEq
    | cons tk tks =>
      simp [exprToks, hte] at hEq
      have : tk = .id t := hEq.1
      subst this
      exact ihe.2.2.2.2.1 t (by simp [hte])
  | _, .spanAt e _, h => by
    unfold exprPrintableOk at h; simp only [Bool.and_eq_true] at h
    have ihe := exprToks_not_special_head (env := env) h.1
    refine ⟨by simp [exprToks], by simp [exprToks], by simp [exprToks], by simp [exprToks], by simp [exprToks], ?_⟩
    intro t r hEq
    cases hte : exprToks env e with
    | nil => simp [exprToks, hte] at hEq
    | cons tk tks =>
      simp [exprToks, hte] at hEq
      have : tk = .id t := hEq.1
      subst this
      exact ihe.2.2.2.2.1 t (by simp [hte])
  | _, .spanSub _ _ _, _ => by
    simp only [exprToks, List.cons_append, List.head?_cons]
    exact ⟨by decide, by decide, by decide, by decide,
      (fun t ht => by cases ht; rfl), (fun _ _ hc => by cases hc)⟩

theorem pExpr_wrapU8_helper {ts rest : List Parse.Tok} {pe : Parse.PExpr} {n : Nat}
    (hts : Parse.pExpr n (ts ++ .p .rp :: rest) = some (pe, .p .rp :: rest))
    (hend : exprEndTok rest.head? = true) :
    Parse.pExpr (n + 1) (u8CastToks ts ++ rest) = some (.cast .u8 pe, rest) := by
  simp only [u8CastToks, List.append_assoc, List.cons_append, List.nil_append, Parse.pExpr,
    Parse.scalarKw, hts, Option.map_some]
  cases rest with
  | nil => rfl
  | cons t r =>
    cases t with
    | p pk =>
      cases pk with
      | dot => cases hend
      | _ => rfl
    | _ => rfl

theorem pExpr_id_nonLp {k : Nat} {x : List Char} {xs : List Parse.Tok}
    (hnlp : xs.head? ≠ some (.p .lp)) :
    Parse.pExpr (k + 1) (.id x :: xs) =
      if x = Parse.kwTrue then some (.bool true, xs)
      else if x = Parse.kwFalse then some (.bool false, xs)
      else if x = Parse.kwNull then some (.null, xs)
      else (Parse.pLVal k (.id x :: xs)).map fun (l, r) => (.rd l, r) := by
  cases xs with
  | nil => rfl
  | cons t r =>
    cases t with
    | p pk => cases pk with | lp => exact absurd rfl hnlp | _ => rfl
    | _ => rfl

theorem pExpr_lp_general {k : Nat} {xs : List Parse.Tok}
    (h1 : xs.head? ≠ some (.p .star))
    (h2 : xs.head? ≠ some (.p .bang))
    (h3 : xs.head? ≠ some (.p .tilde))
    (h4 : xs.head? ≠ some (.p .amp))
    (h5 : ∀ t r', xs = .p .lp :: .id t :: .p .rp :: r' → Parse.scalarKw t = none) :
    Parse.pExpr (k + 1) (.p .lp :: xs) =
      match ((match Parse.pExpr k xs with
        | some (a, .p .qmark :: r) => match Parse.pExpr k r with
          | some (b, .p .colon :: r) => (Parse.pExpr k r).map fun (c, r) => (Parse.PExpr.cond a b c, r)
          | _ => none
        | some (a, .p .rp :: r) => some (a, .p .rp :: r)
        | some (a, .p o :: r) => match Parse.binOpOf o with
          | some op => (Parse.pExpr k r).map fun (b, r) => (Parse.PExpr.bin op a b, r)
          | none => none
        | _ => none) : Option (Parse.PExpr × List Parse.Tok)) with
      | some (e, .p .rp :: .p .dot :: .id ['n'] :: r) => some (Parse.PExpr.spanLen e, r)
      | some (e, .p .rp :: .p .dot :: .id ['p'] :: .p .ls :: r) => match Parse.pExpr k r with
        | some (i, .p .rs :: r) => some (Parse.PExpr.spanAt e i, r)
        | _ => none
      | some (e, .p .rp :: r) => some (e, r)
      | _ => none := by
  cases xs with
  | nil => rfl
  | cons t r =>
    cases t with
    | p pk =>
      cases pk with
      | star => exact absurd rfl h1
      | bang => exact absurd rfl h2
      | tilde => exact absurd rfl h3
      | amp => exact absurd rfl h4
      | lp =>
        cases r with
        | nil => rfl
        | cons t2 r2 =>
          cases t2 with
          | id s =>
            cases r2 with
            | nil => rfl
            | cons t3 r3 =>
              cases t3 with
              | p pk3 =>
                cases pk3 with
                | rp =>
                  have hsk := h5 s r3 rfl
                  conv => lhs; unfold Parse.pExpr
                  dsimp only
                  rw [hsk]; rfl
                | _ => rfl
              | _ => rfl
          | _ => rfl
      | _ => rfl
    | _ => rfl

theorem pExpr_finish_rp {k : Nat} {pe : Parse.PExpr} {rest : List Parse.Tok}
    (hend : exprEndTok rest.head? = true) :
    (match (some (pe, .p .rp :: rest) : Option (Parse.PExpr × List Parse.Tok)) with
     | some (e, .p .rp :: .p .dot :: .id ['n'] :: r) => some (Parse.PExpr.spanLen e, r)
     | some (e, .p .rp :: .p .dot :: .id ['p'] :: .p .ls :: r) => match Parse.pExpr k r with
       | some (i, .p .rs :: r) => some (Parse.PExpr.spanAt e i, r)
       | _ => none
     | some (e, .p .rp :: r) => some (e, r)
     | _ => none) = some (pe, rest) := by
  cases rest with
  | nil => rfl
  | cons t r =>
    cases t with
    | p pk =>
      cases pk with
      | dot => cases hend
      | _ => rfl
    | _ => rfl

theorem pExpr_parse {scope : List Ident} {env : Print.Env} : ∀ {k : Bool} {e : Expr},
    exprPrintableOk scope k e = true → ∀ (n : Nat) (rest : List Parse.Tok),
    4 * (exprToks env e).length ≤ n →
    exprEndTok rest.head? = true →
    Parse.pExpr n (exprToks env e ++ rest) = some (toPExpr env e, rest)
  | _, .lit l, _, n, rest, hn, hend => by
    cases n with
    | zero => simp [exprToks] at hn
    | succ m =>
      cases l with
      | u8 v => rfl
      | u32 v => rfl
      | u64 v => rfl
      | bool b =>
        have hnlp : rest.head? ≠ some (.p .lp) := fun hc => by rw [hc] at hend; cases hend
        cases b <;>
        · simp only [exprToks, litTok, toPExpr, List.singleton_append]
          rw [pExpr_id_nonLp hnlp]
          simp [Parse.kwTrue, Parse.kwFalse]
  | _, .rd l, h, n, rest, hn, hend => by
    cases n with
    | zero => have := exprToks_pos env (.rd l); omega
    | succ m =>
      have hl := pLVal_parse l m rest (by simp [exprToks] at hn; have := exprToks_pos env (.rd l); simp [exprToks] at this; omega) hend
      rcases lvalToks_head_ok h with ⟨x, r, heq, hx, hnlp⟩ | ⟨p, r, heq, hp⟩
      · have hnotLp : (r ++ rest).head? ≠ some (.p .lp) := by
          cases r with
          | nil => cases rest with | nil => simp | cons t _ => intro hc; rw [show t = .p .lp by simpa using hc] at hend; cases hend
          | cons t _ => simpa using hnlp
        have hnt : x.toList ≠ Parse.kwTrue := by simpa [Parse.kwTrue] using identOk_toList_ne hx "true"
        have hnf : x.toList ≠ Parse.kwFalse := by simpa [Parse.kwFalse] using identOk_toList_ne hx "false"
        have hnn : x.toList ≠ Parse.kwNull := by simpa [Parse.kwNull] using identOk_toList_ne hx "NULL"
        unfold exprToks toPExpr
        rw [heq]; simp only [List.cons_append]
        rw [pExpr_id_nonLp hnotLp]
        have hl' : Parse.pLVal m (.id x.toList :: (r ++ rest)) = some (toPLVal l, rest) := by
          simpa [heq] using hl
        simp [hnt, hnf, hnn, hl']
      · unfold exprToks toPExpr
        rw [heq]; simp only [List.cons_append]
        have hl' : Parse.pLVal m (.p .lp :: .p .star :: .id p.toList :: .p .rp :: (r ++ rest)) = some (toPLVal l, rest) := by
          simpa [heq] using hl
        simp only [Parse.pExpr, hl', Option.map_some]
  | _, .un .isNeg e, h, n, rest, hn, _ => by
    unfold exprPrintableOk at h
    cases n with
    | zero => have := exprToks_pos env (.un .isNeg e); omega
    | succ m =>
      have ihe := pExpr_parse (env := env) h m (.p .rp :: rest) (by simp [exprToks] at hn; omega) rfl
      simp only [exprToks, toPExpr, List.append_assoc, List.cons_append, List.nil_append, Parse.pExpr,
        Parse.kwCsIsNeg, ite_true, ihe]
  | _, .un .lnot e, h, n, rest, hn, hend => by
    unfold exprPrintableOk at h
    have hcore : ∀ (m : Nat) (r : List Parse.Tok),
        4 * (exprToks env e).length + 4 ≤ m → exprEndTok r.head? = true →
        Parse.pExpr m ([.p .lp, .p .bang] ++ exprToks env e ++ .p .rp :: r) = some (.un .lnot (toPExpr env e), r) := by
      intro m r hm hr
      cases m with
      | zero => omega
      | succ k =>
        have ihe := pExpr_parse (env := env) h k (.p .rp :: r) (by omega) rfl
        simp only [List.cons_append, List.nil_append, Parse.pExpr, ihe, Option.map_some]
        exact pExpr_finish_rp hr
    by_cases hw : Print.wrapU8 env (.un .lnot e) = true
    · simp only [exprToks, toPExpr, hw, ite_true] at hn ⊢
      cases n with
      | zero => simp [u8CastToks] at hn; omega
      | succ m =>
        have hc := hcore m (.p .rp :: rest) (by simp [u8CastToks] at hn; omega) rfl
        exact pExpr_wrapU8_helper (by simpa [List.append_assoc] using hc) hend
    · have hwf : Print.wrapU8 env (.un .lnot e) = false := Bool.eq_false_iff.mpr hw
      simp only [exprToks, toPExpr, hwf, Bool.false_eq_true, ite_false] at hn ⊢
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using hcore n rest (by simp at hn; omega) hend
  | _, .un .bnot e, h, n, rest, hn, hend => by
    unfold exprPrintableOk at h
    have hcore : ∀ (m : Nat) (r : List Parse.Tok),
        4 * (exprToks env e).length + 4 ≤ m → exprEndTok r.head? = true →
        Parse.pExpr m ([.p .lp, .p .tilde] ++ exprToks env e ++ .p .rp :: r) = some (.un .bnot (toPExpr env e), r) := by
      intro m r hm hr
      cases m with
      | zero => omega
      | succ k =>
        have ihe := pExpr_parse (env := env) h k (.p .rp :: r) (by omega) rfl
        simp only [List.cons_append, List.nil_append, Parse.pExpr, ihe, Option.map_some]
        exact pExpr_finish_rp hr
    by_cases hw : Print.wrapU8 env (.un .bnot e) = true
    · simp only [exprToks, toPExpr, hw, ite_true] at hn ⊢
      cases n with
      | zero => simp [u8CastToks] at hn; omega
      | succ m =>
        have hc := hcore m (.p .rp :: rest) (by simp [u8CastToks] at hn; omega) rfl
        exact pExpr_wrapU8_helper (by simpa [List.append_assoc] using hc) hend
    · have hwf : Print.wrapU8 env (.un .bnot e) = false := Bool.eq_false_iff.mpr hw
      simp only [exprToks, toPExpr, hwf, Bool.false_eq_true, ite_false] at hn ⊢
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using hcore n rest (by simp at hn; omega) hend
  | _, .bin o a b, h, n, rest, hn, hend => by
    have hab : (∃ ka, exprPrintableOk scope ka a = true) ∧ (∃ kb, exprPrintableOk scope kb b = true) := by
      unfold exprPrintableOk at h
      split at h
      · simp only [Bool.and_eq_true] at h; exact ⟨⟨true, h.1⟩, ⟨true, h.2⟩⟩
      · split at h
        · simp only [Bool.and_eq_true] at h; exact ⟨⟨true, h.2⟩, ⟨_, h.1⟩⟩
        · simp only [Bool.and_eq_true] at h; exact ⟨⟨_, h.1⟩, ⟨true, h.2⟩⟩
    rcases hab with ⟨⟨ka, ha⟩, ⟨kb, hb⟩⟩
    have hsha := exprToks_not_special_head (env := env) ha
    have hbinCore : ∀ (op : BinOp), Print.isParenBin op = true →
        ∀ (m : Nat) (r : List Parse.Tok),
          4 * ((exprToks env a).length + (exprToks env b).length) + 4 ≤ m →
          exprEndTok r.head? = true →
          Parse.pExpr m ([.p .lp] ++ exprToks env a ++ [.p (binOpPunct op)] ++ exprToks env b ++ .p .rp :: r) =
            some (.bin op (toPExpr env a) (toPExpr env b), r) := by
      intro op hop m r hm hr
      cases m with
      | zero => omega
      | succ k =>
        have hEndOp : exprEndTok (some (.p (binOpPunct op))) = true := by
          cases op <;> first | exact absurd hop (by decide) | rfl
        have iha := pExpr_parse (env := env) ha k (.p (binOpPunct op) :: (exprToks env b ++ .p .rp :: r))
          (by omega) hEndOp
        have ihb := pExpr_parse (env := env) hb k (.p .rp :: r) (by omega) rfl
        have hbo := binOpOf_binOpPunct hop
        have hneRp : binOpPunct op ≠ .rp := by cases op <;> first | exact absurd hop (by decide) | decide
        have hneQm : binOpPunct op ≠ .qmark := by cases op <;> first | exact absurd hop (by decide) | decide
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        rw [pExpr_lp_general
          (by cases hta : exprToks env a with | nil => have := exprToks_pos env a; simp [hta] at this | cons _ _ => intro hc; exact hsha.1 (by simp [hta] at hc ⊢; exact hc))
          (by cases hta : exprToks env a with | nil => have := exprToks_pos env a; simp [hta] at this | cons _ _ => intro hc; exact hsha.2.1 (by simp [hta] at hc ⊢; exact hc))
          (by cases hta : exprToks env a with | nil => have := exprToks_pos env a; simp [hta] at this | cons _ _ => intro hc; exact hsha.2.2.1 (by simp [hta] at hc ⊢; exact hc))
          (by cases hta : exprToks env a with | nil => have := exprToks_pos env a; simp [hta] at this | cons _ _ => intro hc; exact hsha.2.2.2.1 (by simp [hta] at hc ⊢; exact hc))
          (by intro t r' hEq
              cases hta : exprToks env a with
              | nil => have := exprToks_pos env a; simp [hta] at this
              | cons tk1 tks1 =>
                rw [hta] at hEq
                cases tks1 with
                | nil => simp at hEq
                | cons tk2 tks2 =>
                  cases tks2 with
                  | nil => simp at hEq; exact absurd hEq.2.2.1 hneRp
                  | cons tk3 tks3 => simp at hEq; rcases hEq with ⟨rfl, rfl, rfl, _⟩; exact hsha.2.2.2.2.2 t tks3 hta)]
        rw [iha]
        have hstep : (match (some (toPExpr env a, .p (binOpPunct op) :: (exprToks env b ++ .p .rp :: r)) : Option (Parse.PExpr × List Parse.Tok)) with
          | some (a', .p .qmark :: r1) => match Parse.pExpr k r1 with
            | some (b', .p .colon :: r2) => (Parse.pExpr k r2).map fun (c', r3) => (Parse.PExpr.cond a' b' c', r3)
            | _ => none
          | some (a', .p .rp :: r1) => some (a', .p .rp :: r1)
          | some (a', .p o' :: r1) => match Parse.binOpOf o' with
            | some op' => (Parse.pExpr k r1).map fun (b', r2) => (Parse.PExpr.bin op' a' b', r2)
            | none => none
          | _ => none) = some (.bin op (toPExpr env a) (toPExpr env b), .p .rp :: r) := by
          have : ∀ (x : Parse.Punct), x ≠ .qmark → x ≠ .rp →
              ((match (some (toPExpr env a, .p x :: (exprToks env b ++ .p .rp :: r)) : Option (Parse.PExpr × List Parse.Tok)) with
                | some (a', .p .qmark :: r1) => match Parse.pExpr k r1 with
                  | some (b', .p .colon :: r2) => (Parse.pExpr k r2).map fun (c', r3) => (Parse.PExpr.cond a' b' c', r3)
                  | _ => none
                | some (a', .p .rp :: r1) => some (a', .p .rp :: r1)
                | some (a', .p o' :: r1) => match Parse.binOpOf o' with
                  | some op' => (Parse.pExpr k r1).map fun (b', r2) => (Parse.PExpr.bin op' a' b', r2)
                  | none => none
                | _ => none) : Option (Parse.PExpr × List Parse.Tok)) =
              (match Parse.binOpOf x with
               | some op' => (Parse.pExpr k (exprToks env b ++ Parse.Tok.p .rp :: r)).map fun (b', r2) => (Parse.PExpr.bin op' (toPExpr env a) b', r2)
               | none => none) := by
            intro x h1 h2; cases x <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl
          rw [this (binOpPunct op) hneQm hneRp, hbo, ihb]; rfl
        rw [hstep]
        exact pExpr_finish_rp hr
    have hbinDispatch : ∀ (op : BinOp), Print.isParenBin op = true →
        4 * (exprToks env (.bin op a b)).length ≤ n →
        Parse.pExpr n (exprToks env (.bin op a b) ++ rest) = some (toPExpr env (.bin op a b), rest) := by
      intro op hop hn'
      have heqE : exprToks env (.bin op a b) =
          let s := [.p .lp] ++ exprToks env a ++ [.p (binOpPunct op)] ++ exprToks env b ++ [.p .rp]
          if Print.wrapU8 env (.bin op a b) then u8CastToks s else s := by
        cases op <;> first | exact absurd hop (by decide) | rfl
      rw [heqE] at hn' ⊢
      by_cases hw : Print.wrapU8 env (.bin op a b) = true
      · simp only [toPExpr, hw, ite_true] at hn' ⊢
        cases n with
        | zero => simp [u8CastToks] at hn'; omega
        | succ m =>
          have hc := hbinCore op hop m (.p .rp :: rest) (by simp [u8CastToks] at hn'; omega) rfl
          exact pExpr_wrapU8_helper (by simpa [List.append_assoc] using hc) hend
      · have hwf : Print.wrapU8 env (.bin op a b) = false := Bool.eq_false_iff.mpr hw
        simp only [toPExpr, hwf, Bool.false_eq_true, ite_false] at hn' ⊢
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using hbinCore op hop n rest (by simp at hn'; omega) hend
    cases o with
    | slt | sle | addOvf | subOvf | mulOvf =>
      cases n with
      | zero => simp [exprToks] at hn; omega
      | succ m =>
        have iha := pExpr_parse (env := env) ha m (.p .comma :: (exprToks env b ++ .p .rp :: rest))
          (by simp [exprToks] at hn; omega) rfl
        have ihb := pExpr_parse (env := env) hb m (.p .rp :: rest) (by simp [exprToks] at hn; omega) rfl
        simp only [exprToks, toPExpr, Print.wrapU8, Print.arithOp, Bool.false_and, Bool.and_false,
          Bool.false_eq_true, ite_false, List.append_assoc, List.cons_append, List.nil_append,
          Parse.pExpr, Parse.csBinOpOf, Parse.kwCsIsNeg, Parse.kwCsSlt, Parse.kwCsSle,
          Parse.kwCsAddOvf, Parse.kwCsSubOvf, Parse.kwCsMulOvf, iha, ihb]
        rfl
    | add | sub | mul | band | bor | bxor | eq | ne | lt | le | land | lor | div | mod | shr | shl =>
      exact hbinDispatch _ rfl hn
  | _, .cast t e, h, n, rest, hn, hend => by
    have he : ∃ ke, exprPrintableOk scope ke e = true := by
      cases t with
      | u8 =>
        cases e with
        | bin o a b => unfold exprPrintableOk at h; simp only [Bool.and_eq_true] at h; exact ⟨false, h.2⟩
        | un o e' =>
          cases o with
          | bnot => unfold exprPrintableOk at h; simp only [Bool.and_eq_true] at h; exact ⟨false, h.2⟩
          | lnot | isNeg => exact ⟨false, h⟩
        | _ => exact ⟨false, h⟩
      | u32 | u64 | bool => exact ⟨false, h⟩
    rcases he with ⟨ke, he⟩
    cases n with
    | zero => have := exprToks_pos env (.cast t e); omega
    | succ m =>
      have ihe := pExpr_parse (env := env) he m (.p .rp :: rest) (by simp [exprToks] at hn; omega) rfl
      cases t <;>
      · simp only [exprToks, toPExpr, scalarTyTok, List.append_assoc, List.cons_append, List.nil_append,
          Parse.pExpr, Parse.scalarKw, ihe, Option.map_some]
        exact pExpr_finish_rp hend
  | _, .addr l, h, n, rest, hn, hend => by
    cases n with
    | zero => have := exprToks_pos env (.addr l); omega
    | succ m =>
      have hl := pLVal_parse l m (.p .rp :: rest) (by simp [exprToks] at hn; omega) rfl
      simp only [exprToks, toPExpr, List.append_assoc, List.cons_append, List.nil_append,
        Parse.pExpr, hl, Option.map_some]
      exact pExpr_finish_rp hend
  | _, .cond c a b, h, n, rest, hn, hend => by
    unfold exprPrintableOk at h; simp only [Bool.and_eq_true] at h
    have hab : (∃ ka, exprPrintableOk scope ka a = true) ∧ (∃ kb, exprPrintableOk scope kb b = true) := by
      split at h
      · simp only [Bool.and_eq_true] at h; exact ⟨⟨true, h.2.2⟩, ⟨_, h.2.1⟩⟩
      · simp only [Bool.and_eq_true] at h; exact ⟨⟨_, h.2.1⟩, ⟨true, h.2.2⟩⟩
    rcases hab with ⟨⟨ka, ha⟩, ⟨kb, hb⟩⟩
    cases n with
    | zero => have := exprToks_pos env (.cond c a b); omega
    | succ m =>
      have ihc := pExpr_parse (env := env) h.1 m (.p .qmark :: (exprToks env a ++ .p .colon :: (exprToks env b ++ .p .rp :: rest)))
        (by simp [exprToks] at hn; omega) rfl
      have iha := pExpr_parse (env := env) ha m (.p .colon :: (exprToks env b ++ .p .rp :: rest))
        (by simp [exprToks] at hn; omega) rfl
      have ihb := pExpr_parse (env := env) hb m (.p .rp :: rest)
        (by simp [exprToks] at hn; omega) rfl
      have hshc := exprToks_not_special_head (env := env) h.1
      simp only [exprToks, toPExpr, List.append_assoc, List.cons_append, List.nil_append]
      rw [pExpr_lp_general
        (by cases htc : exprToks env c with | nil => have := exprToks_pos env c; simp [htc] at this | cons _ _ => intro hc; exact hshc.1 (by simp [htc] at hc ⊢; exact hc))
        (by cases htc : exprToks env c with | nil => have := exprToks_pos env c; simp [htc] at this | cons _ _ => intro hc; exact hshc.2.1 (by simp [htc] at hc ⊢; exact hc))
        (by cases htc : exprToks env c with | nil => have := exprToks_pos env c; simp [htc] at this | cons _ _ => intro hc; exact hshc.2.2.1 (by simp [htc] at hc ⊢; exact hc))
        (by cases htc : exprToks env c with | nil => have := exprToks_pos env c; simp [htc] at this | cons _ _ => intro hc; exact hshc.2.2.2.1 (by simp [htc] at hc ⊢; exact hc))
        (by intro t r' hEq
            cases htc : exprToks env c with
            | nil => have := exprToks_pos env c; simp [htc] at this
            | cons tk1 tks1 =>
              rw [htc] at hEq
              cases tks1 with
              | nil => simp at hEq
              | cons tk2 tks2 =>
                cases tks2 with
                | nil => simp at hEq
                | cons tk3 tks3 => simp at hEq; rcases hEq with ⟨rfl, rfl, rfl, _⟩; exact hshc.2.2.2.2.2 t tks3 htc)]
      rw [ihc]; dsimp only
      rw [iha]; dsimp only
      rw [ihb]; dsimp only [Option.map_some]
      exact pExpr_finish_rp hend
  | _, .null t, _, n, rest, hn, hend => by
    cases n with
    | zero => have := exprToks_pos env (.null t); omega
    | succ m =>
      have hnlp : rest.head? ≠ some (.p .lp) := fun hc => by rw [hc] at hend; cases hend
      simp only [exprToks, toPExpr, List.singleton_append]
      rw [pExpr_id_nonLp hnlp]
      simp [Parse.kwTrue, Parse.kwFalse, Parse.kwNull]
  | _, .spanOf l o m_, h, n, rest, hn, _ => by
    unfold exprPrintableOk at h; simp only [Bool.and_eq_true] at h
    cases n with
    | zero => have := exprToks_pos env (.spanOf l o m_); omega
    | succ k =>
      have hl := pLVal_parse l k (.p .comma :: (exprToks env o ++ .p .comma :: (exprToks env m_ ++ .p .rp :: rest)))
        (by simp [exprToks] at hn; omega) rfl
      have ho := pExpr_parse (env := env) h.1.2 k (.p .comma :: (exprToks env m_ ++ .p .rp :: rest))
        (by simp [exprToks] at hn; omega) rfl
      have hm := pExpr_parse (env := env) h.2 k (.p .rp :: rest) (by simp [exprToks] at hn; omega) rfl
      simp only [exprToks, toPExpr, List.append_assoc, List.cons_append, List.nil_append,
        Parse.pExpr, Parse.csBinOpOf, Parse.kwCsIsNeg, Parse.kwCsSlt, Parse.kwCsSle,
        Parse.kwCsAddOvf, Parse.kwCsSubOvf, Parse.kwCsMulOvf, Parse.kwSpanOf, hl, ho, hm]
      rfl
  | _, .spanLen e, h, n, rest, hn, _ => by
    unfold exprPrintableOk at h
    cases n with
    | zero => have := exprToks_pos env (.spanLen e); omega
    | succ k =>
      have ihe := pExpr_parse (env := env) h k (.p .rp :: .p .dot :: .id ['n'] :: rest)
        (by simp [exprToks] at hn; omega) rfl
      have hshe := exprToks_not_special_head (env := env) h
      simp only [exprToks, toPExpr, List.append_assoc, List.cons_append, List.nil_append]
      rw [pExpr_lp_general
        (by cases hte : exprToks env e with | nil => have := exprToks_pos env e; simp [hte] at this | cons _ _ => intro hc; exact hshe.1 (by simp [hte] at hc ⊢; exact hc))
        (by cases hte : exprToks env e with | nil => have := exprToks_pos env e; simp [hte] at this | cons _ _ => intro hc; exact hshe.2.1 (by simp [hte] at hc ⊢; exact hc))
        (by cases hte : exprToks env e with | nil => have := exprToks_pos env e; simp [hte] at this | cons _ _ => intro hc; exact hshe.2.2.1 (by simp [hte] at hc ⊢; exact hc))
        (by cases hte : exprToks env e with | nil => have := exprToks_pos env e; simp [hte] at this | cons _ _ => intro hc; exact hshe.2.2.2.1 (by simp [hte] at hc ⊢; exact hc))
        (by intro t r' hEq
            cases hte : exprToks env e with
            | nil => have := exprToks_pos env e; simp [hte] at this
            | cons tk1 tks1 =>
              rw [hte] at hEq
              cases tks1 with
              | nil => simp at hEq
              | cons tk2 tks2 =>
                cases tks2 with
                | nil => simp at hEq; rcases hEq with ⟨rfl, rfl, _⟩; exact absurd hte (exprToks_ne_lp_id env e t)
                | cons tk3 tks3 => simp at hEq; rcases hEq with ⟨rfl, rfl, rfl, _⟩; exact hshe.2.2.2.2.2 t tks3 hte)]
      rw [ihe]; rfl
  | _, .spanAt e i, h, n, rest, hn, _ => by
    unfold exprPrintableOk at h; simp only [Bool.and_eq_true] at h
    cases n with
    | zero => have := exprToks_pos env (.spanAt e i); omega
    | succ k =>
      have ihe := pExpr_parse (env := env) h.1 k (.p .rp :: .p .dot :: .id ['p'] :: .p .ls :: (exprToks env i ++ .p .rs :: rest))
        (by simp [exprToks] at hn; omega) rfl
      have ihi := pExpr_parse (env := env) h.2 k (.p .rs :: rest) (by simp [exprToks] at hn; omega) rfl
      have hshe := exprToks_not_special_head (env := env) h.1
      simp only [exprToks, toPExpr, List.append_assoc, List.cons_append, List.nil_append]
      rw [pExpr_lp_general
        (by cases hte : exprToks env e with | nil => have := exprToks_pos env e; simp [hte] at this | cons _ _ => intro hc; exact hshe.1 (by simp [hte] at hc ⊢; exact hc))
        (by cases hte : exprToks env e with | nil => have := exprToks_pos env e; simp [hte] at this | cons _ _ => intro hc; exact hshe.2.1 (by simp [hte] at hc ⊢; exact hc))
        (by cases hte : exprToks env e with | nil => have := exprToks_pos env e; simp [hte] at this | cons _ _ => intro hc; exact hshe.2.2.1 (by simp [hte] at hc ⊢; exact hc))
        (by cases hte : exprToks env e with | nil => have := exprToks_pos env e; simp [hte] at this | cons _ _ => intro hc; exact hshe.2.2.2.1 (by simp [hte] at hc ⊢; exact hc))
        (by intro t r' hEq
            cases hte : exprToks env e with
            | nil => have := exprToks_pos env e; simp [hte] at this
            | cons tk1 tks1 =>
              rw [hte] at hEq
              cases tks1 with
              | nil => simp at hEq
              | cons tk2 tks2 =>
                cases tks2 with
                | nil => simp at hEq; rcases hEq with ⟨rfl, rfl, _⟩; exact absurd hte (exprToks_ne_lp_id env e t)
                | cons tk3 tks3 => simp at hEq; rcases hEq with ⟨rfl, rfl, rfl, _⟩; exact hshe.2.2.2.2.2 t tks3 hte)]
      rw [ihe]; dsimp only
      change (match Parse.pExpr k (exprToks env i ++ .p .rs :: rest) with
        | some (i, .p .rs :: r) => some ((toPExpr env e).spanAt i, r)
        | _ => none) = some ((toPExpr env e).spanAt (toPExpr env i), rest)
      rw [ihi]
  | _, .spanSub e o m_, h, n, rest, hn, _ => by
    unfold exprPrintableOk at h; simp only [Bool.and_eq_true] at h
    cases n with
    | zero => have := exprToks_pos env (.spanSub e o m_); omega
    | succ k =>
      have ihe := pExpr_parse (env := env) h.1.1 k (.p .comma :: (exprToks env o ++ .p .comma :: (exprToks env m_ ++ .p .rp :: rest)))
        (by simp [exprToks] at hn; omega) rfl
      have ho := pExpr_parse (env := env) h.1.2 k (.p .comma :: (exprToks env m_ ++ .p .rp :: rest))
        (by simp [exprToks] at hn; omega) rfl
      have hm := pExpr_parse (env := env) h.2 k (.p .rp :: rest) (by simp [exprToks] at hn; omega) rfl
      simp only [exprToks, toPExpr, List.append_assoc, List.cons_append, List.nil_append,
        Parse.pExpr, Parse.csBinOpOf, Parse.kwCsIsNeg, Parse.kwCsSlt, Parse.kwCsSle,
        Parse.kwCsAddOvf, Parse.kwCsSubOvf, Parse.kwCsMulOvf, Parse.kwSpanOf, Parse.kwSpanSub,
        ihe, ho, hm]
      rfl

theorem exprToks_head_ne_rp (env : Print.Env) (e : Expr) :
    (exprToks env e).head? ≠ some (.p .rp) := by
  cases e with
  | lit l => cases l with | bool b => cases b <;> simp [exprToks, litTok] | _ => simp [exprToks, litTok]
  | rd l =>
    have : ∀ l', (lvalToks l').head? ≠ some (.p .rp) := by
      intro l'; induction l' with
      | var _ | glob _ | deref _ => simp [lvalToks]
      | fld a b ih =>
        cases a with
        | deref _ | var _ | glob _ => simp [lvalToks]
        | fld l'' f' =>
          cases h : lvalToks (.fld l'' f') with
          | nil => have := lvalToks_pos (.fld l'' f'); simp [h] at this
          | cons tk _ => unfold lvalToks; rw [h]; rw [h] at ih; simpa using ih
        | idx l'' i' =>
          cases h : lvalToks (.idx l'' i') with
          | nil => have := lvalToks_pos (.idx l'' i'); simp [h] at this
          | cons tk _ => unfold lvalToks; rw [h]; rw [h] at ih; simpa using ih
      | idx a i ih =>
        cases h : lvalToks a with
        | nil => have := lvalToks_pos a; simp [h] at this
        | cons tk _ => unfold lvalToks; rw [h]; rw [h] at ih; simpa using ih
    exact this l
  | un o _ =>
    cases o with
    | isNeg => simp [exprToks]
    | lnot | bnot => dsimp only [exprToks]; split <;> simp [u8CastToks]
  | bin o _ _ =>
    cases o with
    | slt | sle | addOvf | subOvf | mulOvf => simp [exprToks]
    | add | sub | mul | band | bor | bxor | eq | ne | lt | le | land | lor | div | mod | shr | shl =>
      dsimp only [exprToks]; split <;> simp [u8CastToks]
  | cast _ _ | addr _ | cond _ _ _ | null _ | spanOf _ _ _ | spanLen _ | spanAt _ _ | spanSub _ _ _ => simp [exprToks]

theorem pArgs_nonRp {k : Nat} {xs : List Parse.Tok} (h : xs.head? ≠ some (.p .rp)) :
    Parse.pArgs (k + 1) xs =
      match Parse.pExpr k xs with
      | some (e, .p .comma :: r) => match Parse.pArgs k r with
        | some (es, r) => if es.isEmpty then none else some (e :: es, r)
        | none => none
      | some (e, .p .rp :: r) => some ([e], r)
      | _ => none := by
  cases xs with
  | nil => rfl
  | cons t r =>
    cases t with
    | p pk => cases pk with | rp => exact absurd rfl h | _ => rfl
    | _ => rfl

theorem pArgs_parse {scope : List Ident} {env : Print.Env} : ∀ (args : List Expr),
    args.all (exprPrintableOk scope true) = true →
    ∀ (n : Nat) (rest : List Parse.Tok),
      4 * (intercalateToks [.p .comma] (args.map (exprToks env))).length + 4 ≤ n →
      Parse.pArgs n (intercalateToks [.p .comma] (args.map (exprToks env)) ++ .p .rp :: rest) =
        some (args.map (toPExpr env), rest)
  | [], _, n, rest, hn => by
    cases n with | zero => omega | succ k => rfl
  | [e], h, n, rest, hn => by
    cases n with
    | zero => omega
    | succ k =>
      simp only [List.all_cons, List.all_nil, Bool.and_true] at h
      simp only [List.map_singleton, intercalateToks] at hn ⊢
      have ihe := pExpr_parse (env := env) h k (.p .rp :: rest) (by omega) rfl
      have hne : (exprToks env e ++ .p .rp :: rest).head? ≠ some (.p .rp) := by
        cases hte : exprToks env e with
        | nil => have := exprToks_pos env e; simp [hte] at this
        | cons tk _ => intro hc; exact exprToks_head_ne_rp env e (by simp [hte] at hc ⊢; exact hc)
      rw [pArgs_nonRp hne, ihe]
  | e :: e2 :: es, h, n, rest, hn => by
    cases n with
    | zero => omega
    | succ k =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      simp only [List.map_cons, intercalateToks, List.append_assoc, List.cons_append, List.nil_append] at hn ⊢
      have ihe := pExpr_parse (env := env) h.1 k
        (.p .comma :: (intercalateToks [.p .comma] (exprToks env e2 :: es.map (exprToks env)) ++ .p .rp :: rest))
        (by simp at hn; omega) rfl
      have hePos := exprToks_pos env e
      have ihrest := pArgs_parse (env := env) (e2 :: es) (by simp only [List.all_cons, Bool.and_eq_true]; exact h.2) k rest (by
        simp only [List.map_cons]
        simp only [List.length_append, List.length_cons] at hn; omega)
      have hne : (exprToks env e ++ .p .comma :: (intercalateToks [.p .comma] (exprToks env e2 :: es.map (exprToks env)) ++ .p .rp :: rest)).head? ≠ some (.p .rp) := by
        cases hte : exprToks env e with
        | nil => simp [hte] at hePos
        | cons tk _ => intro hc; exact exprToks_head_ne_rp env e (by simp [hte] at hc ⊢; exact hc)
      rw [pArgs_nonRp hne, ihe]
      simp only [List.map_cons] at ihrest
      dsimp only
      rw [ihrest]
      rfl

theorem pCond_general {n : Nat} {xs : List Parse.Tok}
    (h1 : xs.head? ≠ some (.p .bang)) (h2 : xs.head? ≠ some (.p .tilde)) :
    Parse.pCond n (.p .lp :: xs) =
      match ((match Parse.pExpr n xs with
        | some (e', .p .rp :: r') =>
          match e' with
          | .un o _ => if Print.isParenUn o then none else some (e', .p .rp :: r')
          | .bin o _ _ => if Print.isParenBin o then none else some (e', .p .rp :: r')
          | _ => some (e', .p .rp :: r')
        | some (a', .p op' :: r') => match Parse.binOpOf op' with
          | some op => (Parse.pExpr n r').map fun (b', r'') => (Parse.PExpr.bin op a' b', r'')
          | none => none
        | _ => none) : Option (Parse.PExpr × List Parse.Tok)) with
      | some (e, .p .rp :: r) => some (e, r)
      | _ => none := by
  cases xs with
  | nil => rfl
  | cons t r =>
    cases t with
    | p pk => cases pk with | bang => exact absurd rfl h1 | tilde => exact absurd rfl h2 | _ => rfl
    | _ => rfl

theorem pCond_parse {scope : List Ident} {env : Print.Env} {k : Bool} {e : Expr}
    (he : exprPrintableOk scope k e = true) (n : Nat) (rest : List Parse.Tok)
    (hn : 4 * (condExprToks env e).length + 4 ≤ n) :
    Parse.pCond n ([.p .lp] ++ condExprToks env e ++ .p .rp :: rest) = some (toPExpr env e, rest) := by
  have hfallback : ∀ (m : Nat),
      4 * (exprToks env e).length ≤ m →
      (match toPExpr env e with
       | .un o _ => Print.isParenUn o = false
       | .bin o _ _ => Print.isParenBin o = false
       | _ => True) →
      Parse.pCond m ([.p .lp] ++ exprToks env e ++ .p .rp :: rest) = some (toPExpr env e, rest) := by
    intro m hm hok
    have ihe := pExpr_parse (env := env) he m (.p .rp :: rest) hm rfl
    have hshe := exprToks_not_special_head (env := env) he
    simp only [List.cons_append, List.nil_append]
    rw [pCond_general
      (by cases hte : exprToks env e with | nil => have := exprToks_pos env e; simp [hte] at this | cons _ _ => intro hc; exact hshe.2.1 (by simp [hte] at hc ⊢; exact hc))
      (by cases hte : exprToks env e with | nil => have := exprToks_pos env e; simp [hte] at this | cons _ _ => intro hc; exact hshe.2.2.1 (by simp [hte] at hc ⊢; exact hc))]
    rw [ihe]
    cases hpe : toPExpr env e with
    | un o _ => rw [hpe] at hok; simp [hok]
    | bin o _ _ => rw [hpe] at hok; simp [hok]
    | _ => rfl
  cases e with
  | un o e' =>
    cases o with
    | isNeg => exact hfallback n (by simp [condExprToks] at hn; omega) rfl
    | lnot =>
      by_cases hcond : (Print.isParenUn .lnot && !Print.wrapU8 env (.un .lnot e')) = true
      · simp only [condExprToks, hcond, ite_true] at hn ⊢
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        unfold exprPrintableOk at he
        have ihe := pExpr_parse (env := env) he n (.p .rp :: rest) (by simp at hn; omega) rfl
        simp only [List.cons_append, List.nil_append, Parse.pCond, ihe, Option.map_some,
          toPExpr, hcond.2, Bool.false_eq_true, ite_false]
      · have hcf : (Print.isParenUn .lnot && !Print.wrapU8 env (.un .lnot e')) = false := Bool.eq_false_iff.mpr hcond
        simp only [condExprToks, hcf, Bool.false_eq_true, ite_false] at hn ⊢
        have hw : Print.wrapU8 env (.un .lnot e') = true := by
          cases hw0 : Print.wrapU8 env (.un .lnot e') <;> simp [Print.isParenUn, hw0] at hcf ⊢
        exact hfallback n (by omega) (by simp [toPExpr, hw])
    | bnot =>
      by_cases hcond : (Print.isParenUn .bnot && !Print.wrapU8 env (.un .bnot e')) = true
      · simp only [condExprToks, hcond, ite_true] at hn ⊢
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        unfold exprPrintableOk at he
        have ihe := pExpr_parse (env := env) he n (.p .rp :: rest) (by simp at hn; omega) rfl
        simp only [List.cons_append, List.nil_append, Parse.pCond, ihe, Option.map_some,
          toPExpr, hcond.2, Bool.false_eq_true, ite_false]
      · have hcf : (Print.isParenUn .bnot && !Print.wrapU8 env (.un .bnot e')) = false := Bool.eq_false_iff.mpr hcond
        simp only [condExprToks, hcf, Bool.false_eq_true, ite_false] at hn ⊢
        have hw : Print.wrapU8 env (.un .bnot e') = true := by
          cases hw0 : Print.wrapU8 env (.un .bnot e') <;> simp [Print.isParenUn, hw0] at hcf ⊢
        exact hfallback n (by omega) (by simp [toPExpr, hw])
  | bin o a b =>
    by_cases hcond : (Print.isParenBin o && !Print.wrapU8 env (.bin o a b)) = true
    · simp only [condExprToks, hcond, ite_true] at hn ⊢
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
      have hab : (∃ ka, exprPrintableOk scope ka a = true) ∧ (∃ kb, exprPrintableOk scope kb b = true) := by
        unfold exprPrintableOk at he
        split at he
        · simp only [Bool.and_eq_true] at he; exact ⟨⟨true, he.1⟩, ⟨true, he.2⟩⟩
        · split at he
          · simp only [Bool.and_eq_true] at he; exact ⟨⟨true, he.2⟩, ⟨_, he.1⟩⟩
          · simp only [Bool.and_eq_true] at he; exact ⟨⟨_, he.1⟩, ⟨true, he.2⟩⟩
      rcases hab with ⟨⟨ka, ha⟩, ⟨kb, hb⟩⟩
      have hEndOp : exprEndTok (some (.p (binOpPunct o))) = true := by
        cases o <;> first | exact absurd hcond.1 (by decide) | rfl
      have iha := pExpr_parse (env := env) ha n (.p (binOpPunct o) :: (exprToks env b ++ .p .rp :: rest))
        (by simp at hn; omega) hEndOp
      have ihb := pExpr_parse (env := env) hb n (.p .rp :: rest) (by simp at hn; omega) rfl
      have hsha := exprToks_not_special_head (env := env) ha
      have hneRp : binOpPunct o ≠ .rp := by cases o <;> first | exact absurd hcond.1 (by decide) | decide
      have hbo := binOpOf_binOpPunct hcond.1
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [pCond_general
        (by cases hta : exprToks env a with | nil => have := exprToks_pos env a; simp [hta] at this | cons _ _ => intro hc; exact hsha.2.1 (by simp [hta] at hc ⊢; exact hc))
        (by cases hta : exprToks env a with | nil => have := exprToks_pos env a; simp [hta] at this | cons _ _ => intro hc; exact hsha.2.2.1 (by simp [hta] at hc ⊢; exact hc))]
      rw [iha]
      have hstep : ((match (some (toPExpr env a, .p (binOpPunct o) :: (exprToks env b ++ .p .rp :: rest)) : Option (Parse.PExpr × List Parse.Tok)) with
        | some (e', .p .rp :: r') =>
          match e' with
          | .un o _ => if Print.isParenUn o then none else some (e', .p .rp :: r')
          | .bin o _ _ => if Print.isParenBin o then none else some (e', .p .rp :: r')
          | _ => some (e', .p .rp :: r')
        | some (a', .p op' :: r') => match Parse.binOpOf op' with
          | some op => (Parse.pExpr n r').map fun (b', r'') => (Parse.PExpr.bin op a' b', r'')
          | none => none
        | _ => none) : Option (Parse.PExpr × List Parse.Tok)) = some (.bin o (toPExpr env a) (toPExpr env b), .p .rp :: rest) := by
        have : ∀ (x : Parse.Punct), x ≠ .rp →
            ((match (some (toPExpr env a, .p x :: (exprToks env b ++ .p .rp :: rest)) : Option (Parse.PExpr × List Parse.Tok)) with
              | some (e', .p .rp :: r') =>
                match e' with
                | .un o _ => if Print.isParenUn o then none else some (e', .p .rp :: r')
                | .bin o _ _ => if Print.isParenBin o then none else some (e', .p .rp :: r')
                | _ => some (e', .p .rp :: r')
              | some (a', .p op' :: r') => match Parse.binOpOf op' with
                | some op => (Parse.pExpr n r').map fun (b', r'') => (Parse.PExpr.bin op a' b', r'')
                | none => none
              | _ => none) : Option (Parse.PExpr × List Parse.Tok)) =
            (match Parse.binOpOf x with
             | some op => (Parse.pExpr n (exprToks env b ++ .p .rp :: rest)).map fun (b', r'') => (Parse.PExpr.bin op (toPExpr env a) b', r'')
             | none => none) := by
          intro x hx; cases x <;> first | exact absurd rfl hx | rfl
        rw [this (binOpPunct o) hneRp, hbo, ihb]; rfl
      rw [hstep]
      simp [toPExpr, hcond.2]
    · have hcf : (Print.isParenBin o && !Print.wrapU8 env (.bin o a b)) = false := Bool.eq_false_iff.mpr hcond
      simp only [condExprToks, hcf, Bool.false_eq_true, ite_false] at hn ⊢
      cases hop : Print.isParenBin o with
      | false =>
        have hnotW : Print.wrapU8 env (.bin o a b) = false := by
          cases o <;> first | exact absurd hop (by decide) | simp [Print.wrapU8, Print.arithOp]
        exact hfallback n (by omega) (by simp [toPExpr, hnotW, hop])
      | true =>
        have hw : Print.wrapU8 env (.bin o a b) = true := by
          cases hw0 : Print.wrapU8 env (.bin o a b) <;> simp [hop, hw0] at hcf ⊢
        exact hfallback n (by omega) (by simp [toPExpr, hw])
  | lit l => cases l <;> exact hfallback n (by simp [condExprToks] at hn; omega) trivial
  | rd _ | cast _ _ | addr _ | cond _ _ _ | null _ | spanOf _ _ _ | spanLen _ | spanAt _ _ | spanSub _ _ _ =>
    exact hfallback n (by simp [condExprToks] at hn; omega) trivial

/-! ### Statements, Locals, Fields, Top-Level Items, `headerParts`, and `implParts` -/

def toPStmt (env : Print.Env) : Stmt → Parse.PStmt
  | .skip => .skip
  | .assign l e => .assign (toPLVal l) (toPExpr env e)
  | .seq a b => .seq (toPStmt env a) (toPStmt env b)
  | .cond c a b => .cond (toPExpr env c) (toPStmt env a) (toPStmt env b)
  | .forN x b body => .forN x b (toPStmt env body)
  | .forW x b g body => .forW x b (toPExpr env g) (toPStmt env body)
  | .call dst f args => .call dst f (args.map (toPExpr env))
  | .host dst f args => .call dst f (args.map (toPExpr env))
  | .ret none => .ret none
  | .ret (some e) => .ret (some (toPExpr env e))
  | .trap k => .trap k
  | .alloc x (.arr e _) (some i) => .alloc x e (some i)
  | .alloc x t _ => .alloc x t none
  | .free x (.arr _ _) => .free x none
  | .free x t => .free x (some t)

def stmtFlat (env : Print.Env) : Stmt → List Parse.PStmt
  | .seq a b => stmtFlat env a ++ stmtFlat env b
  | s => [toPStmt env s]

theorem stmtFlat_ne_nil (env : Print.Env) : ∀ (s : Stmt), stmtFlat env s ≠ []
  | .seq a b => by
    have ha := stmtFlat_ne_nil env a
    simp only [stmtFlat, ne_eq, List.append_eq_nil_iff, not_and]
    intro h; exact absurd h ha
  | .skip | .assign _ _ | .cond _ _ _ | .forN _ _ _ | .forW _ _ _ _
  | .call _ _ _ | .host _ _ _ | .ret _ | .trap _ | .alloc _ _ _ | .free _ _ => by simp [stmtFlat]

theorem stmtFlat_nonSeq (env : Print.Env) {s : Stmt} (hne : ∀ a b, s ≠ .seq a b) :
    stmtFlat env s = [toPStmt env s] := by
  cases s with
  | seq a b => exact absurd rfl (hne a b)
  | _ => rfl

theorem blockOf_stmtFlat {scope : List Ident} {env : Print.Env} : ∀ (s : Stmt),
    stmtPrintableOk scope s = true →
    Parse.blockOf (stmtFlat env s) = some (toPStmt env s)
  | .seq a b, h => by
    have hns : ∀ a1 a2, a ≠ .seq a1 a2 := by
      intro a1 a2 heq; subst heq; cases h
    have hab : stmtPrintableOk scope a = true ∧ stmtPrintableOk scope b = true := by
      cases a <;> (unfold stmtPrintableOk at h; try cases h)
      all_goals (simp only [Bool.and_eq_true] at h; exact h)
    have ihb := blockOf_stmtFlat (env := env) b hab.2
    have hfb : stmtFlat env b ≠ [] := stmtFlat_ne_nil env b
    rw [stmtFlat, stmtFlat_nonSeq env hns]
    cases hb : stmtFlat env b with
    | nil => exact absurd hb hfb
    | cons x xs =>
      rw [hb] at ihb
      simp only [List.singleton_append, Parse.blockOf, ihb, Option.map_some, toPStmt]
  | .skip, _ | .assign _ _, _ | .cond _ _ _, _ | .forN _ _ _, _ | .forW _ _ _ _, _
  | .call _ _ _, _ | .host _ _ _, _ | .ret _, _ | .trap _, _ | .alloc _ _ _, _ | .free _ _, _ => rfl

def notNumNone : Parse.Tok → Bool
  | .num _ .none => false
  | _ => true

theorem lvalToks_all_notNumNone : ∀ (l : LVal), (lvalToks l).all notNumNone = true
  | .var _ | .glob _ | .deref _ | .fld (.deref _) _ | .fld (.var _) _ | .fld (.glob _) _ => rfl
  | .fld (.fld l f') f => by
    have ih := lvalToks_all_notNumNone (.fld l f')
    unfold lvalToks; simp [ih, notNumNone]
  | .fld (.idx l i) f => by
    have ih := lvalToks_all_notNumNone (.idx l i)
    unfold lvalToks; simp [ih, notNumNone]
  | .idx l i => by cases i <;> simp [lvalToks, indexTok, notNumNone, lvalToks_all_notNumNone l]

theorem exprToks_all_notNumNone (env : Print.Env) : ∀ (e : Expr), (exprToks env e).all notNumNone = true
  | .lit l => by cases l with | bool b => cases b <;> rfl | _ => rfl
  | .rd l => lvalToks_all_notNumNone l
  | .un .isNeg e => by simp [exprToks, notNumNone, exprToks_all_notNumNone env e]
  | .un .lnot e => by
    dsimp only [exprToks]; split <;> simp [u8CastToks, notNumNone, exprToks_all_notNumNone env e]
  | .un .bnot e => by
    dsimp only [exprToks]; split <;> simp [u8CastToks, notNumNone, exprToks_all_notNumNone env e]
  | .bin o a b => by
    cases o with
    | slt | sle | addOvf | subOvf | mulOvf =>
      simp [exprToks, notNumNone, exprToks_all_notNumNone env a, exprToks_all_notNumNone env b]
    | add | sub | mul | band | bor | bxor | eq | ne | lt | le | land | lor | div | mod | shr | shl =>
      dsimp only [exprToks]; split <;>
        simp [u8CastToks, notNumNone, exprToks_all_notNumNone env a, exprToks_all_notNumNone env b]
  | .cast t e => by cases t <;> simp [exprToks, scalarTyTok, notNumNone, exprToks_all_notNumNone env e]
  | .addr l => by simp [exprToks, notNumNone, lvalToks_all_notNumNone l]
  | .cond e a b => by
    simp [exprToks, notNumNone, exprToks_all_notNumNone env e, exprToks_all_notNumNone env a, exprToks_all_notNumNone env b]
  | .null _ => rfl
  | .spanOf l o n => by
    simp [exprToks, notNumNone, lvalToks_all_notNumNone l, exprToks_all_notNumNone env o, exprToks_all_notNumNone env n]
  | .spanLen e => by simp [exprToks, notNumNone, exprToks_all_notNumNone env e]
  | .spanAt e i => by simp [exprToks, notNumNone, exprToks_all_notNumNone env e, exprToks_all_notNumNone env i]
  | .spanSub e o n => by
    simp [exprToks, notNumNone, exprToks_all_notNumNone env e, exprToks_all_notNumNone env o, exprToks_all_notNumNone env n]

theorem exprToks_no_num_none (env : Print.Env) (e : Expr) (tk : Parse.Tok)
    (hmem : tk ∈ exprToks env e) (c : Nat) : tk ≠ .num c .none := by
  intro heq
  have h := List.all_eq_true.mp (exprToks_all_notNumNone env e) tk hmem
  rw [heq] at h; cases h

theorem condExprToks_no_num_none (env : Print.Env) (e : Expr) (tk : Parse.Tok)
    (hmem : tk ∈ condExprToks env e) (c : Nat) : tk ≠ .num c .none := by
  cases e with
  | un o e' =>
    cases o with
    | isNeg => exact exprToks_no_num_none env (.un .isNeg e') tk hmem c
    | lnot | bnot =>
      dsimp only [condExprToks] at hmem
      split at hmem
      · simp only [List.mem_cons] at hmem
        rcases hmem with rfl | h1
        · intro h; cases h
        · exact exprToks_no_num_none env e' tk h1 c
      · exact exprToks_no_num_none env (.un _ e') tk hmem c
  | bin o a b =>
    dsimp only [condExprToks] at hmem
    split at hmem
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with (ha | rfl) | hb
      · exact exprToks_no_num_none env a tk ha c
      · intro h; cases h
      · exact exprToks_no_num_none env b tk hb c
    · exact exprToks_no_num_none env (.bin o a b) tk hmem c
  | lit _ | rd _ | cast _ _ | addr _ | cond _ _ _ | null _ | spanOf _ _ _ | spanLen _ | spanAt _ _ | spanSub _ _ _ =>
    exact exprToks_no_num_none env _ tk hmem c

theorem lvalToks_tail_ok : ∀ (l : LVal) (x : List Char) (r : List Parse.Tok),
    lvalToks l = .id x :: r →
    r = [] ∨ r.head? = some (.p .arrow) ∨ r.head? = some (.p .dot) ∨ r.head? = some (.p .ls)
  | .var _, _, _, h => by simp [lvalToks] at h; exact Or.inl h.2
  | .glob _, _, _, h => by simp [lvalToks] at h; exact Or.inl h.2
  | .deref _, _, _, h => by simp [lvalToks] at h
  | .fld (.deref _) _, _, _, h => by simp [lvalToks] at h; exact Or.inr (Or.inl (by rw [← h.2]; rfl))
  | .fld (.var _) _, _, _, h => by simp [lvalToks] at h; exact Or.inr (Or.inr (Or.inl (by rw [← h.2]; rfl)))
  | .fld (.glob _) _, _, _, h => by simp [lvalToks] at h; exact Or.inr (Or.inr (Or.inl (by rw [← h.2]; rfl)))
  | .fld (.fld l f') f, x, r, h => by
    unfold lvalToks at h
    cases hl : lvalToks (.fld l f') with
    | nil => have := lvalToks_pos (.fld l f'); simp [hl] at this
    | cons tk tks =>
      rw [hl] at h; simp only [List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rcases lvalToks_tail_ok (.fld l f') x tks hl with rfl | h1 | h2 | h3
      · exact Or.inr (Or.inr (Or.inl rfl))
      · cases tks with | nil => cases h1 | cons _ _ => exact Or.inr (Or.inl (by simpa using h1))
      · cases tks with | nil => cases h2 | cons _ _ => exact Or.inr (Or.inr (Or.inl (by simpa using h2)))
      · cases tks with | nil => cases h3 | cons _ _ => exact Or.inr (Or.inr (Or.inr (by simpa using h3)))
  | .fld (.idx l i) f, x, r, h => by
    unfold lvalToks at h
    cases hl : lvalToks (.idx l i) with
    | nil => have := lvalToks_pos (.idx l i); simp [hl] at this
    | cons tk tks =>
      rw [hl] at h; simp only [List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rcases lvalToks_tail_ok (.idx l i) x tks hl with rfl | h1 | h2 | h3
      · exact Or.inr (Or.inr (Or.inl rfl))
      · cases tks with | nil => cases h1 | cons _ _ => exact Or.inr (Or.inl (by simpa using h1))
      · cases tks with | nil => cases h2 | cons _ _ => exact Or.inr (Or.inr (Or.inl (by simpa using h2)))
      · cases tks with | nil => cases h3 | cons _ _ => exact Or.inr (Or.inr (Or.inr (by simpa using h3)))
  | .idx l i, x, r, h => by
    unfold lvalToks at h
    cases hl : lvalToks l with
    | nil => have := lvalToks_pos l; simp [hl] at this
    | cons tk tks =>
      rw [hl] at h; simp only [List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rcases lvalToks_tail_ok l x tks hl with rfl | h1 | h2 | h3
      · exact Or.inr (Or.inr (Or.inr rfl))
      · cases tks with | nil => cases h1 | cons _ _ => exact Or.inr (Or.inl (by simpa using h1))
      · cases tks with | nil => cases h2 | cons _ _ => exact Or.inr (Or.inr (Or.inl (by simpa using h2)))
      · cases tks with | nil => cases h3 | cons _ _ => exact Or.inr (Or.inr (Or.inr (by simpa using h3)))

theorem exprToks_id_lp_is_special (env : Print.Env) (e : Expr) (f : List Char) (r rest : List Parse.Tok)
    (heq : exprToks env e ++ .p .semi :: rest = .id f :: .p .lp :: r) :
    (f = Parse.kwCsIsNeg || (Parse.csBinOpOf f).isSome || f = Parse.kwSpanOf || f = Parse.kwSpanSub) = true := by
  cases e with
  | lit l => cases l with | bool b => cases b <;> simp [exprToks, litTok] at heq | _ => simp [exprToks, litTok] at heq
  | rd l =>
    unfold exprToks at heq
    cases hl : lvalToks l with
    | nil => have := lvalToks_pos l; simp [hl] at this
    | cons tk tks =>
      rw [hl] at heq; simp only [List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, htl⟩
      rcases lvalToks_tail_ok l f tks hl with rfl | h1 | h2 | h3
      · simp at htl
      · cases tks with | nil => cases h1 | cons t _ => simp at h1 htl; rw [h1] at htl; cases htl.1
      · cases tks with | nil => cases h2 | cons t _ => simp at h2 htl; rw [h2] at htl; cases htl.1
      · cases tks with | nil => cases h3 | cons t _ => simp at h3 htl; rw [h3] at htl; cases htl.1
  | un o e' =>
    cases o with
    | isNeg => simp [exprToks] at heq; rw [← heq.1]; decide
    | lnot | bnot => dsimp only [exprToks] at heq; split at heq <;> simp [u8CastToks] at heq
  | bin o a b =>
    cases o with
    | slt | sle | addOvf | subOvf | mulOvf => simp [exprToks] at heq; rw [← heq.1]; decide
    | add | sub | mul | band | bor | bxor | eq | ne | lt | le | land | lor | div | mod | shr | shl =>
      dsimp only [exprToks] at heq; split at heq <;> simp [u8CastToks] at heq
  | cast _ _ | addr _ | cond _ _ _ | null _ | spanLen _ | spanAt _ _ => simp [exprToks] at heq
  | spanOf _ _ _ => simp [exprToks] at heq; rw [← heq.1]; decide
  | spanSub _ _ _ => simp [exprToks] at heq; rw [← heq.1]; decide

theorem stmtToks_pos (env : Print.Env) : ∀ (s : Stmt), 1 ≤ (stmtToks env s).length
  | .skip | .ret none | .trap _ => by simp [stmtToks]
  | .assign l e => by have := lvalToks_pos l; simp [stmtToks]; omega
  | .seq a b => by have := stmtToks_pos env a; simp [stmtToks]; omega
  | .cond c a b => by cases b <;> simp [stmtToks]
  | .forN _ _ _ | .forW _ _ _ _ => by simp [stmtToks]
  | .call dst _ _ | .host dst _ _ => by cases dst <;> simp [stmtToks]
  | .ret (some _) => by simp [stmtToks]
  | .alloc _ t o => by cases t <;> cases o <;> simp [stmtToks]
  | .free _ t => by cases t <;> simp [stmtToks]

theorem identOk_not_startsTy {x : Ident} (hx : identOk x = true) (rest : List Parse.Tok) :
    Parse.startsTy (.id x.toList :: rest) = false := by
  have h1 : x.toList ≠ ['u','i','n','t','8','_','t'] := identOk_toList_ne hx "uint8_t"
  have h2 : x.toList ≠ ['u','i','n','t','3','2','_','t'] := identOk_toList_ne hx "uint32_t"
  have h3 : x.toList ≠ ['u','i','n','t','6','4','_','t'] := identOk_toList_ne hx "uint64_t"
  have h4 : x.toList ≠ ['b','o','o','l'] := identOk_toList_ne hx "bool"
  have h5 : x.toList ≠ ['s','t','r','u','c','t'] := identOk_toList_ne hx "struct"
  have h6 : x.toList ≠ "amcc_span".toList := identOk_toList_ne hx "amcc_span"
  have h7 : x.toList ≠ ['c','o','n','s','t'] := identOk_toList_ne hx "const"
  have hsk : Parse.scalarKw x.toList = none := by
    unfold Parse.scalarKw
    split
    · rename_i heq; exact absurd heq h1
    · rename_i heq; exact absurd heq h2
    · rename_i heq; exact absurd heq h3
    · rename_i heq; exact absurd heq h4
    · rfl
  simp only [Parse.startsTy, hsk, Option.isSome_none, Bool.false_or, Parse.kwStruct, Parse.kwSpan, Parse.kwConst]
  simp [h5, h6, h7]

theorem stmtToks_head_ok {scope : List Ident} {env : Print.Env} : ∀ {s : Stmt},
    stmtPrintableOk scope s = true →
    (stmtToks env s).head? ≠ some (.p .rb) ∧
    (stmtToks env s).head? ≠ some (.id Parse.kwElse) ∧
    ∀ rest, Parse.startsTy (stmtToks env s ++ rest) = false
  | .skip, _ => ⟨by simp [stmtToks], by simp [stmtToks], fun _ => rfl⟩
  | .assign l e, h => by
    unfold stmtPrintableOk at h; simp only [Bool.and_eq_true] at h
    rcases lvalToks_head_ok h.1 with ⟨x, r, heq, hx, _⟩ | ⟨p, r, heq, _⟩
    · have hne : x.toList ≠ Parse.kwElse := by simpa [Parse.kwElse] using identOk_toList_ne hx "else"
      refine ⟨by simp [stmtToks, heq], by simp [stmtToks, heq, hne], fun rest => ?_⟩
      simp only [stmtToks, heq, List.cons_append]
      exact identOk_not_startsTy hx _
    · exact ⟨by simp [stmtToks, heq], by simp [stmtToks, heq], fun rest => by simp [stmtToks, heq, Parse.startsTy]⟩
  | .seq a b, h => by
    have hab : stmtPrintableOk scope a = true ∧ stmtPrintableOk scope b = true := by
      cases a <;> (unfold stmtPrintableOk at h; try cases h)
      all_goals (simp only [Bool.and_eq_true] at h; exact h)
    have iha := stmtToks_head_ok (env := env) hab.1
    cases ha : stmtToks env a with
    | nil => have := stmtToks_pos env a; simp [ha] at this
    | cons tk tks =>
      rw [ha] at iha
      refine ⟨by simpa [stmtToks, ha] using iha.1, by simpa [stmtToks, ha] using iha.2.1, fun rest => ?_⟩
      simpa [stmtToks, ha, List.append_assoc] using iha.2.2 (stmtToks env b ++ rest)
  | .cond c a b, _ => by
    cases b <;> exact ⟨by simp [stmtToks], by simp [stmtToks]; decide, fun _ => rfl⟩
  | .forN _ _ _, _ | .forW _ _ _ _, _ =>
    ⟨by simp [stmtToks], by simp [stmtToks]; decide, fun _ => rfl⟩
  | .call dst f _, h | .host dst f _, h => by
    unfold stmtPrintableOk at h; simp only [Bool.and_eq_true] at h
    cases dst with
    | none =>
      have hne : f.toList ≠ Parse.kwElse := by simpa [Parse.kwElse] using identOk_toList_ne h.1.2 "else"
      exact ⟨by simp [stmtToks], by simp [stmtToks, hne], fun _ => by simp only [stmtToks, List.cons_append]; exact identOk_not_startsTy h.1.2 _⟩
    | some d =>
      have hne : d.toList ≠ Parse.kwElse := by simpa [Parse.kwElse] using identOk_toList_ne h.1.1 "else"
      exact ⟨by simp [stmtToks], by simp [stmtToks, hne], fun _ => by simp only [stmtToks, List.cons_append]; exact identOk_not_startsTy h.1.1 _⟩
  | .ret o, _ => by
    cases o <;> exact ⟨by simp [stmtToks], by simp [stmtToks]; decide, fun _ => rfl⟩
  | .trap _, _ =>
    ⟨by simp [stmtToks], by simp [stmtToks]; decide, fun _ => rfl⟩
  | .alloc x t o, h => by
    have hx : identOk x = true := by
      cases t <;> cases o <;> (unfold stmtPrintableOk at h; try cases h) <;> simp only [Bool.and_eq_true] at h
      all_goals first | exact h.1.1 | exact h.1
    have hne : x.toList ≠ Parse.kwElse := by simpa [Parse.kwElse] using identOk_toList_ne hx "else"
    cases t <;> cases o <;>
      exact ⟨by simp [stmtToks], by simp [stmtToks, hne], fun _ => by simp only [stmtToks, List.cons_append]; exact identOk_not_startsTy hx _⟩
  | .free x t, _ => by
    cases t <;> exact ⟨by simp [stmtToks], by simp [stmtToks]; decide, fun _ => rfl⟩

theorem pAllocStmt_none {ts : List Parse.Tok}
    (h1 : ∀ x f r, ts = .id x :: .p .assign :: .id f :: .p .lp :: r → f ≠ Parse.kwAlloc ∧ f ≠ Parse.kwAllocN)
    (h2 : ∀ f x r, ts = .id f :: .p .lp :: .id x :: r → f ≠ Parse.kwFree ∧ f ≠ Parse.kwFreeN) :
    Parse.pAllocStmt ts = none := by
  cases ts with
  | nil => rfl
  | cons t1 r1 =>
    cases t1 with
    | id s1 =>
      cases r1 with
      | nil => rfl
      | cons t2 r2 =>
        cases t2 with
        | p pk2 =>
          cases pk2 with
          | assign =>
            cases r2 with
            | nil => rfl
            | cons t3 r3 =>
              cases t3 with
              | id s3 =>
                cases r3 with
                | nil => rfl
                | cons t4 r4 =>
                  cases t4 with
                  | p pk4 =>
                    cases pk4 with
                    | lp =>
                      have ⟨hn1, hn2⟩ := h1 s1 s3 r4 rfl
                      simp [Parse.pAllocStmt, hn1, hn2]
                    | _ => rfl
                  | _ => rfl
              | _ => rfl
          | lp =>
            cases r2 with
            | nil => rfl
            | cons t3 r3 =>
              cases t3 with
              | id s3 =>
                have ⟨hn1, hn2⟩ := h2 s1 s3 r3 rfl
                simp [Parse.pAllocStmt, hn1, hn2]
              | _ => rfl
          | _ => rfl
        | _ => rfl
    | _ => rfl

theorem pAssign_parse {scope : List Ident} {env : Print.Env} {l : LVal} {e : Expr}
    (he : exprPrintableOk scope true e = true) (n : Nat) (rest : List Parse.Tok)
    (hn : 4 * (lvalToks l ++ [Parse.Tok.p .assign] ++ exprToks env e ++ [Parse.Tok.p .semi]).length ≤ n + 1) :
    Parse.pAssign n (lvalToks l ++ .p .assign :: (exprToks env e ++ .p .semi :: rest)) =
      some (.assign (toPLVal l) (toPExpr env e), rest) := by
  cases n with
  | zero => have := lvalToks_pos l; simp at hn; omega
  | succ k =>
    have hl := pLVal_parse l k (.p .assign :: (exprToks env e ++ .p .semi :: rest))
      (by simp at hn; omega) rfl
    have he' := pExpr_parse (env := env) he k (.p .semi :: rest)
      (by simp at hn; omega) rfl
    simp only [Parse.pAssign, hl, he']

theorem exprToks_head_not_assign_semi (env : Print.Env) (e : Expr) :
    (exprToks env e).head? ≠ some (.p .assign) ∧ (exprToks env e).head? ≠ some (.p .semi) := by
  cases e with
  | lit l => cases l with | bool b => cases b <;> simp [exprToks, litTok] | _ => simp [exprToks, litTok]
  | rd l =>
    have : ∀ l', (lvalToks l').head? ≠ some (.p .assign) ∧ (lvalToks l').head? ≠ some (.p .semi) := by
      intro l'; induction l' with
      | var _ | glob _ | deref _ => simp [lvalToks]
      | fld a b ih =>
        cases a with
        | deref _ | var _ | glob _ => simp [lvalToks]
        | fld l'' f' =>
          cases h : lvalToks (.fld l'' f') with
          | nil => have := lvalToks_pos (.fld l'' f'); simp [h] at this
          | cons tk _ => unfold lvalToks; rw [h]; rw [h] at ih; simpa using ih
        | idx l'' i' =>
          cases h : lvalToks (.idx l'' i') with
          | nil => have := lvalToks_pos (.idx l'' i'); simp [h] at this
          | cons tk _ => unfold lvalToks; rw [h]; rw [h] at ih; simpa using ih
      | idx a i ih =>
        cases h : lvalToks a with
        | nil => have := lvalToks_pos a; simp [h] at this
        | cons tk _ => unfold lvalToks; rw [h]; rw [h] at ih; simpa using ih
    exact this l
  | un o _ =>
    cases o with
    | isNeg => simp [exprToks]
    | lnot | bnot => dsimp only [exprToks]; split <;> simp [u8CastToks]
  | bin o _ _ =>
    cases o with
    | slt | sle | addOvf | subOvf | mulOvf => simp [exprToks]
    | add | sub | mul | band | bor | bxor | eq | ne | lt | le | land | lor | div | mod | shr | shl =>
      dsimp only [exprToks]; split <;> simp [u8CastToks]
  | cast _ _ | addr _ | cond _ _ _ | null _ | spanOf _ _ _ | spanLen _ | spanAt _ _ | spanSub _ _ _ => simp [exprToks]

theorem pStmts_nonRb {k : Nat} {xs : List Parse.Tok} (h : xs.head? ≠ some (.p .rb)) :
    Parse.pStmts (k + 1) xs =
      match Parse.pStmt k xs with
      | some (s, r) => (Parse.pStmts k r).map fun (ss, r) => (s :: ss, r)
      | none => none := by
  cases xs with
  | nil => rfl
  | cons t r =>
    cases t with
    | p pk => cases pk with | rb => exact absurd rfl h | _ => rfl
    | _ => rfl

theorem pStmt_pStmts_parse {scope : List Ident} {env : Print.Env} :
    ∀ (s : Stmt), stmtPrintableOk scope s = true →
    ((∀ (n : Nat) (rest : List Parse.Tok),
        (∀ a b, s ≠ .seq a b) →
        4 * (stmtToks env s).length ≤ n →
        rest.head? ≠ some (.id Parse.kwElse) →
        Parse.pStmt n (stmtToks env s ++ rest) = some (toPStmt env s, rest)) ∧
     (∀ (n : Nat) (rest : List Parse.Tok),
        4 * (stmtToks env s).length + 1 ≤ n →
        Parse.pStmts n (stmtToks env s ++ .p .rb :: rest) = some (stmtFlat env s, .p .rb :: rest))) := by
  intro s hs
  have mkPair : ∀ (h1 : ∀ (n : Nat) (rest : List Parse.Tok),
        (∀ a b, s ≠ .seq a b) →
        4 * (stmtToks env s).length ≤ n →
        rest.head? ≠ some (.id Parse.kwElse) →
        Parse.pStmt n (stmtToks env s ++ rest) = some (toPStmt env s, rest)),
      (∀ a b, s ≠ .seq a b) →
      ((∀ (n : Nat) (rest : List Parse.Tok),
          (∀ a b, s ≠ .seq a b) →
          4 * (stmtToks env s).length ≤ n →
          rest.head? ≠ some (.id Parse.kwElse) →
          Parse.pStmt n (stmtToks env s ++ rest) = some (toPStmt env s, rest)) ∧
       (∀ (n : Nat) (rest : List Parse.Tok),
          4 * (stmtToks env s).length + 1 ≤ n →
          Parse.pStmts n (stmtToks env s ++ .p .rb :: rest) = some (stmtFlat env s, .p .rb :: rest))) := by
    intro h1 hns
    refine ⟨h1, fun n rest hn => ?_⟩
    cases n with
    | zero => omega
    | succ k =>
      have hpos := stmtToks_pos env s
      have hhd := stmtToks_head_ok (env := env) hs
      have hneRb : (stmtToks env s ++ .p .rb :: rest).head? ≠ some (.p .rb) := by
        cases hts : stmtToks env s with
        | nil => simp [hts] at hpos
        | cons tk _ => intro hc; exact hhd.1 (by simp [hts] at hc ⊢; exact hc)
      rw [pStmts_nonRb hneRb, h1 k (.p .rb :: rest) hns (by omega) (by simp)]
      have hkPos : 1 ≤ k := by omega
      cases k with
      | zero => omega
      | succ k' =>
        simp only [Parse.pStmts, Option.map_some, stmtFlat_nonSeq env hns]
  cases s with
  | seq a b =>
    have hnsa : ∀ a1 a2, a ≠ .seq a1 a2 := by intro a1 a2 heq; subst heq; cases hs
    have hab : stmtPrintableOk scope a = true ∧ stmtPrintableOk scope b = true := by
      cases a <;> (unfold stmtPrintableOk at hs; try cases hs)
      all_goals (simp only [Bool.and_eq_true] at hs; exact hs)
    have iha := pStmt_pStmts_parse (env := env) a hab.1
    have ihb := pStmt_pStmts_parse (env := env) b hab.2
    refine ⟨fun _ _ hns _ _ => absurd rfl (hns a b), fun n rest hn => ?_⟩
    cases n with
    | zero => omega
    | succ k =>
      have hpa := stmtToks_pos env a
      have hpb := stmtToks_pos env b
      have hhda := stmtToks_head_ok (env := env) hab.1
      have hhdb := stmtToks_head_ok (env := env) hab.2
      have hneRb : (stmtToks env a ++ (stmtToks env b ++ .p .rb :: rest)).head? ≠ some (.p .rb) := by
        cases hta : stmtToks env a with
        | nil => simp [hta] at hpa
        | cons tk _ => intro hc; exact hhda.1 (by simp [hta] at hc ⊢; exact hc)
      have hneEl : (stmtToks env b ++ .p .rb :: rest).head? ≠ some (.id Parse.kwElse) := by
        cases htb : stmtToks env b with
        | nil => simp [htb] at hpb
        | cons tk _ => intro hc; exact hhdb.2.1 (by simp [htb] at hc ⊢; exact hc)
      simp only [stmtToks, List.append_assoc] at hn ⊢
      rw [pStmts_nonRb hneRb]
      rw [iha.1 k (stmtToks env b ++ .p .rb :: rest) hnsa (by simp at hn; omega) hneEl]
      dsimp only
      rw [ihb.2 k rest (by simp at hn; omega)]
      simp only [Option.map_some, stmtFlat, stmtFlat_nonSeq env hnsa, List.singleton_append]
  | skip =>
    refine mkPair (fun n rest _ hn _ => ?_) (fun _ _ h => by cases h)
    cases n with
    | zero => simp [stmtToks] at hn
    | succ k => rfl
  | trap code =>
    refine mkPair (fun n rest _ hn _ => ?_) (fun _ _ h => by cases h)
    cases n with
    | zero => simp [stmtToks] at hn
    | succ k => rfl
  | ret o =>
    refine mkPair (fun n rest _ hn _ => ?_) (fun _ _ h => by cases h)
    cases n with
    | zero => have := stmtToks_pos env (.ret o); omega
    | succ k =>
      cases o with
      | none => rfl
      | some e =>
        unfold stmtPrintableOk at hs
        have hhdE := exprToks_head_not_assign_semi env e
        have hpa : Parse.pAllocStmt (stmtToks env (.ret (some e)) ++ rest) = none := by
          apply pAllocStmt_none
          · intro x f r heq
            simp only [stmtToks, List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq] at heq
            cases hte : exprToks env e with
            | nil => have := exprToks_pos env e; simp [hte] at this
            | cons tk _ => rw [hte] at heq hhdE; simp at heq; exact absurd (by rw [heq.2.1]; rfl) hhdE.1
          · intro f x r heq
            simp only [stmtToks, List.cons_append, List.cons.injEq] at heq
            injection heq.1 with h1; rw [← h1]; decide
        have hnotTrap : ∀ c r', exprToks env e ++ .p .semi :: rest ≠ .p .lp :: .num c .none :: .p .rp :: .p .semi :: r' := by
          intro c r' heq
          cases hte : exprToks env e with
          | nil => have := exprToks_pos env e; simp [hte] at this
          | cons t1 tks1 =>
            rw [hte] at heq; cases tks1 with
            | nil => simp at heq
            | cons t2 tks2 =>
              simp at heq
              exact exprToks_no_num_none env e t2 (by rw [hte]; simp) c heq.2.1
        have hnotSemi : (exprToks env e ++ .p .semi :: rest).head? ≠ some (.p .semi) := by
          cases hte : exprToks env e with
          | nil => have := exprToks_pos env e; simp [hte] at this
          | cons tk _ => rw [hte] at hhdE; simpa using hhdE.2
        have ihe := pExpr_parse (env := env) hs k (.p .semi :: rest) (by simp [stmtToks] at hn; omega) rfl
        have hpstep : ∀ (xs : List Parse.Tok),
            (∀ c r', xs ≠ .p .lp :: .num c .none :: .p .rp :: .p .semi :: r') →
            xs.head? ≠ some (.p .semi) →
            Parse.pAllocStmt (.id Parse.kwReturn :: xs) = none →
            Parse.pStmt (k + 1) (.id Parse.kwReturn :: xs) =
              match Parse.pExpr k xs with
              | some (e', .p .semi :: r) => some (.ret (some e'), r)
              | _ => none := by
          intro xs hnt hns hpa'
          unfold Parse.pStmt; rw [hpa']; dsimp only
          cases xs with
          | nil => rfl
          | cons t1 r1 =>
            cases t1 with
            | p pk1 =>
              cases pk1 with
              | semi => exact absurd rfl hns
              | lp =>
                cases r1 with
                | nil => rfl
                | cons t2 r2 =>
                  cases t2 with
                  | num c sfx =>
                    cases sfx with
                    | none =>
                      cases r2 with
                      | nil => rfl
                      | cons t3 r3 =>
                        cases t3 with
                        | p pk3 =>
                          cases pk3 with
                          | rp =>
                            cases r3 with
                            | nil => rfl
                            | cons t4 r4 =>
                              cases t4 with
                              | p pk4 =>
                                cases pk4 with
                                | semi => exact absurd rfl (hnt c r4)
                                | _ => rfl
                              | _ => rfl
                          | _ => rfl
                        | _ => rfl
                    | _ => rfl
                  | _ => rfl
              | _ => rfl
            | _ => rfl
        simp only [stmtToks, List.append_assoc, List.cons_append, List.nil_append] at hpa ⊢
        rw [hpstep _ hnotTrap hnotSemi hpa, ihe]; rfl
  | alloc x t o =>
    refine mkPair (fun n rest _ hn _ => ?_) (fun _ _ h => by cases h)
    cases n with
    | zero => have := stmtToks_pos env (.alloc x t o); omega
    | succ k =>
      cases t with
      | arr e sz =>
        cases o with
        | none => cases hs
        | some i =>
          unfold stmtPrintableOk at hs; simp only [Bool.and_eq_true] at hs
          unfold tyNameOk at hs; simp only [Bool.and_eq_true] at hs
          simp only [stmtToks, toPStmt, List.append_assoc, List.cons_append, List.nil_append]
          have hpa : Parse.pAllocStmt (.id x.toList :: .p .assign :: .id Parse.kwAllocN :: .p .lp ::
              indexTok i :: .p .comma :: .id Parse.kwSizeof :: .p .lp :: (tyNameToks e ++ .p .rp :: .p .rp :: .p .semi :: rest)) =
              some (.alloc x e (some i), rest) := by
            have hsz := pSizeof_parse hs.1.2.1 (.p .rp :: .p .semi :: rest)
            simp only [List.cons_append, List.nil_append] at hsz
            simp only [Parse.pAllocStmt, Parse.kwAlloc, Parse.kwAllocN, pIndex_parse, hsz, str_toList]
            rfl
          unfold Parse.pStmt; rw [hpa]
      | scalar _ | strct _ | ptr _ | span =>
        cases o with
        | some _ => cases hs
        | none =>
          unfold stmtPrintableOk at hs; simp only [Bool.and_eq_true] at hs
          unfold tyNameOk at hs; simp only [Bool.and_eq_true] at hs
          simp only [stmtToks, toPStmt, List.append_assoc, List.cons_append, List.nil_append]
          have hsz := pSizeof_parse hs.2.1 (.p .rp :: .p .semi :: rest)
          simp only [List.cons_append, List.nil_append] at hsz
          unfold Parse.pStmt
          simp only [Parse.pAllocStmt, ite_true, hsz, str_toList]
  | free x t =>
    refine mkPair (fun n rest _ hn _ => ?_) (fun _ _ h => by cases h)
    cases n with
    | zero => have := stmtToks_pos env (.free x t); omega
    | succ k =>
      cases t with
      | arr _ _ =>
        simp only [stmtToks, toPStmt, List.cons_append, List.nil_append]
        have hpa : Parse.pAllocStmt (.id Parse.kwFreeN :: .p .lp :: .id x.toList :: .p .rp :: .p .semi :: rest) =
            some (.free x none, rest) := by
          simp only [Parse.pAllocStmt, Parse.kwFree, Parse.kwFreeN, str_toList]; rfl
        unfold Parse.pStmt; rw [hpa]
      | scalar _ | strct _ | ptr _ | span =>
        unfold stmtPrintableOk at hs; simp only [Bool.and_eq_true] at hs
        unfold tyNameOk at hs; simp only [Bool.and_eq_true] at hs
        simp only [stmtToks, toPStmt, List.append_assoc, List.cons_append, List.nil_append]
        have hsz := pSizeof_parse hs.2.1 (.p .rp :: .p .semi :: rest)
        simp only [List.cons_append, List.nil_append] at hsz
        unfold Parse.pStmt
        simp only [Parse.pAllocStmt, ite_true, hsz, str_toList]
  | cond c a b =>
    unfold stmtPrintableOk at hs; simp only [Bool.and_eq_true] at hs
    have iha := pStmt_pStmts_parse (env := env) a hs.1.2
    have ihb := pStmt_pStmts_parse (env := env) b hs.2
    have hflatA := blockOf_stmtFlat (env := env) a hs.1.2
    have hflatB := blockOf_stmtFlat (env := env) b hs.2
    have hbodyA : ∀ (m : Nat) (r : List Parse.Tok),
        4 * (stmtToks env a).length + 2 ≤ m →
        Parse.pBody m (.p .lb :: (stmtToks env a ++ .p .rb :: r)) = some (toPStmt env a, r) := by
      intro m r hm
      cases m with
      | zero => omega
      | succ j => simp only [Parse.pBody, iha.2 j r (by omega), hflatA, Option.map_some]
    have hbodyB : ∀ (m : Nat) (r : List Parse.Tok),
        4 * (stmtToks env b).length + 2 ≤ m →
        Parse.pBody m (.p .lb :: (stmtToks env b ++ .p .rb :: r)) = some (toPStmt env b, r) := by
      intro m r hm
      cases m with
      | zero => omega
      | succ j => simp only [Parse.pBody, ihb.2 j r (by omega), hflatB, Option.map_some]
    have hifStep : ∀ (k : Nat) (xs : List Parse.Tok),
        (∀ num r', xs ≠ .num num .none :: .p .rp :: .p .semi :: r') →
        Parse.pStmt (k + 1) (.id Parse.kwIf :: .p .lp :: xs) =
          match Parse.pCond k (.p .lp :: xs) with
          | some (c', r) => match Parse.pBody k r with
            | some (a', .id e :: r') =>
              if e = Parse.kwElse then (Parse.pBody k r').map fun (b', r) => (.cond c' a' b', r)
              else some (.cond c' a' .skip, .id e :: r')
            | some (a', r) => some (.cond c' a' .skip, r)
            | none => none
          | none => none := by
      intro k xs hnt
      have hpa : Parse.pAllocStmt (.id Parse.kwIf :: .p .lp :: xs) = none := by
        apply pAllocStmt_none
        · intro _ _ _ h; cases h
        · intro f _ _ h; simp at h; rw [← h.1]; decide
      unfold Parse.pStmt; rw [hpa]; dsimp only
      cases xs with
      | nil => rfl
      | cons t1 r1 =>
        cases t1 with
        | num num sfx =>
          cases sfx with
          | none =>
            cases r1 with
            | nil => rfl
            | cons t2 r2 =>
              cases t2 with
              | p pk2 =>
                cases pk2 with
                | rp =>
                  cases r2 with
                  | nil => rfl
                  | cons t3 r3 =>
                    cases t3 with
                    | p pk3 =>
                      cases pk3 with
                      | semi => exact absurd rfl (hnt num r3)
                      | _ => rfl
                    | _ => rfl
                | _ => rfl
              | _ => rfl
          | _ => rfl
        | _ => rfl
    have hnotNum : ∀ (r0 : List Parse.Tok) (num : Nat) (r' : List Parse.Tok),
        condExprToks env c ++ .p .rp :: r0 ≠ .num num .none :: .p .rp :: .p .semi :: r' := by
      intro r0 num r' heq
      cases htc : condExprToks env c with
      | nil =>
        have hposC : 1 ≤ (condExprToks env c).length := by
          cases c with
          | un o e' =>
            cases o with
            | isNeg => exact exprToks_pos env _
            | lnot | bnot =>
              dsimp only [condExprToks]
              split
              · simp
              · exact exprToks_pos env _
          | bin o x y =>
            dsimp only [condExprToks]
            split
            · have := exprToks_pos env x; simp; omega
            · exact exprToks_pos env _
          | _ => exact exprToks_pos env _
        simp [htc] at hposC
      | cons tk tks =>
        rw [htc] at heq; simp at heq
        exact condExprToks_no_num_none env c tk (by rw [htc]; simp) num heq.1
    refine mkPair (fun n rest _ hn hneEl => ?_) (fun _ _ h => by cases h)
    cases n with
    | zero => have := stmtToks_pos env (.cond c a b); omega
    | succ k =>
      by_cases hbs : b = .skip
      · subst hbs
        simp only [stmtToks, toPStmt, List.append_assoc, List.cons_append, List.nil_append] at hn ⊢
        rw [hifStep k _ (hnotNum _)]
        have hpc := pCond_parse (env := env) hs.1.1 k (.p .lb :: (stmtToks env a ++ .p .rb :: rest)) (by simp at hn; omega)
        simp only [List.cons_append, List.nil_append] at hpc
        rw [hpc]
        have hba := hbodyA k rest (by simp at hn; omega)
        dsimp only; rw [hba]
        cases rest with
        | nil => rfl
        | cons t r =>
          cases t with
          | id e =>
            have hne : e ≠ Parse.kwElse := fun hc => hneEl (by rw [hc]; rfl)
            simp [hne]
          | _ => rfl
      · have hstEq : stmtToks env (.cond c a b) =
            [.id Parse.kwIf, .p .lp] ++ condExprToks env c ++ [.p .rp, .p .lb] ++ stmtToks env a ++
            [.p .rb, .id Parse.kwElse, .p .lb] ++ stmtToks env b ++ [.p .rb] := by
          cases b <;> first | exact absurd rfl hbs | rfl
        rw [hstEq] at hn ⊢
        simp only [toPStmt, List.append_assoc, List.cons_append, List.nil_append] at hn ⊢
        rw [hifStep k _ (hnotNum _)]
        have hpc := pCond_parse (env := env) hs.1.1 k
          (.p .lb :: (stmtToks env a ++ .p .rb :: .id Parse.kwElse :: .p .lb :: (stmtToks env b ++ .p .rb :: rest)))
          (by simp at hn; omega)
        simp only [List.cons_append, List.nil_append] at hpc
        rw [hpc]
        have hba := hbodyA k (.id Parse.kwElse :: .p .lb :: (stmtToks env b ++ .p .rb :: rest)) (by simp at hn; omega)
        have hbb := hbodyB k rest (by simp at hn; omega)
        dsimp only; rw [hba]; dsimp only
        simp only [ite_true, hbb, Option.map_some]
  | forN x b body =>
    unfold stmtPrintableOk at hs; simp only [Bool.and_eq_true] at hs
    have ih := pStmt_pStmts_parse (env := env) body hs.2
    have hflat := blockOf_stmtFlat (env := env) body hs.2
    refine mkPair (fun n rest _ hn _ => ?_) (fun _ _ h => by cases h)
    cases n with
    | zero => have := stmtToks_pos env (.forN x b body); omega
    | succ k =>
      cases k with
      | zero => simp [stmtToks] at hn; omega
      | succ j =>
        have hpa : Parse.pAllocStmt (stmtToks env (.forN x b body) ++ rest) = none := by
          apply pAllocStmt_none
          · intro _ _ _ h; simp [stmtToks] at h
          · intro f _ _ h; simp [stmtToks] at h; rw [← h.1]; decide
        simp only [stmtToks, toPStmt, List.append_assoc, List.cons_append, List.nil_append] at hpa hn ⊢
        unfold Parse.pStmt; rw [hpa]
        have hbody : Parse.pBody (j + 1) (.p .lb :: (stmtToks env body ++ .p .rb :: rest)) = some (toPStmt env body, rest) := by
          simp only [Parse.pBody, ih.2 j rest (by simp at hn; omega), hflat, Option.map_some]
        simp only [Parse.kwFor, Parse.kwIf, pIndex_parse, Bool.and_self, ite_true,
          hbody, Option.map_some, str_toList]
        rfl
  | forW x b g body =>
    unfold stmtPrintableOk at hs; simp only [Bool.and_eq_true] at hs
    have ih := pStmt_pStmts_parse (env := env) body hs.2
    have hflat := blockOf_stmtFlat (env := env) body hs.2
    refine mkPair (fun n rest _ hn _ => ?_) (fun _ _ h => by cases h)
    cases n with
    | zero => have := stmtToks_pos env (.forW x b g body); omega
    | succ k =>
      cases k with
      | zero => simp [stmtToks] at hn; omega
      | succ j =>
        have hpa : Parse.pAllocStmt (stmtToks env (.forW x b g body) ++ rest) = none := by
          apply pAllocStmt_none
          · intro _ _ _ h; simp [stmtToks] at h
          · intro f _ _ h; simp [stmtToks] at h; rw [← h.1]; decide
        simp only [stmtToks, toPStmt, List.append_assoc, List.cons_append, List.nil_append] at hpa hn ⊢
        unfold Parse.pStmt; rw [hpa]
        have hg := pExpr_parse (env := env) hs.1.2 (j + 1)
          (.p .semi :: .p .incr :: .id x.toList :: .p .rp :: .p .lb :: (stmtToks env body ++ .p .rb :: rest))
          (by simp at hn; omega) rfl
        have hbody : Parse.pBody (j + 1) (.p .lb :: (stmtToks env body ++ .p .rb :: rest)) = some (toPStmt env body, rest) := by
          simp only [Parse.pBody, ih.2 j rest (by simp at hn; omega), hflat, Option.map_some]
        simp only [Parse.kwFor, Parse.kwIf, pIndex_parse, hg, Bool.and_self, ite_true,
          hbody, Option.map_some, str_toList]
        rfl
  | call dst f args | host dst f args =>
    unfold stmtPrintableOk at hs; simp only [Bool.and_eq_true] at hs
    refine mkPair (fun n rest _ hn _ => ?_) (fun _ _ h => by cases h)
    cases n with
    | zero => cases dst <;> (simp [stmtToks] at hn; omega)
    | succ k =>
      have hargs := pArgs_parse (env := env) args hs.2 k (.p .semi :: rest)
        (by cases dst <;> (simp [stmtToks] at hn; omega))
      have hfNotSpec : (f.toList = Parse.kwCsIsNeg || (Parse.csBinOpOf f.toList).isSome ||
          f.toList = Parse.kwSpanOf || f.toList = Parse.kwSpanSub) = false := by
        have h1 : f.toList ≠ ['c','s','_','i','s','_','n','e','g'] := identOk_toList_ne hs.1.2 "cs_is_neg"
        have h2 : f.toList ≠ ['c','s','_','s','l','t'] := identOk_toList_ne hs.1.2 "cs_slt"
        have h3 : f.toList ≠ ['c','s','_','s','l','e'] := identOk_toList_ne hs.1.2 "cs_sle"
        have h4 : f.toList ≠ ['c','s','_','a','d','d','_','o','v','f'] := identOk_toList_ne hs.1.2 "cs_add_ovf"
        have h5 : f.toList ≠ ['c','s','_','s','u','b','_','o','v','f'] := identOk_toList_ne hs.1.2 "cs_sub_ovf"
        have h6 : f.toList ≠ ['c','s','_','m','u','l','_','o','v','f'] := identOk_toList_ne hs.1.2 "cs_mul_ovf"
        have h7 : f.toList ≠ "amcc_span_of".toList := identOk_toList_ne hs.1.2 "amcc_span_of"
        have h8 : f.toList ≠ "amcc_span_sub".toList := identOk_toList_ne hs.1.2 "amcc_span_sub"
        have hcs : Parse.csBinOpOf f.toList = none := by
          simp [Parse.csBinOpOf, Parse.kwCsSlt, Parse.kwCsSle, Parse.kwCsAddOvf, Parse.kwCsSubOvf, Parse.kwCsMulOvf,
            h2, h3, h4, h5, h6]
        simp [hcs, Parse.kwCsIsNeg, Parse.kwSpanOf, Parse.kwSpanSub, h1, h7, h8]
      cases dst with
      | none =>
        have hpa : Parse.pAllocStmt (.id f.toList :: .p .lp :: (intercalateToks [.p .comma] (args.map (exprToks env)) ++ .p .rp :: .p .semi :: rest)) = none := by
          apply pAllocStmt_none
          · intro _ _ _ h; cases h
          · intro f' _ _ h; simp at h; rw [← h.1]
            exact ⟨by simpa [Parse.kwFree] using identOk_toList_ne hs.1.2 "amcc_free",
                   by simpa [Parse.kwFreeN] using identOk_toList_ne hs.1.2 "amcc_free_n"⟩
        have hnotNum : ∀ c r', intercalateToks [.p .comma] (args.map (exprToks env)) ++ .p .rp :: .p .semi :: rest ≠ .num c .none :: .p .rp :: .p .semi :: r' := by
          intro c r' heq
          cases args with
          | nil => simp [intercalateToks] at heq
          | cons e es =>
            have hmem : (intercalateToks [.p .comma] ((e :: es).map (exprToks env)) ++ .p .rp :: .p .semi :: rest).head? = some (.num c .none) := by rw [heq]; rfl
            cases hte : exprToks env e with
            | nil => have := exprToks_pos env e; simp [hte] at this
            | cons tk _ =>
              cases es with
              | nil =>
                simp [intercalateToks, hte] at hmem
                exact exprToks_no_num_none env e tk (by rw [hte]; simp) c hmem
              | cons _ _ =>
                simp [intercalateToks, hte] at hmem
                exact exprToks_no_num_none env e tk (by rw [hte]; simp) c hmem
        have hstep : ∀ (xs : List Parse.Tok),
            (∀ c r', xs ≠ .num c .none :: .p .rp :: .p .semi :: r') →
            Parse.pAllocStmt (.id f.toList :: .p .lp :: xs) = none →
            Parse.pStmt (k + 1) (.id f.toList :: .p .lp :: xs) =
              match Parse.pArgs k xs with
              | some (as, .p .semi :: r) => some (.call none f as, r)
              | _ => none := by
          intro xs hnt hpa'
          have hnif : f.toList ≠ Parse.kwIf := by simpa [Parse.kwIf] using identOk_toList_ne hs.1.2 "if"
          have hnfor : f.toList ≠ Parse.kwFor := by simpa [Parse.kwFor] using identOk_toList_ne hs.1.2 "for"
          have hnret : f.toList ≠ Parse.kwReturn := by simpa [Parse.kwReturn] using identOk_toList_ne hs.1.2 "return"
          unfold Parse.pStmt; rw [hpa']; dsimp only
          cases xs with
          | nil => simp [hnif, hnfor, hnret, hfNotSpec, str_toList]; rfl
          | cons t1 r1 =>
            cases t1 with
            | num c sfx =>
              cases sfx with
              | none =>
                cases r1 with
                | nil => simp [hnif, hnfor, hnret, hfNotSpec, str_toList]; rfl
                | cons t2 r2 =>
                  cases t2 with
                  | p pk2 =>
                    cases pk2 with
                    | rp =>
                      cases r2 with
                      | nil => simp [hnif, hnfor, hnret, hfNotSpec, str_toList]; rfl
                      | cons t3 r3 =>
                        cases t3 with
                        | p pk3 =>
                          cases pk3 with
                          | semi => exact absurd rfl (hnt c r3)
                          | _ => simp [hnif, hnfor, hnret, hfNotSpec, str_toList]; rfl
                        | _ => simp [hnif, hnfor, hnret, hfNotSpec, str_toList]; rfl
                    | _ => simp [hnif, hnfor, hnret, hfNotSpec, str_toList]; rfl
                  | _ => simp [hnif, hnfor, hnret, hfNotSpec, str_toList]; rfl
              | _ => simp [hnif, hnfor, hnret, hfNotSpec, str_toList]; rfl
            | _ => simp [hnif, hnfor, hnret, hfNotSpec, str_toList]; rfl
        simp only [stmtToks, toPStmt, List.append_assoc, List.cons_append, List.nil_append]
        rw [hstep _ hnotNum hpa, hargs]
      | some d =>
        have hpa : Parse.pAllocStmt (.id d.toList :: .p .assign :: .id f.toList :: .p .lp ::
            (intercalateToks [.p .comma] (args.map (exprToks env)) ++ .p .rp :: .p .semi :: rest)) = none := by
          apply pAllocStmt_none
          · intro _ f' _ h; simp at h; rw [← h.2.1]
            exact ⟨by simpa [Parse.kwAlloc] using identOk_toList_ne hs.1.2 "amcc_alloc",
                   by simpa [Parse.kwAllocN] using identOk_toList_ne hs.1.2 "amcc_alloc_n"⟩
          · intro _ _ _ h; cases h
        have hnif : d.toList ≠ Parse.kwIf := by simpa [Parse.kwIf] using identOk_toList_ne hs.1.1 "if"
        have hnfor : d.toList ≠ Parse.kwFor := by simpa [Parse.kwFor] using identOk_toList_ne hs.1.1 "for"
        have hnret : d.toList ≠ Parse.kwReturn := by simpa [Parse.kwReturn] using identOk_toList_ne hs.1.1 "return"
        simp only [stmtToks, toPStmt, List.append_assoc, List.cons_append, List.nil_append]
        unfold Parse.pStmt; rw [hpa]; dsimp only
        simp only [hnif, hnfor, hnret, ite_false, str_toList]
        rw [if_neg (by simpa using hfNotSpec), hargs]
  | assign l e =>
    unfold stmtPrintableOk at hs; simp only [Bool.and_eq_true] at hs
    refine mkPair (fun n rest _ hn _ => ?_) (fun _ _ h => by cases h)
    cases n with
    | zero => have := stmtToks_pos env (.assign l e); omega
    | succ k =>
      have hass := pAssign_parse (env := env) hs.2 k rest (by simpa [stmtToks] using hn)
      rcases lvalToks_head_ok hs.1 with ⟨x, r, heq, hx, _⟩ | ⟨p, r, heq, _⟩
      · have htail := lvalToks_tail_ok l x.toList r heq
        have hpa : Parse.pAllocStmt (lvalToks l ++ .p .assign :: (exprToks env e ++ .p .semi :: rest)) = none := by
          apply pAllocStmt_none
          · intro x' f r' hEq
            rw [heq] at hEq; simp only [List.cons_append, List.cons.injEq] at hEq
            rcases hEq with ⟨_, htl⟩
            rcases htail with rfl | h1 | h2 | h3
            · simp only [List.nil_append, List.cons.injEq] at htl
              have hsp := exprToks_id_lp_is_special env e f r' rest htl.2
              have hne1 : f ≠ Parse.kwAlloc := fun hc => by rw [hc] at hsp; cases hsp
              have hne2 : f ≠ Parse.kwAllocN := fun hc => by rw [hc] at hsp; cases hsp
              exact ⟨hne1, hne2⟩
            · cases r with | nil => cases h1 | cons t _ => simp at h1 htl; rw [h1] at htl; cases htl.1
            · cases r with | nil => cases h2 | cons t _ => simp at h2 htl; rw [h2] at htl; cases htl.1
            · cases r with | nil => cases h3 | cons t _ => simp at h3 htl; rw [h3] at htl; cases htl.1
          · intro f x' r' hEq
            rw [heq] at hEq; simp only [List.cons_append, List.cons.injEq] at hEq
            rcases hEq with ⟨_, htl⟩
            rcases htail with rfl | h1 | h2 | h3
            · simp at htl
            · cases r with | nil => cases h1 | cons t _ => simp at h1 htl; rw [h1] at htl; cases htl.1
            · cases r with | nil => cases h2 | cons t _ => simp at h2 htl; rw [h2] at htl; cases htl.1
            · cases r with | nil => cases h3 | cons t _ => simp at h3 htl; rw [h3] at htl; cases htl.1
        have hnif : x.toList ≠ Parse.kwIf := by simpa [Parse.kwIf] using identOk_toList_ne hx "if"
        have hnfor : x.toList ≠ Parse.kwFor := by simpa [Parse.kwFor] using identOk_toList_ne hx "for"
        have hnret : x.toList ≠ Parse.kwReturn := by simpa [Parse.kwReturn] using identOk_toList_ne hx "return"
        simp only [stmtToks, toPStmt, List.append_assoc, List.cons_append, List.nil_append]
        rw [← hass]; rw [heq] at hpa ⊢
        simp only [List.cons_append] at hpa ⊢
        unfold Parse.pStmt; rw [hpa]; dsimp only
        rcases htail with rfl | h1 | h2 | h3
        · simp only [List.nil_append, hnif, hnfor, hnret, ite_false]
          cases hte : exprToks env e ++ .p .semi :: rest with
          | nil => simp at hte
          | cons t1 r1 =>
            cases t1 with
            | id f =>
              cases r1 with
              | nil => rfl
              | cons t2 r2 =>
                cases t2 with
                | p pk2 =>
                  cases pk2 with
                  | lp =>
                    have hsp := exprToks_id_lp_is_special env e f r2 rest hte
                    simp [hsp]
                  | _ => rfl
                | _ => rfl
            | _ => rfl
        · cases r with
          | nil => cases h1
          | cons t1 r1 =>
            have ht1 : t1 = .p .arrow := by simpa using h1
            subst ht1; simp [hnif, hnfor, hnret]
        · cases r with
          | nil => cases h2
          | cons t1 r1 =>
            have ht1 : t1 = .p .dot := by simpa using h2
            subst ht1; simp [hnif, hnfor, hnret]
        · cases r with
          | nil => cases h3
          | cons t1 r1 =>
            have ht1 : t1 = .p .ls := by simpa using h3
            subst ht1; simp [hnif, hnfor, hnret]
      · simp only [stmtToks, toPStmt, List.append_assoc, List.cons_append, List.nil_append]
        rw [← hass, heq]
        rfl

theorem pStmt_parse {scope : List Ident} {env : Print.Env} {s : Stmt}
    (hs : stmtPrintableOk scope s = true) (hns : ∀ a b, s ≠ .seq a b)
    (n : Nat) (rest : List Parse.Tok)
    (hn : 4 * (stmtToks env s).length ≤ n)
    (hneEl : rest.head? ≠ some (.id Parse.kwElse)) :
    Parse.pStmt n (stmtToks env s ++ rest) = some (toPStmt env s, rest) :=
  (pStmt_pStmts_parse (env := env) s hs).1 n rest hns hn hneEl

theorem pStmts_parse {scope : List Ident} {env : Print.Env} {s : Stmt}
    (hs : stmtPrintableOk scope s = true) (n : Nat) (rest : List Parse.Tok)
    (hn : 4 * (stmtToks env s).length + 1 ≤ n) :
    Parse.pStmts n (stmtToks env s ++ .p .rb :: rest) = some (stmtFlat env s, .p .rb :: rest) :=
  (pStmt_pStmts_parse (env := env) s hs).2 n rest hn

theorem dropUnused_opt (b : Bool) (rest : List Parse.Tok) :
    Parse.dropUnused ((if b then unusedAttrToks else []) ++ .p .assign :: rest) = .p .assign :: rest := by
  cases b <;> rfl

theorem pLocals_parse {scope : List Ident} {env : Print.Env} (unused : Ident → Bool) :
    ∀ (ls : List LocalDef),
    ls.all (fun ld => identOk ld.name && valTyIdentsOk ld.ty && exprPrintableOk scope true ld.init) = true →
    ∀ (n : Nat) (rest : List Parse.Tok),
      4 * (ls.flatMap (localToks env unused)).length + 1 ≤ n →
      Parse.startsTy rest = false →
      Parse.pLocals n (ls.flatMap (localToks env unused) ++ rest) =
        some (ls.map fun ld => (ld.name, ld.ty, toPExpr env ld.init), rest)
  | [], _, n, rest, hn, hst => by
    cases n with
    | zero => omega
    | succ k => simp [Parse.pLocals, hst]
  | ld :: ls, h, n, rest, hn, hst => by
    cases n with
    | zero => omega
    | succ k =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      simp only [List.flatMap_cons, localToks, List.append_assoc, List.cons_append, List.nil_append] at hn ⊢
      have hst1 : Parse.startsTy (declareValToks ld.ty [.id ld.name.toList] ++
          ((if unused ld.name then unusedAttrToks else []) ++
           .p .assign :: (exprToks env ld.init ++ .p .semi :: (ls.flatMap (localToks env unused) ++ rest)))) = true :=
        declareValToks_startsTy ld.ty [.id ld.name.toList] _
      have hns : ((if unused ld.name then unusedAttrToks else []) ++
          .p .assign :: (exprToks env ld.init ++ .p .semi :: (ls.flatMap (localToks env unused) ++ rest))).head? ≠ some (.p .ls) := by
        cases unused ld.name <;> simp [unusedAttrToks]
      have hnp : ((if unused ld.name then unusedAttrToks else []) ++
          .p .assign :: (exprToks env ld.init ++ .p .semi :: (ls.flatMap (localToks env unused) ++ rest))).head? ≠ some (.p .lp) := by
        cases unused ld.name <;> simp [unusedAttrToks]
      obtain ⟨r, hcb, hpd⟩ := declareValToks_parse ld.ty [.id ld.name.toList] (.name ld.name)
        (directDcl_name ld.name).toAny k _ (by simp at hn; omega) hns hnp
      have he := pExpr_parse (env := env) h.1.2 k (.p .semi :: (ls.flatMap (localToks env unused) ++ rest))
        (by simp at hn; omega) rfl
      have hposD := declareValToks_pos ld.ty [.id ld.name.toList]
      have ih := pLocals_parse (env := env) unused ls h.2 k rest
        (by simp only [List.length_append, List.length_cons] at hn; omega) hst
      have hpar : Parse.param (isCptr ld.ty, baseOfTy ld.ty.toTy, dclOfTy ld.ty.toTy (.name ld.name)) = some (ld.name, ld.ty) :=
        param_paramDcl (ld.name, ld.ty)
      unfold Parse.pLocals
      rw [hst1]; simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      rw [hcb]; dsimp only
      rw [hpd]; dsimp only [Option.map_some]
      rw [dropUnused_opt]; dsimp only
      rw [he, hpar]; dsimp only
      rw [ih]; rfl

theorem pFields_parse : ∀ (fs : List (Ident × Ty)) (n : Nat) (rest : List Parse.Tok),
    4 * (fs.flatMap (fun fv => declareToks fv.2 [.id fv.1.toList] ++ [.p .semi])).length + 1 ≤ n →
    Parse.pFields n (fs.flatMap (fun fv => declareToks fv.2 [.id fv.1.toList] ++ [.p .semi]) ++ .p .rb :: rest) =
      some (fs, .p .rb :: rest)
  | [], n, rest, hn => by cases n with | zero => omega | succ k => rfl
  | fv :: fs, n, rest, hn => by
    cases n with
    | zero => omega
    | succ k =>
      simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append] at hn ⊢
      obtain ⟨r, hb, hpd⟩ := declareToks_parse fv.2 [.id fv.1.toList] (.name fv.1)
        (directDcl_name fv.1).toSpec k
        (.p .semi :: (fs.flatMap (fun fv => declareToks fv.2 [.id fv.1.toList] ++ [.p .semi]) ++ .p .rb :: rest))
        (by simp only [List.length_append, List.length_cons] at hn; omega) (by simp) (by simp)
      have hneNil := declareToks_ne_nil fv.2 [.id fv.1.toList]
      have hposD : 1 ≤ (declareToks fv.2 [.id fv.1.toList]).length := by
        cases h : declareToks fv.2 [.id fv.1.toList] with | nil => exact absurd h hneNil | cons _ _ => simp
      have ih := pFields_parse fs k rest (by simp only [List.length_append, List.length_cons] at hn; omega)
      have hneRb : (declareToks fv.2 [.id fv.1.toList] ++
          Parse.Tok.p .semi :: (fs.flatMap (fun fv => declareToks fv.2 [.id fv.1.toList] ++ [.p .semi]) ++ .p .rb :: rest)).head? ≠ some (.p .rb) := by
        cases h : declareToks fv.2 [.id fv.1.toList] with
        | nil => exact absurd h hneNil
        | cons tk tks =>
          rw [h] at hb
          cases tk with
          | id _ => simp
          | _ => cases hb
      have hstep : ∀ (xs : List Parse.Tok), xs.head? ≠ some (.p .rb) →
          Parse.pFields (k + 1) xs =
            match Parse.baseTy xs with
            | some (some b, r) => match Parse.pDcl k r with
              | some (d, .p .semi :: r) => match Parse.tyOf b d with
                | some f => (Parse.pFields k r).map fun (fs, r) => (f :: fs, r)
                | none => none
              | _ => none
            | _ => none := by
        intro xs hxs
        cases xs with
        | nil => rfl
        | cons t _ =>
          cases t with
          | p pk => cases pk <;> first | exact absurd rfl hxs | rfl
          | _ => rfl
      rw [hstep _ hneRb, hb]; dsimp only
      rw [hpd]; dsimp only
      rw [tyOf_dclOfTy]
      simp only [Parse.tyOf, ih, Option.map_some]

theorem isFunDcl_dclOfTy_false : ∀ (t : Ty) (d : Parse.Dcl),
    Parse.isFunDcl d = false → Parse.isFunDcl (dclOfTy t d) = false
  | .scalar _, _, h => h
  | .strct _, _, h => h
  | .span, _, h => h
  | .arr t k, d, h => isFunDcl_dclOfTy_false t (.arr d k) (by simpa [Parse.isFunDcl] using h)
  | .ptr t, d, h => isFunDcl_dclOfTy_false t (.ptr d) (by simpa [Parse.isFunDcl] using h)

theorem isFunDcl_dclOfTy_name (t : Ty) (x : Ident) :
    Parse.isFunDcl (dclOfTy t (.name x)) = false :=
  isFunDcl_dclOfTy_false t (.name x) rfl

theorem constLit_litTok (l : Lit) :
    Parse.constLit (match l with | .u8 _ => .u8 | .u32 _ => .u32 | .u64 _ => .u64 | .bool _ => .bool) (litTok l) = some l := by
  cases l with
  | u8 v =>
    have hlt : v.toNat < 256 := v.toNat_lt
    simp [litTok, Parse.constLit, hlt]
  | u32 v =>
    have hlt : v.toNat < 4294967296 := v.toNat_lt
    simp [litTok, Parse.constLit, hlt]
  | u64 v =>
    have hlt : v.toNat < 18446744073709551616 := v.toNat_lt
    simp [litTok, Parse.constLit, hlt]
  | bool b => cases b <;> rfl

theorem declareToks_head_id : ∀ (t : Ty) (xt : List Parse.Tok),
    ∃ k, (declareToks t xt).head? = some (.id k) ∧
      k ≠ Parse.kwTypedef ∧ k ≠ Parse.kwNoreturn ∧
      k ≠ Parse.kwStatic ∧ k ≠ Parse.kwExtern ∧ k ≠ Parse.kwConst
  | .scalar s, _ => by
    cases s <;> refine ⟨_, rfl, by decide, by decide, by decide, by decide, by decide⟩
  | .strct _, _ => ⟨Parse.kwStruct, rfl, by decide, by decide, by decide, by decide, by decide⟩
  | .span, _ => ⟨Parse.kwSpan, rfl, by decide, by decide, by decide, by decide, by decide⟩
  | .arr t _, xt => declareToks_head_id t _
  | .ptr (.arr t _), xt => declareToks_head_id (.arr t _) _
  | .ptr (.scalar s), xt => declareToks_head_id (.scalar s) _
  | .ptr (.strct n), xt => declareToks_head_id (.strct n) _
  | .ptr (.ptr t), xt => declareToks_head_id (.ptr t) _
  | .ptr .span, xt => declareToks_head_id .span _

theorem funSigToks_head_id (fd : FunDef) :
    ∃ k, (funSigToks fd).head? = some (.id k) ∧
      k ≠ Parse.kwTypedef ∧ k ≠ Parse.kwNoreturn ∧
      k ≠ Parse.kwStatic ∧ k ≠ Parse.kwExtern := by
  cases hret : fd.ret with
  | none =>
    refine ⟨Parse.kwVoid, ?_, by decide, by decide, by decide, by decide⟩
    simp [funSigToks, hret]
  | some vt =>
    cases vt with
    | cptr t =>
      refine ⟨Parse.kwConst, ?_, by decide, by decide, by decide, by decide⟩
      simp [funSigToks, hret, declareValToks]
    | scalar s =>
      obtain ⟨k, hk, h1, h2, h3, h4, _⟩ := declareToks_head_id (.scalar s) _
      exact ⟨k, by simpa [funSigToks, hret, declareValToks] using hk, h1, h2, h3, h4⟩
    | ptr t =>
      obtain ⟨k, hk, h1, h2, h3, h4, _⟩ := declareToks_head_id (.ptr t) _
      exact ⟨k, by simpa [funSigToks, hret, declareValToks] using hk, h1, h2, h3, h4⟩
    | span =>
      obtain ⟨k, hk, h1, h2, h3, h4, _⟩ := declareToks_head_id .span _
      exact ⟨k, by simpa [funSigToks, hret, declareValToks] using hk, h1, h2, h3, h4⟩

theorem pStruct_none_of_head {n : Nat} {k : List Char} {r : List Parse.Tok} (h : k ≠ Parse.kwTypedef) :
    Parse.pStruct n (.id k :: r) = none := by
  unfold Parse.pStruct; split
  · rename_i t s nm r' heq; simp at heq; rw [← heq.1]; simp [h]
  · rfl

theorem pTrapProto_none_of_head {k : List Char} {r : List Parse.Tok} (h : k ≠ Parse.kwNoreturn) :
    Parse.pTrapProto (.id k :: r) = none := by
  unfold Parse.pTrapProto; split
  · rename_i nr _ _ _ _ _ heq; simp at heq; rw [← heq.1]; simp [h]
  · rfl

theorem pItem_allocInc (n : Nat) (rest : List Parse.Tok) :
    Parse.pItem n (.allocInc :: rest) = some (.allocInc, rest) := rfl

theorem pItem_spanHdr (n : Nat) (rest : List Parse.Tok) :
    Parse.pItem n (.spanHdr :: rest) = some (.spanHdr, rest) := rfl

theorem pItem_trapProto (n : Nat) (rest : List Parse.Tok) :
    Parse.pItem n (trapProtoToks ++ rest) = some (.trapProto, rest) := rfl

theorem pItem_structDef (sd : StructDef) (n : Nat) (rest : List Parse.Tok)
    (hn : 4 * (structDefToks sd).length + 1 ≤ n) :
    Parse.pItem n (structDefToks sd ++ rest) = some (.strct sd, rest) := by
  simp only [structDefToks, List.append_assoc, List.cons_append, List.nil_append] at hn ⊢
  have hf := pFields_parse sd.fields n (.id sd.name.toList :: .p .semi :: rest)
    (by simp only [List.length_append, List.length_cons, List.length_nil] at hn; omega)
  simp [Parse.pItem, Parse.pStruct, hf, str_toList]

theorem pItem_constDef (c : ConstDef) (n : Nat) (rest : List Parse.Tok)
    (hn : 4 * (constDefToks c).length + 1 ≤ n) :
    Parse.pItem n (constDefToks c ++ rest) = some (.cnst c, rest) := by
  have hlt : 5 ≤ n := by simp [constDefToks] at hn; omega
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  cases c with
  | mk nm val =>
    have hne : Parse.kwConst ≠ Parse.kwInline := by decide
    cases val with
    | u8 v =>
      have hcl := constLit_litTok (.u8 v)
      have hb := baseTy_scalar .u8 (.id nm.toList :: .p .assign :: litTok (.u8 v) :: .p .semi :: rest)
      have hcb : Parse.cBaseTy (.id Parse.kwConst :: scalarTyTok .u8 :: .id nm.toList :: .p .assign :: litTok (.u8 v) :: .p .semi :: rest) =
          some ((true, some (.scalar .u8)), .id nm.toList :: .p .assign :: litTok (.u8 v) :: .p .semi :: rest) := by
        simp only [Parse.cBaseTy, ite_true, hb, Option.map_some]
      unfold constDefToks; simp only [List.cons_append, List.nil_append]
      unfold Parse.pItem
      rw [pStruct_none_of_head (by decide), pTrapProto_none_of_head (by decide)]
      unfold Parse.pDecl; dsimp only
      simp only [hne, decide_false, Bool.and_false, Bool.false_eq_true, ite_false, ite_true]
      rw [hcb]; dsimp only
      simp only [Parse.pDcl, Parse.pDirect, Parse.pSuffix, Parse.isFunDcl, Bool.false_eq_true, ite_false, ite_true, str_toList, hcl]
      rfl
    | u32 v =>
      have hcl := constLit_litTok (.u32 v)
      have hb := baseTy_scalar .u32 (.id nm.toList :: .p .assign :: litTok (.u32 v) :: .p .semi :: rest)
      have hcb : Parse.cBaseTy (.id Parse.kwConst :: scalarTyTok .u32 :: .id nm.toList :: .p .assign :: litTok (.u32 v) :: .p .semi :: rest) =
          some ((true, some (.scalar .u32)), .id nm.toList :: .p .assign :: litTok (.u32 v) :: .p .semi :: rest) := by
        simp only [Parse.cBaseTy, ite_true, hb, Option.map_some]
      unfold constDefToks; simp only [List.cons_append, List.nil_append]
      unfold Parse.pItem
      rw [pStruct_none_of_head (by decide), pTrapProto_none_of_head (by decide)]
      unfold Parse.pDecl; dsimp only
      simp only [hne, decide_false, Bool.and_false, Bool.false_eq_true, ite_false, ite_true]
      rw [hcb]; dsimp only
      simp only [Parse.pDcl, Parse.pDirect, Parse.pSuffix, Parse.isFunDcl, Bool.false_eq_true, ite_false, ite_true, str_toList, hcl]
      rfl
    | u64 v =>
      have hcl := constLit_litTok (.u64 v)
      have hb := baseTy_scalar .u64 (.id nm.toList :: .p .assign :: litTok (.u64 v) :: .p .semi :: rest)
      have hcb : Parse.cBaseTy (.id Parse.kwConst :: scalarTyTok .u64 :: .id nm.toList :: .p .assign :: litTok (.u64 v) :: .p .semi :: rest) =
          some ((true, some (.scalar .u64)), .id nm.toList :: .p .assign :: litTok (.u64 v) :: .p .semi :: rest) := by
        simp only [Parse.cBaseTy, ite_true, hb, Option.map_some]
      unfold constDefToks; simp only [List.cons_append, List.nil_append]
      unfold Parse.pItem
      rw [pStruct_none_of_head (by decide), pTrapProto_none_of_head (by decide)]
      unfold Parse.pDecl; dsimp only
      simp only [hne, decide_false, Bool.and_false, Bool.false_eq_true, ite_false, ite_true]
      rw [hcb]; dsimp only
      simp only [Parse.pDcl, Parse.pDirect, Parse.pSuffix, Parse.isFunDcl, Bool.false_eq_true, ite_false, ite_true, str_toList, hcl]
      rfl
    | bool v =>
      have hcl := constLit_litTok (.bool v)
      have hb := baseTy_scalar .bool (.id nm.toList :: .p .assign :: litTok (.bool v) :: .p .semi :: rest)
      have hcb : Parse.cBaseTy (.id Parse.kwConst :: scalarTyTok .bool :: .id nm.toList :: .p .assign :: litTok (.bool v) :: .p .semi :: rest) =
          some ((true, some (.scalar .bool)), .id nm.toList :: .p .assign :: litTok (.bool v) :: .p .semi :: rest) := by
        simp only [Parse.cBaseTy, ite_true, hb, Option.map_some]
      unfold constDefToks; simp only [List.cons_append, List.nil_append]
      unfold Parse.pItem
      rw [pStruct_none_of_head (by decide), pTrapProto_none_of_head (by decide)]
      unfold Parse.pDecl; dsimp only
      simp only [hne, decide_false, Bool.and_false, Bool.false_eq_true, ite_false, ite_true]
      rw [hcb]; dsimp only
      simp only [Parse.pDcl, Parse.pDirect, Parse.pSuffix, Parse.isFunDcl, Bool.false_eq_true, ite_false, ite_true, str_toList, hcl]
      rfl

def pDeclBody (n : Nat) (isRo : Bool) (st : Parse.Stor) (ts : List Parse.Tok) :
    Option (Parse.Item × List Parse.Tok) :=
  match Parse.cBaseTy ts with
  | some ((isC, b), r) => match Parse.pDcl n r with
    | some (d, r) =>
      if Parse.isFunDcl d then
        if isRo then none
        else match Parse.funOf isC b d with
          | some sg => match r with
            | .p .semi :: r => some (.proto st sg, r)
            | .p .lb :: r => match Parse.pLocals n r with
              | some (ls, r) => match Parse.pStmts n r with
                | some (ss, .p .rb :: r) => (Parse.blockOf ss).map fun body => (.fn st sg ls body, r)
                | _ => none
              | none => none
            | _ => none
          | none => none
      else if isC then
        match st, b, d, r with
        | .stat, some (.scalar t), .name x, .p .assign :: tk :: .p .semi :: r =>
          if isRo then none else (Parse.constLit t tk).map fun l => (.cnst ⟨x, l⟩, r)
        | _, _, _, _ => none
      else match b, r with
        | some b, .p .semi :: r =>
          (Parse.tyOf b d).map fun (x, t) => (if isRo then .roGlob st ⟨x, t⟩ else .glob st ⟨x, t⟩, r)
        | _, _ => none
    | none => none
  | none => none

theorem pDecl_id_none (n : Nat) (k : List Char) (r : List Parse.Tok)
    (hns : k ≠ Parse.kwStatic) (hne : k ≠ Parse.kwExtern) :
    Parse.pDecl n (.id k :: r) = pDeclBody n false .none (.id k :: r) := by
  cases r with
  | nil => simp [Parse.pDecl, pDeclBody, hns, hne]; rfl
  | cons t r' => cases t <;> (simp [Parse.pDecl, pDeclBody, hns, hne]; rfl)

theorem pDecl_ext (n : Nat) (r : List Parse.Tok) :
    Parse.pDecl n (.id Parse.kwExtern :: r) = pDeclBody n false .ext r := by
  cases r with
  | nil => rfl
  | cons t r' => cases t <;> rfl

theorem pDecl_ro_id_none (n : Nat) (k : List Char) (r : List Parse.Tok)
    (hns : k ≠ Parse.kwStatic) (hne : k ≠ Parse.kwExtern) :
    Parse.pDecl n (.roMark :: .id k :: r) = pDeclBody n true .none (.id k :: r) := by
  cases r with
  | nil => simp [Parse.pDecl, pDeclBody, hns, hne]; rfl
  | cons t r' => cases t <;> (simp [Parse.pDecl, pDeclBody, hns, hne]; rfl)

theorem pDecl_ro_ext (n : Nat) (r : List Parse.Tok) :
    Parse.pDecl n (.roMark :: .id Parse.kwExtern :: r) = pDeclBody n true .ext r := by
  cases r with
  | nil => rfl
  | cons t r' => cases t <;> rfl

theorem pDecl_global_core (isRo : Bool) (st : Parse.Stor) (g : GlobalDef) (n : Nat) (rest : List Parse.Tok)
    (hn : 4 * (declareToks g.ty [.id g.name.toList]).length + 1 ≤ n) :
    pDeclBody n isRo st (declareToks g.ty [.id g.name.toList] ++ .p .semi :: rest) =
      some (if isRo then .roGlob st g else .glob st g, rest) := by
  obtain ⟨r, hb, hpd⟩ := declareToks_parse g.ty [.id g.name.toList] (.name g.name)
    (directDcl_name g.name).toSpec n (.p .semi :: rest) hn (by simp) (by simp)
  obtain ⟨k, hk, _, _, _, _, hnc⟩ := declareToks_head_id g.ty [.id g.name.toList]
  have hnc' : (declareToks g.ty [.id g.name.toList] ++ .p .semi :: rest).head? ≠ some (.id Parse.kwConst) := by
    cases hd : declareToks g.ty [.id g.name.toList] with
    | nil => simp [hd] at hk
    | cons tk _ => rw [hd] at hk; simp at hk; subst hk; simp [hnc]
  have hcb := cBaseTy_of_baseTy hnc' hb
  unfold pDeclBody
  rw [hcb]; dsimp only
  rw [hpd]; dsimp only
  rw [isFunDcl_dclOfTy_name]
  simp only [Bool.false_eq_true, ite_false]
  rw [tyOf_dclOfTy]; rfl

theorem pItem_globalExtDef (g : GlobalDef) (n : Nat) (rest : List Parse.Tok)
    (hn : 4 * (globalExtDefToks g).length + 1 ≤ n) :
    Parse.pItem n (globalExtDefToks g ++ rest) = some (.glob .none g, rest) := by
  obtain ⟨k, hk, hnt, hnn, hns, hne, _⟩ := declareToks_head_id g.ty [.id g.name.toList]
  have hcore := pDecl_global_core false .none g n rest (by simp [globalExtDefToks] at hn; omega)
  simp only [globalExtDefToks, List.append_assoc, List.cons_append, List.nil_append] at hcore ⊢
  cases hd : declareToks g.ty [.id g.name.toList] with
  | nil => simp [hd] at hk
  | cons tk tks =>
    rw [hd] at hk hcore; simp at hk; subst hk
    simp only [List.cons_append] at hcore ⊢
    unfold Parse.pItem
    rw [pStruct_none_of_head hnt, pTrapProto_none_of_head hnn, pDecl_id_none n k _ hns hne]
    exact hcore

theorem pItem_globalExtern (g : GlobalDef) (n : Nat) (rest : List Parse.Tok)
    (hn : 4 * (globalExternToks g).length + 1 ≤ n) :
    Parse.pItem n (globalExternToks g ++ rest) = some (.glob .ext g, rest) := by
  have hcore := pDecl_global_core false .ext g n rest (by simp [globalExternToks] at hn; omega)
  simp only [globalExternToks, List.append_assoc, List.cons_append, List.nil_append]
  unfold Parse.pItem
  rw [pStruct_none_of_head (by decide), pTrapProto_none_of_head (by decide), pDecl_ext]
  simpa [List.append_assoc] using hcore

theorem pItem_roGlobalExtDef (g : GlobalDef) (n : Nat) (rest : List Parse.Tok)
    (hn : 4 * (roGlobalExtDefToks g).length + 1 ≤ n) :
    Parse.pItem n (roGlobalExtDefToks g ++ rest) = some (.roGlob .none g, rest) := by
  obtain ⟨k, hk, _, _, hns, hne, _⟩ := declareToks_head_id g.ty [.id g.name.toList]
  have hcore := pDecl_global_core true .none g n rest (by simp [roGlobalExtDefToks, globalExtDefToks] at hn; omega)
  simp only [roGlobalExtDefToks, globalExtDefToks, List.append_assoc, List.cons_append, List.nil_append] at hcore ⊢
  cases hd : declareToks g.ty [.id g.name.toList] with
  | nil => simp [hd] at hk
  | cons tk tks =>
    rw [hd] at hk hcore; simp at hk; subst hk
    simp only [List.cons_append] at hcore ⊢
    unfold Parse.pItem Parse.pStruct Parse.pTrapProto
    dsimp only
    rw [pDecl_ro_id_none n k _ hns hne]
    exact hcore

theorem pItem_roGlobalExtern (g : GlobalDef) (n : Nat) (rest : List Parse.Tok)
    (hn : 4 * (roGlobalExternToks g).length + 1 ≤ n) :
    Parse.pItem n (roGlobalExternToks g ++ rest) = some (.roGlob .ext g, rest) := by
  have hcore := pDecl_global_core true .ext g n rest (by simp [roGlobalExternToks, globalExternToks] at hn; omega)
  simp only [roGlobalExternToks, globalExternToks, List.append_assoc, List.cons_append, List.nil_append]
  unfold Parse.pItem Parse.pStruct Parse.pTrapProto
  dsimp only
  rw [pDecl_ro_ext]
  simpa [List.append_assoc] using hcore

theorem pItem_funProto (fd : FunDef) (n : Nat) (rest : List Parse.Tok)
    (hn : 4 * (funProtoToks fd).length + 1 ≤ n) :
    Parse.pItem n (funProtoToks fd ++ rest) = some (.proto .none (Parse.FunDef.sig fd), rest) := by
  obtain ⟨k, hk, hnt, hnn, hns, hne⟩ := funSigToks_head_id fd
  obtain ⟨isC, b, d, r, hcb, hpd, hfun, hfo⟩ :=
    funSigToks_parse fd n (.p .semi :: rest) (by simp [funProtoToks] at hn; omega) (by simp) (by simp)
  simp only [funProtoToks, List.append_assoc, List.cons_append, List.nil_append]
  cases hf : funSigToks fd with
  | nil => simp [hf] at hk
  | cons tk tks =>
    rw [hf] at hk hcb; simp at hk; subst hk
    simp only [List.cons_append] at hcb ⊢
    unfold Parse.pItem
    rw [pStruct_none_of_head hnt, pTrapProto_none_of_head hnn, pDecl_id_none n k _ hns hne]
    unfold pDeclBody
    rw [hcb]; dsimp only
    rw [hpd]; dsimp only
    rw [hfun]; simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [hfo]

theorem pItem_funDef (env : Print.Env) (unused : Ident → Bool) (fd : FunDef)
    (hfd : funPrintableOk fd = true) (n : Nat) (rest : List Parse.Tok)
    (hn : 4 * (funDefToks env unused fd).length + 1 ≤ n) :
    let env' := env.forFun fd
    Parse.pItem n (funDefToks env unused fd ++ rest) =
      some (.fn .none (Parse.FunDef.sig fd)
        (fd.locals.map fun ld => (ld.name, ld.ty, toPExpr env' ld.init))
        (toPStmt env' fd.body), rest) := by
  intro env'
  unfold funPrintableOk at hfd; simp only [Bool.and_eq_true] at hfd
  obtain ⟨k, hk, hnt, hnn, hns, hne⟩ := funSigToks_head_id fd
  have hstBody : Parse.startsTy (stmtToks env' fd.body ++ .p .rb :: rest) = false :=
    (stmtToks_head_ok (env := env') hfd.2).2.2 (.p .rb :: rest)
  have hnLen : 4 * ((funSigToks fd).length + 1 + (fd.locals.flatMap (localToks env' unused)).length + (stmtToks env' fd.body).length + 1) + 1 ≤ n := by
    simpa only [funDefToks, env', List.length_append, List.length_cons, List.length_nil] using hn
  obtain ⟨isC, b, d, r, hcb, hpd, hfun, hfo⟩ :=
    funSigToks_parse fd n (.p .lb :: (fd.locals.flatMap (localToks env' unused) ++ stmtToks env' fd.body ++ .p .rb :: rest))
      (by omega) (by simp) (by simp)
  have hloc := pLocals_parse (env := env') unused fd.locals hfd.1.2 n (stmtToks env' fd.body ++ .p .rb :: rest)
    (by omega) hstBody
  have hstmts := pStmts_parse (env := env') hfd.2 n rest (by omega)
  have hflat := blockOf_stmtFlat (env := env') fd.body hfd.2
  simp only [funDefToks, List.append_assoc, List.cons_append, List.nil_append]
  cases hf : funSigToks fd with
  | nil => simp [hf] at hk
  | cons tk tks =>
    rw [hf] at hk hcb; simp at hk; subst hk
    simp only [List.cons_append, List.append_assoc] at hcb ⊢
    unfold Parse.pItem
    rw [pStruct_none_of_head hnt, pTrapProto_none_of_head hnn, pDecl_id_none n k _ hns hne]
    unfold pDeclBody
    rw [hcb]; dsimp only
    rw [hpd]; dsimp only
    rw [hfun]; simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [hfo]; dsimp only
    have hloc' : Parse.pLocals n (fd.locals.flatMap (localToks env' unused) ++ (stmtToks env' fd.body ++ .p .rb :: rest)) =
        some (fd.locals.map fun ld => (ld.name, ld.ty, toPExpr env' ld.init), stmtToks env' fd.body ++ .p .rb :: rest) := hloc
    rw [List.append_assoc, hloc']; dsimp only
    rw [hstmts]; dsimp only
    rw [hflat]; rfl

theorem pItemsF_segs (n : Nat) :
    ∀ (segs : List (List Parse.Tok × Parse.Item)) (k : Nat),
      segs.length ≤ k →
      (∀ s ∈ segs, 1 ≤ s.1.length ∧ ∀ rest, Parse.pItem n (s.1 ++ rest) = some (s.2, rest)) →
      Parse.pItemsF k n (segs.flatMap Prod.fst) = some (segs.map Prod.snd)
  | [], k, _, _ => by cases k <;> rfl
  | (seg, it) :: segs, k, hk, hall => by
    cases k with
    | zero => simp at hk
    | succ k' =>
      have h1 := hall (seg, it) (by simp)
      have hrest := pItemsF_segs n segs k' (by simp at hk; omega) (fun s hs => hall s (by simp [hs]))
      cases hseg : seg with
      | nil => simp [hseg] at h1
      | cons tk tks =>
        simp only [List.flatMap_cons, List.map_cons, List.cons_append]
        unfold Parse.pItemsF
        have hitem : Parse.pItem n (tk :: (tks ++ segs.flatMap Prod.fst)) = some (it, segs.flatMap Prod.fst) := by
          simpa [hseg] using h1.2 (segs.flatMap Prod.fst)
        rw [hitem]; dsimp only; rw [hrest]; rfl

theorem segs_length_le_flatMap {α : Type} : ∀ (segs : List (List Parse.Tok × α)),
    (∀ s ∈ segs, 1 ≤ s.1.length) →
    segs.length ≤ (segs.flatMap Prod.fst).length
  | [], _ => by simp
  | s :: segs, hall => by
    have h1 := hall s (by simp)
    have h2 := segs_length_le_flatMap segs (fun x hx => hall x (by simp [hx]))
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    omega

theorem seg_length_le_flatMap {α : Type} : ∀ {segs : List (List Parse.Tok × α)} {s : List Parse.Tok × α},
    s ∈ segs → s.1.length ≤ (segs.flatMap Prod.fst).length
  | [], _, h => by cases h
  | a :: as, s, h => by
    simp only [List.mem_cons] at h
    simp only [List.flatMap_cons, List.length_append]
    rcases h with rfl | hmem
    · omega
    · have := seg_length_le_flatMap hmem; omega

def headerBodyItems (p : Program) : List Parse.Item :=
  (if p.funs.any (fun fd => Print.Stmt.hasTrap fd.body) then [.trapProto] else []) ++
  p.structs.map .strct ++
  p.consts.map .cnst ++
  p.globals.map (.glob .ext) ++
  p.ro.map (.roGlob .ext) ++
  p.funs.map (fun fd => .proto .none (Parse.FunDef.sig fd))

def headerItems (p : Program) : List Parse.Item :=
  (if p.funs.any (fun fd => Print.Stmt.hasAlloc fd.body) then [.allocInc] else []) ++
  (if Print.usesSpan p then [.spanHdr] else []) ++
  headerBodyItems p

theorem items_headerBody (p : Program) (hpr : PrintableOk p = true) :
    Parse.items (Parse.headerBody p) = some (headerItems p) := by
  let segs : List (List Parse.Tok × Parse.Item) :=
    (if p.funs.any (fun fd => Print.Stmt.hasAlloc fd.body) then [([.allocInc], .allocInc)] else []) ++
    (if Print.usesSpan p then [([.spanHdr], .spanHdr)] else []) ++
    (if p.funs.any (fun fd => Print.Stmt.hasTrap fd.body) then [(trapProtoToks, .trapProto)] else []) ++
    p.structs.map (fun sd => (structDefToks sd, .strct sd)) ++
    p.consts.map (fun c => (constDefToks c, .cnst c)) ++
    p.globals.map (fun g => (globalExternToks g, .glob .ext g)) ++
    p.ro.map (fun g => (roGlobalExternToks g, .roGlob .ext g)) ++
    p.funs.map (fun fd => (funProtoToks fd, .proto .none (Parse.FunDef.sig fd)))
  have hflat : segs.flatMap Prod.fst = headerBodyToks p := by
    simp only [segs, headerBodyToks, List.flatMap_append, List.flatMap_map]
    have h1 : ((if p.funs.any (fun fd => Print.Stmt.hasAlloc fd.body) then [([Parse.Tok.allocInc], Parse.Item.allocInc)] else []).flatMap Prod.fst) =
        if p.funs.any (fun fd => Print.Stmt.hasAlloc fd.body) then [.allocInc] else [] := by split <;> rfl
    have h2 : ((if Print.usesSpan p then [([Parse.Tok.spanHdr], Parse.Item.spanHdr)] else []).flatMap Prod.fst) =
        if Print.usesSpan p then [.spanHdr] else [] := by split <;> rfl
    have h3 : ((if p.funs.any (fun fd => Print.Stmt.hasTrap fd.body) then [(trapProtoToks, Parse.Item.trapProto)] else []).flatMap Prod.fst) =
        if p.funs.any (fun fd => Print.Stmt.hasTrap fd.body) then trapProtoToks else [] := by split <;> simp
    rw [h1, h2, h3]
  have hmap : segs.map Prod.snd = headerItems p := by
    simp only [segs, headerItems, headerBodyItems, List.map_append, List.map_map, Function.comp_def, List.append_assoc]
    have h1 : ((if p.funs.any (fun fd => Print.Stmt.hasAlloc fd.body) then [([Parse.Tok.allocInc], Parse.Item.allocInc)] else []).map Prod.snd) =
        if p.funs.any (fun fd => Print.Stmt.hasAlloc fd.body) then [.allocInc] else [] := by split <;> rfl
    have h2 : ((if Print.usesSpan p then [([Parse.Tok.spanHdr], Parse.Item.spanHdr)] else []).map Prod.snd) =
        if Print.usesSpan p then [.spanHdr] else [] := by split <;> rfl
    have h3 : ((if p.funs.any (fun fd => Print.Stmt.hasTrap fd.body) then [(trapProtoToks, Parse.Item.trapProto)] else []).map Prod.snd) =
        if p.funs.any (fun fd => Print.Stmt.hasTrap fd.body) then [.trapProto] else [] := by split <;> rfl
    rw [h1, h2, h3]
  have hall : ∀ s ∈ segs, 1 ≤ s.1.length ∧ ∀ rest, Parse.pItem (4 * ((segs.flatMap Prod.fst).length + 1)) (s.1 ++ rest) = some (s.2, rest) := by
    intro s hs
    have hle : 4 * s.1.length + 1 ≤ 4 * ((segs.flatMap Prod.fst).length + 1) := by
      have := seg_length_le_flatMap hs; omega
    simp only [segs, List.mem_append, List.mem_map] at hs
    rcases hs with (((((((h | h) | h) | ⟨sd, _, rfl⟩) | ⟨c, _, rfl⟩) | ⟨g, _, rfl⟩) | ⟨g, _, rfl⟩) | ⟨fd, _, rfl⟩)
    · split at h
      · simp at h; subst h; exact ⟨by simp, pItem_allocInc _⟩
      · simp at h
    · split at h
      · simp at h; subst h; exact ⟨by simp, pItem_spanHdr _⟩
      · simp at h
    · split at h
      · simp at h; subst h; exact ⟨by simp [trapProtoToks], pItem_trapProto _⟩
      · simp at h
    · exact ⟨by simp [structDefToks], fun rest => pItem_structDef sd _ rest hle⟩
    · exact ⟨by simp [constDefToks], fun rest => pItem_constDef c _ rest hle⟩
    · exact ⟨by simp [globalExternToks], fun rest => pItem_globalExtern g _ rest hle⟩
    · exact ⟨by simp [roGlobalExternToks, globalExternToks], fun rest => pItem_roGlobalExtern g _ rest hle⟩
    · exact ⟨by simp [funProtoToks], fun rest => pItem_funProto fd _ rest hle⟩
  unfold Parse.items
  rw [lex_headerBody p hpr]; simp only [bind, Option.bind]
  rw [← hflat, ← hmap]
  exact pItemsF_segs _ segs _ (Nat.le_trans (segs_length_le_flatMap segs (fun s hs => (hall s hs).1)) (Nat.le_succ _)) hall

def implItems (ss : List StructDef) (p : Program) : List Parse.Item :=
  let env : Print.Env := { structs := ss, globals := Wf.allGlobals p.globals p.ro }
  p.globals.map (.glob .none) ++
  p.ro.map (.roGlob .none) ++
  p.funs.map fun fd =>
    let env' := env.forFun fd
    .fn .none (Parse.FunDef.sig fd)
      (fd.locals.map fun ld => (ld.name, ld.ty, toPExpr env' ld.init))
      (toPStmt env' fd.body)

theorem items_implBody (ss : List StructDef) (p : Program) (hpr : PrintableOk p = true) :
    Parse.items (Parse.implBody ss p) = some (implItems ss p) := by
  let env : Print.Env := { structs := ss, globals := Wf.allGlobals p.globals p.ro }
  let unusedOf (fd : FunDef) : Ident → Bool :=
    fun x => !(Print.occursId x.toList (Print.stmt (env.forFun fd) 1 fd.body).toList)
  let segs : List (List Parse.Tok × Parse.Item) :=
    p.globals.map (fun g => (globalExtDefToks g, .glob .none g)) ++
    p.ro.map (fun g => (roGlobalExtDefToks g, .roGlob .none g)) ++
    p.funs.map fun fd =>
      let env' := env.forFun fd
      (funDefToks env (unusedOf fd) fd,
       .fn .none (Parse.FunDef.sig fd)
         (fd.locals.map fun ld => (ld.name, ld.ty, toPExpr env' ld.init))
         (toPStmt env' fd.body))
  have hflat : segs.flatMap Prod.fst = implBodyToks ss p := by
    simp only [segs, implBodyToks, env, unusedOf, List.flatMap_append, List.flatMap_map]
  have hmap : segs.map Prod.snd = implItems ss p := by
    simp only [segs, implItems, env, List.map_append, List.map_map, Function.comp_def]
  have hprFuns : ∀ fd ∈ p.funs, funPrintableOk fd = true := by
    unfold PrintableOk at hpr; simp only [Bool.and_eq_true, List.all_eq_true] at hpr
    intro fd hmem; exact (hpr.2 fd hmem).2
  have hall : ∀ s ∈ segs, 1 ≤ s.1.length ∧ ∀ rest, Parse.pItem (4 * ((segs.flatMap Prod.fst).length + 1)) (s.1 ++ rest) = some (s.2, rest) := by
    intro s hs
    have hle : 4 * s.1.length + 1 ≤ 4 * ((segs.flatMap Prod.fst).length + 1) := by
      have := seg_length_le_flatMap hs; omega
    simp only [segs, List.mem_append, List.mem_map] at hs
    rcases hs with ((⟨g, _, rfl⟩ | ⟨g, _, rfl⟩) | ⟨fd, hmem, rfl⟩)
    · exact ⟨by simp [globalExtDefToks], fun rest => pItem_globalExtDef g _ rest hle⟩
    · exact ⟨by simp [roGlobalExtDefToks, globalExtDefToks], fun rest => pItem_roGlobalExtDef g _ rest hle⟩
    · exact ⟨by have := stmtToks_pos (env.forFun fd) fd.body; simp [funDefToks]; omega,
             fun rest => pItem_funDef env (unusedOf fd) fd (hprFuns fd hmem) _ rest hle⟩
  unfold Parse.items
  rw [lex_implBody ss p hpr]; simp only [bind, Option.bind]
  rw [← hflat, ← hmap]
  exact pItemsF_segs _ segs _ (Nat.le_trans (segs_length_le_flatMap segs (fun s hs => (hall s hs).1)) (Nat.le_succ _)) hall

theorem filterMap_const_none {α β : Type} (xs : List α) :
    xs.filterMap (fun _ => (none : Option β)) = [] := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => exact ih

theorem filterMap_const_some {α β : Type} (xs : List α) (f : α → β) :
    xs.filterMap (fun x => some (f x)) = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem filterMap_some_id {α : Type} (xs : List α) :
    xs.filterMap (fun x => some x) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem map_const_eq_replicate {α β : Type} (xs : List α) (b : β) :
    xs.map (fun _ => b) = List.replicate xs.length b := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp [ih, List.replicate_succ]

theorem headerParts_headerBodyItems (p : Program) :
    Parse.headerParts (headerBodyItems p) =
      some (p.funs.any (fun fd => Print.Stmt.hasTrap fd.body),
            p.structs, p.consts, p.globals, p.ro, p.funs.map Parse.FunDef.sig) := by
  let core : List Parse.Item :=
    p.structs.map .strct ++
    p.consts.map .cnst ++
    p.globals.map (.glob .ext) ++
    p.ro.map (.roGlob .ext) ++
    p.funs.map (fun fd => .proto .none (Parse.FunDef.sig fd))
  have hnotSpecial : core.head? ≠ some .trapProto ∧ core.head? ≠ some .allocInc ∧ core.head? ≠ some .spanHdr := by
    have hmem : ∀ it ∈ core, it ≠ .trapProto ∧ it ≠ .allocInc ∧ it ≠ .spanHdr := by
      intro it hit
      simp only [core, List.mem_append, List.mem_map] at hit
      rcases hit with ((((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) <;>
        exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
    cases hc : core with
    | nil => simp
    | cons it _ =>
      have := hmem it (by rw [hc]; simp)
      simp [this.1, this.2.1, this.2.2]
  have hcore : Parse.headerParts core =
      some (false, p.structs, p.consts, p.globals, p.ro, p.funs.map Parse.FunDef.sig) := by
    have hstep : Parse.headerParts core =
        let ss := core.filterMap fun | .strct sd => some sd | _ => none
        let cs := core.filterMap fun | .cnst c => some c | _ => none
        let gs := core.filterMap fun | .glob .ext g => some g | _ => none
        let ros := core.filterMap fun | .roGlob .ext g => some g | _ => none
        let ps := core.filterMap fun | .proto .none sg => some sg | _ => none
        if core.length = ss.length + cs.length + gs.length + ros.length + ps.length &&
           core.map Parse.Item.kind =
             List.replicate ss.length 0 ++ List.replicate cs.length 10 ++ List.replicate gs.length 1 ++
             List.replicate ros.length 9 ++ List.replicate ps.length 2
        then some (false, ss, cs, gs, ros, ps) else none := by
      cases hc : core with
      | nil => rfl
      | cons it _ =>
        rw [hc] at hnotSpecial
        cases it with
        | trapProto => exact absurd rfl hnotSpecial.1
        | allocInc => exact absurd rfl hnotSpecial.2.1
        | spanHdr => exact absurd rfl hnotSpecial.2.2
        | _ => rfl
    rw [hstep]
    simp only [core, List.filterMap_append, List.filterMap_map, Function.comp_def,
      filterMap_const_none, filterMap_const_some, filterMap_some_id,
      List.nil_append, List.append_nil, List.length_append, List.length_map,
      List.map_append, List.map_map, Parse.Item.kind, map_const_eq_replicate,
      decide_true, Bool.and_self, ite_true]
  unfold headerBodyItems
  cases ht : p.funs.any (fun fd => Print.Stmt.hasTrap fd.body) with
  | false => simpa [core, List.append_assoc] using hcore
  | true =>
    have heq : ([Parse.Item.trapProto] ++ p.structs.map .strct ++ p.consts.map .cnst ++
        p.globals.map (.glob .ext) ++ p.ro.map (.roGlob .ext) ++ p.funs.map (fun fd => .proto .none (Parse.FunDef.sig fd))) =
        .trapProto :: core := by simp [core, List.append_assoc]
    simp only [ite_true]
    rw [heq]
    simp only [Parse.headerParts, hcore]; rfl

theorem implParts_implItems (ss : List StructDef) (p : Program) :
    let env : Print.Env := { structs := ss, globals := Wf.allGlobals p.globals p.ro }
    Parse.implParts (implItems ss p) =
      some (p.globals, p.ro, p.funs.map fun fd =>
        let env' := env.forFun fd
        (Parse.FunDef.sig fd,
         fd.locals.map fun ld => (ld.name, ld.ty, toPExpr env' ld.init),
         toPStmt env' fd.body)) := by
  intro env
  unfold Parse.implParts implItems
  simp only [List.filterMap_append, List.filterMap_map, Function.comp_def,
    filterMap_const_none, filterMap_const_some, filterMap_some_id,
    List.nil_append, List.append_nil, List.length_append, List.length_map,
    List.map_append, List.map_map, Parse.Item.kind, map_const_eq_replicate,
    decide_true, Bool.and_self, ite_true, env]

/-! ## 5. Layer 3: Resolution Recovery (`resolveL`, `resolveE`, `resolveS`, `resolveLocals`, `resolveFun`) -/

/-- Compatibility linking `Print.Env` (used during printing), `Parse.Ctx` (used during
parse resolution), and `Wf.Ctx` (used during `Wf.checkFun`). -/
structure CtxCompat (env : Print.Env) (c : Parse.Ctx) (w : Wf.Ctx) : Prop where
  structs_env : env.structs = w.structs
  structs_c   : c.structs = w.structs
  globals_env : env.globals = Wf.allGlobals w.globals w.ro
  globals_c   : c.globals = Wf.allGlobals w.globals w.ro
  castU8_env  : env.castU8 = true
  scope_eq    : c.scope = w.locals
  vars_prefix : ∃ suf, env.vars = w.locals ++ suf
  hosts_eq    : c.hosts = w.hosts
  fun_agree   : ∀ f fd, w.fun? f = some fd →
    c.funs.find? (·.name == f) = some (Parse.FunDef.sig fd) ∧
    c.hosts.find? (·.name == f) = none

theorem find?_append_of_some {α : Type} {p : α → Bool} {xs ys : List α} {a : α}
    (h : xs.find? p = some a) : (xs ++ ys).find? p = some a := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.find?_cons] at h
    simp only [List.cons_append, List.find?_cons]
    cases hp : p x with
    | true => rw [hp] at h; exact h
    | false => rw [hp] at h; exact ih h

theorem find?_append_eq {α : Type} (p : α → Bool) (xs ys : List α) :
    (xs ++ ys).find? p = match xs.find? p with | some a => some a | none => ys.find? p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, List.find?_cons]
    cases p x <;> simp [ih]

theorem allGlobals_find? (gs ro : List GlobalDef) (g : Ident) :
    (Wf.allGlobals gs ro).find? (·.name == g) =
      match gs.find? (·.name == g) with | some d => some d | none => ro.find? (·.name == g) := by
  cases ro with
  | nil => simp only [Wf.allGlobals, List.find?_nil]; cases gs.find? (·.name == g) <;> rfl
  | cons r rs =>
    change (gs ++ r :: rs).find? (·.name == g) = _
    rw [find?_append_eq]
    cases gs.find? (·.name == g) <;> rfl

theorem CtxCompat.varTy_eq {env c w} (hc : CtxCompat env c w) {x : Ident} {vt : ValTy}
    (hx : w.local? x = some vt) :
    Parse.varTy c x = some vt.toTy ∧ env.var? x = some vt.toTy := by
  unfold Wf.Ctx.local? at hx
  cases hf : w.locals.find? (fun lv => lv.1 == x) with
  | none => rw [hf] at hx; cases hx
  | some p =>
    rw [hf] at hx; simp only [Option.map_some, Option.some.injEq] at hx; subst hx
    obtain ⟨suf, hsuf⟩ := hc.vars_prefix
    have hf' : (w.locals ++ suf).find? (fun lv => lv.1 == x) = some p := find?_append_of_some hf
    exact ⟨by simp [Parse.varTy, hc.scope_eq, hf], by simp [Print.Env.var?, hsuf, hf']⟩

theorem lvTy_and_env_lval {env c w} (hc : CtxCompat env c w) :
    ∀ {l : LVal} {t : Ty}, Wf.inferLVal w l = some t →
      Parse.lvTy c l = some t ∧ env.lval l = some t
  | .var x, t, h => by
    unfold Wf.inferLVal at h
    cases hx : w.local? x with
    | none => rw [hx] at h; cases h
    | some vt =>
      rw [hx] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
      exact hc.varTy_eq hx
  | .glob g, t, h => by
    unfold Wf.inferLVal Wf.Ctx.global? at h
    have hg : (Wf.allGlobals w.globals w.ro).find? (·.name == g) =
        match w.globals.find? (·.name == g) with | some d => some d | none => w.ro.find? (·.name == g) :=
      allGlobals_find? w.globals w.ro g
    simp only [Parse.lvTy, Print.Env.lval, hc.globals_c, hc.globals_env, hg]
    exact ⟨h, h⟩
  | .deref p, t, h => by
    unfold Wf.inferLVal at h
    cases hp : w.local? p with
    | none => rw [hp] at h; cases h
    | some vt =>
      rw [hp] at h
      have ⟨hv1, hv2⟩ := hc.varTy_eq hp
      cases vt with
      | ptr u | cptr u =>
        simp only [Option.some.injEq] at h; subst h
        simp [Parse.lvTy, Print.Env.lval, hv1, hv2, ValTy.toTy]
      | scalar _ | span => cases h
  | .fld l f, t, h => by
    unfold Wf.inferLVal at h
    cases hl : Wf.inferLVal w l with
    | none => rw [hl] at h; cases h
    | some tl =>
      rw [hl] at h
      cases tl with
      | strct nm =>
        have ⟨h1, h2⟩ := lvTy_and_env_lval hc hl
        dsimp only at h
        unfold Wf.Ctx.field? Wf.Ctx.struct? at h
        simp only [bind, Option.bind] at h
        cases hs : w.structs.find? (·.name == nm) with
        | none => rw [hs] at h; cases h
        | some sd =>
          rw [hs] at h; dsimp only at h
          cases hfv : sd.fields.find? (·.1 == f) with
          | none => rw [hfv] at h; cases h
          | some fv =>
            rw [hfv] at h; simp only [Option.some.injEq] at h; subst h
            exact ⟨by simp [Parse.lvTy, h1, Parse.fieldTy, hc.structs_c, hs, hfv],
                   by simp [Print.Env.lval, h2, hc.structs_env, hs, hfv]⟩
      | _ => cases h
  | .idx l i, t, h => by
    unfold Wf.inferLVal at h
    cases hi : Wf.indexOk w i with
    | false => rw [hi] at h; cases h
    | true =>
      rw [hi] at h; simp only [ite_true] at h
      cases hl : Wf.inferLVal w l with
      | none => rw [hl] at h; cases h
      | some tl =>
        rw [hl] at h
        cases tl with
        | arr u _ =>
          simp only [Option.some.injEq] at h; subst h
          have ⟨h1, h2⟩ := lvTy_and_env_lval hc hl
          simp [Parse.lvTy, Print.Env.lval, h1, h2]
        | _ => cases h

theorem exTy_and_printExTy {env c w} (hc : CtxCompat env c w) :
    ∀ {e : Expr} {t : Ty}, Wf.inferExpr w e = some t →
      Parse.exTy c e = some t ∧
      Print.exTy env e = (match t with | .scalar s => some s | _ => none)
  | .lit l, t, h => by
    cases l <;> (simp [Wf.inferExpr, Wf.litTy] at h; subst h; exact ⟨rfl, rfl⟩)
  | .null u, t, h => by
    simp [Wf.inferExpr] at h; subst h; exact ⟨rfl, rfl⟩
  | .rd l, t, h => by
    unfold Wf.inferExpr at h
    cases hl : Wf.inferLVal w l with
    | none => rw [hl] at h; cases h
    | some tl =>
      rw [hl] at h; dsimp only at h
      split at h
      · simp only [Option.some.injEq] at h; subst h
        have ⟨h1, h2⟩ := lvTy_and_env_lval hc hl
        exact ⟨by simpa [Parse.exTy] using h1, by cases tl <;> simp [Print.exTy, h2]⟩
      · cases h
  | .un o e, t, h => by
    unfold Wf.inferExpr at h
    cases he : Wf.inferExpr w e with
    | none => rw [he] at h; cases h
    | some te =>
      rw [he] at h; simp only [bind, Option.bind] at h
      have ⟨ih1, ih2⟩ := exTy_and_printExTy hc he
      cases o with
      | lnot =>
        cases te with
        | scalar s => cases s <;> (simp [Wf.unTy] at h; try subst h; try exact ⟨rfl, rfl⟩)
        | _ => cases h
      | isNeg =>
        cases te with
        | scalar s => cases s <;> (simp [Wf.unTy] at h; try subst h; try exact ⟨rfl, rfl⟩)
        | _ => cases h
      | bnot =>
        dsimp only [Wf.unTy] at h
        split at h
        · simp only [Option.some.injEq] at h; subst h
          exact ⟨by simpa [Parse.exTy] using ih1, by simpa [Print.exTy] using ih2⟩
        · cases h
  | .bin o a b, t, h => by
    unfold Wf.inferExpr at h
    cases ha : Wf.inferExpr w a with
    | none => rw [ha] at h; cases h
    | some ta =>
      rw [ha] at h; simp only [bind, Option.bind] at h
      cases hb : Wf.inferExpr w b with
      | none => rw [hb] at h; cases h
      | some tb =>
        rw [hb] at h; dsimp only at h
        have ⟨iha1, iha2⟩ := exTy_and_printExTy hc ha
        cases o with
        | add | sub | mul | band | bor | bxor | div | mod | shr | shl =>
          dsimp only [Wf.binTy] at h
          split at h
          · rename_i hw
            simp only [Option.some.injEq] at h; subst h
            simp only [Bool.and_eq_true] at hw
            cases ta with
            | scalar s =>
              cases s with
              | u8 | u32 | u64 =>
                exact ⟨by simp [Parse.exTy, Parse.isCmp, iha1],
                       by simp [Print.exTy, Print.arithOp, iha2]⟩
              | bool => cases hw.1
            | _ => cases hw.1
          · cases h
        | lt | le | slt | sle | addOvf | subOvf | mulOvf | eq | ne | land | lor =>
          dsimp only [Wf.binTy] at h
          split at h
          · simp only [Option.some.injEq] at h; subst h
            exact ⟨by simp [Parse.exTy, Parse.isCmp], by simp [Print.exTy, Print.arithOp]⟩
          · cases h
  | .cast s e, t, h => by
    unfold Wf.inferExpr at h
    cases he : Wf.inferExpr w e with
    | none => rw [he] at h; cases h
    | some te =>
      rw [he] at h; simp only [bind, Option.bind] at h
      split at h
      · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩
      · cases h
  | .addr l, t, h => by
    unfold Wf.inferExpr at h
    cases hl : Wf.inferLVal w l with
    | none => rw [hl] at h; cases h
    | some tl =>
      rw [hl] at h; simp only [bind, Option.bind] at h
      split at h
      · cases h
      · simp only [Option.some.injEq] at h; subst h
        have ⟨h1, _⟩ := lvTy_and_env_lval hc hl
        exact ⟨by simp [Parse.exTy, h1], rfl⟩
  | .cond e a b, t, h => by
    unfold Wf.inferExpr at h
    cases he : Wf.inferExpr w e with
    | none => rw [he] at h; cases h
    | some tc =>
      rw [he] at h; simp only [bind, Option.bind] at h
      cases ha : Wf.inferExpr w a with
      | none => rw [ha] at h; cases h
      | some ta =>
        rw [ha] at h; dsimp only at h
        cases hb : Wf.inferExpr w b with
        | none => rw [hb] at h; cases h
        | some tb =>
          rw [hb] at h; dsimp only at h
          split at h
          · rename_i hcond
            simp only [Option.some.injEq] at h; subst h
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            have ⟨iha1, iha2⟩ := exTy_and_printExTy hc ha
            have ⟨_, ihb2⟩ := exTy_and_printExTy hc hb
            refine ⟨by simpa [Parse.exTy] using iha1, ?_⟩
            rw [← hcond.1.2] at ihb2
            cases ta with
            | scalar s => simp [Print.exTy, iha2]
            | _ => simp [Print.exTy, iha2, ihb2]
          · cases h
  | .spanOf l o n, t, h => by
    unfold Wf.inferExpr at h
    cases hl : Wf.inferLVal w l with | none => rw [hl] at h; cases h | some tl =>
    cases ho : Wf.inferExpr w o with | none => rw [hl, ho] at h; cases h | some to_ =>
    cases hn : Wf.inferExpr w n with | none => rw [hl, ho, hn] at h; cases h | some tn =>
    rw [hl, ho, hn] at h; simp only [bind, Option.bind] at h
    cases tl with
    | arr u _ =>
      cases u with
      | scalar s =>
        cases s with
        | u8 =>
          dsimp only at h
          split at h
          · simp at h; subst h; exact ⟨rfl, rfl⟩
          · cases h
        | _ => cases h
      | _ => cases h
    | _ => cases h
  | .spanLen e, t, h => by
    unfold Wf.inferExpr at h
    cases he : Wf.inferExpr w e with | none => rw [he] at h; cases h | some te =>
    rw [he] at h; simp only [bind, Option.bind] at h
    split at h
    · simp at h; subst h; exact ⟨rfl, rfl⟩
    · cases h
  | .spanAt e i, t, h => by
    unfold Wf.inferExpr at h
    cases he : Wf.inferExpr w e with | none => rw [he] at h; cases h | some te =>
    cases hi : Wf.inferExpr w i with | none => rw [he, hi] at h; cases h | some ti =>
    rw [he, hi] at h; simp only [bind, Option.bind] at h
    split at h
    · simp at h; subst h; exact ⟨rfl, rfl⟩
    · cases h
  | .spanSub e o n, t, h => by
    unfold Wf.inferExpr at h
    cases he : Wf.inferExpr w e with | none => rw [he] at h; cases h | some te =>
    cases ho : Wf.inferExpr w o with | none => rw [he, ho] at h; cases h | some to_ =>
    cases hn : Wf.inferExpr w n with | none => rw [he, ho, hn] at h; cases h | some tn =>
    rw [he, ho, hn] at h; simp only [bind, Option.bind] at h
    split at h
    · simp at h; subst h; exact ⟨rfl, rfl⟩
    · cases h

theorem wrapU8_bnot_iff {env c w e t} (hc : CtxCompat env c w) (he : Wf.inferExpr w e = some t) :
    Print.wrapU8 env (.un .bnot e) = true ↔ t = .scalar .u8 := by
  have ⟨_, hpe⟩ := exTy_and_printExTy hc he
  simp only [Print.wrapU8, hc.castU8_env, Bool.true_and, hpe]
  cases t with
  | scalar s => cases s <;> simp
  | _ => simp

theorem wrapU8_bin_iff {env c w o a b t} (hc : CtxCompat env c w) (he : Wf.inferExpr w (.bin o a b) = some t) :
    Print.wrapU8 env (.bin o a b) = true ↔ Print.arithOp o = true ∧ t = .scalar .u8 := by
  have ⟨_, hpe⟩ := exTy_and_printExTy hc he
  simp only [Print.wrapU8, hc.castU8_env, Bool.true_and, Bool.and_eq_true, hpe]
  cases t with
  | scalar s => cases s <;> simp
  | _ => simp

theorem resolveL_toPLVal {env c w scope} (hc : CtxCompat env c w)
    (hsub : ∀ x ∈ w.locals.map Prod.fst, x ∈ scope) :
    ∀ {l : LVal} {t : Ty}, Wf.inferLVal w l = some t → lvalPrintableOk scope l = true →
      Parse.resolveL c (toPLVal l) = some l
  | .var x, t, hl, _ => by
    unfold Wf.inferLVal Wf.Ctx.local? at hl
    cases hf : w.locals.find? (fun lv => lv.1 == x) with
    | none => rw [hf] at hl; cases hl
    | some p =>
      have hmem := List.mem_of_find?_eq_some hf
      have hpred := List.find?_some hf
      have hany : c.scope.any (fun lv => lv.1 == x) = true :=
        List.any_eq_true.mpr ⟨p, hc.scope_eq ▸ hmem, hpred⟩
      simp [toPLVal, Parse.resolveL, hany]
  | .glob g, t, hl, hp => by
    unfold lvalPrintableOk at hp; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    have hnotSc : c.scope.any (fun lv => lv.1 == g) = false := by
      rw [Bool.eq_false_iff]; intro hany
      obtain ⟨p, hpMem, hpEq⟩ := List.any_eq_true.mp hany
      have hpg : p.1 = g := eq_of_beq hpEq
      have hmemSc : g ∈ scope := hsub g (hpg ▸ List.mem_map_of_mem (hc.scope_eq ▸ hpMem))
      have hcont : scope.contains g = true := List.contains_iff_mem.mpr hmemSc
      rw [hcont] at hp; cases hp.2
    unfold Wf.inferLVal Wf.Ctx.global? at hl
    have hgf : (Wf.allGlobals w.globals w.ro).find? (·.name == g) ≠ none := by
      rw [allGlobals_find?]
      cases h1 : w.globals.find? (·.name == g) with
      | some d => simp
      | none =>
        rw [h1] at hl; dsimp only at hl
        cases h2 : w.ro.find? (·.name == g) with
        | some d => simp
        | none => rw [h2] at hl; cases hl
    cases hgf' : (Wf.allGlobals w.globals w.ro).find? (·.name == g) with
    | none => exact absurd hgf' hgf
    | some gd =>
      have hanyG : c.globals.any (·.name == g) = true :=
        List.any_eq_true.mpr ⟨gd, hc.globals_c ▸ List.mem_of_find?_eq_some hgf',
          List.find?_some (p := fun x : GlobalDef => x.name == g) hgf'⟩
      simp [toPLVal, Parse.resolveL, hnotSc, hanyG]
  | .deref p, _, _, _ => rfl
  | .fld (.deref p) f, _, _, _ => rfl
  | .fld (.var x) f, t, hl, hp => by
    unfold Wf.inferLVal at hl
    cases hl' : Wf.inferLVal w (.var x) with
    | none => rw [hl'] at hl; cases hl
    | some tl =>
      unfold lvalPrintableOk at hp; simp only [Bool.and_eq_true] at hp
      have ih := resolveL_toPLVal hc hsub hl' hp.1
      have hto : toPLVal (.fld (.var x) f) = .fld (toPLVal (.var x)) f := rfl
      rw [hto]; simp [Parse.resolveL, ih]
  | .fld (.glob g) f, t, hl, hp => by
    unfold Wf.inferLVal at hl
    cases hl' : Wf.inferLVal w (.glob g) with
    | none => rw [hl'] at hl; cases hl
    | some tl =>
      unfold lvalPrintableOk at hp; simp only [Bool.and_eq_true] at hp
      have ih := resolveL_toPLVal hc hsub hl' hp.1
      have hto : toPLVal (.fld (.glob g) f) = .fld (toPLVal (.glob g)) f := rfl
      rw [hto]; simp [Parse.resolveL, ih]
  | .fld (.fld l f') f, t, hl, hp => by
    unfold Wf.inferLVal at hl
    cases hl' : Wf.inferLVal w (.fld l f') with
    | none => rw [hl'] at hl; cases hl
    | some tl =>
      unfold lvalPrintableOk at hp; simp only [Bool.and_eq_true] at hp
      have ih := resolveL_toPLVal hc hsub hl' hp.1
      have hto : toPLVal (.fld (.fld l f') f) = .fld (toPLVal (.fld l f')) f := rfl
      rw [hto]; simp [Parse.resolveL, ih]
  | .fld (.idx l i) f, t, hl, hp => by
    unfold Wf.inferLVal at hl
    cases hl' : Wf.inferLVal w (.idx l i) with
    | none => rw [hl'] at hl; cases hl
    | some tl =>
      unfold lvalPrintableOk at hp; simp only [Bool.and_eq_true] at hp
      have ih := resolveL_toPLVal hc hsub hl' hp.1
      have hto : toPLVal (.fld (.idx l i) f) = .fld (toPLVal (.idx l i)) f := rfl
      rw [hto]; simp [Parse.resolveL, ih]
  | .idx l i, t, hl, hp => by
    unfold Wf.inferLVal at hl
    split at hl
    · cases hl' : Wf.inferLVal w l with
      | none => rw [hl'] at hl; cases hl
      | some tl =>
        unfold lvalPrintableOk at hp; simp only [Bool.and_eq_true] at hp
        have ih := resolveL_toPLVal hc hsub hl' hp.1
        have hto : toPLVal (.idx l i) = .idx (toPLVal l) i := rfl
        rw [hto]; simp [Parse.resolveL, ih]
    · cases hl

theorem toPExpr_flex (env : Print.Env) : ∀ (e : Expr), (toPExpr env e).flex = exprFlex e
  | .lit (.u8 _) | .lit (.u32 _) | .lit (.u64 _) | .lit (.bool _) | .null _ | .rd _
  | .cast _ _ | .addr _ | .cond _ _ _ | .spanOf _ _ _ | .spanLen _ | .spanAt _ _ | .spanSub _ _ _ => rfl
  | .un .lnot _ => by dsimp only [toPExpr, exprFlex]; split <;> rfl
  | .un .bnot _ => by dsimp only [toPExpr, exprFlex]; split <;> rfl
  | .un .isNeg _ => rfl
  | .bin o _ _ => by dsimp only [toPExpr, exprFlex]; split <;> rfl

theorem resolveE_exTy_isSome {env c w scope} (hc : CtxCompat env c w)
    (hsub : ∀ x ∈ w.locals.map Prod.fst, x ∈ scope) :
    ∀ {k : Bool} {e : Expr} {t : Ty},
      Wf.inferExpr w e = some t → exprPrintableOk scope k e = true →
      ∀ exp' r, Parse.resolveE c (toPExpr env e) exp' = some r → (Parse.exTy c r).isSome = true
  | _, .lit l, _, _, _, exp', r, hres => by
    cases l with
    | u8 v | u32 v =>
      unfold toPExpr Parse.resolveE at hres
      split at hres
      · simp at hres; subst hres; rfl
      · split at hres
        · simp at hres; subst hres; rfl
        · cases hres
    | u64 v =>
      unfold toPExpr Parse.resolveE at hres
      split at hres
      · simp at hres; subst hres; rfl
      · cases hres
    | bool b => simp [toPExpr, Parse.resolveE] at hres; subst hres; rfl
  | _, .null _, _, _, _, exp', r, hres => by
    cases exp' with
    | none => cases hres
    | some u => cases u <;> simp [toPExpr, Parse.resolveE] at hres; subst hres; rfl
  | _, .rd l, t, he, hp, exp', r, hres => by
    unfold Wf.inferExpr at he
    cases hl : Wf.inferLVal w l with
    | none => rw [hl] at he; cases he
    | some tl =>
      have hrl := resolveL_toPLVal hc hsub hl hp
      have ⟨hlv, _⟩ := lvTy_and_env_lval hc hl
      simp [toPExpr, Parse.resolveE, hrl] at hres; subst hres
      simp [Parse.exTy, hlv]
  | _, .addr l, _, he, hp, exp', r, hres => by
    unfold Wf.inferExpr at he
    cases hl : Wf.inferLVal w l with
    | none => rw [hl] at he; cases he
    | some tl =>
      have hrl := resolveL_toPLVal hc hsub hl hp
      have ⟨hlv, _⟩ := lvTy_and_env_lval hc hl
      simp [toPExpr, Parse.resolveE, hrl] at hres; subst hres
      simp [Parse.exTy, hlv]
  | _, .un o e, t, he, hp, exp', r, hres => by
    unfold Wf.inferExpr at he
    cases he' : Wf.inferExpr w e with
    | none => rw [he'] at he; cases he
    | some te =>
      rw [he'] at he; simp only [bind, Option.bind] at he
      cases o with
      | lnot =>
        simp [toPExpr, Print.wrapU8, Parse.resolveE] at hres
        rcases hres with ⟨_, _, rfl⟩; rfl
      | isNeg =>
        simp [toPExpr, Parse.resolveE] at hres
        rcases hres with ⟨_, _, rfl⟩; rfl
      | bnot =>
        unfold exprPrintableOk at hp
        by_cases hw : Print.wrapU8 env (.un .bnot e) = true
        · have hto : toPExpr env (.un .bnot e) = .cast .u8 (.un .bnot (toPExpr env e)) := by
            simp [toPExpr, hw]
          rw [hto] at hres; unfold Parse.resolveE at hres
          cases hr1 : Parse.resolveE c (toPExpr env e) Parse.u8Ty with
          | none =>
            rw [hr1] at hres; dsimp only at hres
            cases hr2 : Parse.resolveE c (.un .bnot (toPExpr env e)) none with
            | none => rw [hr2] at hres; cases hres
            | some x => rw [hr2] at hres; simp at hres; subst hres; rfl
          | some e'' =>
            rw [hr1] at hres; dsimp only at hres
            split at hres
            · rename_i h8; simp at hres; subst hres; simp [Parse.exTy, h8, Parse.u8Ty]
            · cases hr2 : Parse.resolveE c (.un .bnot (toPExpr env e)) none with
              | none => rw [hr2] at hres; cases hres
              | some x => rw [hr2] at hres; simp at hres; subst hres; rfl
        · have hwf : Print.wrapU8 env (.un .bnot e) = false := Bool.eq_false_iff.mpr hw
          have hto : toPExpr env (.un .bnot e) = .un .bnot (toPExpr env e) := by
            simp [toPExpr, hwf]
          rw [hto] at hres; unfold Parse.resolveE at hres; simp only [bind, Option.bind] at hres
          cases hr1 : Parse.resolveE c (toPExpr env e) exp' with
          | none => rw [hr1] at hres; cases hres
          | some e'' =>
            rw [hr1] at hres; dsimp only [Option.map_some] at hres
            split at hres
            · cases hres
            · simp only [pure, Option.pure_def, Option.some.injEq] at hres; subst hres
              exact resolveE_exTy_isSome hc hsub he' hp exp' e'' hr1
  | _, .bin o a b, t, he, hp, exp', r, hres => by
    unfold Wf.inferExpr at he
    cases ha : Wf.inferExpr w a with | none => rw [ha] at he; cases he | some ta =>
    cases hb : Wf.inferExpr w b with | none => rw [ha, hb] at he; cases he | some tb =>
    have ⟨⟨ka, hpa⟩, ⟨kb, hpb⟩⟩ : (∃ ka, exprPrintableOk scope ka a = true) ∧ (∃ kb, exprPrintableOk scope kb b = true) := by
      unfold exprPrintableOk at hp
      split at hp
      · simp only [Bool.and_eq_true] at hp; exact ⟨⟨true, hp.1⟩, ⟨true, hp.2⟩⟩
      · split at hp
        · simp only [Bool.and_eq_true] at hp; exact ⟨⟨true, hp.2⟩, ⟨_, hp.1⟩⟩
        · simp only [Bool.and_eq_true] at hp; exact ⟨⟨_, hp.1⟩, ⟨true, hp.2⟩⟩
    have hbinRes : ∀ (e0 : Option Ty) (r0 : Expr),
        Parse.binWith c o (toPExpr env a).flex (toPExpr env b).flex
          (Parse.resolveE c (toPExpr env a)) (Parse.resolveE c (toPExpr env b)) e0 = some r0 →
        (Parse.exTy c r0).isSome = true := by
      intro e0 r0 hbw
      unfold Parse.binWith at hbw
      split at hbw
      · simp only [bind, Option.bind, pure, Option.pure_def] at hbw
        cases h1 : Parse.resolveE c (toPExpr env a) Parse.boolTy with | none => rw [h1] at hbw; cases hbw | some a' =>
        cases h2 : Parse.resolveE c (toPExpr env b) Parse.boolTy with | none => rw [h1, h2] at hbw; cases hbw | some b' =>
        rw [h1, h2] at hbw; simp at hbw; subst hbw
        have hcmp : Parse.isCmp o = true := by rename_i hor; cases o <;> simp [Parse.isCmp] at hor ⊢
        simp [Parse.exTy, hcmp]
      · split at hbw
        · simp only [bind, Option.bind, pure, Option.pure_def] at hbw
          cases h1 : Parse.resolveE c (toPExpr env a) Parse.u64Ty with | none => rw [h1] at hbw; cases hbw | some a' =>
          cases h2 : Parse.resolveE c (toPExpr env b) Parse.u64Ty with | none => rw [h1, h2] at hbw; cases hbw | some b' =>
          rw [h1, h2] at hbw; simp at hbw; subst hbw
          have hcmp : Parse.isCmp o = true := by rename_i _ hs; cases o <;> simp [Parse.isSignedBin, Parse.isCmp] at hs ⊢
          simp [Parse.exTy, hcmp]
        · dsimp only at hbw
          split at hbw
          · simp only [bind, Option.bind, pure, Option.pure_def] at hbw
            cases h2 : Parse.resolveE c (toPExpr env b) _ with | none => rw [h2] at hbw; cases hbw | some b' =>
            rw [h2] at hbw; dsimp only at hbw
            cases h1 : Parse.resolveE c (toPExpr env a) _ with | none => rw [h1] at hbw; cases hbw | some a' =>
            rw [h1] at hbw; simp at hbw; subst hbw
            unfold Parse.exTy
            split
            · rfl
            · exact resolveE_exTy_isSome hc hsub ha hpa _ a' h1
          · simp only [bind, Option.bind, pure, Option.pure_def] at hbw
            cases h1 : Parse.resolveE c (toPExpr env a) _ with | none => rw [h1] at hbw; cases hbw | some a' =>
            rw [h1] at hbw; dsimp only at hbw
            cases h2 : Parse.resolveE c (toPExpr env b) _ with | none => rw [h2] at hbw; cases hbw | some b' =>
            rw [h2] at hbw; simp at hbw; subst hbw
            unfold Parse.exTy
            split
            · rfl
            · exact resolveE_exTy_isSome hc hsub ha hpa _ a' h1
    by_cases hw : Print.wrapU8 env (.bin o a b) = true
    · have hto : toPExpr env (.bin o a b) = .cast .u8 (.bin o (toPExpr env a) (toPExpr env b)) := by
        simp [toPExpr, hw]
      rw [hto] at hres; unfold Parse.resolveE at hres
      split at hres
      · cases hbw : Parse.binWith c o (toPExpr env a).flex (toPExpr env b).flex
            (Parse.resolveE c (toPExpr env a)) (Parse.resolveE c (toPExpr env b)) Parse.u8Ty with
        | none =>
          rw [hbw] at hres; dsimp only at hres
          cases hfb : Parse.resolveE c (.bin o (toPExpr env a) (toPExpr env b)) none with
          | none => rw [hfb] at hres; cases hres
          | some x => rw [hfb] at hres; simp at hres; subst hres; rfl
        | some r0 =>
          rw [hbw] at hres; dsimp only at hres
          split at hres
          · simp at hres; subst hres; exact hbinRes Parse.u8Ty r0 hbw
          · cases hfb : Parse.resolveE c (.bin o (toPExpr env a) (toPExpr env b)) none with
            | none => rw [hfb] at hres; cases hres
            | some x => rw [hfb] at hres; simp at hres; subst hres; rfl
      · cases hfb : Parse.resolveE c (.bin o (toPExpr env a) (toPExpr env b)) none with
        | none => rw [hfb] at hres; cases hres
        | some x => rw [hfb] at hres; simp at hres; subst hres; rfl
    · have hwf : Print.wrapU8 env (.bin o a b) = false := Bool.eq_false_iff.mpr hw
      have hto : toPExpr env (.bin o a b) = .bin o (toPExpr env a) (toPExpr env b) := by
        simp [toPExpr, hwf]
      rw [hto] at hres; unfold Parse.resolveE at hres; simp only [bind, Option.bind] at hres
      cases hbw : Parse.binWith c o (toPExpr env a).flex (toPExpr env b).flex
          (Parse.resolveE c (toPExpr env a)) (Parse.resolveE c (toPExpr env b)) exp' with
      | none => rw [hbw] at hres; cases hres
      | some r0 =>
        rw [hbw] at hres; dsimp only at hres
        split at hres
        · cases hres
        · simp only [pure, Option.pure_def, Option.some.injEq] at hres; subst hres
          exact hbinRes exp' r0 hbw
  | _, .cast s e, _, _, _, exp', r, hres => by
    have hto : toPExpr env (.cast s e) = .cast s (toPExpr env e) := rfl
    rw [hto] at hres
    cases hpe : toPExpr env e with
    | bin o a b =>
      rw [hpe] at hres
      cases s with
      | u8 =>
        unfold Parse.resolveE at hres
        split at hres
        · split at hres
          · rename_i r0 _; split at hres
            · rename_i h8; simp at hres; subst hres; simp [h8, Parse.u8Ty]
            · cases hfb : Parse.resolveE c (.bin o a b) none with
              | none => rw [hfb] at hres; cases hres
              | some x => rw [hfb] at hres; simp at hres; subst hres; rfl
          · cases hfb : Parse.resolveE c (.bin o a b) none with
            | none => rw [hfb] at hres; cases hres
            | some x => rw [hfb] at hres; simp at hres; subst hres; rfl
        · cases hfb : Parse.resolveE c (.bin o a b) none with
          | none => rw [hfb] at hres; cases hres
          | some x => rw [hfb] at hres; simp at hres; subst hres; rfl
      | u32 | u64 | bool =>
        unfold Parse.resolveE at hres
        cases hfb : Parse.resolveE c (.bin o a b) none with
        | none => rw [hfb] at hres; cases hres
        | some x => rw [hfb] at hres; simp at hres; subst hres; rfl
    | un u a =>
      rw [hpe] at hres
      cases s with
      | u8 =>
        cases u with
        | bnot =>
          unfold Parse.resolveE at hres
          split at hres
          · rename_i e' _; split at hres
            · rename_i h8; simp at hres; subst hres; simp [Parse.exTy, h8, Parse.u8Ty]
            · cases hfb : Parse.resolveE c (.un .bnot a) none with
              | none => rw [hfb] at hres; cases hres
              | some x => rw [hfb] at hres; simp at hres; subst hres; rfl
          · cases hfb : Parse.resolveE c (.un .bnot a) none with
            | none => rw [hfb] at hres; cases hres
            | some x => rw [hfb] at hres; simp at hres; subst hres; rfl
        | lnot | isNeg =>
          unfold Parse.resolveE at hres
          cases hfb : Parse.resolveE c (.un _ a) none with
          | none => rw [hfb] at hres; cases hres
          | some x => rw [hfb] at hres; simp at hres; subst hres; rfl
      | u32 | u64 | bool =>
        unfold Parse.resolveE at hres
        cases hfb : Parse.resolveE c (.un u a) none with
        | none => rw [hfb] at hres; cases hres
        | some x => rw [hfb] at hres; simp at hres; subst hres; rfl
    | null | numU _ | numULL _ | bool _ | rd _ | cast _ _ | addr _ | cond _ _ _ | spanOf _ _ _ | spanLen _ | spanAt _ _ | spanSub _ _ _ =>
      rw [hpe] at hres
      cases s <;>
      · unfold Parse.resolveE at hres
        cases hfb : Parse.resolveE c _ none with
        | none => rw [hfb] at hres; cases hres
        | some x => rw [hfb] at hres; simp at hres; subst hres; rfl
  | _, .cond e a b, _, he, hp, exp', r, hres => by
    unfold Wf.inferExpr at he
    cases hce : Wf.inferExpr w e with | none => rw [hce] at he; cases he | some _ =>
    cases ha : Wf.inferExpr w a with | none => rw [hce, ha] at he; cases he | some _ =>
    cases hb : Wf.inferExpr w b with | none => rw [hce, ha, hb] at he; cases he | some _ =>
    have ⟨ka, hpa⟩ : ∃ ka, exprPrintableOk scope ka a = true := by
      unfold exprPrintableOk at hp; simp only [Bool.and_eq_true] at hp
      split at hp
      · simp only [Bool.and_eq_true] at hp; exact ⟨true, hp.2.2⟩
      · simp only [Bool.and_eq_true] at hp; exact ⟨_, hp.2.1⟩
    simp only [toPExpr, Parse.resolveE, bind, Option.bind, pure, Option.pure_def] at hres
    cases h1 : Parse.resolveE c (toPExpr env e) Parse.boolTy with | none => rw [h1] at hres; cases hres | some e' =>
    rw [h1] at hres; dsimp only at hres
    split at hres
    · cases h2 : Parse.resolveE c (toPExpr env b) exp' with | none => rw [h2] at hres; cases hres | some b' =>
      rw [h2] at hres; dsimp only at hres
      cases h3 : Parse.resolveE c (toPExpr env a) (Parse.orElse (Parse.exTy c b') exp') with | none => rw [h3] at hres; cases hres | some a' =>
      rw [h3] at hres; simp at hres; subst hres
      exact resolveE_exTy_isSome hc hsub ha hpa _ a' h3
    · cases h2 : Parse.resolveE c (toPExpr env a) exp' with | none => rw [h2] at hres; cases hres | some a' =>
      rw [h2] at hres; dsimp only at hres
      cases h3 : Parse.resolveE c (toPExpr env b) (Parse.orElse (Parse.exTy c a') exp') with | none => rw [h3] at hres; cases hres | some b' =>
      rw [h3] at hres; simp at hres; subst hres
      exact resolveE_exTy_isSome hc hsub ha hpa _ a' h2
  | _, .spanOf l o n, _, _, _, exp', r, hres => by
    simp only [toPExpr, Parse.resolveE, bind, Option.bind, pure, Option.pure_def] at hres
    cases h1 : Parse.resolveL c (toPLVal l) with | none => rw [h1] at hres; cases hres | some l' =>
    cases h2 : Parse.resolveE c (toPExpr env o) Parse.u32Ty with | none => rw [h1, h2] at hres; cases hres | some o' =>
    cases h3 : Parse.resolveE c (toPExpr env n) Parse.u32Ty with | none => rw [h1, h2, h3] at hres; cases hres | some n' =>
    rw [h1, h2, h3] at hres; simp at hres; subst hres; rfl
  | _, .spanLen e, _, _, _, exp', r, hres => by
    simp only [toPExpr, Parse.resolveE, bind, Option.bind, pure, Option.pure_def] at hres
    cases h1 : Parse.resolveE c (toPExpr env e) Parse.spanTy with | none => rw [h1] at hres; cases hres | some e' =>
    rw [h1] at hres; dsimp only at hres
    split at hres
    · simp at hres; subst hres; rfl
    · cases hres
  | _, .spanAt e i, _, _, _, exp', r, hres => by
    simp only [toPExpr, Parse.resolveE, bind, Option.bind, pure, Option.pure_def] at hres
    cases h1 : Parse.resolveE c (toPExpr env e) Parse.spanTy with | none => rw [h1] at hres; cases hres | some e' =>
    rw [h1] at hres; dsimp only at hres
    split at hres
    · cases h2 : Parse.resolveE c (toPExpr env i) Parse.u32Ty with | none => rw [h2] at hres; cases hres | some i' =>
      rw [h2] at hres; simp at hres; subst hres; rfl
    · cases hres
  | _, .spanSub e o n, _, _, _, exp', r, hres => by
    simp only [toPExpr, Parse.resolveE, bind, Option.bind, pure, Option.pure_def] at hres
    cases h1 : Parse.resolveE c (toPExpr env e) Parse.spanTy with | none => rw [h1] at hres; cases hres | some e' =>
    rw [h1] at hres; dsimp only at hres
    split at hres
    · cases h2 : Parse.resolveE c (toPExpr env o) Parse.u32Ty with | none => rw [h2] at hres; cases hres | some o' =>
      cases h3 : Parse.resolveE c (toPExpr env n) Parse.u32Ty with | none => rw [h2, h3] at hres; cases hres | some n' =>
      rw [h2, h3] at hres; simp at hres; subst hres; rfl
    · cases hres

theorem orElse_ne_u8 {a b : Option Ty} (hs : a.isSome = true) (hne : a ≠ Parse.u8Ty) :
    Parse.orElse a b ≠ Parse.u8Ty := by
  cases a with
  | none => cases hs
  | some t => simpa [Parse.orElse] using hne

theorem canReadAsU8_sound {env c w scope} (hc : CtxCompat env c w)
    (hsub : ∀ x ∈ w.locals.map Prod.fst, x ∈ scope) :
    ∀ {k : Bool} {e : Expr} {t : Ty},
      Wf.inferExpr w e = some t → t ≠ .scalar .u8 → exprPrintableOk scope k e = true →
      (∀ exp' r, Parse.resolveE c (toPExpr env e) exp' = some r → exp' ≠ Parse.u8Ty → Parse.exTy c r ≠ Parse.u8Ty) ∧
      (canReadAsU8 e = false → ∀ exp' r, Parse.resolveE c (toPExpr env e) exp' = some r → Parse.exTy c r ≠ Parse.u8Ty)
  | _, .lit l, t, he, hne, _ => by
    cases l with
    | u8 _ => simp [Wf.inferExpr, Wf.litTy] at he; exact absurd he.symm hne
    | u32 v =>
      constructor
      · intro exp' r hres hexp
        unfold toPExpr Parse.resolveE at hres
        have hne' : exp' ≠ some (.scalar .u8) := hexp
        simp only [hne', decide_false, Bool.false_and, Bool.false_eq_true, ite_false] at hres
        split at hres
        · simp at hres; subst hres; simp [Parse.exTy, Parse.u8Ty]
        · cases hres
      · intro hcr exp' r hres
        unfold canReadAsU8 at hcr
        have hge : ¬(v.toNat < 256) := by simpa using hcr
        unfold toPExpr Parse.resolveE at hres
        have hlt256 : ¬(v.toNat < 2 ^ 8) := hge
        simp only [hlt256, decide_false, Bool.and_false, Bool.false_eq_true, ite_false] at hres
        split at hres
        · simp at hres; subst hres; simp [Parse.exTy, Parse.u8Ty]
        · cases hres
    | u64 v =>
      have hall : ∀ exp' r, Parse.resolveE c (toPExpr env (.lit (.u64 v))) exp' = some r → Parse.exTy c r ≠ Parse.u8Ty := by
        intro exp' r hres; unfold toPExpr Parse.resolveE at hres
        split at hres
        · simp at hres; subst hres; simp [Parse.exTy, Parse.u8Ty]
        · cases hres
      exact ⟨fun exp' r hres _ => hall exp' r hres, fun _ => hall⟩
    | bool b =>
      have hall : ∀ exp' r, Parse.resolveE c (toPExpr env (.lit (.bool b))) exp' = some r → Parse.exTy c r ≠ Parse.u8Ty := by
        intro exp' r hres; simp [toPExpr, Parse.resolveE] at hres; subst hres; simp [Parse.exTy, Parse.u8Ty]
      exact ⟨fun exp' r hres _ => hall exp' r hres, fun _ => hall⟩
  | _, .null u, _, _, _, _ => by
    have hall : ∀ exp' r, Parse.resolveE c (toPExpr env (.null u)) exp' = some r → Parse.exTy c r ≠ Parse.u8Ty := by
      intro exp' r hres
      cases exp' with
      | none => cases hres
      | some ty => cases ty <;> simp [toPExpr, Parse.resolveE] at hres; subst hres; intro hc'; cases hc'
    exact ⟨fun exp' r hres _ => hall exp' r hres, fun _ => hall⟩
  | _, .rd l, t, he, hne, hp => by
    unfold Wf.inferExpr at he
    cases hl : Wf.inferLVal w l with
    | none => rw [hl] at he; cases he
    | some tl =>
      rw [hl] at he; dsimp only at he
      have htl : tl = t := by
        split at he
        · exact Option.some.inj he
        · cases he
      subst htl
      have hrl := resolveL_toPLVal hc hsub hl hp
      have ⟨hlv, _⟩ := lvTy_and_env_lval hc hl
      have hall : ∀ exp' r, Parse.resolveE c (toPExpr env (.rd l)) exp' = some r → Parse.exTy c r ≠ Parse.u8Ty := by
        intro exp' r hres
        simp [toPExpr, Parse.resolveE, hrl] at hres; subst hres
        simp only [Parse.exTy, hlv, Parse.u8Ty, ne_eq, Option.some.injEq]
        exact hne
      exact ⟨fun exp' r hres _ => hall exp' r hres, fun _ => hall⟩
  | _, .addr l, _, _, _, _ => by
    have hall : ∀ exp' r, Parse.resolveE c (toPExpr env (.addr l)) exp' = some r → Parse.exTy c r ≠ Parse.u8Ty := by
      intro exp' r hres
      unfold toPExpr Parse.resolveE at hres
      cases hrl : Parse.resolveL c (toPLVal l) with
      | none => rw [hrl] at hres; cases hres
      | some l' =>
        rw [hrl] at hres; simp at hres; subst hres
        unfold Parse.exTy; cases Parse.lvTy c l' <;> simp [Parse.u8Ty]
    exact ⟨fun exp' r hres _ => hall exp' r hres, fun _ => hall⟩
  | _, .un o e, t, he, hne, hp => by
    unfold Wf.inferExpr at he
    cases he' : Wf.inferExpr w e with
    | none => rw [he'] at he; cases he
    | some te =>
      rw [he'] at he; simp only [bind, Option.bind] at he
      cases o with
      | lnot =>
        have hall : ∀ exp' r, Parse.resolveE c (toPExpr env (.un .lnot e)) exp' = some r → Parse.exTy c r ≠ Parse.u8Ty := by
          intro exp' r hres
          have hnw : Print.wrapU8 env (.un .lnot e) = false := rfl
          simp [toPExpr, hnw, Parse.resolveE] at hres; rcases hres with ⟨_, _, rfl⟩; simp [Parse.exTy, Parse.u8Ty]
        exact ⟨fun exp' r hres _ => hall exp' r hres, fun _ => hall⟩
      | isNeg =>
        have hall : ∀ exp' r, Parse.resolveE c (toPExpr env (.un .isNeg e)) exp' = some r → Parse.exTy c r ≠ Parse.u8Ty := by
          intro exp' r hres
          have hnw : Print.wrapU8 env (.un .isNeg e) = false := rfl
          simp [toPExpr, hnw, Parse.resolveE] at hres; rcases hres with ⟨_, _, rfl⟩; simp [Parse.exTy, Parse.u8Ty]
        exact ⟨fun exp' r hres _ => hall exp' r hres, fun _ => hall⟩
      | bnot =>
        dsimp only [Wf.unTy] at he
        have hte : te = t := by
          split at he
          · exact Option.some.inj he
          · cases he
        subst hte
        have hnw : Print.wrapU8 env (.un .bnot e) = false := by
          rw [Bool.eq_false_iff]; intro hw; exact hne ((wrapU8_bnot_iff hc he').mp hw)
        have hall : ∀ exp' r, Parse.resolveE c (toPExpr env (.un .bnot e)) exp' = some r → Parse.exTy c r ≠ Parse.u8Ty := by
          intro exp' r hres
          have hto : toPExpr env (.un .bnot e) = .un .bnot (toPExpr env e) := by simp [toPExpr, hnw]
          rw [hto] at hres; unfold Parse.resolveE at hres; simp only [bind, Option.bind] at hres
          cases h1 : Parse.resolveE c (toPExpr env e) exp' with
          | none => rw [h1] at hres; cases hres
          | some e'' =>
            rw [h1] at hres; dsimp only [Option.map_some] at hres
            split at hres
            · cases hres
            · rename_i hnot8; simp only [pure, Option.pure_def, Option.some.injEq] at hres; subst hres; exact hnot8
        exact ⟨fun exp' r hres _ => hall exp' r hres, fun _ => hall⟩
  | _, .bin o a b, t, he, hne, hp => by
    have hnw : Print.wrapU8 env (.bin o a b) = false := by
      rw [Bool.eq_false_iff]; intro hw; exact hne ((wrapU8_bin_iff hc he).mp hw).2
    have hall : ∀ exp' r, Parse.resolveE c (toPExpr env (.bin o a b)) exp' = some r → Parse.exTy c r ≠ Parse.u8Ty := by
      intro exp' r hres
      have hto : toPExpr env (.bin o a b) = .bin o (toPExpr env a) (toPExpr env b) := by simp [toPExpr, hnw]
      rw [hto] at hres; unfold Parse.resolveE at hres; simp only [bind, Option.bind] at hres
      cases hbw : Parse.binWith c o (toPExpr env a).flex (toPExpr env b).flex
          (Parse.resolveE c (toPExpr env a)) (Parse.resolveE c (toPExpr env b)) exp' with
      | none => rw [hbw] at hres; cases hres
      | some r0 =>
        rw [hbw] at hres; dsimp only at hres
        split at hres
        · cases hres
        · rename_i hnot8
          simp only [pure, Option.pure_def, Option.some.injEq] at hres; subst hres
          by_cases har : Print.arithOp o = true
          · intro h8; exact hnot8 (by simp [har, h8])
          · have hcmp : Parse.isCmp o = true := by cases o <;> simp [Print.arithOp, Parse.isCmp] at har ⊢
            have hr0Bin : ∃ x y, r0 = .bin o x y := by
              unfold Parse.binWith at hbw
              split at hbw
              · simp only [bind, Option.bind, pure, Option.pure_def] at hbw
                cases h1 : Parse.resolveE c (toPExpr env a) Parse.boolTy with | none => rw [h1] at hbw; cases hbw | some x =>
                cases h2 : Parse.resolveE c (toPExpr env b) Parse.boolTy with | none => rw [h1, h2] at hbw; cases hbw | some y =>
                rw [h1, h2] at hbw; simp at hbw; exact ⟨x, y, hbw.symm⟩
              · split at hbw
                · simp only [bind, Option.bind, pure, Option.pure_def] at hbw
                  cases h1 : Parse.resolveE c (toPExpr env a) Parse.u64Ty with | none => rw [h1] at hbw; cases hbw | some x =>
                  cases h2 : Parse.resolveE c (toPExpr env b) Parse.u64Ty with | none => rw [h1, h2] at hbw; cases hbw | some y =>
                  rw [h1, h2] at hbw; simp at hbw; exact ⟨x, y, hbw.symm⟩
                · dsimp only at hbw; split at hbw
                  · simp only [bind, Option.bind, pure, Option.pure_def] at hbw
                    cases h2 : Parse.resolveE c (toPExpr env b) _ with | none => rw [h2] at hbw; cases hbw | some y =>
                    rw [h2] at hbw; dsimp only at hbw
                    cases h1 : Parse.resolveE c (toPExpr env a) _ with | none => rw [h1] at hbw; cases hbw | some x =>
                    rw [h1] at hbw; simp at hbw; exact ⟨x, y, hbw.symm⟩
                  · simp only [bind, Option.bind, pure, Option.pure_def] at hbw
                    cases h1 : Parse.resolveE c (toPExpr env a) _ with | none => rw [h1] at hbw; cases hbw | some x =>
                    rw [h1] at hbw; dsimp only at hbw
                    cases h2 : Parse.resolveE c (toPExpr env b) _ with | none => rw [h2] at hbw; cases hbw | some y =>
                    rw [h2] at hbw; simp at hbw; exact ⟨x, y, hbw.symm⟩
            rcases hr0Bin with ⟨x, y, rfl⟩
            simp [Parse.exTy, hcmp, Parse.u8Ty]
    exact ⟨fun exp' r hres _ => hall exp' r hres, fun _ => hall⟩
  | _, .cast s e, t, he, hne, _ => by
    unfold Wf.inferExpr at he
    cases he' : Wf.inferExpr w e with | none => rw [he'] at he; cases he | some te =>
    rw [he'] at he; simp only [bind, Option.bind] at he
    have ht : Ty.scalar s = t := by
      split at he
      · exact Option.some.inj he
      · cases he
    subst ht
    have hsne : s ≠ .u8 := fun hs => hne (by rw [hs])
    have hall : ∀ exp' r, Parse.resolveE c (toPExpr env (.cast s e)) exp' = some r → Parse.exTy c r ≠ Parse.u8Ty := by
      intro exp' r hres
      cases s with
      | u8 => exact absurd rfl hsne
      | u32 | u64 | bool =>
        unfold toPExpr Parse.resolveE at hres
        cases h1 : Parse.resolveE c (toPExpr env e) none with
        | none => rw [h1] at hres; cases hres
        | some e' => rw [h1] at hres; simp at hres; subst hres; simp [Parse.exTy, Parse.u8Ty]
    exact ⟨fun exp' r hres _ => hall exp' r hres, fun _ => hall⟩
  | _, .cond e a b, t, he, hne, hp => by
    unfold Wf.inferExpr at he
    cases hce : Wf.inferExpr w e with | none => rw [hce] at he; cases he | some tc =>
    cases ha : Wf.inferExpr w a with | none => rw [hce, ha] at he; cases he | some ta =>
    cases hb : Wf.inferExpr w b with | none => rw [hce, ha, hb] at he; cases he | some tb =>
    rw [hce, ha, hb] at he; simp only [bind, Option.bind] at he
    have ⟨hcond, hta⟩ : (tc == Ty.scalar .bool && ta == tb && Wf.isValTy ta) = true ∧ ta = t := by
      split at he
      · rename_i hc'; exact ⟨hc', Option.some.inj he⟩
      · cases he
    subst hta
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    have htb : tb = ta := hcond.1.2.symm
    subst htb
    have ⟨⟨ka, hpa⟩, ⟨kb, hpb⟩⟩ : (∃ ka, exprPrintableOk scope ka a = true) ∧ (∃ kb, exprPrintableOk scope kb b = true) := by
      unfold exprPrintableOk at hp; simp only [Bool.and_eq_true] at hp
      split at hp
      · simp only [Bool.and_eq_true] at hp; exact ⟨⟨true, hp.2.2⟩, ⟨_, hp.2.1⟩⟩
      · simp only [Bool.and_eq_true] at hp; exact ⟨⟨_, hp.2.1⟩, ⟨true, hp.2.2⟩⟩
    have iha := canReadAsU8_sound hc hsub ha hne hpa
    have ihb := canReadAsU8_sound hc hsub hb hne hpb
    constructor
    · intro exp' r hres hexp
      simp only [toPExpr, Parse.resolveE, bind, Option.bind, pure, Option.pure_def, toPExpr_flex] at hres
      cases h1 : Parse.resolveE c (toPExpr env e) Parse.boolTy with | none => rw [h1] at hres; cases hres | some e' =>
      rw [h1] at hres; dsimp only at hres
      split at hres
      · cases h2 : Parse.resolveE c (toPExpr env b) exp' with | none => rw [h2] at hres; cases hres | some b' =>
        rw [h2] at hres; dsimp only at hres
        cases h3 : Parse.resolveE c (toPExpr env a) (Parse.orElse (Parse.exTy c b') exp') with | none => rw [h3] at hres; cases hres | some a' =>
        rw [h3] at hres; simp at hres; subst hres
        have hsb := resolveE_exTy_isSome hc hsub hb hpb exp' b' h2
        have hnb := ihb.1 exp' b' h2 hexp
        exact iha.1 _ a' h3 (orElse_ne_u8 hsb hnb)
      · cases h2 : Parse.resolveE c (toPExpr env a) exp' with | none => rw [h2] at hres; cases hres | some a' =>
        rw [h2] at hres; dsimp only at hres
        cases h3 : Parse.resolveE c (toPExpr env b) (Parse.orElse (Parse.exTy c a') exp') with | none => rw [h3] at hres; cases hres | some b' =>
        rw [h3] at hres; simp at hres; subst hres
        exact iha.1 exp' a' h2 hexp
    · intro hcr exp' r hres
      unfold canReadAsU8 at hcr
      simp only [toPExpr, Parse.resolveE, bind, Option.bind, pure, Option.pure_def, toPExpr_flex] at hres
      cases h1 : Parse.resolveE c (toPExpr env e) Parse.boolTy with | none => rw [h1] at hres; cases hres | some e' =>
      rw [h1] at hres; dsimp only at hres
      by_cases hfl : (exprFlex a && !exprFlex b) = true
      · simp only [hfl, ite_true] at hcr hres
        cases h2 : Parse.resolveE c (toPExpr env b) exp' with | none => rw [h2] at hres; cases hres | some b' =>
        rw [h2] at hres; dsimp only at hres
        cases h3 : Parse.resolveE c (toPExpr env a) (Parse.orElse (Parse.exTy c b') exp') with | none => rw [h3] at hres; cases hres | some a' =>
        rw [h3] at hres; simp at hres; subst hres
        have hsb := resolveE_exTy_isSome hc hsub hb hpb exp' b' h2
        have hnb := ihb.2 hcr exp' b' h2
        exact iha.1 _ a' h3 (orElse_ne_u8 hsb hnb)
      · have hflf : (exprFlex a && !exprFlex b) = false := Bool.eq_false_iff.mpr hfl
        simp only [hflf, Bool.false_eq_true, ite_false] at hcr hres
        cases h2 : Parse.resolveE c (toPExpr env a) exp' with | none => rw [h2] at hres; cases hres | some a' =>
        rw [h2] at hres; dsimp only at hres
        cases h3 : Parse.resolveE c (toPExpr env b) (Parse.orElse (Parse.exTy c a') exp') with | none => rw [h3] at hres; cases hres | some b' =>
        rw [h3] at hres; simp at hres; subst hres
        exact iha.2 hcr exp' a' h2
  | _, .spanOf l o n, _, _, _, _ => by
    have hall : ∀ exp' r, Parse.resolveE c (toPExpr env (.spanOf l o n)) exp' = some r → Parse.exTy c r ≠ Parse.u8Ty := by
      intro exp' r hres
      simp only [toPExpr, Parse.resolveE, bind, Option.bind, pure, Option.pure_def] at hres
      cases h1 : Parse.resolveL c (toPLVal l) with | none => rw [h1] at hres; cases hres | some _ =>
      cases h2 : Parse.resolveE c (toPExpr env o) Parse.u32Ty with | none => rw [h1, h2] at hres; cases hres | some _ =>
      cases h3 : Parse.resolveE c (toPExpr env n) Parse.u32Ty with | none => rw [h1, h2, h3] at hres; cases hres | some _ =>
      rw [h1, h2, h3] at hres; simp at hres; subst hres; simp [Parse.exTy, Parse.u8Ty]
    exact ⟨fun exp' r hres _ => hall exp' r hres, fun _ => hall⟩
  | _, .spanLen e, _, _, _, _ => by
    have hall : ∀ exp' r, Parse.resolveE c (toPExpr env (.spanLen e)) exp' = some r → Parse.exTy c r ≠ Parse.u8Ty := by
      intro exp' r hres
      simp only [toPExpr, Parse.resolveE, bind, Option.bind, pure, Option.pure_def] at hres
      cases h1 : Parse.resolveE c (toPExpr env e) Parse.spanTy with | none => rw [h1] at hres; cases hres | some _ =>
      rw [h1] at hres; dsimp only at hres
      split at hres
      · simp at hres; subst hres; simp [Parse.exTy, Parse.u8Ty]
      · cases hres
    exact ⟨fun exp' r hres _ => hall exp' r hres, fun _ => hall⟩
  | _, .spanAt e i, t, he, hne, _ => by
    unfold Wf.inferExpr at he
    cases h1 : Wf.inferExpr w e with | none => rw [h1] at he; cases he | some _ =>
    cases h2 : Wf.inferExpr w i with | none => rw [h1, h2] at he; cases he | some _ =>
    rw [h1, h2] at he; simp only [bind, Option.bind] at he
    split at he
    · simp at he; exact absurd he.symm hne
    · cases he
  | _, .spanSub e o n, _, _, _, _ => by
    have hall : ∀ exp' r, Parse.resolveE c (toPExpr env (.spanSub e o n)) exp' = some r → Parse.exTy c r ≠ Parse.u8Ty := by
      intro exp' r hres
      simp only [toPExpr, Parse.resolveE, bind, Option.bind, pure, Option.pure_def] at hres
      cases h1 : Parse.resolveE c (toPExpr env e) Parse.spanTy with | none => rw [h1] at hres; cases hres | some _ =>
      rw [h1] at hres; dsimp only at hres
      split at hres
      · cases h2 : Parse.resolveE c (toPExpr env o) Parse.u32Ty with | none => rw [h2] at hres; cases hres | some _ =>
        cases h3 : Parse.resolveE c (toPExpr env n) Parse.u32Ty with | none => rw [h2, h3] at hres; cases hres | some _ =>
        rw [h2, h3] at hres; simp at hres; subst hres; simp [Parse.exTy, Parse.u8Ty]
      · cases hres
    exact ⟨fun exp' r hres _ => hall exp' r hres, fun _ => hall⟩

theorem binTy_eq_some_arg_eq {o : BinOp} {a b t : Ty} (h : Wf.binTy o a b = some t) : a = b := by
  cases o <;>
  · dsimp only [Wf.binTy] at h
    split at h
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
      first | exact hc.2 | exact hc.1 | exact hc.1.trans hc.2.symm
    · cases h

theorem binTy_arith_res {o : BinOp} {a b t : Ty} (har : Print.arithOp o = true)
    (h : Wf.binTy o a b = some t) : a = t ∧ b = t := by
  cases o <;> first
    | exact absurd har (by decide)
    | (dsimp only [Wf.binTy] at h; split at h
       · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, Option.some.injEq] at hc h
         exact ⟨h, hc.2.symm.trans h⟩
       · cases h)

theorem binTy_signed_args {o : BinOp} {a b t : Ty} (hs : Parse.isSignedBin o = true)
    (h : Wf.binTy o a b = some t) : a = .scalar .u64 ∧ b = .scalar .u64 := by
  cases o <;> first
    | exact absurd hs (by decide)
    | (dsimp only [Wf.binTy] at h; split at h
       · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hc
       · cases h)

theorem exprPrintableOk_cast_u8_inner {scope : List Ident} {k : Bool} {e : Expr}
    (hp : exprPrintableOk scope k (.cast .u8 e) = true) :
    exprPrintableOk scope false e = true := by
  cases e with
  | bin _ _ _ => unfold exprPrintableOk at hp; exact ((Bool.and_eq_true _ _).mp hp).2
  | un u _ =>
    cases u with
    | bnot => unfold exprPrintableOk at hp; exact ((Bool.and_eq_true _ _).mp hp).2
    | lnot | isNeg => exact hp
  | _ => exact hp

theorem resolveE_cast_u8_aux {env c w scope} (hc : CtxCompat env c w)
    (hsub : ∀ x ∈ w.locals.map Prod.fst, x ∈ scope)
    {k : Bool} {e : Expr} {te : Ty} {exp : Option Ty}
    (he' : Wf.inferExpr w e = some te)
    (hp : exprPrintableOk scope k (.cast .u8 e) = true)
    (ih : Parse.resolveE c (toPExpr env e) none = some e) :
    Parse.resolveE c (toPExpr env (.cast .u8 e)) exp = some (.cast .u8 e) := by
  cases e with
  | bin o a b =>
    unfold exprPrintableOk at hp
    have ⟨hp1, hp2⟩ := (Bool.and_eq_true _ _).mp hp
    by_cases hw : Print.wrapU8 env (.bin o a b) = true
    · have hto : toPExpr env (.cast .u8 (.bin o a b)) = .cast .u8 (.cast .u8 (.bin o (toPExpr env a) (toPExpr env b))) := by
        simp [toPExpr, hw]
      rw [hto]; unfold Parse.resolveE
      have ih' : Parse.resolveE c (.cast .u8 (.bin o (toPExpr env a) (toPExpr env b))) none = some (.bin o a b) := by
        simpa [toPExpr, hw] using ih
      rw [ih']; rfl
    · have hwf : Print.wrapU8 env (.bin o a b) = false := Bool.eq_false_iff.mpr hw
      have ih' : Parse.resolveE c (.bin o (toPExpr env a) (toPExpr env b)) none = some (.bin o a b) := by
        simpa [toPExpr, hwf] using ih
      have hto : toPExpr env (.cast .u8 (.bin o a b)) = .cast .u8 (.bin o (toPExpr env a) (toPExpr env b)) := by
        simp [toPExpr, hwf]
      rw [hto]; unfold Parse.resolveE
      by_cases har : Print.arithOp o = true
      · rw [har] at hp1 ⊢
        simp only [ite_true] at hp1 ⊢
        have hne8 : te ≠ .scalar .u8 := fun h8 => hw ((wrapU8_bin_iff hc he').mpr ⟨har, h8⟩)
        cases hbw : Parse.binWith c o (toPExpr env a).flex (toPExpr env b).flex
            (Parse.resolveE c (toPExpr env a)) (Parse.resolveE c (toPExpr env b)) Parse.u8Ty with
        | none => rw [ih']; rfl
        | some r0 =>
          have hneR : Parse.exTy c r0 ≠ Parse.u8Ty := by
            have he'0 := he'
            unfold Wf.inferExpr at he'0
            cases ha : Wf.inferExpr w a with | none => rw [ha] at he'0; cases he'0 | some ta =>
            cases hb : Wf.inferExpr w b with | none => rw [ha, hb] at he'0; cases he'0 | some tb =>
            rw [ha, hb] at he'0; simp only [bind, Option.bind] at he'0
            have ⟨hta, htb⟩ := binTy_arith_res har he'0
            subst hta; subst htb
            have hnotLL : (o = .land || o = .lor) = false := by cases o <;> simp [Print.arithOp] at har ⊢
            have hnotS : Parse.isSignedBin o = false := by cases o <;> simp [Print.arithOp, Parse.isSignedBin] at har ⊢
            have hnotC : Parse.isCmp o = false := by cases o <;> simp [Print.arithOp, Parse.isCmp] at har ⊢
            have hpab := hp2
            unfold exprPrintableOk at hpab
            have hcf : (o == .land || o == .lor || Parse.isSignedBin o) = false := by
              cases o <;> first | (simp [Print.arithOp] at har; done) | decide
            simp only [hcf, hnotC, Bool.not_false, Bool.false_eq_true, ite_false] at hpab
            unfold Parse.binWith at hbw
            rw [toPExpr_flex, toPExpr_flex] at hbw
            simp only [hnotLL, hnotS, hnotC, Bool.false_eq_true, ite_false] at hbw
            by_cases hfl : (exprFlex a && !exprFlex b) = true
            · rw [hfl] at hp1 hpab hbw
              simp only [ite_true, Bool.not_eq_true'] at hp1
              simp only [ite_true, Bool.and_eq_true] at hpab
              simp only [ite_true, bind, Option.bind, pure] at hbw
              cases h2 : Parse.resolveE c (toPExpr env b) Parse.u8Ty with | none => rw [h2] at hbw; cases hbw | some b' =>
              rw [h2] at hbw; dsimp only at hbw
              cases h1 : Parse.resolveE c (toPExpr env a) (Parse.orElse (Parse.exTy c b') Parse.u8Ty) with | none => rw [h1] at hbw; cases hbw | some a' =>
              rw [h1] at hbw; simp at hbw; subst hbw
              have hsb := resolveE_exTy_isSome hc hsub hb hpab.1 Parse.u8Ty b' h2
              have hnb := (canReadAsU8_sound hc hsub hb hne8 hpab.1).2 hp1 Parse.u8Ty b' h2
              have hna := (canReadAsU8_sound hc hsub ha hne8 hpab.2).1 _ a' h1 (orElse_ne_u8 hsb hnb)
              simpa [Parse.exTy, hnotC] using hna
            · have hflf : (exprFlex a && !exprFlex b) = false := Bool.eq_false_iff.mpr hfl
              rw [hflf] at hp1 hpab hbw
              simp only [Bool.false_eq_true, ite_false, Bool.not_eq_true'] at hp1
              simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true] at hpab
              simp only [Bool.false_eq_true, ite_false, bind, Option.bind, pure] at hbw
              cases h1 : Parse.resolveE c (toPExpr env a) Parse.u8Ty with | none => rw [h1] at hbw; cases hbw | some a' =>
              rw [h1] at hbw; dsimp only at hbw
              cases h2 : Parse.resolveE c (toPExpr env b) (Parse.orElse (Parse.exTy c a') Parse.u8Ty) with | none => rw [h2] at hbw; cases hbw | some b' =>
              rw [h2] at hbw; simp at hbw; subst hbw
              have hna := (canReadAsU8_sound hc hsub ha hne8 hpab.1).2 hp1 Parse.u8Ty a' h1
              simpa [Parse.exTy, hnotC] using hna
          simp [hneR, ih']
      · have harf : Print.arithOp o = false := Bool.eq_false_iff.mpr har
        simp [harf, ih']
  | un u a =>
    cases u with
    | bnot =>
      unfold exprPrintableOk at hp; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
      by_cases hw : Print.wrapU8 env (.un .bnot a) = true
      · have hto : toPExpr env (.cast .u8 (.un .bnot a)) = .cast .u8 (.cast .u8 (.un .bnot (toPExpr env a))) := by
          simp [toPExpr, hw]
        rw [hto]; unfold Parse.resolveE
        have ih' : Parse.resolveE c (.cast .u8 (.un .bnot (toPExpr env a))) none = some (.un .bnot a) := by
          simpa [toPExpr, hw] using ih
        rw [ih']; rfl
      · have hwf : Print.wrapU8 env (.un .bnot a) = false := Bool.eq_false_iff.mpr hw
        have ih' : Parse.resolveE c (.un .bnot (toPExpr env a)) none = some (.un .bnot a) := by
          simpa [toPExpr, hwf] using ih
        have haWf : Wf.inferExpr w a = some te := by
          unfold Wf.inferExpr at he'
          cases ha : Wf.inferExpr w a with | none => rw [ha] at he'; cases he' | some ta =>
          rw [ha] at he'; simp only [bind, Option.bind] at he'; dsimp only [Wf.unTy] at he'
          split at he'
          · have hta : ta = te := Option.some.inj he'; subst hta; rfl
          · cases he'
        have hne8 : te ≠ .scalar .u8 := fun h8 => hw ((wrapU8_bnot_iff hc haWf).mpr h8)
        have hto : toPExpr env (.cast .u8 (.un .bnot a)) = .cast .u8 (.un .bnot (toPExpr env a)) := by
          simp [toPExpr, hwf]
        rw [hto]; unfold Parse.resolveE
        cases hr : Parse.resolveE c (toPExpr env a) Parse.u8Ty with
        | none => rw [ih']; rfl
        | some a' =>
          have hna := (canReadAsU8_sound hc hsub haWf hne8 hp.2).2 hp.1 Parse.u8Ty a' hr
          simp [hna, ih']
    | lnot =>
      have hnw : Print.wrapU8 env (.un .lnot a) = false := rfl
      have hto : toPExpr env (.cast .u8 (.un .lnot a)) = .cast .u8 (.un .lnot (toPExpr env a)) := by simp [toPExpr, hnw]
      have ih' : Parse.resolveE c (.un .lnot (toPExpr env a)) none = some (.un .lnot a) := by simpa [toPExpr, hnw] using ih
      rw [hto]; unfold Parse.resolveE; rw [ih']; rfl
    | isNeg =>
      have hto : toPExpr env (.cast .u8 (.un .isNeg a)) = .cast .u8 (.un .isNeg (toPExpr env a)) := rfl
      have ih' : Parse.resolveE c (.un .isNeg (toPExpr env a)) none = some (.un .isNeg a) := ih
      rw [hto]; unfold Parse.resolveE; rw [ih']; rfl
  | lit l =>
    have hto : toPExpr env (.cast .u8 (.lit l)) = .cast .u8 (toPExpr env (.lit l)) := rfl
    rw [hto]
    cases l <;> (dsimp only [toPExpr] at ih ⊢; unfold Parse.resolveE; rw [ih]; rfl)
  | rd _ | cast _ _ | addr _ | cond _ _ _ | null _ | spanOf _ _ _ | spanLen _ | spanAt _ _ | spanSub _ _ _ =>
    dsimp only [toPExpr] at ih ⊢
    unfold Parse.resolveE; rw [ih]; rfl

set_option maxHeartbeats 400000 in
theorem resolveE_toPExpr {env c w scope} (hc : CtxCompat env c w)
    (hsub : ∀ x ∈ w.locals.map Prod.fst, x ∈ scope) :
    ∀ {k : Bool} {e : Expr} {t : Ty} {exp : Option Ty},
      Wf.inferExpr w e = some t →
      exprPrintableOk scope k e = true →
      (exp = some t ∨ (k = false ∧ exp = none)) →
      Parse.resolveE c (toPExpr env e) exp = some e
  | k, .lit l, t, exp, he, hp, hexp => by
    cases l with
    | u8 v =>
      simp only [Wf.inferExpr, Wf.litTy, Option.some.injEq] at he; subst he
      unfold exprPrintableOk at hp; subst hp
      rcases hexp with rfl | ⟨hk, _⟩
      · have hlt : v.toNat < 2 ^ 8 := v.toNat_lt
        simp [toPExpr, Parse.resolveE, hlt]
      · cases hk
    | u32 v =>
      simp only [Wf.inferExpr, Wf.litTy, Option.some.injEq] at he; subst he
      have hne8 : exp ≠ some (.scalar .u8) := by
        rcases hexp with rfl | ⟨_, rfl⟩ <;> decide
      have hlt : v.toNat < 2 ^ 32 := v.toNat_lt
      simp [toPExpr, Parse.resolveE, hne8, hlt]
    | u64 v =>
      have hlt : v.toNat < 2 ^ 64 := v.toNat_lt
      simp [toPExpr, Parse.resolveE, hlt]
    | bool b => rfl
  | k, .null u, t, exp, he, hp, hexp => by
    simp only [Wf.inferExpr, Option.some.injEq] at he; subst he
    unfold exprPrintableOk at hp; simp only [Bool.and_eq_true] at hp
    rcases hexp with rfl | ⟨hk, _⟩
    · rfl
    · rw [hk] at hp; cases hp.1
  | _, .rd l, t, exp, he, hp, _ => by
    unfold Wf.inferExpr at he
    cases hl : Wf.inferLVal w l with
    | none => rw [hl] at he; cases he
    | some tl =>
      have hrl := resolveL_toPLVal hc hsub hl hp
      simp [toPExpr, Parse.resolveE, hrl]
  | _, .addr l, t, exp, he, hp, _ => by
    unfold Wf.inferExpr at he
    cases hl : Wf.inferLVal w l with
    | none => rw [hl] at he; cases he
    | some tl =>
      have hrl := resolveL_toPLVal hc hsub hl hp
      simp [toPExpr, Parse.resolveE, hrl]
  | k, .un o e, t, exp, he, hp, hexp => by
    unfold Wf.inferExpr at he
    cases he' : Wf.inferExpr w e with
    | none => rw [he'] at he; cases he
    | some te =>
      rw [he'] at he; simp only [bind, Option.bind] at he
      cases o with
      | lnot =>
        cases te with
        | scalar s =>
          cases s with
          | bool =>
            unfold exprPrintableOk at hp
            have ih := resolveE_toPExpr hc hsub he' hp (Or.inl rfl)
            have hnw : Print.wrapU8 env (.un .lnot e) = false := rfl
            simp [toPExpr, hnw, Parse.resolveE, Parse.boolTy, ih]
          | _ => cases he
        | _ => cases he
      | isNeg =>
        cases te with
        | scalar s =>
          cases s with
          | u64 =>
            unfold exprPrintableOk at hp
            have ih := resolveE_toPExpr hc hsub he' hp (Or.inl rfl)
            simp [toPExpr, Parse.resolveE, Parse.u64Ty, ih]
          | _ => cases he
        | _ => cases he
      | bnot =>
        dsimp only [Wf.unTy] at he
        have hte : te = t := by
          split at he
          · exact Option.some.inj he
          · cases he
        subst hte
        unfold exprPrintableOk at hp
        by_cases h8 : te = .scalar .u8
        · subst h8
          have hw : Print.wrapU8 env (.un .bnot e) = true := (wrapU8_bnot_iff hc he').mpr rfl
          have ih := resolveE_toPExpr hc hsub he' hp (Or.inl rfl)
          have ⟨hext, _⟩ := exTy_and_printExTy hc he'
          have hto : toPExpr env (.un .bnot e) = .cast .u8 (.un .bnot (toPExpr env e)) := by simp [toPExpr, hw]
          rw [hto]; unfold Parse.resolveE
          simp only [Parse.u8Ty]; rw [ih]; simp [hext]
        · have hnw : Print.wrapU8 env (.un .bnot e) = false := by
            rw [Bool.eq_false_iff]; intro hw; exact h8 ((wrapU8_bnot_iff hc he').mp hw)
          have ih := resolveE_toPExpr hc hsub he' hp hexp
          have ⟨hext, _⟩ := exTy_and_printExTy hc he'
          have hne8 : some te ≠ Parse.u8Ty := fun h => h8 (Option.some.inj h)
          have hto : toPExpr env (.un .bnot e) = .un .bnot (toPExpr env e) := by simp [toPExpr, hnw]
          rw [hto]; unfold Parse.resolveE; simp only [bind, Option.bind, pure]
          rw [ih]; simp [Parse.exTy, hext, hne8]
  | k, .bin o a b, t, exp, he, hp, hexp => by
    have heOrig := he
    unfold Wf.inferExpr at he
    cases ha : Wf.inferExpr w a with | none => rw [ha] at he; cases he | some ta =>
    cases hb : Wf.inferExpr w b with | none => rw [ha, hb] at he; cases he | some tb =>
    rw [ha, hb] at he; simp only [bind, Option.bind] at he
    have hbw : ∀ (e0 : Option Ty),
        (Print.arithOp o = true → e0 = some t ∨ (k = false ∧ e0 = none)) →
        Parse.binWith c o (toPExpr env a).flex (toPExpr env b).flex
          (Parse.resolveE c (toPExpr env a)) (Parse.resolveE c (toPExpr env b)) e0 = some (.bin o a b) := by
      intro e0 he0
      unfold Parse.binWith
      rw [toPExpr_flex, toPExpr_flex]
      by_cases hll : (o = .land || o = .lor) = true
      · have hor : o = .land ∨ o = .lor := by simpa using hll
        have ⟨hta, htb⟩ : ta = .scalar .bool ∧ tb = .scalar .bool := by
          rcases hor with rfl | rfl
          · dsimp only [Wf.binTy] at he; split at he; rename_i hc'; simp at hc'; exact hc'; cases he
          · dsimp only [Wf.binTy] at he; split at he; rename_i hc'; simp at hc'; exact hc'; cases he
        subst hta; subst htb
        have ⟨hpa, hpb⟩ : exprPrintableOk scope true a = true ∧ exprPrintableOk scope true b = true := by
          unfold exprPrintableOk at hp
          have hcond : (o == .land || o == .lor || Parse.isSignedBin o) = true := by rcases hor with rfl | rfl <;> rfl
          simp only [hcond, ite_true, Bool.and_eq_true] at hp; exact hp
        have iha := resolveE_toPExpr hc hsub ha hpa (Or.inl rfl)
        have ihb := resolveE_toPExpr hc hsub hb hpb (Or.inl rfl)
        simp only [hll, ite_true, bind, Option.bind, pure, Parse.boolTy]
        rw [iha, ihb]
      · have hllf : (o = .land || o = .lor) = false := Bool.eq_false_iff.mpr hll
        simp only [hllf, Bool.false_eq_true, ite_false]
        by_cases hsb : Parse.isSignedBin o = true
        · have ⟨hta, htb⟩ := binTy_signed_args hsb he
          subst hta; subst htb
          have ⟨hpa, hpb⟩ : exprPrintableOk scope true a = true ∧ exprPrintableOk scope true b = true := by
            unfold exprPrintableOk at hp
            have hcond : (o == .land || o == .lor || Parse.isSignedBin o) = true := by simp [hsb]
            simp only [hcond, ite_true, Bool.and_eq_true] at hp; exact hp
          have iha := resolveE_toPExpr hc hsub ha hpa (Or.inl rfl)
          have ihb := resolveE_toPExpr hc hsub hb hpb (Or.inl rfl)
          simp only [hsb, ite_true, bind, Option.bind, pure, Parse.u64Ty]
          rw [iha, ihb]
        · have hsbf : Parse.isSignedBin o = false := Bool.eq_false_iff.mpr hsb
          simp only [hsbf, Bool.false_eq_true, ite_false]
          have hcondF : (o == .land || o == .lor || Parse.isSignedBin o) = false := by
            cases o <;> first | (simp [Parse.isSignedBin] at hllf hsbf; done) | decide
          have htab : ta = tb := binTy_eq_some_arg_eq he
          subst htab
          have hhint : (if Parse.isCmp o then none else e0) = some ta ∨ ((!Parse.isCmp o && k) = false ∧ (if Parse.isCmp o then none else e0) = none) := by
            cases hcmp : Parse.isCmp o with
            | true => exact Or.inr ⟨by simp, rfl⟩
            | false =>
              have har : Print.arithOp o = true := by cases o <;> simp [Parse.isCmp, Print.arithOp] at hcmp ⊢
              have hteq : t = ta := (binTy_arith_res har he).1.symm
              subst hteq
              simpa [Bool.true_and] using he0 har
          unfold exprPrintableOk at hp
          simp only [hcondF, Bool.false_eq_true, ite_false] at hp
          by_cases hfl : (exprFlex a && !exprFlex b) = true
          · rw [hfl] at hp ⊢
            simp only [ite_true, Bool.and_eq_true] at hp
            simp only [ite_true]
            have ihb := resolveE_toPExpr hc hsub hb hp.1 hhint
            have ⟨hexb, _⟩ := exTy_and_printExTy hc hb
            have horB : Parse.orElse (Parse.exTy c b) (if Parse.isCmp o then none else e0) = some ta := by
              simp [Parse.orElse, hexb]
            have iha := resolveE_toPExpr hc hsub ha hp.2 (Or.inl horB)
            simp only [bind, Option.bind, pure]
            rw [ihb]; dsimp only; rw [iha]
          · have hflf : (exprFlex a && !exprFlex b) = false := Bool.eq_false_iff.mpr hfl
            rw [hflf] at hp ⊢
            simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true] at hp
            simp only [Bool.false_eq_true, ite_false]
            have iha := resolveE_toPExpr hc hsub ha hp.1 hhint
            have ⟨hexa, _⟩ := exTy_and_printExTy hc ha
            have horA : Parse.orElse (Parse.exTy c a) (if Parse.isCmp o then none else e0) = some ta := by
              simp [Parse.orElse, hexa]
            have ihb := resolveE_toPExpr hc hsub hb hp.2 (Or.inl horA)
            simp only [bind, Option.bind, pure]
            rw [iha]; dsimp only; rw [ihb]
    by_cases hw : Print.wrapU8 env (.bin o a b) = true
    · have ⟨har, ht8⟩ := (wrapU8_bin_iff hc heOrig).mp hw
      subst ht8
      have hbw8 := hbw Parse.u8Ty (fun _ => Or.inl rfl)
      have ⟨hext, _⟩ := exTy_and_printExTy hc heOrig
      have hto : toPExpr env (.bin o a b) = .cast .u8 (.bin o (toPExpr env a) (toPExpr env b)) := by simp [toPExpr, hw]
      rw [hto]; unfold Parse.resolveE
      simp only [har, ite_true]
      rw [hbw8]; simp [hext, Parse.u8Ty]
    · have hwf : Print.wrapU8 env (.bin o a b) = false := Bool.eq_false_iff.mpr hw
      have hbw0 := hbw exp (fun _ => hexp)
      have ⟨hext, _⟩ := exTy_and_printExTy hc heOrig
      have hnot8 : (Print.arithOp o && decide (Parse.exTy c (.bin o a b) = Parse.u8Ty)) = false := by
        rw [Bool.eq_false_iff]; intro hc8
        simp only [Bool.and_eq_true, decide_eq_true_eq, hext, Parse.u8Ty, Option.some.injEq] at hc8
        exact hw ((wrapU8_bin_iff hc heOrig).mpr hc8)
      have hto : toPExpr env (.bin o a b) = .bin o (toPExpr env a) (toPExpr env b) := by simp [toPExpr, hwf]
      rw [hto]; unfold Parse.resolveE; simp only [bind, Option.bind, pure]
      rw [hbw0]; simp [hnot8]
  | _, .cast s e, t, exp, he, hp, _ => by
    unfold Wf.inferExpr at he
    cases he' : Wf.inferExpr w e with | none => rw [he'] at he; cases he | some te =>
    rw [he'] at he; simp only [bind, Option.bind] at he
    cases s with
    | u32 =>
      unfold exprPrintableOk at hp
      have ih := resolveE_toPExpr hc hsub he' hp (Or.inr ⟨rfl, rfl⟩)
      have hto : toPExpr env (.cast .u32 e) = .cast .u32 (toPExpr env e) := rfl
      rw [hto]; unfold Parse.resolveE; rw [ih]; rfl
    | u64 =>
      unfold exprPrintableOk at hp
      have ih := resolveE_toPExpr hc hsub he' hp (Or.inr ⟨rfl, rfl⟩)
      have hto : toPExpr env (.cast .u64 e) = .cast .u64 (toPExpr env e) := rfl
      rw [hto]; unfold Parse.resolveE; rw [ih]; rfl
    | bool =>
      unfold exprPrintableOk at hp
      have ih := resolveE_toPExpr hc hsub he' hp (Or.inr ⟨rfl, rfl⟩)
      have hto : toPExpr env (.cast .bool e) = .cast .bool (toPExpr env e) := rfl
      rw [hto]; unfold Parse.resolveE; rw [ih]; rfl
    | u8 =>
      have ih := resolveE_toPExpr hc hsub he' (exprPrintableOk_cast_u8_inner hp) (Or.inr ⟨rfl, rfl⟩)
      exact resolveE_cast_u8_aux hc hsub he' hp ih
  | k, .cond e a b, t, exp, he, hp, hexp => by
    unfold Wf.inferExpr at he
    cases hce : Wf.inferExpr w e with | none => rw [hce] at he; cases he | some tc =>
    cases ha : Wf.inferExpr w a with | none => rw [hce, ha] at he; cases he | some ta =>
    cases hb : Wf.inferExpr w b with | none => rw [hce, ha, hb] at he; cases he | some tb =>
    rw [hce, ha, hb] at he; simp only [bind, Option.bind] at he
    have ⟨hcond, hta⟩ : (tc == Ty.scalar .bool && ta == tb && Wf.isValTy ta) = true ∧ ta = t := by
      split at he
      · rename_i hc'; exact ⟨hc', Option.some.inj he⟩
      · cases he
    subst hta
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    have htc : tc = .scalar .bool := hcond.1.1
    have htb : tb = ta := hcond.1.2.symm
    subst htc; subst htb
    unfold exprPrintableOk at hp
    have ⟨hpe, hprest⟩ := (Bool.and_eq_true _ _).mp hp
    have ihe := resolveE_toPExpr hc hsub hce hpe (Or.inl rfl)
    simp only [toPExpr, Parse.resolveE, bind, Option.bind, pure, Parse.boolTy, toPExpr_flex]
    rw [ihe]; dsimp only
    by_cases hfl : (exprFlex a && !exprFlex b) = true
    · rw [hfl] at hprest ⊢
      simp only [ite_true, Bool.and_eq_true] at hprest
      simp only [ite_true]
      have ihb := resolveE_toPExpr hc hsub hb hprest.1 hexp
      have ⟨hexb, _⟩ := exTy_and_printExTy hc hb
      have horB : Parse.orElse (Parse.exTy c b) exp = some tb := by simp [Parse.orElse, hexb]
      have iha := resolveE_toPExpr hc hsub ha hprest.2 (Or.inl horB)
      rw [ihb]; dsimp only; rw [iha]
    · have hflf : (exprFlex a && !exprFlex b) = false := Bool.eq_false_iff.mpr hfl
      rw [hflf] at hprest ⊢
      simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true] at hprest
      simp only [Bool.false_eq_true, ite_false]
      have iha := resolveE_toPExpr hc hsub ha hprest.1 hexp
      have ⟨hexa, _⟩ := exTy_and_printExTy hc ha
      have horA : Parse.orElse (Parse.exTy c a) exp = some tb := by simp [Parse.orElse, hexa]
      have ihb := resolveE_toPExpr hc hsub hb hprest.2 (Or.inl horA)
      rw [iha]; dsimp only; rw [ihb]
  | _, .spanOf l o n, t, exp, he, hp, _ => by
    unfold Wf.inferExpr at he
    cases hl : Wf.inferLVal w l with | none => rw [hl] at he; cases he | some tl =>
    cases ho : Wf.inferExpr w o with | none => rw [hl, ho] at he; cases he | some to_ =>
    cases hn : Wf.inferExpr w n with | none => rw [hl, ho, hn] at he; cases he | some tn =>
    rw [hl, ho, hn] at he; simp only [bind, Option.bind] at he
    have ⟨hto, htn⟩ : to_ = .scalar .u32 ∧ tn = .scalar .u32 := by
      cases tl with
      | arr u _ => cases u with
        | scalar s => cases s with
          | u8 =>
            dsimp only at he
            split at he
            · rename_i h'; simp at h'; exact ⟨h'.1.2, h'.2⟩
            · cases he
          | _ => cases he
        | _ => cases he
      | _ => cases he
    subst hto; subst htn
    unfold exprPrintableOk at hp; simp only [Bool.and_eq_true] at hp
    have hrl := resolveL_toPLVal hc hsub hl hp.1.1
    have iho := resolveE_toPExpr hc hsub ho hp.1.2 (Or.inl rfl)
    have ihn := resolveE_toPExpr hc hsub hn hp.2 (Or.inl rfl)
    simp [toPExpr, Parse.resolveE, Parse.u32Ty, hrl, iho, ihn]
  | _, .spanLen e, t, exp, he, hp, _ => by
    unfold Wf.inferExpr at he
    cases he' : Wf.inferExpr w e with | none => rw [he'] at he; cases he | some te =>
    rw [he'] at he; simp only [bind, Option.bind] at he
    have hte : te = .span := by
      split at he
      · rename_i hsp; exact eq_of_beq hsp
      · cases he
    subst hte
    unfold exprPrintableOk at hp
    have ihe := resolveE_toPExpr hc hsub he' hp (Or.inl rfl)
    have ⟨hext, _⟩ := exTy_and_printExTy hc he'
    simp [toPExpr, Parse.resolveE, Parse.spanTy, ihe, hext]
  | _, .spanAt e i, t, exp, he, hp, _ => by
    unfold Wf.inferExpr at he
    cases he' : Wf.inferExpr w e with | none => rw [he'] at he; cases he | some te =>
    cases hi : Wf.inferExpr w i with | none => rw [he', hi] at he; cases he | some ti =>
    rw [he', hi] at he; simp only [bind, Option.bind] at he
    have hcond : (te == Ty.span && ti == Ty.scalar .u32) = true := by
      split at he
      · rename_i hc'; exact hc'
      · cases he
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    rcases hcond with ⟨rfl, rfl⟩
    unfold exprPrintableOk at hp; simp only [Bool.and_eq_true] at hp
    have ihe := resolveE_toPExpr hc hsub he' hp.1 (Or.inl rfl)
    have ihi := resolveE_toPExpr hc hsub hi hp.2 (Or.inl rfl)
    have ⟨hext, _⟩ := exTy_and_printExTy hc he'
    simp [toPExpr, Parse.resolveE, Parse.spanTy, Parse.u32Ty, ihe, ihi, hext]
  | _, .spanSub e o n, t, exp, he, hp, _ => by
    unfold Wf.inferExpr at he
    cases he' : Wf.inferExpr w e with | none => rw [he'] at he; cases he | some te =>
    cases ho : Wf.inferExpr w o with | none => rw [he', ho] at he; cases he | some to_ =>
    cases hn : Wf.inferExpr w n with | none => rw [he', ho, hn] at he; cases he | some tn =>
    rw [he', ho, hn] at he; simp only [bind, Option.bind] at he
    have hcond : (te == Ty.span && to_ == Ty.scalar .u32 && tn == Ty.scalar .u32) = true := by
      split at he
      · rename_i hc'; exact hc'
      · cases he
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨rfl, rfl⟩, rfl⟩
    unfold exprPrintableOk at hp; simp only [Bool.and_eq_true] at hp
    have ihe := resolveE_toPExpr hc hsub he' hp.1.1 (Or.inl rfl)
    have iho := resolveE_toPExpr hc hsub ho hp.1.2 (Or.inl rfl)
    have ihn := resolveE_toPExpr hc hsub hn hp.2 (Or.inl rfl)
    have ⟨hext, _⟩ := exTy_and_printExTy hc he'
    simp [toPExpr, Parse.resolveE, Parse.spanTy, Parse.u32Ty, ihe, iho, ihn, hext]

theorem resolveArgs_toPExpr {env c w scope} (hc : CtxCompat env c w)
    (hsub : ∀ x ∈ w.locals.map Prod.fst, x ∈ scope) :
    ∀ (args : List Expr) (vts : List ValTy),
      args.length = vts.length →
      (∀ p ∈ List.zip args vts, Wf.inferExpr w p.1 = some p.2.toTy) →
      args.all (exprPrintableOk scope true) = true →
      Parse.resolveArgs c (args.map (toPExpr env)) vts = some args
  | [], [], _, _, _ => rfl
  | a :: as, vt :: vts, hlen, hty, hpr => by
    simp only [List.all_cons, Bool.and_eq_true] at hpr
    have ha := hty (a, vt) (by simp)
    have iha := resolveE_toPExpr hc hsub ha hpr.1 (Or.inl rfl)
    have ihs := resolveArgs_toPExpr hc hsub as vts (by simp at hlen; omega)
      (fun p hp => hty p (by simp [hp])) hpr.2
    simp [Parse.resolveArgs, iha, ihs]
  | [], _ :: _, hlen, _, _ | _ :: _, [], hlen, _, _ => by simp at hlen

theorem resolveS_toPStmt {env c w scope ret} (hc : CtxCompat env c w) (hret : c.ret = ret)
    (hsub : ∀ x ∈ w.locals.map Prod.fst, x ∈ scope) :
    ∀ {s : Stmt}, Wf.checkStmt w ret s = [] → stmtPrintableOk scope s = true →
      Parse.resolveS c (toPStmt env s) = some s
  | .skip, _, _ => rfl
  | .trap _, _, _ => rfl
  | .assign l e, hwf, hp => by
    unfold Wf.checkStmt at hwf; simp only [List.append_eq_nil_iff] at hwf
    have h2 := hwf.2
    cases hl : Wf.inferLVal w l with | none => rw [hl] at h2; cases h2 | some tl =>
    cases he : Wf.inferExpr w e with | none => rw [hl, he] at h2; cases h2 | some te =>
    rw [hl, he] at h2; dsimp only at h2
    have hte : te = tl := by
      split at h2
      · cases h2
      split at h2
      · cases h2
      split at h2
      · rename_i _ _ hty; simp only [Bool.and_eq_true, beq_iff_eq] at hty; exact hty.1.symm
      · cases h2
    subst hte
    unfold stmtPrintableOk at hp; simp only [Bool.and_eq_true] at hp
    have hrl := resolveL_toPLVal hc hsub hl hp.1
    have ⟨hlv, _⟩ := lvTy_and_env_lval hc hl
    have hre := resolveE_toPExpr hc hsub he hp.2 (Or.inl hlv)
    simp [toPStmt, Parse.resolveS, hrl, hre]
  | .seq a b, hwf, hp => by
    unfold Wf.checkStmt at hwf; simp only [List.append_eq_nil_iff] at hwf
    have hab : stmtPrintableOk scope a = true ∧ stmtPrintableOk scope b = true := by
      cases a <;> (unfold stmtPrintableOk at hp; try cases hp)
      all_goals (simp only [Bool.and_eq_true] at hp; exact hp)
    have iha := resolveS_toPStmt hc hret hsub hwf.1 hab.1
    have ihb := resolveS_toPStmt hc hret hsub hwf.2 hab.2
    simp [toPStmt, Parse.resolveS, iha, ihb]
  | .cond e a b, hwf, hp => by
    unfold Wf.checkStmt at hwf; simp only [List.append_eq_nil_iff] at hwf
    have he : Wf.inferExpr w e = some (.scalar .bool) := by
      have h := hwf.1.1.2
      split at h
      · exact eq_of_beq ‹_›
      · cases h
    unfold stmtPrintableOk at hp; simp only [Bool.and_eq_true] at hp
    have hre := resolveE_toPExpr hc hsub he hp.1.1 (Or.inl rfl)
    have iha := resolveS_toPStmt hc hret hsub hwf.1.2 hp.1.2
    have ihb := resolveS_toPStmt hc hret hsub hwf.2 hp.2
    simp [toPStmt, Parse.resolveS, Parse.boolTy, hre, iha, ihb]
  | .forN x b body, hwf, hp => by
    unfold Wf.checkStmt at hwf; simp only [List.append_eq_nil_iff] at hwf
    unfold stmtPrintableOk at hp; simp only [Bool.and_eq_true] at hp
    have ih := resolveS_toPStmt hc hret hsub hwf.2 hp.2
    simp [toPStmt, Parse.resolveS, ih]
  | .forW x b g body, hwf, hp => by
    unfold Wf.checkStmt at hwf; simp only [List.append_eq_nil_iff] at hwf
    have hg : Wf.inferExpr w g = some (.scalar .bool) := by
      have h := hwf.1.2
      split at h
      · exact eq_of_beq ‹_›
      · cases h
    unfold stmtPrintableOk at hp; simp only [Bool.and_eq_true] at hp
    have hrg := resolveE_toPExpr hc hsub hg hp.1.2 (Or.inl rfl)
    have ih := resolveS_toPStmt hc hret hsub hwf.2 hp.2
    simp [toPStmt, Parse.resolveS, Parse.boolTy, hrg, ih]
  | .ret none, _, _ => rfl
  | .ret (some e), hwf, hp => by
    unfold Wf.checkStmt at hwf; simp only [List.append_eq_nil_iff] at hwf
    have h2 := hwf.2
    cases ret with
    | none => cases h2
    | some rt =>
      cases he : Wf.inferExpr w e with | none => rw [he] at h2; cases h2 | some te =>
      rw [he] at h2; dsimp only at h2
      have hte : te = rt.toTy := by
        split at h2
        · rename_i hty; simp only [Bool.and_eq_true, beq_iff_eq] at hty; exact hty.1.symm
        · cases h2
      subst hte
      unfold stmtPrintableOk at hp
      have hre := resolveE_toPExpr (exp := c.ret.map ValTy.toTy) hc hsub he hp (Or.inl (by simp [hret]))
      simp [toPStmt, Parse.resolveS, hre]
  | .call dst f args, hwf, hp => by
    unfold Wf.checkStmt at hwf
    cases hf : w.fun? f with
    | none => rw [hf] at hwf; cases hwf
    | some fd =>
      rw [hf] at hwf; dsimp only at hwf
      simp only [List.append_eq_nil_iff] at hwf
      have hlenEq : args.length = fd.params.length := by
        have h := hwf.1.2
        split at h
        · cases h
        · rename_i hne; simpa using hne
      have hzip : ∀ p ∈ List.zip args (fd.params.map Prod.snd), Wf.inferExpr w p.1 = some p.2.toTy := by
        have h := hwf.1.2
        have hne : (args.length != fd.params.length) = false := by simp [hlenEq]
        simp only [hne, Bool.false_eq_true, ite_false, List.flatMap_eq_nil_iff] at h
        intro p hpMem
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpMem
        simp only [List.length_zip, List.length_map] at hi
        have hi' : i < (List.zip args fd.params).length := by simp; omega
        have hitem := h (List.zip args fd.params)[i] (List.getElem_mem hi')
        simp only [List.getElem_zip, List.getElem_map] at hitem ⊢
        split at hitem
        · rename_i hc'; simp only [Bool.and_eq_true, beq_iff_eq] at hc'; exact hc'.1
        · cases hitem
      unfold stmtPrintableOk at hp; simp only [Bool.and_eq_true] at hp
      have ⟨hfn, hnoHost⟩ := hc.fun_agree f fd hf
      have hargs := resolveArgs_toPExpr hc hsub args (fd.params.map Prod.snd) (by simp [hlenEq]) hzip hp.2
      simp [toPStmt, Parse.resolveS, hnoHost, hfn, Parse.FunDef.sig, hargs]
  | .host dst f args, hwf, hp => by
    unfold Wf.checkStmt at hwf
    cases hf : w.host? f with
    | none => rw [hf] at hwf; cases hwf
    | some hd =>
      rw [hf] at hwf; dsimp only at hwf
      simp only [List.append_eq_nil_iff] at hwf
      have hlenEq : args.length = hd.params.length := by
        have h := hwf.1.2
        split at h
        · cases h
        · rename_i hne; simpa using hne
      have hzip : ∀ p ∈ List.zip args hd.params, Wf.inferExpr w p.1 = some p.2.toTy := by
        have h := hwf.1.2
        have hne : (args.length != hd.params.length) = false := by simp [hlenEq]
        simp only [hne, Bool.false_eq_true, ite_false, List.flatMap_eq_nil_iff] at h
        intro p hpMem
        have hitem := h p hpMem
        split at hitem
        · rename_i hc'; simp only [Bool.and_eq_true, beq_iff_eq] at hc'; exact hc'.1
        · cases hitem
      unfold stmtPrintableOk at hp; simp only [Bool.and_eq_true] at hp
      have hargs := resolveArgs_toPExpr hc hsub args hd.params hlenEq hzip hp.2
      have hhf : c.hosts.find? (·.name == f) = some hd := by simpa [Wf.Ctx.host?, hc.hosts_eq] using hf
      simp [toPStmt, Parse.resolveS, hhf, hargs]
  | .alloc x t o, hwf, hp => by
    unfold Wf.checkStmt at hwf; simp only [List.append_eq_nil_iff] at hwf
    have hloc : w.local? x = some (.ptr t) := by
      have h := hwf.1.1.1
      split at h
      · exact eq_of_beq ‹_›
      · cases h
    have ⟨hv, _⟩ := hc.varTy_eq hloc
    cases t with
    | arr e k =>
      cases o with
      | none => cases hp
      | some i => simp [toPStmt, Parse.resolveS, hv, ValTy.toTy]
    | scalar _ | strct _ | ptr _ | span =>
      cases o with
      | some _ => cases hp
      | none => simp [toPStmt, Parse.resolveS, hv, ValTy.toTy]
  | .free x t, hwf, _ => by
    unfold Wf.checkStmt at hwf
    have hloc : w.local? x = some (.ptr t) := by
      split at hwf
      · exact eq_of_beq ‹_›
      · cases hwf
    have ⟨hv, _⟩ := hc.varTy_eq hloc
    cases t <;> simp [toPStmt, Parse.resolveS, hv, ValTy.toTy]

theorem resolveLocals_parse {env : Print.Env} {c : Parse.Ctx} {wBase : Wf.Ctx} {fd : FunDef}
    (hstructsE : env.structs = wBase.structs)
    (hstructsC : c.structs = wBase.structs)
    (hglobalsE : env.globals = Wf.allGlobals wBase.globals wBase.ro)
    (hglobalsC : c.globals = Wf.allGlobals wBase.globals wBase.ro)
    (hcastU8 : env.castU8 = true)
    (hhosts : c.hosts = wBase.hosts)
    (hfunAgree : ∀ f fd', wBase.fun? f = some fd' →
      c.funs.find? (·.name == f) = some (Parse.FunDef.sig fd') ∧ c.hosts.find? (·.name == f) = none)
    (hvars : env.vars = fd.params ++ fd.locals.map (fun l => (l.name, l.ty)))
    (hinits : ∀ (i : Nat) (ld : LocalDef), fd.locals[i]? = some ld →
      Wf.inferExpr { wBase with locals := fd.params ++ (fd.locals.take i).map (fun l => (l.name, l.ty)) } ld.init = some ld.ty.toTy) :
    ∀ (pre suf : List LocalDef),
      fd.locals = pre ++ suf →
      suf.all (fun ld => exprPrintableOk (fd.params.map Prod.fst ++ fd.locals.map LocalDef.name) true ld.init) = true →
      Parse.resolveLocals c (fd.params ++ pre.map (fun l => (l.name, l.ty)))
        (suf.map fun ld => (ld.name, ld.ty, toPExpr env ld.init)) = some suf := by
  intro pre suf
  induction suf generalizing pre with
  | nil => intro _ _; rfl
  | cons ld rest ih =>
    intro hlocEq hpr
    simp only [List.all_cons, Bool.and_eq_true] at hpr
    have hget : fd.locals[pre.length]? = some ld := by
      rw [hlocEq]; simp
    have htake : fd.locals.take pre.length = pre := by
      rw [hlocEq, List.take_left]
    have hinf := hinits pre.length ld hget
    rw [htake] at hinf
    let sc := fd.params ++ pre.map (fun l => (l.name, l.ty))
    let w_i : Wf.Ctx := { wBase with locals := sc }
    have hcompat : CtxCompat env { c with scope := sc } w_i :=
      { structs_env := hstructsE
      , structs_c := hstructsC
      , globals_env := hglobalsE
      , globals_c := hglobalsC
      , castU8_env := hcastU8
      , scope_eq := rfl
      , vars_prefix := ⟨(ld :: rest).map (fun l => (l.name, l.ty)), by
          simp [w_i, sc, hvars, hlocEq, List.map_append, List.append_assoc]⟩
      , hosts_eq := hhosts
      , fun_agree := hfunAgree }
    have hsub : ∀ x ∈ w_i.locals.map Prod.fst, x ∈ fd.params.map Prod.fst ++ fd.locals.map LocalDef.name := by
      intro x hx
      simp only [w_i, sc, List.map_append, List.map_map, Function.comp_def, List.mem_append] at hx ⊢
      rcases hx with h1 | h2
      · exact Or.inl h1
      · right; rw [hlocEq, List.map_append, List.mem_append]; exact Or.inl h2
    have hre := resolveE_toPExpr hcompat hsub hinf hpr.1 (Or.inl rfl)
    have hrest := ih (pre ++ [ld]) (by simp [hlocEq, List.append_assoc]) hpr.2
    have hscNext : sc ++ [(ld.name, ld.ty)] = fd.params ++ (pre ++ [ld]).map (fun l => (l.name, l.ty)) := by
      simp [sc, List.map_append, List.append_assoc]
    simp only [List.map_cons, Parse.resolveLocals, bind, Option.bind, pure]
    change (do let e' ← Parse.resolveE { c with scope := sc } (toPExpr env ld.init) (some ld.ty.toTy)
               let r ← Parse.resolveLocals c (sc ++ [(ld.name, ld.ty)]) (rest.map fun ld => (ld.name, ld.ty, toPExpr env ld.init))
               pure ({ name := ld.name, ty := ld.ty, init := e' } :: r)) = some (ld :: rest)
    rw [hre]; simp only [bind, Option.bind, hscNext, hrest]; rfl

theorem resolveFun_parse {p : Program} {i : Nat} {fd : FunDef}
    (hwf : p.wf = true)
    (hpr : PrintableOk p = true)
    (hget : p.funs[i]? = some fd) :
    let env : Print.Env := { structs := p.structs, globals := Wf.allGlobals p.globals p.ro }
    let env' := env.forFun fd
    let ctx : Parse.Ctx := { structs := p.structs, globals := Wf.allGlobals p.globals p.ro,
                             funs := p.funs.map Parse.FunDef.sig, hosts := p.hosts, scope := [], ret := none }
    Parse.resolveFun ctx (Parse.FunDef.sig fd)
      (fd.locals.map fun ld => (ld.name, ld.ty, toPExpr env' ld.init))
      (toPStmt env' fd.body) = some fd := by
  intro env env' ctx
  have hchk : Wf.check p = [] := List.isEmpty_iff.mp hwf
  unfold Wf.check at hchk
  simp only [List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at hchk
  have hpwFuns : (p.funs.map FunDef.name).Pairwise (· ≠ ·) := by
    have hd : Wf.dups (p.funs.map FunDef.name) = [] := by
      have h := hchk.1.2; unfold Wf.distinct at h; simpa using h
    exact dups_eq_nil_iff.mp hd
  have hiLt : i < p.funs.length := by
    cases hlt : decide (i < p.funs.length) with
    | true => exact of_decide_eq_true hlt
    | false =>
      have hge : p.funs.length ≤ i := Nat.not_lt.mp (of_decide_eq_false hlt)
      rw [List.getElem?_eq_none hge] at hget; cases hget
  have hmemZip : (fd, i) ∈ p.funs.zipIdx := by
    have heq : p.funs[i] = fd := by rw [List.getElem?_eq_getElem hiLt] at hget; exact Option.some.inj hget
    subst heq
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [hiLt], by simp⟩
  have hcf := hchk.2 (fd, i) hmemZip
  unfold Wf.checkFun at hcf; dsimp only at hcf
  simp only [List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at hcf
  have hprAll := hpr
  unfold PrintableOk at hprAll; simp only [Bool.and_eq_true, List.all_eq_true] at hprAll
  have hfdMem : fd ∈ p.funs := List.mem_of_getElem? hget
  have hfdPr := (hprAll.2 fd hfdMem).2
  unfold funPrintableOk at hfdPr; simp only [Bool.and_eq_true] at hfdPr
  let wBase : Wf.Ctx := { structs := p.structs, globals := p.globals, funs := p.funs.take i,
                          locals := fd.params, hosts := p.hosts, ro := p.ro }
  have hfunAgree : ∀ f fd', wBase.fun? f = some fd' →
      ctx.funs.find? (·.name == f) = some (Parse.FunDef.sig fd') ∧ ctx.hosts.find? (·.name == f) = none := by
    intro f fd' hwfF
    have hmemTake : fd' ∈ p.funs.take i := List.mem_of_find?_eq_some hwfF
    have hmemP : fd' ∈ p.funs := List.mem_of_mem_take hmemTake
    have hname : fd'.name = f := eq_of_beq (List.find?_some (p := fun x : FunDef => x.name == f) hwfF)
    have hfindP : p.funs.find? (·.name == f) = some fd' := by
      have huniq : ∀ (xs : List FunDef), (xs.map FunDef.name).Pairwise (· ≠ ·) →
          ∀ y ∈ xs, xs.find? (·.name == y.name) = some y := by
        intro xs; induction xs with
        | nil => intro _ _ h; cases h
        | cons x xs ih =>
          intro hpw y hy
          rw [List.map_cons, List.pairwise_cons] at hpw
          simp only [List.mem_cons] at hy
          rcases hy with rfl | hy
          · simp
          · have hne : x.name ≠ y.name := hpw.1 y.name (List.mem_map_of_mem hy)
            simp [beq_false_of_ne hne, ih hpw.2 y hy]
      simpa [hname] using huniq p.funs hpwFuns fd' hmemP
    have hfindSig : (p.funs.map Parse.FunDef.sig).find? (·.name == f) = some (Parse.FunDef.sig fd') := by
      have hmap : ∀ (xs : List FunDef), (xs.map Parse.FunDef.sig).find? (·.name == f) =
          (xs.find? (·.name == f)).map Parse.FunDef.sig := by
        intro xs; induction xs with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.map_cons, List.find?_cons, Parse.FunDef.sig]
          cases (x.name == f) <;> simp [ih, Parse.FunDef.sig]
      rw [hmap, hfindP]; rfl
    have hnoHost : p.hosts.find? (·.name == f) = none := by
      have hnh := (hprAll.2 fd' hmemP).1
      rw [Bool.not_eq_true'] at hnh
      cases hhf : p.hosts.find? (·.name == f) with
      | none => rfl
      | some hd =>
        have hany : p.hosts.any (·.name == fd'.name) = true :=
          List.any_eq_true.mpr ⟨hd, List.mem_of_find?_eq_some hhf,
            hname ▸ List.find?_some (p := fun x : HostDecl => x.name == f) hhf⟩
        rw [hany] at hnh; cases hnh
    exact ⟨hfindSig, hnoHost⟩
  have hinits : ∀ (j : Nat) (ld : LocalDef), fd.locals[j]? = some ld →
      Wf.inferExpr { wBase with locals := fd.params ++ (fd.locals.take j).map (fun l => (l.name, l.ty)) } ld.init = some ld.ty.toTy := by
    intro j ld hj
    have hjLt : j < fd.locals.length := by
      cases hlt : decide (j < fd.locals.length) with
      | true => exact of_decide_eq_true hlt
      | false => rw [List.getElem?_eq_none (Nat.not_lt.mp (of_decide_eq_false hlt))] at hj; cases hj
    have hldEq : fd.locals[j] = ld := by rw [List.getElem?_eq_getElem hjLt] at hj; exact Option.some.inj hj
    have hmemZ : (ld, j) ∈ fd.locals.zipIdx := by
      rw [List.mem_iff_getElem]; exact ⟨j, by simp [hjLt], by simp [hldEq]⟩
    have hchkL := hcf.1.1.2 (ld, j) hmemZ
    have h2 := hchkL.2
    cases hinf : Wf.inferExpr { wBase with locals := fd.params ++ (fd.locals.take j).map (fun l => (l.name, l.ty)) } ld.init with
    | none => rw [hinf] at h2; cases h2
    | some t =>
      rw [hinf] at h2; dsimp only at h2
      have heq : ld.ty.toTy = t := by
        split at h2
        · rename_i hc'; simp only [Bool.and_eq_true, beq_iff_eq] at hc'; exact hc'.1
        · cases h2
      rw [heq]
  have hlocPr : fd.locals.all (fun ld => exprPrintableOk (fd.params.map Prod.fst ++ fd.locals.map LocalDef.name) true ld.init) = true := by
    rw [List.all_eq_true]; intro ld hld
    have h := List.all_eq_true.mp hfdPr.1.2 ld hld
    simp only [Bool.and_eq_true] at h; exact h.2
  have hlocs := resolveLocals_parse (env := env') (c := { ctx with ret := fd.ret }) (wBase := wBase) (fd := fd)
    rfl rfl rfl rfl rfl rfl hfunAgree rfl hinits [] fd.locals rfl hlocPr
  simp only [List.map_nil, List.append_nil] at hlocs
  let fullSc := fd.params ++ fd.locals.map (fun l => (l.name, l.ty))
  let wFull : Wf.Ctx := { wBase with locals := fullSc }
  have hcompatFull : CtxCompat env' { ctx with scope := fullSc, ret := fd.ret } wFull :=
    { structs_env := rfl, structs_c := rfl, globals_env := rfl, globals_c := rfl,
      castU8_env := rfl, scope_eq := rfl, vars_prefix := ⟨[], by simp [env', Print.Env.forFun, wFull, fullSc]⟩,
      hosts_eq := rfl, fun_agree := hfunAgree }
  have hsubFull : ∀ x ∈ wFull.locals.map Prod.fst, x ∈ fd.params.map Prod.fst ++ fd.locals.map LocalDef.name := by
    intro x hx; simpa [wFull, fullSc, List.map_append, List.map_map, Function.comp_def] using hx
  have hbody := resolveS_toPStmt hcompatFull rfl hsubFull hcf.1.2 hfdPr.2
  unfold Parse.resolveFun
  simp only [Parse.FunDef.sig, bind, Option.bind, pure]
  rw [hlocs]; dsimp only
  have hmapSc : (fd.locals.map fun ld => (ld.name, ld.ty, toPExpr env' ld.init)).map (fun (x, vt, _) => (x, vt)) =
      fd.locals.map (fun l => (l.name, l.ty)) := by
    simp [List.map_map, Function.comp_def]
  rw [hmapSc]
  have hbody' : Parse.resolveS { ctx with scope := fd.params ++ fd.locals.map (fun l => (l.name, l.ty)), ret := fd.ret }
      (toPStmt env' fd.body) = some fd.body := hbody
  rw [hbody']

/-! ## 6. Master Round-Trip Theorem & `normU8Band` Normalization -/

theorem PrintableOk_header {p : Program} (hpr : PrintableOk p = true) :
    PrintableOk (Codegen.header p) = true := by
  unfold PrintableOk at hpr ⊢
  simp only [Codegen.header, Codegen.split, Bool.and_eq_true, List.all_eq_true] at hpr ⊢
  refine ⟨hpr.1, fun fd hfd => ⟨by simp, (hpr.2 fd hfd).2⟩⟩

theorem PrintableOk_impl {p : Program} (hpr : PrintableOk p = true) :
    PrintableOk (Codegen.impl p) = true := by
  unfold PrintableOk at hpr ⊢
  simp only [Codegen.impl, Codegen.split, Bool.and_eq_true, List.all_eq_true] at hpr ⊢
  refine ⟨⟨⟨⟨by simp, by simp⟩, hpr.1.1.2⟩, hpr.1.2⟩, fun fd hfd => ⟨by simp, (hpr.2 fd hfd).2⟩⟩

theorem list_mapM_of_getElem? {α β : Type} (xs : List α) (f : α → β) (g : β → Option α)
    (h : ∀ (i : Nat) (a : α), xs[i]? = some a → g (f a) = some a) :
    (xs.map f).mapM g = some xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    have h0 : g (f a) = some a := h 0 a rfl
    have hrest : (rest.map f).mapM g = some rest := ih (fun i b hb => h (i + 1) b hb)
    simp only [List.map_cons, List.mapM_cons, bind, Option.bind, pure, h0, hrest]

theorem headerBodyItems_head_ne (p : Program) :
    (headerBodyItems p).head? ≠ some .allocInc ∧ (headerBodyItems p).head? ≠ some .spanHdr := by
  have hmem : ∀ it ∈ headerBodyItems p, it ≠ .allocInc ∧ it ≠ .spanHdr := by
    intro it hit
    unfold headerBodyItems at hit
    simp only [List.mem_append, List.mem_map] at hit
    rcases hit with (((((h | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩)
    · split at h
      · simp only [List.mem_singleton] at h; subst h
        exact ⟨(fun hc => by cases hc), (fun hc => by cases hc)⟩
      · simp at h
    · exact ⟨(fun hc => by cases hc), (fun hc => by cases hc)⟩
    · exact ⟨(fun hc => by cases hc), (fun hc => by cases hc)⟩
    · exact ⟨(fun hc => by cases hc), (fun hc => by cases hc)⟩
    · exact ⟨(fun hc => by cases hc), (fun hc => by cases hc)⟩
    · exact ⟨(fun hc => by cases hc), (fun hc => by cases hc)⟩
  cases hh : headerBodyItems p with
  | nil => simp
  | cons it _ =>
    have := hmem it (by rw [hh]; simp)
    simp [this.1, this.2]

/-- **UNIVERSAL PRINT-PARSE ROUND-TRIP THEOREM**: for ANY well-formed `CSubset.Program p`
passing the fast pure-AST predicate `PrintableOk p = true`, printing its header and
implementation halves (`Codegen.header p`, `Codegen.impl p`) and reading them back via
`Parse.program2` recovers `some p` exactly. -/
theorem program2_print_roundtrip {p : Program}
    (hwf : p.wf = true) (hpr : PrintableOk p = true) :
    Parse.program2 p.hosts (Parse.headerBody (Codegen.header p))
      (Parse.implBody p.structs (Codegen.impl p)) = some p := by
  have hih := items_headerBody (Codegen.header p) (PrintableOk_header hpr)
  have hii := items_implBody p.structs (Codegen.impl p) (PrintableOk_impl hpr)
  have hne := headerBodyItems_head_ne (Codegen.header p)
  have hhp := headerParts_headerBodyItems (Codegen.header p)
  have hip := implParts_implItems p.structs (Codegen.impl p)
  dsimp only [Codegen.header, Codegen.impl, Codegen.split] at hhp hip
  let env : Print.Env := { structs := p.structs, globals := Wf.allGlobals p.globals p.ro }
  let ctx : Parse.Ctx := { structs := p.structs, globals := Wf.allGlobals p.globals p.ro,
                           funs := p.funs.map Parse.FunDef.sig, hosts := p.hosts, scope := [], ret := none }
  have hmapM : (p.funs.map fun fd =>
        let env' := env.forFun fd
        (Parse.FunDef.sig fd,
         fd.locals.map fun ld => (ld.name, ld.ty, toPExpr env' ld.init),
         toPStmt env' fd.body)).mapM (fun (sg, ls, b) => Parse.resolveFun ctx sg ls b) = some p.funs :=
    list_mapM_of_getElem? p.funs _ _ (fun i fd hget => resolveFun_parse hwf hpr hget)
  have hsigMap : (p.funs.map fun fd =>
        let env' := env.forFun fd
        (Parse.FunDef.sig fd,
         fd.locals.map fun ld => (ld.name, ld.ty, toPExpr env' ld.init),
         toPStmt env' fd.body)).map Prod.fst = p.funs.map Parse.FunDef.sig := by
    simp [List.map_map, Function.comp_def]
  have hhp' : Parse.headerParts (headerBodyItems (Codegen.header p)) =
      some (p.funs.any (fun fd => Print.Stmt.hasTrap fd.body),
            p.structs, p.consts, p.globals, p.ro, p.funs.map Parse.FunDef.sig) := hhp
  have hip' : Parse.implParts (implItems p.structs (Codegen.impl p)) =
      some (p.globals, p.ro, p.funs.map fun fd =>
        let env' := env.forFun fd
        (Parse.FunDef.sig fd,
         fd.locals.map fun ld => (ld.name, ld.ty, toPExpr env' ld.init),
         toPStmt env' fd.body)) := hip
  have hbodyOk : ∀ (ai sh : Bool),
      ai = p.funs.any (fun fd => Print.Stmt.hasAlloc fd.body) →
      sh = Print.usesSpan (Codegen.header p) →
      (do
        let (tp, ss, cs, gs, ros, ps) ← Parse.headerParts (headerBodyItems (Codegen.header p))
        let (gs', ros', fs) ← Parse.implParts (implItems p.structs (Codegen.impl p))
        if gs' ≠ gs || ros' ≠ ros then none
        else if ps ≠ fs.map (·.1) then none
        else
          let ctx' : Parse.Ctx := { structs := ss, globals := Wf.allGlobals gs ros, funs := ps, hosts := p.hosts, scope := [], ret := none }
          let funs ← fs.mapM fun (sg, ls, b) => Parse.resolveFun ctx' sg ls b
          if tp ≠ funs.any (fun fd => Print.Stmt.hasTrap fd.body) then none
          else if ai ≠ funs.any (fun fd => Print.Stmt.hasAlloc fd.body) then none
          else
            let p' : Program := { structs := ss, globals := gs, funs, hosts := p.hosts, ro := ros, consts := cs }
            if sh ≠ Print.usesSpan (Codegen.header p') then none
            else pure p') = some p := by
    intro ai sh hai hsh
    simp only [bind, Option.bind, pure, hhp', hip', hsigMap, ne_eq, not_true_eq_false,
               decide_false, Bool.or_self, Bool.false_eq_true, ite_false]
    have hmapM' : (List.map (fun fd =>
        (Parse.FunDef.sig fd,
         List.map (fun ld => (ld.name, ld.ty, toPExpr (env.forFun fd) ld.init)) fd.locals,
         toPStmt (env.forFun fd) fd.body)) p.funs).mapM
        (fun x => Parse.resolveFun ctx x.1 x.2.1 x.2.2) = some p.funs := hmapM
    change (Option.bind ((List.map (fun fd =>
        (Parse.FunDef.sig fd,
         List.map (fun ld => (ld.name, ld.ty, toPExpr (env.forFun fd) ld.init)) fd.locals,
         toPStmt (env.forFun fd) fd.body)) p.funs).mapM
        (fun x => Parse.resolveFun ctx x.1 x.2.1 x.2.2)) fun funs =>
      if p.funs.any (fun fd => Print.Stmt.hasTrap fd.body) ≠ funs.any (fun fd => Print.Stmt.hasTrap fd.body) then none
      else if ai ≠ funs.any (fun fd => Print.Stmt.hasAlloc fd.body) then none
      else
        let p' : Program := { structs := p.structs, globals := p.globals, funs, hosts := p.hosts, ro := p.ro, consts := p.consts }
        if sh ≠ Print.usesSpan (Codegen.header p') then none
        else some p') = some p
    rw [hmapM']; dsimp only
    have hpEq : ({ structs := p.structs, globals := p.globals, funs := p.funs, hosts := p.hosts,
                   ro := p.ro, consts := p.consts } : Program) = p := by cases p; rfl
    simp [hai, hsh, hpEq]
  unfold Parse.program2
  simp only [bind, Option.bind, hih, hii]
  cases hha : (Codegen.header p).funs.any (fun fd => Print.Stmt.hasAlloc fd.body) <;>
  cases hus : Print.usesSpan (Codegen.header p)
  · have hhi : headerItems (Codegen.header p) = headerBodyItems (Codegen.header p) := by
      unfold headerItems; simp [hha, hus]
    rw [hhi]
    cases hh : headerBodyItems (Codegen.header p) with
    | nil =>
      have hbody := hbodyOk false false hha.symm hus.symm
      rw [hh] at hbody; exact hbody
    | cons it rest =>
      rw [hh] at hne
      cases it with
      | allocInc => exact absurd rfl hne.1
      | spanHdr => exact absurd rfl hne.2
      | _ =>
        have hbody := hbodyOk false false hha.symm hus.symm
        rw [hh] at hbody; exact hbody
  · have hhi : headerItems (Codegen.header p) = .spanHdr :: headerBodyItems (Codegen.header p) := by
      unfold headerItems; simp [hha, hus]
    rw [hhi]
    exact hbodyOk false true hha.symm hus.symm
  · have hhi : headerItems (Codegen.header p) = .allocInc :: headerBodyItems (Codegen.header p) := by
      unfold headerItems; simp [hha, hus]
    rw [hhi]
    cases hh : headerBodyItems (Codegen.header p) with
    | nil =>
      have hbody := hbodyOk true false hha.symm hus.symm
      rw [hh] at hbody; exact hbody
    | cons it rest =>
      rw [hh] at hne
      cases it with
      | spanHdr => exact absurd rfl hne.2
      | _ =>
        have hbody := hbodyOk true false hha.symm hus.symm
        rw [hh] at hbody; exact hbody
  · have hhi : headerItems (Codegen.header p) = .allocInc :: .spanHdr :: headerBodyItems (Codegen.header p) := by
      unfold headerItems; simp [hha, hus]
    rw [hhi]
    exact hbodyOk true true hha.symm hus.symm

/-! ### 6B. Semantic-Preserving `normU8Band` Normalization

When a schema (e.g. `tier5_triage.ssim`, using `Pmask` on a `u8` mask) emits
`(uint8_t)(a & b)` with two `u32` literals `a, b < 256`, `Print.expr` prints
`((uint8_t)(au & bu))`, which is character-for-character identical to the printed
`u8` bitwise-and `(a : u8) & (b : u8)`. `normU8Band` rewrites such constant nodes
to their `u8` form; we prove it preserves:
1. Exact `CSubset` evaluation (`evalExpr`, `execStmt`, `callAt`, `callFun`).
2. Exact printed C strings (`Parse.headerBody`, `Parse.implBody`).
3. `Program.wf` and `CCompileProof.C17Ok`.
4. `Parse.program2` round-trip (`program2_print_normU8Band_roundtrip`). -/

def normU8BandCast : ScalarTy → Expr → Expr
  | .u8, .bin .band (.lit (.u32 a)) (.lit (.u32 b)) =>
    if a.toNat < 256 && b.toNat < 256 then
      .bin .band (.lit (.u8 (UInt8.ofNat a.toNat))) (.lit (.u8 (UInt8.ofNat b.toNat)))
    else .cast .u8 (.bin .band (.lit (.u32 a)) (.lit (.u32 b)))
  | t, e => .cast t e

theorem normU8BandCast_spec (t : ScalarTy) (e : Expr) :
    normU8BandCast t e = .cast t e ∨
    ∃ a b : UInt32, t = .u8 ∧ e = .bin .band (.lit (.u32 a)) (.lit (.u32 b)) ∧
      a.toNat < 256 ∧ b.toNat < 256 ∧
      normU8BandCast t e = .bin .band (.lit (.u8 (UInt8.ofNat a.toNat))) (.lit (.u8 (UInt8.ofNat b.toNat))) := by
  cases t with
  | u32 | u64 | bool => exact Or.inl rfl
  | u8 =>
    cases e with
    | bin o a b =>
      cases o with
      | band =>
        cases a with
        | lit la =>
          cases la with
          | u32 av =>
            cases b with
            | lit lb =>
              cases lb with
              | u32 bv =>
                unfold normU8BandCast
                by_cases h : (av.toNat < 256 && bv.toNat < 256) = true
                · right
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
                  exact ⟨av, bv, rfl, rfl, h.1, h.2, by simp [h.1, h.2]⟩
                · left
                  have hf : (decide (av.toNat < 256) && decide (bv.toNat < 256)) = false := Bool.eq_false_iff.mpr h
                  simp [hf]
              | u8 _ | u64 _ | bool _ => exact Or.inl rfl
            | _ => exact Or.inl rfl
          | u8 _ | u64 _ | bool _ => exact Or.inl rfl
        | _ => exact Or.inl rfl
      | _ => exact Or.inl rfl
    | _ => exact Or.inl rfl

def normU8BandExpr : Expr → Expr
  | .un o e => .un o (normU8BandExpr e)
  | .bin o a b => .bin o (normU8BandExpr a) (normU8BandExpr b)
  | .cast t e => normU8BandCast t (normU8BandExpr e)
  | .cond c a b => .cond (normU8BandExpr c) (normU8BandExpr a) (normU8BandExpr b)
  | .spanOf l o n => .spanOf l (normU8BandExpr o) (normU8BandExpr n)
  | .spanLen e => .spanLen (normU8BandExpr e)
  | .spanAt e i => .spanAt (normU8BandExpr e) (normU8BandExpr i)
  | .spanSub e o n => .spanSub (normU8BandExpr e) (normU8BandExpr o) (normU8BandExpr n)
  | e => e

def normU8BandStmt : Stmt → Stmt
  | .assign l e => .assign l (normU8BandExpr e)
  | .seq a b => .seq (normU8BandStmt a) (normU8BandStmt b)
  | .cond c a b => .cond (normU8BandExpr c) (normU8BandStmt a) (normU8BandStmt b)
  | .forN x b body => .forN x b (normU8BandStmt body)
  | .forW x b g body => .forW x b (normU8BandExpr g) (normU8BandStmt body)
  | .call d f args => .call d f (args.map normU8BandExpr)
  | .ret (some e) => .ret (some (normU8BandExpr e))
  | .host d f args => .host d f (args.map normU8BandExpr)
  | s => s

def normU8BandFun (fd : FunDef) : FunDef :=
  { fd with
    locals := fd.locals.map fun ld => { ld with init := normU8BandExpr ld.init }
    body := normU8BandStmt fd.body }

def normU8Band (p : Program) : Program :=
  { p with funs := p.funs.map normU8BandFun }

theorem u32_band_toUInt8 (a b : UInt32) :
    (a &&& b).toUInt8 = UInt8.ofNat a.toNat &&& UInt8.ofNat b.toNat := by
  have h1 : UInt8.ofNat a.toNat = a.toUInt8 := by apply UInt8.toNat_inj.mp; simp
  have h2 : UInt8.ofNat b.toNat = b.toUInt8 := by apply UInt8.toNat_inj.mp; simp
  rw [h1, h2]
  exact UInt32.toUInt8_and a b

theorem normU8Band_evalExpr (σ : Store) (e : Expr) : evalExpr σ (normU8BandExpr e) = evalExpr σ e := by
  induction e with
  | lit _ | null _ | rd _ | addr _ => rfl
  | un o e ih => simp [normU8BandExpr, evalExpr, ih]
  | bin o a b iha ihb => cases o <;> simp [normU8BandExpr, evalExpr, iha, ihb]
  | cast t e ih =>
    unfold normU8BandExpr
    rcases normU8BandCast_spec t (normU8BandExpr e) with h | ⟨a, b, rfl, heq, _, _, h⟩
    · rw [h]; simp [evalExpr, ih]
    · rw [h]
      have hsrc : evalExpr σ e = .ok (.u32 (a &&& b)) := by
        rw [← ih, heq]; rfl
      simp only [evalExpr, evalBin, evalCast, bind, Except.bind, hsrc, u32_band_toUInt8]
  | cond c a b ihc iha ihb => simp [normU8BandExpr, evalExpr, ihc, iha, ihb]
  | spanOf l o n iho ihn => simp [normU8BandExpr, evalExpr, iho, ihn]
  | spanLen e ih => simp [normU8BandExpr, evalExpr, ih]
  | spanAt e i ihe ihi => simp [normU8BandExpr, evalExpr, ihe, ihi]
  | spanSub e o n ihe iho ihn => simp [normU8BandExpr, evalExpr, ihe, iho, ihn]

theorem normU8Band_mapM_evalExpr (σ : Store) (args : List Expr) :
    (args.map normU8BandExpr).mapM (evalExpr σ) = args.mapM (evalExpr σ) := by
  induction args with
  | nil => rfl
  | cons a as ih => simp [List.mapM_cons, normU8Band_evalExpr, ih]

theorem normU8Band_buildFrame (m : Mem) (fd : FunDef) (vs : List Value) :
    buildFrame m (normU8BandFun fd) vs = buildFrame m fd vs := by
  unfold buildFrame normU8BandFun; dsimp only
  have hfold : ∀ (ls : List LocalDef) (acc : Env),
      (ls.map fun ld => { ld with init := normU8BandExpr ld.init }).foldlM
        (fun acc ld => do let v ← evalExpr (m.toStore acc) ld.init; .ok (acc ++ [(ld.name, v)])) acc =
      ls.foldlM
        (fun acc ld => do let v ← evalExpr (m.toStore acc) ld.init; .ok (acc ++ [(ld.name, v)])) acc := by
    intro ls; induction ls with
    | nil => intro _; rfl
    | cons ld rest ih =>
      intro acc
      simp only [List.map_cons, List.foldlM_cons, bind, Except.bind, normU8Band_evalExpr]
      cases evalExpr (m.toStore acc) ld.init with
      | error e => rfl
      | ok v => exact ih _
  simp only [bind, Except.bind]
  cases bindParams fd.params vs with
  | error _ => rfl
  | ok ps => exact hfold fd.locals ps

theorem normU8Band_lookupFun (p : Program) (f : Ident) :
    lookupFun (normU8Band p) f =
      match lookupFun p f with | .ok fd => .ok (normU8BandFun fd) | .error e => .error e := by
  unfold lookupFun normU8Band; dsimp only
  have hfind : ∀ (fs : List FunDef),
      (fs.map normU8BandFun).find? (fun fd => fd.name == f) =
      (fs.find? (fun fd => fd.name == f)).map normU8BandFun := by
    intro fs; induction fs with
    | nil => rfl
    | cons fd rest ih =>
      simp only [List.map_cons, List.find?_cons, normU8BandFun]
      cases (fd.name == f) <;> simp [ih, normU8BandFun]
  rw [hfind]
  cases p.funs.find? (fun fd => fd.name == f) <;> rfl

theorem normU8Band_forLoopW {f1 f2 : Store → Except Err (Store × Outcome)}
    (hf : ∀ σ, f1 σ = f2 σ) (g : Expr) (x : Ident) :
    ∀ i rem σ, forLoopW f1 (normU8BandExpr g) x i rem σ = forLoopW f2 g x i rem σ
  | i, 0, σ => rfl
  | i, rem + 1, σ => by
    simp only [forLoopW, bind, Except.bind, normU8Band_evalExpr]
    cases evalExpr (σ.setLocal x (.u32 (UInt32.ofNat i))) g with
    | error _ => rfl
    | ok v =>
      cases v with
      | bool b =>
        cases b with
        | false => rfl
        | true =>
          rw [hf]
          cases f2 (σ.setLocal x (.u32 (UInt32.ofNat i))) with
          | error _ => rfl
          | ok r =>
            cases r with
            | mk σ₁ out =>
              cases out with
              | normal => exact normU8Band_forLoopW hf g x (i + 1) rem σ₁
              | ret _ => rfl
      | _ => rfl

theorem normU8Band_forLoop {f1 f2 : Store → Except Err (Store × Outcome)}
    (hf : ∀ σ, f1 σ = f2 σ) (x : Ident) :
    ∀ i rem σ, forLoop f1 x i rem σ = forLoop f2 x i rem σ
  | i, 0, σ => rfl
  | i, rem + 1, σ => by
    simp only [forLoop, bind, Except.bind, hf]
    cases f2 (σ.setLocal x (.u32 (UInt32.ofNat i))) with
    | error _ => rfl
    | ok r =>
      cases r with
      | mk σ₁ out =>
        cases out with
        | normal => exact normU8Band_forLoop hf x (i + 1) rem σ₁
        | ret _ => rfl

theorem normU8Band_execAt (p : Program) {c1 c2 : Stmt → Store → Except Err (Store × Outcome)}
    (hc : ∀ s σ, c1 (normU8BandStmt s) σ = c2 s σ) :
    ∀ s σ, execAt (normU8Band p) c1 (normU8BandStmt s) σ = execAt p c2 s σ
  | .skip, _ | .ret none, _ | .trap _, _ | .free _ _, _ => rfl
  | .alloc x t o, σ => by simp [normU8BandStmt, execAt, allocReq, normU8Band]
  | .assign l e, σ => by simp [normU8BandStmt, execAt, normU8Band_evalExpr]
  | .ret (some e), σ => by simp [normU8BandStmt, execAt, normU8Band_evalExpr]
  | .seq a b, σ => by
    simp only [normU8BandStmt, execAt, bind, Except.bind, normU8Band_execAt p hc a σ]
    cases execAt p c2 a σ with
    | error _ => rfl
    | ok r =>
      cases r with
      | mk σ₁ out =>
        cases out with
        | normal => exact normU8Band_execAt p hc b σ₁
        | ret _ => rfl
  | .cond e a b, σ => by
    simp only [normU8BandStmt, execAt, bind, Except.bind, normU8Band_evalExpr]
    cases evalExpr σ e with
    | error _ => rfl
    | ok v =>
      cases v with
      | bool bv =>
        cases bv
        · exact normU8Band_execAt p hc b σ
        · exact normU8Band_execAt p hc a σ
      | _ => rfl
  | .forN x b body, σ => by
    simp only [normU8BandStmt, execAt, bind, Except.bind]
    cases evalIndex σ b with
    | error _ => rfl
    | ok n => exact normU8Band_forLoop (normU8Band_execAt p hc body) x 0 n σ
  | .forW x b g body, σ => by
    simp only [normU8BandStmt, execAt, bind, Except.bind]
    cases evalIndex σ b with
    | error _ => rfl
    | ok n => exact normU8Band_forLoopW (normU8Band_execAt p hc body) g x 0 n σ
  | .host d f args, σ => by
    simp only [normU8BandStmt, execAt, normU8Band_mapM_evalExpr]
  | .call d f args, σ => by
    simp only [normU8BandStmt, execAt, bind, Except.bind, normU8Band_lookupFun, normU8Band_mapM_evalExpr]
    cases lookupFun p f with
    | error _ => rfl
    | ok fd =>
      dsimp only
      cases args.mapM (evalExpr σ) with
      | error _ => rfl
      | ok vs =>
        dsimp only
        rw [normU8Band_buildFrame]
        cases buildFrame σ.toMem fd vs with
        | error _ => rfl
        | ok frame =>
          dsimp only [normU8BandFun]
          rw [hc fd.body (σ.toMem.toStore frame)]

theorem normU8Band_execStmt (p : Program) :
    ∀ d s σ, execStmt (normU8Band p) d (normU8BandStmt s) σ = execStmt p d s σ
  | 0, s, σ => normU8Band_execAt p (fun _ _ => rfl) s σ
  | d + 1, s, σ => normU8Band_execAt p (normU8Band_execStmt p d) s σ

theorem normU8Band_callAt (p : Program) (d : Nat) (m : Mem) (f : Ident) (args : List Value) :
    Amcc.Logic.callAt (normU8Band p) d m f args = Amcc.Logic.callAt p d m f args := by
  unfold Amcc.Logic.callAt
  simp only [bind, Except.bind, normU8Band_lookupFun]
  cases lookupFun p f with
  | error _ => rfl
  | ok fd =>
    simp only [normU8Band_buildFrame]
    cases buildFrame m fd args with
    | error _ => rfl
    | ok frame =>
      dsimp only [normU8BandFun]
      rw [normU8Band_execStmt]

theorem normU8Band_callFun (p : Program) (m : Mem) (f : Ident) (args : List Value) :
    callFun (normU8Band p) m f args = callFun p m f args := by
  have hlen : (normU8Band p).funs.length = p.funs.length := by simp [normU8Band]
  simpa [Amcc.Logic.callFun_eq_callAt, hlen] using normU8Band_callAt p p.funs.length m f args

-- Exact printed-C equality under `normU8Band`

theorem normU8Band_printExTy (env : Print.Env) (e : Expr) :
    Print.exTy env (normU8BandExpr e) = Print.exTy env e := by
  induction e with
  | lit _ | null _ | rd _ | addr _ | spanOf _ _ _ | spanLen _ | spanAt _ _ | spanSub _ _ _ => rfl
  | un o e ih => cases o <;> simp [normU8BandExpr, Print.exTy, ih]
  | bin o a b iha ihb => simp [normU8BandExpr, Print.exTy, iha, ihb]
  | cast t e _ =>
    unfold normU8BandExpr
    rcases normU8BandCast_spec t (normU8BandExpr e) with h | ⟨a, b, rfl, _, _, _, h⟩
    · rw [h]; rfl
    · rw [h]; rfl
  | cond c a b _ iha ihb => simp [normU8BandExpr, Print.exTy, iha, ihb]

theorem normU8Band_printExpr {env : Print.Env} (h8 : env.castU8 = true) (e : Expr) :
    Print.expr env (normU8BandExpr e) = Print.expr env e := by
  induction e with
  | lit _ | null _ | rd _ | addr _ => rfl
  | un o e ih =>
    cases o <;> simp [normU8BandExpr, Print.expr, Print.wrapU8, normU8Band_printExTy, ih]
  | bin o a b iha ihb =>
    cases o <;>
      simp [normU8BandExpr, Print.expr, Print.wrapU8, Print.exTy, normU8Band_printExTy, iha, ihb]
  | cast t e ih =>
    unfold normU8BandExpr
    rcases normU8BandCast_spec t (normU8BandExpr e) with h | ⟨a, b, rfl, heq, ha, hb, h⟩
    · rw [h]; simp [Print.expr, ih]
    · rw [h]
      have ha' : toString a.toUInt8 = toString a := by
        change toString a.toUInt8.toNat = toString a.toNat; simp [Nat.mod_eq_of_lt ha]
      have hb' : toString b.toUInt8 = toString b := by
        change toString b.toUInt8.toNat = toString b.toNat; simp [Nat.mod_eq_of_lt hb]
      have hePrint : Print.expr env e = Print.expr env (.bin .band (.lit (.u32 a)) (.lit (.u32 b))) := by
        rw [← ih, heq]
      rw [show Print.expr env (.cast .u8 e) = s!"(({Print.scalarTy .u8}){Print.expr env e})" from rfl, hePrint]
      simp [Print.expr, Print.wrapU8, Print.arithOp, Print.exTy, h8, Print.u8Cast,
            Print.lit, Print.scalarTy, Print.binOp, ha', hb']
      rfl
  | cond c a b ihc iha ihb => simp [normU8BandExpr, Print.expr, ihc, iha, ihb]
  | spanOf l o n iho ihn => simp [normU8BandExpr, Print.expr, iho, ihn]
  | spanLen e ih => simp [normU8BandExpr, Print.expr, ih]
  | spanAt e i ihe ihi => simp [normU8BandExpr, Print.expr, ihe, ihi]
  | spanSub e o n ihe iho ihn => simp [normU8BandExpr, Print.expr, ihe, iho, ihn]

theorem normU8Band_printCondExpr {env : Print.Env} (h8 : env.castU8 = true) (e : Expr) :
    Print.condExpr env (normU8BandExpr e) = Print.condExpr env e := by
  cases e with
  | lit l => exact normU8Band_printExpr h8 (.lit l)
  | null t => exact normU8Band_printExpr h8 (.null t)
  | rd l => exact normU8Band_printExpr h8 (.rd l)
  | addr l => exact normU8Band_printExpr h8 (.addr l)
  | cond c a b => exact normU8Band_printExpr h8 (.cond c a b)
  | spanOf l o n => exact normU8Band_printExpr h8 (.spanOf l o n)
  | spanLen x => exact normU8Band_printExpr h8 (.spanLen x)
  | spanAt x i => exact normU8Band_printExpr h8 (.spanAt x i)
  | spanSub x o n => exact normU8Band_printExpr h8 (.spanSub x o n)
  | un o e =>
    have hx := normU8Band_printExpr h8 (.un o e)
    unfold normU8BandExpr at hx ⊢
    cases o <;>
      simp [Print.condExpr, Print.wrapU8, normU8Band_printExTy, hx, normU8Band_printExpr h8]
  | bin o a b =>
    have hx := normU8Band_printExpr h8 (.bin o a b)
    unfold normU8BandExpr at hx ⊢
    cases o <;>
      simp [Print.condExpr, Print.wrapU8, Print.exTy, normU8Band_printExTy, hx, normU8Band_printExpr h8]
  | cast t e =>
    have he := normU8Band_printExpr h8 (.cast t e)
    unfold normU8BandExpr at he ⊢
    rcases normU8BandCast_spec t (normU8BandExpr e) with h | ⟨a, b, rfl, _, _, _, h⟩
    · rw [h] at he ⊢; exact he
    · rw [h] at he ⊢
      simp only [Print.condExpr, Print.wrapU8, Print.arithOp, Print.exTy, h8, Bool.and_self,
                 Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
      exact he

theorem normU8Band_printStmt {env : Print.Env} (h8 : env.castU8 = true) :
    ∀ (ind : Nat) (s : Stmt), Print.stmt env ind (normU8BandStmt s) = Print.stmt env ind s
  | _, .skip | _, .ret none | _, .trap _ | _, .alloc _ _ _ | _, .free _ _ => rfl
  | ind, .assign l e => by simp [normU8BandStmt, Print.stmt, normU8Band_printExpr h8]
  | ind, .seq a b => by simp [normU8BandStmt, Print.stmt, normU8Band_printStmt h8 ind a, normU8Band_printStmt h8 ind b]
  | ind, .cond c a b => by
    by_cases hbs : b = .skip
    · subst hbs
      simp only [normU8BandStmt, Print.stmt, normU8Band_printCondExpr h8, normU8Band_printStmt h8]
    · have hne : normU8BandStmt b ≠ .skip := by
        cases b with
        | skip => exact absurd rfl hbs
        | ret o => cases o <;> (intro h; cases h)
        | _ => intro h; cases h
      have hps : ∀ c' a' b', b' ≠ .skip →
          Print.stmt env ind (.cond c' a' b') =
            s!"{Print.indent ind}if ({Print.condExpr env c'}) \{\n" ++ Print.stmt env (ind + 1) a'
              ++ s!"{Print.indent ind}} else \{\n" ++ Print.stmt env (ind + 1) b'
              ++ s!"{Print.indent ind}}\n" := by
        intro c' a' b' hb'; cases b' with | skip => exact absurd rfl hb' | _ => rfl
      change Print.stmt env ind (.cond (normU8BandExpr c) (normU8BandStmt a) (normU8BandStmt b)) = _
      rw [hps _ _ _ hne, hps _ _ _ hbs, normU8Band_printCondExpr h8, normU8Band_printStmt h8, normU8Band_printStmt h8]
  | ind, .forN x b body => by simp [normU8BandStmt, Print.stmt, normU8Band_printStmt h8]
  | ind, .forW x b g body => by
    simp [normU8BandStmt, Print.stmt, normU8Band_printExpr h8, normU8Band_printStmt h8]
  | ind, .call d f args => by
    cases d <;> simp [normU8BandStmt, Print.stmt, List.map_map, Function.comp_def, normU8Band_printExpr h8]
  | ind, .ret (some e) => by simp [normU8BandStmt, Print.stmt, normU8Band_printExpr h8]
  | ind, .host d f args => by
    cases d <;> simp [normU8BandStmt, Print.stmt, List.map_map, Function.comp_def, normU8Band_printExpr h8]

theorem normU8Band_hasTrap (s : Stmt) : Print.Stmt.hasTrap (normU8BandStmt s) = Print.Stmt.hasTrap s := by
  induction s with
  | seq _ _ iha ihb | cond _ _ _ iha ihb => simp [normU8BandStmt, Print.Stmt.hasTrap, iha, ihb]
  | forN _ _ _ ih | forW _ _ _ _ ih => simp [normU8BandStmt, Print.Stmt.hasTrap, ih]
  | ret o => cases o <;> rfl
  | _ => rfl

theorem normU8Band_hasAlloc (s : Stmt) : Print.Stmt.hasAlloc (normU8BandStmt s) = Print.Stmt.hasAlloc s := by
  induction s with
  | seq _ _ iha ihb | cond _ _ _ iha ihb => simp [normU8BandStmt, Print.Stmt.hasAlloc, iha, ihb]
  | forN _ _ _ ih | forW _ _ _ _ ih => simp [normU8BandStmt, Print.Stmt.hasAlloc, ih]
  | ret o => cases o <;> rfl
  | _ => rfl

theorem normU8Band_exprUsesSpan (e : Expr) : Print.exprUsesSpan (normU8BandExpr e) = Print.exprUsesSpan e := by
  induction e with
  | lit _ | null _ | rd _ | addr _ | spanOf _ _ _ | spanLen _ | spanAt _ _ | spanSub _ _ _ => rfl
  | un _ _ ih => simp [normU8BandExpr, Print.exprUsesSpan, ih]
  | bin _ _ _ iha ihb => simp [normU8BandExpr, Print.exprUsesSpan, iha, ihb]
  | cast t e ih =>
    unfold normU8BandExpr
    rcases normU8BandCast_spec t (normU8BandExpr e) with h | ⟨a, b, rfl, heq, _, _, h⟩
    · rw [h]; simp [Print.exprUsesSpan, ih]
    · rw [h]; simp [Print.exprUsesSpan, ← ih, heq]
  | cond _ _ _ ihc iha ihb => simp [normU8BandExpr, Print.exprUsesSpan, ihc, iha, ihb]

theorem normU8Band_spanTy (s : Stmt) : Print.Stmt.spanTy (normU8BandStmt s) = Print.Stmt.spanTy s := by
  induction s with
  | seq _ _ iha ihb | cond _ _ _ iha ihb => simp [normU8BandStmt, Print.Stmt.spanTy, iha, ihb]
  | forN _ _ _ ih | forW _ _ _ _ ih => simp [normU8BandStmt, Print.Stmt.spanTy, ih]
  | ret o => cases o <;> rfl
  | _ => rfl

theorem normU8Band_anyExprS_span (s : Stmt) :
    Print.anyExprS Print.exprUsesSpan (normU8BandStmt s) = Print.anyExprS Print.exprUsesSpan s := by
  induction s with
  | skip | trap _ | alloc _ _ _ | free _ _ => rfl
  | assign _ _ => exact normU8Band_exprUsesSpan _
  | ret o => cases o <;> simp [normU8BandStmt, Print.anyExprS, normU8Band_exprUsesSpan]
  | seq _ _ iha ihb => simp [normU8BandStmt, Print.anyExprS, iha, ihb]
  | cond _ _ _ iha ihb => simp [normU8BandStmt, Print.anyExprS, normU8Band_exprUsesSpan, iha, ihb]
  | forN _ _ _ ih => exact ih
  | forW _ _ _ _ ih => simp [normU8BandStmt, Print.anyExprS, normU8Band_exprUsesSpan, ih]
  | call _ _ _ | host _ _ _ => simp [normU8BandStmt, Print.anyExprS, List.any_map, Function.comp_def, normU8Band_exprUsesSpan]

theorem normU8Band_spanHeader (p : Program) :
    Print.spanHeader (Codegen.header (normU8Band p)) = Print.spanHeader (Codegen.header p) := by
  unfold Print.spanHeader
  have hus : Print.usesSpan (Codegen.header (normU8Band p)) = Print.usesSpan (Codegen.header p) := by
    simp only [Print.usesSpan, Codegen.header, Codegen.split, normU8Band]
    have hfa : (p.funs.map normU8BandFun).any Print.funUsesSpan = p.funs.any Print.funUsesSpan := by
      simp only [List.any_map, Function.comp_def]
      congr 1; funext fd
      simp [Print.funUsesSpan, Print.anyExprF, normU8BandFun, List.any_map, Function.comp_def,
            normU8Band_exprUsesSpan, normU8Band_anyExprS_span, normU8Band_spanTy]
    rw [hfa]
  rw [hus]

theorem normU8Band_headerBody (p : Program) :
    Parse.headerBody (Codegen.header (normU8Band p)) = Parse.headerBody (Codegen.header p) := by
  have hha : Print.allocInclude (Codegen.header (normU8Band p)) = Print.allocInclude (Codegen.header p) := by
    unfold Print.allocInclude
    simp [Codegen.header, Codegen.split, normU8Band, List.any_map, Function.comp_def, normU8BandFun, normU8Band_hasAlloc]
  have hht : Print.trapProto (Codegen.header (normU8Band p)) = Print.trapProto (Codegen.header p) := by
    unfold Print.trapProto
    simp [Codegen.header, Codegen.split, normU8Band, List.any_map, Function.comp_def, normU8BandFun, normU8Band_hasTrap]
  have hfp : (p.funs.map normU8BandFun).map Print.funProto = p.funs.map Print.funProto := by
    simp [List.map_map, Function.comp_def, Print.funProto, Print.funSig, normU8BandFun]
  unfold Parse.headerBody
  rw [hha, normU8Band_spanHeader p, hht]
  simp only [Codegen.header, Codegen.split, normU8Band, hfp]

theorem normU8Band_funDef (env : Print.Env) (h8 : env.castU8 = true) (fd : FunDef) :
    Print.funDef env (normU8BandFun fd) = Print.funDef env fd := by
  have hforFun : env.forFun (normU8BandFun fd) = env.forFun fd := by
    simp [Print.Env.forFun, normU8BandFun, List.map_map, Function.comp_def]
  have h8' : (env.forFun fd).castU8 = true := h8
  unfold Print.funDef
  rw [hforFun]
  dsimp only [normU8BandFun]
  rw [normU8Band_printStmt h8']
  simp [Print.funSig, List.map_map, Function.comp_def, normU8Band_printExpr h8']

theorem normU8Band_implBody (ss : List StructDef) (p : Program) :
    Parse.implBody ss (Codegen.impl (normU8Band p)) = Parse.implBody ss (Codegen.impl p) := by
  unfold Parse.implBody
  simp only [Codegen.impl, Codegen.split, normU8Band, List.map_map, Function.comp_def]
  congr 2
  apply List.map_congr_left
  intro fd _
  have hnm : (normU8BandFun fd).name = fd.name := rfl
  rw [hnm, normU8Band_funDef _ rfl fd]

-- `Wf` and `C17Ok` preservation under `normU8Band`

theorem normU8Band_inferExpr (w : Wf.Ctx) (e : Expr) :
    Wf.inferExpr w (normU8BandExpr e) = Wf.inferExpr w e := by
  induction e with
  | lit _ | null _ | rd _ | addr _ => rfl
  | un o e ih => simp [normU8BandExpr, Wf.inferExpr, ih]
  | bin o a b iha ihb => simp [normU8BandExpr, Wf.inferExpr, iha, ihb]
  | cast t e ih =>
    unfold normU8BandExpr
    rcases normU8BandCast_spec t (normU8BandExpr e) with h | ⟨a, b, rfl, heq, _, _, h⟩
    · rw [h]; simp [Wf.inferExpr, ih]
    · rw [h]
      have hsrc : Wf.inferExpr w e = some (.scalar .u32) := by rw [← ih, heq]; rfl
      simp [Wf.inferExpr, Wf.litTy, Wf.binTy, Wf.isWord, hsrc]
  | cond c a b ihc iha ihb => simp [normU8BandExpr, Wf.inferExpr, ihc, iha, ihb]
  | spanOf l o n iho ihn => simp [normU8BandExpr, Wf.inferExpr, iho, ihn]
  | spanLen e ih => simp [normU8BandExpr, Wf.inferExpr, ih]
  | spanAt e i ihe ihi => simp [normU8BandExpr, Wf.inferExpr, ihe, ihi]
  | spanSub e o n ihe iho ihn => simp [normU8BandExpr, Wf.inferExpr, ihe, iho, ihn]

theorem normU8Band_addrChecks (e : Expr) : Wf.addrChecks (normU8BandExpr e) = Wf.addrChecks e := by
  induction e with
  | lit _ | null _ | rd _ | addr _ => rfl
  | un _ _ ih => exact ih
  | bin _ _ _ iha ihb => simp [normU8BandExpr, Wf.addrChecks, iha, ihb]
  | cast t e ih =>
    unfold normU8BandExpr
    rcases normU8BandCast_spec t (normU8BandExpr e) with h | ⟨a, b, rfl, heq, _, _, h⟩
    · rw [h]; exact ih
    · rw [h]; simp [Wf.addrChecks, ← ih, heq]
  | cond _ _ _ ihc iha ihb => simp [normU8BandExpr, Wf.addrChecks, ihc, iha, ihb]
  | spanOf _ _ _ iho ihn => simp [normU8BandExpr, Wf.addrChecks, iho, ihn]
  | spanLen _ ih => exact ih
  | spanAt _ _ ihe ihi => simp [normU8BandExpr, Wf.addrChecks, ihe, ihi]
  | spanSub _ _ _ ihe iho ihn => simp [normU8BandExpr, Wf.addrChecks, ihe, iho, ihn]

theorem normU8Band_exprIsRoPtr (w : Wf.Ctx) (e : Expr) :
    Wf.exprIsRoPtr w (normU8BandExpr e) = Wf.exprIsRoPtr w e := by
  induction e with
  | cond _ _ _ _ iha ihb => simp [normU8BandExpr, Wf.exprIsRoPtr, iha, ihb]
  | cast t e _ =>
    unfold normU8BandExpr
    rcases normU8BandCast_spec t (normU8BandExpr e) with h | ⟨a, b, rfl, _, _, _, h⟩
    · rw [h]; rfl
    · rw [h]; rfl
  | _ => rfl

theorem normU8Band_assigns (s : Stmt) : Wf.Stmt.assigns (normU8BandStmt s) = Wf.Stmt.assigns s := by
  induction s with
  | assign l _ => cases l <;> rfl
  | seq _ _ iha ihb | cond _ _ _ iha ihb => simp [normU8BandStmt, Wf.Stmt.assigns, iha, ihb]
  | forN _ _ _ ih | forW _ _ _ _ ih => simp [normU8BandStmt, Wf.Stmt.assigns, ih]
  | call d _ _ | host d _ _ => cases d <;> rfl
  | ret o => cases o <;> rfl
  | _ => rfl

theorem normU8Band_alwaysReturns (s : Stmt) :
    Wf.Stmt.alwaysReturns (normU8BandStmt s) = Wf.Stmt.alwaysReturns s := by
  induction s with
  | seq _ _ iha ihb | cond _ _ _ iha ihb => simp [normU8BandStmt, Wf.Stmt.alwaysReturns, iha, ihb]
  | ret o => cases o <;> rfl
  | _ => rfl

theorem inferExpr_funs_irrel {w1 w2 : Wf.Ctx}
    (hs : w1.structs = w2.structs) (hg : w1.globals = w2.globals)
    (hl : w1.locals = w2.locals) (hr : w1.ro = w2.ro) :
    (∀ l, Wf.inferLVal w1 l = Wf.inferLVal w2 l) ∧
    (∀ e, Wf.inferExpr w1 e = Wf.inferExpr w2 e) ∧
    (∀ e, Wf.exprIsRoPtr w1 e = Wf.exprIsRoPtr w2 e) := by
  have hlv : ∀ l, Wf.inferLVal w1 l = Wf.inferLVal w2 l := by
    intro l; induction l with
    | var _ => simp [Wf.inferLVal, Wf.Ctx.local?, hl]
    | glob _ => simp [Wf.inferLVal, Wf.Ctx.global?, hg, hr]
    | deref _ => simp [Wf.inferLVal, Wf.Ctx.local?, hl]
    | fld l _ ih => simp [Wf.inferLVal, ih, Wf.Ctx.field?, Wf.Ctx.struct?, hs]
    | idx l i ih =>
      have hi : Wf.indexOk w1 i = Wf.indexOk w2 i := by cases i <;> simp [Wf.indexOk, Wf.Ctx.local?, hl]
      simp [Wf.inferLVal, hi, ih]
  have hex : ∀ e, Wf.inferExpr w1 e = Wf.inferExpr w2 e := by
    intro e; induction e with
    | lit _ | null _ => rfl
    | rd l | addr l => simp [Wf.inferExpr, hlv]
    | un _ _ ih => simp [Wf.inferExpr, ih]
    | bin _ _ _ ih1 ih2 => simp [Wf.inferExpr, ih1, ih2]
    | cast _ _ ih => simp [Wf.inferExpr, ih]
    | cond _ _ _ ih1 ih2 ih3 => simp [Wf.inferExpr, ih1, ih2, ih3]
    | spanOf _ _ _ ih1 ih2 => simp [Wf.inferExpr, hlv, ih1, ih2]
    | spanLen _ ih => simp [Wf.inferExpr, ih]
    | spanAt _ _ ih1 ih2 => simp [Wf.inferExpr, ih1, ih2]
    | spanSub _ _ _ ih1 ih2 ih3 => simp [Wf.inferExpr, ih1, ih2, ih3]
  have hro : ∀ e, Wf.exprIsRoPtr w1 e = Wf.exprIsRoPtr w2 e := by
    have hlvR : ∀ l, Wf.rootIsRo w1 l = Wf.rootIsRo w2 l := by
      intro l; induction l with
      | var _ => rfl
      | glob _ => simp [Wf.rootIsRo, hg, hr]
      | deref _ => simp [Wf.rootIsRo, hl]
      | fld _ _ ih | idx _ _ ih => exact ih
    intro e; induction e with
    | rd l => cases l <;> simp [Wf.exprIsRoPtr, hl]
    | addr l => exact hlvR l
    | cond _ _ _ _ ih1 ih2 => simp [Wf.exprIsRoPtr, ih1, ih2]
    | _ => rfl
  exact ⟨hlv, hex, hro⟩

theorem normU8Band_checkStmt {w1 w2 : Wf.Ctx}
    (hs : w1.structs = w2.structs) (hg : w1.globals = w2.globals) (hl : w1.locals = w2.locals)
    (hh : w1.hosts = w2.hosts) (hr : w1.ro = w2.ro)
    (hf : w1.funs = w2.funs.map normU8BandFun) (ret : Option ValTy) (s : Stmt) :
    Wf.checkStmt w1 ret (normU8BandStmt s) = Wf.checkStmt w2 ret s := by
  have ⟨hlvEq, hctx, hro⟩ := inferExpr_funs_irrel hs hg hl hr
  have hrootRo : ∀ l, Wf.rootIsRo w1 l = Wf.rootIsRo w2 l := by
    intro l; induction l with
    | var _ => rfl
    | glob _ => simp [Wf.rootIsRo, hg, hr]
    | deref _ => simp [Wf.rootIsRo, hl]
    | fld _ _ ih | idx _ _ ih => exact ih
  have hlCptr : ∀ l, Wf.lvalIsCptr w1 l = Wf.lvalIsCptr w2 l := by
    intro l; cases l <;> simp [Wf.lvalIsCptr, hl]
  have hlocEq : ∀ x, w1.local? x = w2.local? x := fun x => by simp [Wf.Ctx.local?, hl]
  have hidxEq : ∀ i, Wf.indexOk w1 i = Wf.indexOk w2 i := fun i => by cases i <;> simp [Wf.indexOk, hl, Wf.Ctx.local?]
  have hhostEq : ∀ f, w1.host? f = w2.host? f := fun f => by simp [Wf.Ctx.host?, hh]
  have hfunEq : ∀ f, w1.fun? f = (w2.fun? f).map normU8BandFun := by
    intro f; simp only [Wf.Ctx.fun?, hf]
    have hmap : ∀ (fs : List FunDef),
        (fs.map normU8BandFun).find? (fun fd => fd.name == f) =
        (fs.find? (fun fd => fd.name == f)).map normU8BandFun := by
      intro fs; induction fs with
      | nil => rfl
      | cons fd rest ih => simp only [List.map_cons, List.find?_cons, normU8BandFun]; cases (fd.name == f) <;> simp [ih, normU8BandFun]
    exact hmap w2.funs
  induction s with
  | skip | trap _ => rfl
  | assign l e =>
    simp only [normU8BandStmt, Wf.checkStmt, normU8Band_addrChecks, hlvEq, normU8Band_inferExpr, hctx,
               hrootRo, normU8Band_exprIsRoPtr, hro, hlCptr]
  | seq a b iha ihb => simp [normU8BandStmt, Wf.checkStmt, iha, ihb]
  | cond c a b iha ihb =>
    simp only [normU8BandStmt, Wf.checkStmt, normU8Band_addrChecks, normU8Band_inferExpr, hctx, iha, ihb]
  | forN x b body ih =>
    simp only [normU8BandStmt, Wf.checkStmt, hlocEq, hidxEq, normU8Band_assigns, ih]
  | forW x b g body ih =>
    simp only [normU8BandStmt, Wf.checkStmt, hlocEq, hidxEq, normU8Band_assigns, normU8Band_addrChecks,
               normU8Band_inferExpr, hctx, ih]
  | ret o =>
    cases o with
    | none => rfl
    | some e =>
      simp only [normU8BandStmt, Wf.checkStmt, normU8Band_addrChecks, normU8Band_inferExpr, hctx,
                 normU8Band_exprIsRoPtr, hro]
  | alloc x t o => simp only [normU8BandStmt, Wf.checkStmt, hlocEq, hidxEq, hs]
  | free x t => simp only [normU8BandStmt, Wf.checkStmt, hlocEq]
  | call dst f args =>
    simp only [normU8BandStmt, Wf.checkStmt, hfunEq]
    cases w2.fun? f with
    | none => rfl
    | some fd =>
      simp only [Option.map_some, normU8BandFun, List.flatMap_map, Function.comp_def,
                 normU8Band_addrChecks, List.length_map, hlocEq]
      have hzip : ∀ (as : List Expr) (ps : List (Ident × ValTy)),
          (List.zip (as.map normU8BandExpr) ps).flatMap (fun ap =>
            if Wf.inferExpr w1 ap.1 == some ap.2.2.toTy && (!Wf.exprIsRoPtr w1 ap.1 || ap.2.2.isCptr) then []
            else [s!"call to {f}: argument type mismatch"]) =
          (List.zip as ps).flatMap (fun ap =>
            if Wf.inferExpr w2 ap.1 == some ap.2.2.toTy && (!Wf.exprIsRoPtr w2 ap.1 || ap.2.2.isCptr) then []
            else [s!"call to {f}: argument type mismatch"]) := by
        intro as; induction as with
        | nil => intro ps; cases ps <;> rfl
        | cons a as ih =>
          intro ps; cases ps with
          | nil => rfl
          | cons p ps =>
            simp only [List.map_cons, List.zip_cons_cons, List.flatMap_cons]
            dsimp only
            rw [normU8Band_inferExpr, hctx, normU8Band_exprIsRoPtr, hro, ih ps]
      rw [hzip]
  | host dst f args =>
    simp only [normU8BandStmt, Wf.checkStmt, hhostEq]
    cases w2.host? f with
    | none => rfl
    | some hd =>
      simp only [List.flatMap_map, Function.comp_def, normU8Band_addrChecks, List.length_map, hlocEq]
      have hzip : ∀ (as : List Expr) (ps : List ValTy),
          (List.zip (as.map normU8BandExpr) ps).flatMap (fun ap =>
            if Wf.inferExpr w1 ap.1 == some ap.2.toTy && (!Wf.exprIsRoPtr w1 ap.1 || ap.2.isCptr) then []
            else [s!"host call to {f}: argument type mismatch"]) =
          (List.zip as ps).flatMap (fun ap =>
            if Wf.inferExpr w2 ap.1 == some ap.2.toTy && (!Wf.exprIsRoPtr w2 ap.1 || ap.2.isCptr) then []
            else [s!"host call to {f}: argument type mismatch"]) := by
        intro as; induction as with
        | nil => intro ps; cases ps <;> rfl
        | cons a as ih =>
          intro ps; cases ps with
          | nil => rfl
          | cons p ps =>
            simp only [List.map_cons, List.zip_cons_cons, List.flatMap_cons]
            dsimp only
            rw [normU8Band_inferExpr, hctx, normU8Band_exprIsRoPtr, hro, ih ps]
      rw [hzip]

theorem normU8Band_wf {p : Program} (hwf : p.wf = true) : (normU8Band p).wf = true := by
  have hchk : Wf.check p = [] := List.isEmpty_iff.mp hwf
  apply List.isEmpty_iff.mpr
  unfold Wf.check at hchk ⊢
  simp only [normU8Band, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at hchk ⊢
  have hnames : (p.funs.map normU8BandFun).map FunDef.name = p.funs.map FunDef.name := by
    simp [List.map_map, Function.comp_def, normU8BandFun]
  refine ⟨⟨⟨hchk.1.1.1, hchk.1.1.2⟩, by rw [hnames]; exact hchk.1.2⟩, ?_⟩
  intro pair hmem
  obtain ⟨k, hk, hpair⟩ := List.mem_iff_getElem.mp hmem
  simp only [List.length_zipIdx, List.length_map] at hk
  have hpairEq : pair = (normU8BandFun p.funs[k], k) := by
    rw [← hpair]; simp [List.getElem_zipIdx]
  subst hpairEq
  have horig := hchk.2 (p.funs[k], k) (by rw [List.mem_iff_getElem]; exact ⟨k, by simp [hk], by simp⟩)
  unfold Wf.checkFun at horig ⊢; dsimp only [normU8BandFun] at horig ⊢
  simp only [List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at horig ⊢
  have hln : (p.funs[k].locals.map fun ld => { ld with init := normU8BandExpr ld.init }).map LocalDef.name =
      p.funs[k].locals.map LocalDef.name := by simp [List.map_map, Function.comp_def]
  have hlt : (p.funs[k].locals.map fun ld => { ld with init := normU8BandExpr ld.init }).map (fun l => (l.name, l.ty)) =
      p.funs[k].locals.map (fun l => (l.name, l.ty)) := by simp [List.map_map, Function.comp_def]
  refine ⟨⟨⟨by rw [hln]; exact horig.1.1.1, ?_⟩, ?_⟩, ?_⟩
  · intro lpair hlmem
    obtain ⟨j, hj, hlpair⟩ := List.mem_iff_getElem.mp hlmem
    simp only [List.length_zipIdx, List.length_map] at hj
    have hlEq : lpair = ({ p.funs[k].locals[j] with init := normU8BandExpr p.funs[k].locals[j].init }, j) := by
      rw [← hlpair]; simp [List.getElem_zipIdx]
    subst hlEq
    have hlorig := horig.1.1.2 (p.funs[k].locals[j], j) (by rw [List.mem_iff_getElem]; exact ⟨j, by simp [hj], by simp⟩)
    dsimp only at hlorig ⊢
    have htakeL : ((p.funs[k].locals.map fun ld => { ld with init := normU8BandExpr ld.init }).take j).map (fun l => (l.name, l.ty)) =
        (p.funs[k].locals.take j).map (fun l => (l.name, l.ty)) := by
      rw [← List.map_take]; simp [List.map_map, Function.comp_def]
    have ⟨_, hctxE, hroE⟩ := inferExpr_funs_irrel
      (w1 := { structs := p.structs, globals := p.globals, funs := (p.funs.map normU8BandFun).take k,
               locals := p.funs[k].params ++ ((p.funs[k].locals.map fun ld => { ld with init := normU8BandExpr ld.init }).take j).map (fun l => (l.name, l.ty)),
               hosts := p.hosts, ro := p.ro })
      (w2 := { structs := p.structs, globals := p.globals, funs := p.funs.take k,
               locals := p.funs[k].params ++ (p.funs[k].locals.take j).map (fun l => (l.name, l.ty)),
               hosts := p.hosts, ro := p.ro })
      rfl rfl (by rw [htakeL]) rfl
    rw [normU8Band_addrChecks, normU8Band_inferExpr, hctxE, normU8Band_exprIsRoPtr, hroE]
    exact hlorig
  · have hcs := normU8Band_checkStmt
      (w1 := { structs := p.structs, globals := p.globals, funs := (p.funs.map normU8BandFun).take k,
               locals := p.funs[k].params ++ (p.funs[k].locals.map fun ld => { ld with init := normU8BandExpr ld.init }).map (fun l => (l.name, l.ty)),
               hosts := p.hosts, ro := p.ro })
      (w2 := { structs := p.structs, globals := p.globals, funs := p.funs.take k,
               locals := p.funs[k].params ++ p.funs[k].locals.map (fun l => (l.name, l.ty)),
               hosts := p.hosts, ro := p.ro })
      rfl rfl (by rw [hlt]) rfl rfl (by rw [List.map_take]) p.funs[k].ret p.funs[k].body
    rw [hcs]
    exact horig.1.2
  · rw [normU8Band_alwaysReturns]; exact horig.2

theorem normU8Band_exprIdxOk (e : Expr) : CRep.exprIdxOk (normU8BandExpr e) = CRep.exprIdxOk e := by
  induction e with
  | lit _ | null _ | rd _ | addr _ => rfl
  | un _ _ ih => exact ih
  | bin _ _ _ iha ihb => simp [normU8BandExpr, CRep.exprIdxOk, iha, ihb]
  | cast t e ih =>
    unfold normU8BandExpr
    rcases normU8BandCast_spec t (normU8BandExpr e) with h | ⟨a, b, rfl, heq, _, _, h⟩
    · rw [h]; exact ih
    · rw [h]; simp [CRep.exprIdxOk, ← ih, heq]
  | cond _ _ _ ihc iha ihb => simp [normU8BandExpr, CRep.exprIdxOk, ihc, iha, ihb]
  | spanOf _ _ _ iho ihn => simp [normU8BandExpr, CRep.exprIdxOk, iho, ihn]
  | spanLen _ ih => exact ih
  | spanAt _ _ ihe ihi => simp [normU8BandExpr, CRep.exprIdxOk, ihe, ihi]
  | spanSub _ _ _ ihe iho ihn => simp [normU8BandExpr, CRep.exprIdxOk, ihe, iho, ihn]

theorem normU8Band_stmtIdxOk (s : Stmt) : CCompileProof.stmtIdxOk (normU8BandStmt s) = CCompileProof.stmtIdxOk s := by
  induction s with
  | skip | trap _ | alloc _ _ _ | free _ _ => rfl
  | assign _ _ => simp [normU8BandStmt, CCompileProof.stmtIdxOk, normU8Band_exprIdxOk]
  | ret o => cases o <;> simp [normU8BandStmt, CCompileProof.stmtIdxOk, normU8Band_exprIdxOk]
  | seq _ _ iha ihb => simp [normU8BandStmt, CCompileProof.stmtIdxOk, iha, ihb]
  | cond _ _ _ iha ihb => simp [normU8BandStmt, CCompileProof.stmtIdxOk, normU8Band_exprIdxOk, iha, ihb]
  | forN _ _ _ ih => exact ih
  | forW _ _ _ _ ih => simp [normU8BandStmt, CCompileProof.stmtIdxOk, normU8Band_exprIdxOk, ih]
  | call _ _ _ | host _ _ _ => simp [normU8BandStmt, CCompileProof.stmtIdxOk, List.all_map, Function.comp_def, normU8Band_exprIdxOk]

theorem normU8Band_stmtLoopOk (s : Stmt) : CCompileProof.stmtLoopOk (normU8BandStmt s) = CCompileProof.stmtLoopOk s := by
  induction s with
  | seq _ _ iha ihb | cond _ _ _ iha ihb => simp [normU8BandStmt, CCompileProof.stmtLoopOk, iha, ihb]
  | forN _ _ _ ih | forW _ _ _ _ ih => simp [normU8BandStmt, CCompileProof.stmtLoopOk, normU8Band_assigns, ih]
  | ret o => cases o <;> rfl
  | _ => rfl

theorem normU8Band_stmtMayFreeU8 (u8tbl ftbl : List (Ident × Bool)) (s : Stmt) :
    CCompileProof.stmtMayFreeU8 u8tbl ftbl (normU8BandStmt s) = CCompileProof.stmtMayFreeU8 u8tbl ftbl s := by
  induction s with
  | seq _ _ iha ihb | cond _ _ _ iha ihb => simp [normU8BandStmt, CCompileProof.stmtMayFreeU8, iha, ihb]
  | forN _ _ _ ih | forW _ _ _ _ ih => exact ih
  | ret o => cases o <;> rfl
  | _ => rfl

theorem normU8Band_c17Ok {p : Program} (hok : CCompileProof.C17Ok p = true) :
    CCompileProof.C17Ok (normU8Band p) = true := by
  unfold CCompileProof.C17Ok at hok ⊢
  simp only [Bool.and_eq_true] at hok ⊢
  have hwf' := normU8Band_wf hok.1.1
  have hftbl : CCompileProof.buildFreeU8Tbl (normU8Band p) = CCompileProof.buildFreeU8Tbl p := by
    unfold CCompileProof.buildFreeU8Tbl normU8Band; dsimp only
    have hfold : ∀ (fs : List FunDef) (acc : List (Ident × Bool)),
        (fs.map normU8BandFun).foldl (fun ftbl fd => ftbl ++ [(fd.name, CCompileProof.stmtMayFreeU8 (CCompileProof.buildU8ArrTbl p.structs) ftbl fd.body)]) acc =
        fs.foldl (fun ftbl fd => ftbl ++ [(fd.name, CCompileProof.stmtMayFreeU8 (CCompileProof.buildU8ArrTbl p.structs) ftbl fd.body)]) acc := by
      intro fs; induction fs with
      | nil => intro _; rfl
      | cons fd rest ih =>
        intro acc; simp only [List.map_cons, List.foldl_cons, normU8BandFun, normU8Band_stmtMayFreeU8]
        exact ih _
    exact hfold p.funs []
  have hfs : CCompileProof.freeSpanSafe (normU8Band p) = CCompileProof.freeSpanSafe p := by
    unfold CCompileProof.freeSpanSafe
    rw [hftbl]
    simp only [normU8Band, List.all_map, Function.comp_def]
    congr 1; funext fd
    simp [CCompileProof.funHasSpan, normU8BandFun, List.any_map, Function.comp_def]
  refine ⟨⟨hwf', by rw [hfs]; exact hok.1.2⟩, ?_⟩
  simp only [normU8Band, List.all_map, Function.comp_def, normU8BandFun,
             normU8Band_exprIdxOk, normU8Band_stmtLoopOk, normU8Band_stmtIdxOk]
  exact hok.2

/-- **NORMALIZED ROUND-TRIP COROLLARY** (for schemas such as `tier5_triage.ssim` whose
`Pmask` emits `(uint8_t)(u32_lit & u32_lit)`): the printed C of `p` is byte-identical
to the printed C of `normU8Band p`, parses back to `some (normU8Band p)`, and
`normU8Band p` has identical `CSubset` semantics (`normU8Band_callAt`, `normU8Band_callFun`),
`wf`, and `C17Ok` to `p`. -/
theorem program2_print_normU8Band_roundtrip {p : Program}
    (hwf : p.wf = true) (hpr : PrintableOk (normU8Band p) = true) :
    Parse.program2 p.hosts (Parse.headerBody (Codegen.header p))
      (Parse.implBody p.structs (Codegen.impl p)) = some (normU8Band p) := by
  rw [← normU8Band_headerBody p, ← normU8Band_implBody p.structs p]
  exact program2_print_roundtrip (p := normU8Band p) (normU8Band_wf hwf) hpr

/-- **CHUNKED `PrintableOk` HELPER**: lets the Lean kernel prove `PrintableOk p = true` on
large schemas (such as 388-function `wide.ssim`) without deep recursion by checking the
header declarations separately and the function list in slices. -/
theorem printableOk_of_parts {p : Program}
    (hstructs : p.structs.all (fun sd => identOk sd.name && sd.fields.all (fun fv => identOk fv.1 && tyIdentsOk fv.2)) = true)
    (hconsts : p.consts.all (fun c => identOk c.name) = true)
    (hglobals : p.globals.all (fun g => identOk g.name && tyIdentsOk g.ty) = true)
    (hro : p.ro.all (fun g => identOk g.name && tyIdentsOk g.ty) = true)
    (hfuns : p.funs.all (fun fd => !p.hosts.any (·.name == fd.name) && funPrintableOk fd) = true) :
    PrintableOk p = true := by
  unfold PrintableOk
  simp [hstructs, hconsts, hglobals, hro, hfuns]

/-! ### 6C. Concrete Kernel-Verified Read-Back Theorems on Built-in Programs

Every theorem below is checked by the Lean kernel with ONLY standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) — no `#guard`, no `native_decide`. -/

theorem orders_readback :
    let p := Templates.ArrayTable.genC Schema.Examples.orders
    Parse.program2 p.hosts (Parse.headerBody (Codegen.header p))
      (Parse.implBody p.structs (Codegen.impl p)) = some p :=
  program2_print_roundtrip (by decide) (by decide)

theorem keysOnly_readback :
    let p := Templates.ArrayTable.genC Schema.Examples.keysOnly
    Parse.program2 p.hosts (Parse.headerBody (Codegen.header p))
      (Parse.implBody p.structs (Codegen.impl p)) = some p :=
  program2_print_roundtrip (by decide) (by decide)

theorem divTrap_readback :
    let p := PrintChecks.divTrap
    Parse.program2 p.hosts (Parse.headerBody (Codegen.header p))
      (Parse.implBody p.structs (Codegen.impl p)) = some p :=
  program2_print_roundtrip (by decide) (by decide)

theorem spanDemo_readback :
    let p := CSubset.SpanChecks.spanDemo
    Parse.program2 p.hosts (Parse.headerBody (Codegen.header p))
      (Parse.implBody p.structs (Codegen.impl p)) = some p :=
  program2_print_roundtrip (by decide) (by decide)

/-! ### 6D. Semantic-Preserving `normSeq` Normalization & Composition with `normU8Band`

`Codegen.Parse.pStmts` parses a sequence of C statements right-associated
(`.seq s1 (.seq s2 ...)`), whereas code generators (such as VLang's compiler)
can emit left-nested sequences `.seq (.seq a b) c`. `normSeq` re-associates every
`.seq` to the right (recursing into `.cond`, `.forN`, `.forW`) while preserving:
1. Exact `CSubset` semantics (`normSeq_execStmt`, `normSeq_callAt`, `normSeq_callFun`),
2. Byte-identical printed C (`normSeq_printStmt`, `normSeq_funDef`, `normSeq_printProgram`,
   `normSeq_printHeader`, `normSeq_printImpl`, `normSeq_splitFiles`,
   `normSeq_headerBody`, `normSeq_implBody`),
3. Well-formedness and C17 safety (`normSeq_wf`, `normSeq_c17Ok`),
4. `Parse.program2` round-trip (`program2_print_normSeq_roundtrip`),
5. Exact commutativity and composition with `normU8Band` (`normSeq_normU8Band_comm`,
   `normPrint`, `program2_print_normPrint_roundtrip`). -/

/-- Append `c` onto the rightmost spine of `a`, re-associating any left-nested `.seq`. -/
def normSeqAppend : Stmt → Stmt → Stmt
  | .seq a b, c => normSeqAppend a (normSeqAppend b c)
  | a, c        => .seq a c

/-- Re-associate every `.seq` to the right, recursing into `.cond`, `.forN`, and `.forW`. -/
def normSeqStmt : Stmt → Stmt
  | .seq a b         => normSeqAppend (normSeqStmt a) (normSeqStmt b)
  | .cond c a b      => .cond c (normSeqStmt a) (normSeqStmt b)
  | .forN x b body   => .forN x b (normSeqStmt body)
  | .forW x b g body => .forW x b g (normSeqStmt body)
  | s                => s

def normSeqFun (fd : FunDef) : FunDef :=
  { fd with body := normSeqStmt fd.body }

def normSeq (p : Program) : Program :=
  { p with funs := p.funs.map normSeqFun }

theorem normSeqAppend_ne_skip (a c : Stmt) : normSeqAppend a c ≠ .skip := by
  induction a generalizing c with
  | seq a1 a2 ih1 _ => exact ih1 _
  | _ => intro h; cases h

theorem normSeqStmt_eq_skip_iff (s : Stmt) : normSeqStmt s = .skip ↔ s = .skip := by
  cases s with
  | skip => simp [normSeqStmt]
  | seq a b =>
    simp only [normSeqStmt]
    exact ⟨fun h => absurd h (normSeqAppend_ne_skip _ _), fun h => by cases h⟩
  | _ => simp [normSeqStmt]

-- Semantics preservation under `normSeq`

theorem normSeq_buildFrame (m : Mem) (fd : FunDef) (vs : List Value) :
    buildFrame m (normSeqFun fd) vs = buildFrame m fd vs :=
  rfl

theorem normSeq_lookupFun (p : Program) (f : Ident) :
    lookupFun (normSeq p) f =
      match lookupFun p f with | .ok fd => .ok (normSeqFun fd) | .error e => .error e := by
  unfold lookupFun normSeq; dsimp only
  have hfind : ∀ (fs : List FunDef),
      (fs.map normSeqFun).find? (fun fd => fd.name == f) =
      (fs.find? (fun fd => fd.name == f)).map normSeqFun := by
    intro fs; induction fs with
    | nil => rfl
    | cons fd rest ih =>
      simp only [List.map_cons, List.find?_cons, normSeqFun]
      cases (fd.name == f) <;> simp [ih, normSeqFun]
  rw [hfind]
  cases p.funs.find? (fun fd => fd.name == f) <;> rfl

private theorem execAt_seq_assoc (p : Program)
    (c : Stmt → Store → Except Err (Store × Outcome)) (a b d : Stmt) (σ : Store) :
    execAt p c (.seq (.seq a b) d) σ = execAt p c (.seq a (.seq b d)) σ := by
  simp only [execAt, bind, Except.bind]
  cases execAt p c a σ with
  | error _ => rfl
  | ok r1 =>
    cases r1 with
    | mk σ1 o1 =>
      cases o1 with
      | ret _ => rfl
      | normal =>
        cases execAt p c b σ1 with
        | error _ => rfl
        | ok r2 =>
          cases r2 with
          | mk σ2 o2 =>
            cases o2 <;> rfl

theorem execAt_normSeqAppend (p : Program)
    (c : Stmt → Store → Except Err (Store × Outcome)) (a b : Stmt) (σ : Store) :
    execAt p c (normSeqAppend a b) σ = execAt p c (.seq a b) σ := by
  induction a generalizing b σ with
  | seq a1 a2 ih1 ih2 =>
    simp only [normSeqAppend]
    rw [ih1 (normSeqAppend a2 b) σ, execAt_seq_assoc]
    simp only [execAt, bind, Except.bind]
    cases execAt p c a1 σ with
    | error _ => rfl
    | ok r1 =>
      cases r1 with
      | mk σ1 o1 =>
        cases o1 with
        | ret _ => rfl
        | normal => exact ih2 b σ1
  | _ => rfl

private theorem normSeq_forLoopW {f1 f2 : Store → Except Err (Store × Outcome)}
    (hf : ∀ σ, f1 σ = f2 σ) (g : Expr) (x : Ident) :
    ∀ i rem σ, forLoopW f1 g x i rem σ = forLoopW f2 g x i rem σ
  | i, 0, σ => rfl
  | i, rem + 1, σ => by
    simp only [forLoopW, bind, Except.bind]
    cases evalExpr (σ.setLocal x (.u32 (UInt32.ofNat i))) g with
    | error _ => rfl
    | ok v =>
      cases v with
      | bool b =>
        cases b with
        | false => rfl
        | true =>
          rw [hf]
          cases f2 (σ.setLocal x (.u32 (UInt32.ofNat i))) with
          | error _ => rfl
          | ok r =>
            cases r with
            | mk σ₁ out =>
              cases out with
              | normal => exact normSeq_forLoopW hf g x (i + 1) rem σ₁
              | ret _ => rfl
      | _ => rfl

theorem normSeq_execAt (p : Program) {c1 c2 : Stmt → Store → Except Err (Store × Outcome)}
    (hc : ∀ s σ, c1 (normSeqStmt s) σ = c2 s σ) :
    ∀ s σ, execAt (normSeq p) c1 (normSeqStmt s) σ = execAt p c2 s σ
  | .skip, _ | .assign _ _, _ | .ret none, _ | .ret (some _), _ | .trap _, _
  | .free _ _, _ | .host _ _ _, _ => rfl
  | .alloc x t o, σ => by simp [normSeqStmt, execAt, allocReq, normSeq]
  | .seq a b, σ => by
    simp only [normSeqStmt]
    rw [execAt_normSeqAppend]
    simp only [execAt, bind, Except.bind, normSeq_execAt p hc a σ]
    cases execAt p c2 a σ with
    | error _ => rfl
    | ok r =>
      cases r with
      | mk σ₁ out =>
        cases out with
        | normal => exact normSeq_execAt p hc b σ₁
        | ret _ => rfl
  | .cond e a b, σ => by
    simp only [normSeqStmt, execAt, bind, Except.bind]
    cases evalExpr σ e with
    | error _ => rfl
    | ok v =>
      cases v with
      | bool bv =>
        cases bv
        · exact normSeq_execAt p hc b σ
        · exact normSeq_execAt p hc a σ
      | _ => rfl
  | .forN x b body, σ => by
    simp only [normSeqStmt, execAt, bind, Except.bind]
    cases evalIndex σ b with
    | error _ => rfl
    | ok n => exact normU8Band_forLoop (normSeq_execAt p hc body) x 0 n σ
  | .forW x b g body, σ => by
    simp only [normSeqStmt, execAt, bind, Except.bind]
    cases evalIndex σ b with
    | error _ => rfl
    | ok n => exact normSeq_forLoopW (normSeq_execAt p hc body) g x 0 n σ
  | .call d f args, σ => by
    simp only [normSeqStmt, execAt, bind, Except.bind, normSeq_lookupFun]
    cases lookupFun p f with
    | error _ => rfl
    | ok fd =>
      dsimp only
      cases args.mapM (evalExpr σ) with
      | error _ => rfl
      | ok vs =>
        dsimp only
        rw [normSeq_buildFrame]
        cases buildFrame σ.toMem fd vs with
        | error _ => rfl
        | ok frame =>
          dsimp only [normSeqFun]
          rw [hc fd.body (σ.toMem.toStore frame)]

theorem normSeq_execStmt (p : Program) :
    ∀ d s σ, execStmt (normSeq p) d (normSeqStmt s) σ = execStmt p d s σ
  | 0, s, σ => normSeq_execAt p (fun _ _ => rfl) s σ
  | d + 1, s, σ => normSeq_execAt p (normSeq_execStmt p d) s σ

theorem normSeq_callAt (p : Program) (d : Nat) (m : Mem) (f : Ident) (args : List Value) :
    Amcc.Logic.callAt (normSeq p) d m f args = Amcc.Logic.callAt p d m f args := by
  unfold Amcc.Logic.callAt
  simp only [bind, Except.bind, normSeq_lookupFun]
  cases lookupFun p f with
  | error _ => rfl
  | ok fd =>
    simp only [normSeq_buildFrame]
    cases buildFrame m fd args with
    | error _ => rfl
    | ok frame =>
      dsimp only [normSeqFun]
      rw [normSeq_execStmt]

theorem normSeq_callFun (p : Program) (m : Mem) (f : Ident) (args : List Value) :
    callFun (normSeq p) m f args = callFun p m f args := by
  have hlen : (normSeq p).funs.length = p.funs.length := by simp [normSeq]
  simpa [Amcc.Logic.callFun_eq_callAt, hlen] using normSeq_callAt p p.funs.length m f args

-- Exact printed-C equality under `normSeq`

theorem normSeqAppend_printStmt (env : Print.Env) (ind : Nat) (a c : Stmt) :
    Print.stmt env ind (normSeqAppend a c) = Print.stmt env ind a ++ Print.stmt env ind c := by
  induction a generalizing c with
  | seq a1 a2 ih1 ih2 =>
    simp only [normSeqAppend, Print.stmt]
    rw [ih1 (normSeqAppend a2 c), ih2 c, String.append_assoc]
  | _ => rfl

theorem normSeq_printStmt (env : Print.Env) :
    ∀ (ind : Nat) (s : Stmt), Print.stmt env ind (normSeqStmt s) = Print.stmt env ind s
  | ind, .skip | ind, .assign _ _ | ind, .ret _ | ind, .trap _ | ind, .alloc _ _ _
  | ind, .free _ _ | ind, .call _ _ _ | ind, .host _ _ _ => rfl
  | ind, .seq a b => by
    simp only [normSeqStmt, normSeqAppend_printStmt, Print.stmt, normSeq_printStmt env ind a,
      normSeq_printStmt env ind b]
  | ind, .cond c a b => by
    by_cases hbs : b = .skip
    · subst hbs
      simp [normSeqStmt, Print.stmt, normSeq_printStmt env (ind + 1) a]
    · have hne : normSeqStmt b ≠ .skip := fun h => hbs ((normSeqStmt_eq_skip_iff b).mp h)
      have hps : ∀ (e : Expr) (a' b' : Stmt), b' ≠ .skip →
          Print.stmt env ind (.cond e a' b') =
            s!"{Print.indent ind}if ({Print.condExpr env e}) \{\n" ++ Print.stmt env (ind + 1) a'
              ++ s!"{Print.indent ind}} else \{\n" ++ Print.stmt env (ind + 1) b'
              ++ s!"{Print.indent ind}}\n" := by
        intro e a' b' hb'; cases b' with | skip => exact absurd rfl hb' | _ => rfl
      change Print.stmt env ind (.cond c (normSeqStmt a) (normSeqStmt b)) = _
      rw [hps c (normSeqStmt a) (normSeqStmt b) hne, hps c a b hbs,
        normSeq_printStmt env (ind + 1) a, normSeq_printStmt env (ind + 1) b]
  | ind, .forN x b body => by simp [normSeqStmt, Print.stmt, normSeq_printStmt env (ind + 1) body]
  | ind, .forW x b g body => by simp [normSeqStmt, Print.stmt, normSeq_printStmt env (ind + 1) body]

theorem normSeqAppend_hasTrap (a c : Stmt) :
    Print.Stmt.hasTrap (normSeqAppend a c) = (Print.Stmt.hasTrap a || Print.Stmt.hasTrap c) := by
  induction a generalizing c with
  | seq a1 a2 ih1 ih2 =>
    simp only [normSeqAppend, Print.Stmt.hasTrap]
    rw [ih1, ih2, Bool.or_assoc]
  | _ => rfl

theorem normSeq_hasTrap (s : Stmt) : Print.Stmt.hasTrap (normSeqStmt s) = Print.Stmt.hasTrap s := by
  induction s with
  | seq _ _ iha ihb => simp [normSeqStmt, normSeqAppend_hasTrap, Print.Stmt.hasTrap, iha, ihb]
  | cond _ _ _ iha ihb => simp [normSeqStmt, Print.Stmt.hasTrap, iha, ihb]
  | forN _ _ _ ih | forW _ _ _ _ ih => simp [normSeqStmt, Print.Stmt.hasTrap, ih]
  | _ => rfl

theorem normSeqAppend_hasAlloc (a c : Stmt) :
    Print.Stmt.hasAlloc (normSeqAppend a c) = (Print.Stmt.hasAlloc a || Print.Stmt.hasAlloc c) := by
  induction a generalizing c with
  | seq a1 a2 ih1 ih2 =>
    simp only [normSeqAppend, Print.Stmt.hasAlloc]
    rw [ih1, ih2, Bool.or_assoc]
  | _ => rfl

theorem normSeq_hasAlloc (s : Stmt) : Print.Stmt.hasAlloc (normSeqStmt s) = Print.Stmt.hasAlloc s := by
  induction s with
  | seq _ _ iha ihb => simp [normSeqStmt, normSeqAppend_hasAlloc, Print.Stmt.hasAlloc, iha, ihb]
  | cond _ _ _ iha ihb => simp [normSeqStmt, Print.Stmt.hasAlloc, iha, ihb]
  | forN _ _ _ ih | forW _ _ _ _ ih => simp [normSeqStmt, Print.Stmt.hasAlloc, ih]
  | _ => rfl

theorem normSeqAppend_spanTy (a c : Stmt) :
    Print.Stmt.spanTy (normSeqAppend a c) = (Print.Stmt.spanTy a || Print.Stmt.spanTy c) := by
  induction a generalizing c with
  | seq a1 a2 ih1 ih2 =>
    simp only [normSeqAppend, Print.Stmt.spanTy]
    rw [ih1, ih2, Bool.or_assoc]
  | _ => rfl

theorem normSeq_spanTy (s : Stmt) : Print.Stmt.spanTy (normSeqStmt s) = Print.Stmt.spanTy s := by
  induction s with
  | seq _ _ iha ihb => simp [normSeqStmt, normSeqAppend_spanTy, Print.Stmt.spanTy, iha, ihb]
  | cond _ _ _ iha ihb => simp [normSeqStmt, Print.Stmt.spanTy, iha, ihb]
  | forN _ _ _ ih | forW _ _ _ _ ih => simp [normSeqStmt, Print.Stmt.spanTy, ih]
  | _ => rfl

theorem normSeqAppend_anyExprS (q : Expr → Bool) (a c : Stmt) :
    Print.anyExprS q (normSeqAppend a c) = (Print.anyExprS q a || Print.anyExprS q c) := by
  induction a generalizing c with
  | seq a1 a2 ih1 ih2 =>
    simp only [normSeqAppend, Print.anyExprS]
    rw [ih1, ih2, Bool.or_assoc]
  | _ => rfl

theorem normSeq_anyExprS (q : Expr → Bool) (s : Stmt) :
    Print.anyExprS q (normSeqStmt s) = Print.anyExprS q s := by
  induction s with
  | seq _ _ iha ihb => simp [normSeqStmt, normSeqAppend_anyExprS, Print.anyExprS, iha, ihb]
  | cond _ _ _ iha ihb => simp [normSeqStmt, Print.anyExprS, iha, ihb]
  | forN _ _ _ ih | forW _ _ _ _ ih => simp [normSeqStmt, Print.anyExprS, ih]
  | _ => rfl

theorem normSeq_allocInclude (p : Program) :
    Print.allocInclude (normSeq p) = Print.allocInclude p := by
  unfold Print.allocInclude
  simp [normSeq, List.any_map, Function.comp_def, normSeqFun, normSeq_hasAlloc]

theorem normSeq_trapProto (p : Program) :
    Print.trapProto (normSeq p) = Print.trapProto p := by
  unfold Print.trapProto
  simp [normSeq, List.any_map, Function.comp_def, normSeqFun, normSeq_hasTrap]

theorem normSeq_spanHeader (p : Program) :
    Print.spanHeader (normSeq p) = Print.spanHeader p := by
  unfold Print.spanHeader
  have hus : Print.usesSpan (normSeq p) = Print.usesSpan p := by
    simp only [Print.usesSpan, normSeq]
    have hfa : (p.funs.map normSeqFun).any Print.funUsesSpan = p.funs.any Print.funUsesSpan := by
      simp only [List.any_map, Function.comp_def]
      congr 1; funext fd
      simp [Print.funUsesSpan, Print.anyExprF, normSeqFun, normSeq_anyExprS, normSeq_spanTy]
    rw [hfa]
  rw [hus]

theorem normSeq_funDef (env : Print.Env) (fd : FunDef) :
    Print.funDef env (normSeqFun fd) = Print.funDef env fd := by
  unfold Print.funDef
  have hforFun : env.forFun (normSeqFun fd) = env.forFun fd := rfl
  rw [hforFun]
  dsimp only [normSeqFun]
  rw [normSeq_printStmt]
  rfl

theorem normSeq_printProgram (p : Program) :
    Print.program (normSeq p) = Print.program p := by
  unfold Print.program
  rw [normSeq_allocInclude p, normSeq_spanHeader p, normSeq_trapProto p]
  have henv : Print.Env.ofProgram (normSeq p) = Print.Env.ofProgram p := rfl
  have hhp : Print.hostProtos (normSeq p) = Print.hostProtos p := rfl
  rw [henv, hhp]
  simp only [normSeq, List.map_map, Function.comp_def, normSeq_funDef]

theorem normSeq_header (p : Program) :
    Codegen.header (normSeq p) = normSeq (Codegen.header p) :=
  rfl

theorem normSeq_impl (p : Program) :
    Codegen.impl (normSeq p) = normSeq (Codegen.impl p) :=
  rfl

theorem normSeq_printHeader (name : String) (p : Program) :
    Print.header name (Codegen.header (normSeq p)) = Print.header name (Codegen.header p) := by
  rw [normSeq_header]
  unfold Print.header
  rw [normSeq_allocInclude, normSeq_spanHeader, normSeq_trapProto]
  have hfp : ((Codegen.header p).funs.map normSeqFun).map Print.funProto =
      (Codegen.header p).funs.map Print.funProto := by
    simp [List.map_map, Function.comp_def, Print.funProto, Print.funSig, normSeqFun]
  simp only [normSeq, hfp]

theorem normSeq_printImpl (name : String) (ss : List StructDef) (p : Program) :
    Print.impl name ss (Codegen.impl (normSeq p)) = Print.impl name ss (Codegen.impl p) := by
  rw [normSeq_impl]
  unfold Print.impl
  simp only [normSeq, List.map_map, Function.comp_def]
  congr 2
  apply List.map_congr_left
  intro fd _
  have hnm : (normSeqFun fd).name = fd.name := rfl
  rw [hnm, normSeq_funDef]

theorem normSeq_splitFiles (name : String) (p : Program) :
    Print.splitFiles name (normSeq p) = Print.splitFiles name p := by
  unfold Print.splitFiles
  rw [normSeq_printHeader, normSeq_printImpl]
  rfl

theorem normSeq_headerBody (p : Program) :
    Parse.headerBody (Codegen.header (normSeq p)) = Parse.headerBody (Codegen.header p) := by
  rw [normSeq_header]
  unfold Parse.headerBody
  rw [normSeq_allocInclude, normSeq_spanHeader, normSeq_trapProto]
  have hfp : ((Codegen.header p).funs.map normSeqFun).map Print.funProto =
      (Codegen.header p).funs.map Print.funProto := by
    simp [List.map_map, Function.comp_def, Print.funProto, Print.funSig, normSeqFun]
  simp only [normSeq, hfp]

theorem normSeq_implBody (ss : List StructDef) (p : Program) :
    Parse.implBody ss (Codegen.impl (normSeq p)) = Parse.implBody ss (Codegen.impl p) := by
  rw [normSeq_impl]
  unfold Parse.implBody
  simp only [normSeq, List.map_map, Function.comp_def]
  congr 2
  apply List.map_congr_left
  intro fd _
  have hnm : (normSeqFun fd).name = fd.name := rfl
  rw [hnm, normSeq_funDef]

-- `Wf` and `C17Ok` preservation under `normSeq`

theorem normSeqAppend_assigns (a c : Stmt) :
    Wf.Stmt.assigns (normSeqAppend a c) = Wf.Stmt.assigns a ++ Wf.Stmt.assigns c := by
  induction a generalizing c with
  | seq a1 a2 ih1 ih2 =>
    simp only [normSeqAppend, Wf.Stmt.assigns]
    rw [ih1, ih2, List.append_assoc]
  | _ => rfl

theorem normSeq_assigns (s : Stmt) : Wf.Stmt.assigns (normSeqStmt s) = Wf.Stmt.assigns s := by
  induction s with
  | seq _ _ iha ihb => simp [normSeqStmt, normSeqAppend_assigns, Wf.Stmt.assigns, iha, ihb]
  | cond _ _ _ iha ihb => simp [normSeqStmt, Wf.Stmt.assigns, iha, ihb]
  | forN _ _ _ ih | forW _ _ _ _ ih => simp [normSeqStmt, Wf.Stmt.assigns, ih]
  | _ => rfl

theorem normSeqAppend_alwaysReturns (a c : Stmt) :
    Wf.Stmt.alwaysReturns (normSeqAppend a c) = (Wf.Stmt.alwaysReturns a || Wf.Stmt.alwaysReturns c) := by
  induction a generalizing c with
  | seq a1 a2 ih1 ih2 =>
    simp only [normSeqAppend, Wf.Stmt.alwaysReturns]
    rw [ih1, ih2, Bool.or_assoc]
  | _ => rfl

theorem normSeq_alwaysReturns (s : Stmt) :
    Wf.Stmt.alwaysReturns (normSeqStmt s) = Wf.Stmt.alwaysReturns s := by
  induction s with
  | seq _ _ iha ihb => simp [normSeqStmt, normSeqAppend_alwaysReturns, Wf.Stmt.alwaysReturns, iha, ihb]
  | cond _ _ _ iha ihb => simp [normSeqStmt, Wf.Stmt.alwaysReturns, iha, ihb]
  | forN _ _ _ _ | forW _ _ _ _ _ => rfl
  | _ => rfl

theorem normSeqAppend_checkStmt (w : Wf.Ctx) (ret : Option ValTy) (a c : Stmt) :
    Wf.checkStmt w ret (normSeqAppend a c) = Wf.checkStmt w ret a ++ Wf.checkStmt w ret c := by
  induction a generalizing c with
  | seq a1 a2 ih1 ih2 =>
    simp only [normSeqAppend, Wf.checkStmt]
    rw [ih1, ih2, List.append_assoc]
  | _ => rfl

theorem normSeq_checkStmt {w1 w2 : Wf.Ctx}
    (hs : w1.structs = w2.structs) (hg : w1.globals = w2.globals)
    (hl : w1.locals = w2.locals) (hro : w1.ro = w2.ro) (hh : w1.hosts = w2.hosts)
    (hf : w1.funs = w2.funs.map normSeqFun) (ret : Option ValTy) (s : Stmt) :
    Wf.checkStmt w1 ret (normSeqStmt s) = Wf.checkStmt w2 ret s := by
  have ⟨hlvEq, hctx, hroEq⟩ := inferExpr_funs_irrel hs hg hl hro
  have hlocEq : ∀ x, w1.local? x = w2.local? x := fun x => by simp [Wf.Ctx.local?, hl]
  have hidxEq : ∀ i, Wf.indexOk w1 i = Wf.indexOk w2 i := fun i => by cases i <;> simp [Wf.indexOk, hlocEq]
  have hrootRo : ∀ l, Wf.rootIsRo w1 l = Wf.rootIsRo w2 l := by
    intro l; induction l with
    | var _ => rfl
    | glob _ => simp [Wf.rootIsRo, hg, hro]
    | deref _ => simp [Wf.rootIsRo, hl]
    | fld _ _ ih | idx _ _ ih => exact ih
  have hlCptr : ∀ l, Wf.lvalIsCptr w1 l = Wf.lvalIsCptr w2 l := fun l => by
    cases l <;> simp [Wf.lvalIsCptr, hl]
  have hhostEq : ∀ f, w1.host? f = w2.host? f := fun f => by simp [Wf.Ctx.host?, hh]
  have hfunEq : ∀ f, w1.fun? f = (w2.fun? f).map normSeqFun := fun f => by
    unfold Wf.Ctx.fun?; rw [hf]
    have hmap : ∀ fs : List FunDef,
        (fs.map normSeqFun).find? (fun fd => fd.name == f) =
        (fs.find? (fun fd => fd.name == f)).map normSeqFun := by
      intro fs; induction fs with
      | nil => rfl
      | cons fd rest ih => simp only [List.map_cons, List.find?_cons, normSeqFun]; cases (fd.name == f) <;> simp [ih, normSeqFun]
    exact hmap w2.funs
  induction s with
  | skip | trap _ => rfl
  | assign l e =>
    simp only [normSeqStmt, Wf.checkStmt, hlvEq, hctx, hrootRo, hroEq, hlCptr]
  | seq a b iha ihb =>
    simp only [normSeqStmt, normSeqAppend_checkStmt, Wf.checkStmt, iha, ihb]
  | cond c a b iha ihb =>
    simp only [normSeqStmt, Wf.checkStmt, hctx, iha, ihb]
  | forN x b body ih =>
    simp only [normSeqStmt, Wf.checkStmt, hlocEq, hidxEq, normSeq_assigns, ih]
  | forW x b g body ih =>
    simp only [normSeqStmt, Wf.checkStmt, hlocEq, hidxEq, normSeq_assigns, hctx, ih]
  | ret o =>
    cases o with
    | none => rfl
    | some e => simp only [normSeqStmt, Wf.checkStmt, hctx, hroEq]
  | alloc x t o => simp only [normSeqStmt, Wf.checkStmt, hlocEq, hidxEq, hs]
  | free x t => simp only [normSeqStmt, Wf.checkStmt, hlocEq]
  | call dst f args =>
    simp only [normSeqStmt, Wf.checkStmt, hfunEq]
    cases w2.fun? f with
    | none => rfl
    | some fd =>
      simp only [Option.map_some, normSeqFun, hlocEq]
      have hzip : ∀ (as : List Expr) (ps : List (Ident × ValTy)),
          (List.zip as ps).flatMap (fun ap =>
            if Wf.inferExpr w1 ap.1 == some ap.2.2.toTy && (!Wf.exprIsRoPtr w1 ap.1 || ap.2.2.isCptr) then []
            else [s!"call to {f}: argument type mismatch"]) =
          (List.zip as ps).flatMap (fun ap =>
            if Wf.inferExpr w2 ap.1 == some ap.2.2.toTy && (!Wf.exprIsRoPtr w2 ap.1 || ap.2.2.isCptr) then []
            else [s!"call to {f}: argument type mismatch"]) := by
        intro as; induction as with
        | nil => intro ps; cases ps <;> rfl
        | cons a as ih =>
          intro ps; cases ps with
          | nil => rfl
          | cons p ps =>
            simp only [List.zip_cons_cons, List.flatMap_cons]
            dsimp only
            rw [hctx, hroEq, ih ps]
      rw [hzip]
  | host dst f args =>
    simp only [normSeqStmt, Wf.checkStmt, hhostEq]
    cases w2.host? f with
    | none => rfl
    | some hd =>
      simp only [hlocEq]
      have hzip : ∀ (as : List Expr) (ps : List ValTy),
          (List.zip as ps).flatMap (fun ap =>
            if Wf.inferExpr w1 ap.1 == some ap.2.toTy && (!Wf.exprIsRoPtr w1 ap.1 || ap.2.isCptr) then []
            else [s!"host call to {f}: argument type mismatch"]) =
          (List.zip as ps).flatMap (fun ap =>
            if Wf.inferExpr w2 ap.1 == some ap.2.toTy && (!Wf.exprIsRoPtr w2 ap.1 || ap.2.isCptr) then []
            else [s!"host call to {f}: argument type mismatch"]) := by
        intro as; induction as with
        | nil => intro ps; cases ps <;> rfl
        | cons a as ih =>
          intro ps; cases ps with
          | nil => rfl
          | cons p ps =>
            simp only [List.zip_cons_cons, List.flatMap_cons]
            dsimp only
            rw [hctx, hroEq, ih ps]
      rw [hzip]

theorem normSeq_wf {p : Program} (hwf : p.wf = true) : (normSeq p).wf = true := by
  have hchk : Wf.check p = [] := List.isEmpty_iff.mp hwf
  apply List.isEmpty_iff.mpr
  unfold Wf.check at hchk ⊢
  simp only [normSeq, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at hchk ⊢
  have hnames : (p.funs.map normSeqFun).map FunDef.name = p.funs.map FunDef.name := by
    simp [List.map_map, Function.comp_def, normSeqFun]
  refine ⟨⟨⟨hchk.1.1.1, hchk.1.1.2⟩, by rw [hnames]; exact hchk.1.2⟩, ?_⟩
  intro pair hmem
  obtain ⟨k, hk, hpair⟩ := List.mem_iff_getElem.mp hmem
  simp only [List.length_zipIdx, List.length_map] at hk
  have hpairEq : pair = (normSeqFun p.funs[k], k) := by
    rw [← hpair]; simp [List.getElem_zipIdx]
  subst hpairEq
  have horig := hchk.2 (p.funs[k], k) (by rw [List.mem_iff_getElem]; exact ⟨k, by simp [hk], by simp⟩)
  unfold Wf.checkFun at horig ⊢; dsimp only [normSeqFun] at horig ⊢
  simp only [List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at horig ⊢
  refine ⟨⟨⟨horig.1.1.1, ?_⟩, ?_⟩, ?_⟩
  · intro lpair hlmem
    obtain ⟨j, hj, hlpair⟩ := List.mem_iff_getElem.mp hlmem
    simp only [List.length_zipIdx] at hj
    have hlEq : lpair = (p.funs[k].locals[j], j) := by
      rw [← hlpair]; simp [List.getElem_zipIdx]
    subst hlEq
    have hlorig := horig.1.1.2 (p.funs[k].locals[j], j) (by rw [List.mem_iff_getElem]; exact ⟨j, by simp [hj], by simp⟩)
    dsimp only at hlorig ⊢
    have ⟨_, hctxE, hroE⟩ := inferExpr_funs_irrel
      (w1 := { structs := p.structs, globals := p.globals, funs := (p.funs.map normSeqFun).take k,
               locals := p.funs[k].params ++ (p.funs[k].locals.take j).map (fun l => (l.name, l.ty)),
               hosts := p.hosts, ro := p.ro })
      (w2 := { structs := p.structs, globals := p.globals, funs := p.funs.take k,
               locals := p.funs[k].params ++ (p.funs[k].locals.take j).map (fun l => (l.name, l.ty)),
               hosts := p.hosts, ro := p.ro })
      rfl rfl rfl rfl
    rw [hctxE, hroE]
    exact hlorig
  · have hcs := normSeq_checkStmt
      (w1 := { structs := p.structs, globals := p.globals, funs := (p.funs.map normSeqFun).take k,
               locals := p.funs[k].params ++ p.funs[k].locals.map (fun l => (l.name, l.ty)),
               hosts := p.hosts, ro := p.ro })
      (w2 := { structs := p.structs, globals := p.globals, funs := p.funs.take k,
               locals := p.funs[k].params ++ p.funs[k].locals.map (fun l => (l.name, l.ty)),
               hosts := p.hosts, ro := p.ro })
      rfl rfl rfl rfl rfl (by rw [List.map_take]) p.funs[k].ret p.funs[k].body
    rw [hcs]
    exact horig.1.2
  · rw [normSeq_alwaysReturns]; exact horig.2

theorem normSeqAppend_stmtIdxOk (a c : Stmt) :
    CCompileProof.stmtIdxOk (normSeqAppend a c) =
      (CCompileProof.stmtIdxOk a && CCompileProof.stmtIdxOk c) := by
  induction a generalizing c with
  | seq a1 a2 ih1 ih2 =>
    simp only [normSeqAppend, CCompileProof.stmtIdxOk]
    rw [ih1, ih2, Bool.and_assoc]
  | _ => rfl

theorem normSeq_stmtIdxOk (s : Stmt) :
    CCompileProof.stmtIdxOk (normSeqStmt s) = CCompileProof.stmtIdxOk s := by
  induction s with
  | seq _ _ iha ihb => simp [normSeqStmt, normSeqAppend_stmtIdxOk, CCompileProof.stmtIdxOk, iha, ihb]
  | cond _ _ _ iha ihb => simp [normSeqStmt, CCompileProof.stmtIdxOk, iha, ihb]
  | forN _ _ _ ih | forW _ _ _ _ ih => simp [normSeqStmt, CCompileProof.stmtIdxOk, ih]
  | _ => rfl

theorem normSeqAppend_stmtLoopOk (a c : Stmt) :
    CCompileProof.stmtLoopOk (normSeqAppend a c) =
      (CCompileProof.stmtLoopOk a && CCompileProof.stmtLoopOk c) := by
  induction a generalizing c with
  | seq a1 a2 ih1 ih2 =>
    simp only [normSeqAppend, CCompileProof.stmtLoopOk]
    rw [ih1, ih2, Bool.and_assoc]
  | _ => rfl

theorem normSeq_stmtLoopOk (s : Stmt) :
    CCompileProof.stmtLoopOk (normSeqStmt s) = CCompileProof.stmtLoopOk s := by
  induction s with
  | seq _ _ iha ihb => simp [normSeqStmt, normSeqAppend_stmtLoopOk, CCompileProof.stmtLoopOk, iha, ihb]
  | cond _ _ _ iha ihb => simp [normSeqStmt, CCompileProof.stmtLoopOk, iha, ihb]
  | forN _ _ _ ih | forW _ _ _ _ ih =>
    simp [normSeqStmt, CCompileProof.stmtLoopOk, normSeq_assigns, ih]
  | _ => rfl

theorem normSeqAppend_stmtMayFreeU8 (u8tbl ftbl : List (Ident × Bool)) (a c : Stmt) :
    CCompileProof.stmtMayFreeU8 u8tbl ftbl (normSeqAppend a c) =
      (CCompileProof.stmtMayFreeU8 u8tbl ftbl a || CCompileProof.stmtMayFreeU8 u8tbl ftbl c) := by
  induction a generalizing c with
  | seq a1 a2 ih1 ih2 =>
    simp only [normSeqAppend, CCompileProof.stmtMayFreeU8]
    rw [ih1, ih2, Bool.or_assoc]
  | _ => rfl

theorem normSeq_stmtMayFreeU8 (u8tbl ftbl : List (Ident × Bool)) (s : Stmt) :
    CCompileProof.stmtMayFreeU8 u8tbl ftbl (normSeqStmt s) =
      CCompileProof.stmtMayFreeU8 u8tbl ftbl s := by
  induction s with
  | seq _ _ iha ihb =>
    simp [normSeqStmt, normSeqAppend_stmtMayFreeU8, CCompileProof.stmtMayFreeU8, iha, ihb]
  | cond _ _ _ iha ihb => simp [normSeqStmt, CCompileProof.stmtMayFreeU8, iha, ihb]
  | forN _ _ _ ih | forW _ _ _ _ ih => exact ih
  | _ => rfl

theorem normSeq_c17Ok {p : Program} (hok : CCompileProof.C17Ok p = true) :
    CCompileProof.C17Ok (normSeq p) = true := by
  unfold CCompileProof.C17Ok at hok ⊢
  simp only [Bool.and_eq_true] at hok ⊢
  have hwf' := normSeq_wf hok.1.1
  have hftbl : CCompileProof.buildFreeU8Tbl (normSeq p) = CCompileProof.buildFreeU8Tbl p := by
    unfold CCompileProof.buildFreeU8Tbl normSeq; dsimp only
    have hfold : ∀ (fs : List FunDef) (acc : List (Ident × Bool)),
        (fs.map normSeqFun).foldl
          (fun ftbl fd => ftbl ++ [(fd.name, CCompileProof.stmtMayFreeU8 (CCompileProof.buildU8ArrTbl p.structs) ftbl fd.body)]) acc =
        fs.foldl
          (fun ftbl fd => ftbl ++ [(fd.name, CCompileProof.stmtMayFreeU8 (CCompileProof.buildU8ArrTbl p.structs) ftbl fd.body)]) acc := by
      intro fs; induction fs with
      | nil => intro _; rfl
      | cons fd rest ih =>
        intro acc; simp only [List.map_cons, List.foldl_cons, normSeqFun, normSeq_stmtMayFreeU8]
        exact ih _
    exact hfold p.funs []
  have hfs : CCompileProof.freeSpanSafe (normSeq p) = CCompileProof.freeSpanSafe p := by
    unfold CCompileProof.freeSpanSafe
    rw [hftbl]
    simp only [normSeq, List.all_map, Function.comp_def]
    rfl
  refine ⟨⟨hwf', by rw [hfs]; exact hok.1.2⟩, ?_⟩
  simp only [normSeq, List.all_map, Function.comp_def, normSeqFun,
             normSeq_stmtLoopOk, normSeq_stmtIdxOk]
  exact hok.2

/-- **NORMALIZED ROUND-TRIP COROLLARY (`normSeq`)**: the printed C of `p` is byte-identical
to the printed C of `normSeq p`, parses back to `some (normSeq p)`, and `normSeq p` has
identical `CSubset` semantics (`normSeq_callAt`, `normSeq_callFun`), `wf`, and `C17Ok` to `p`. -/
theorem program2_print_normSeq_roundtrip {p : Program}
    (hwf : p.wf = true) (hpr : PrintableOk (normSeq p) = true) :
    Parse.program2 p.hosts (Parse.headerBody (Codegen.header p))
      (Parse.implBody p.structs (Codegen.impl p)) = some (normSeq p) := by
  rw [← normSeq_headerBody p, ← normSeq_implBody p.structs p]
  exact program2_print_roundtrip (p := normSeq p) (normSeq_wf hwf) hpr

-- Composition with `normU8Band`

theorem normSeqAppend_normU8Band (a c : Stmt) :
    normSeqAppend (normU8BandStmt a) (normU8BandStmt c) = normU8BandStmt (normSeqAppend a c) := by
  induction a generalizing c with
  | seq a1 a2 ih1 ih2 =>
    simp only [normU8BandStmt, normSeqAppend]
    rw [ih2, ih1]
  | ret o => cases o <;> rfl
  | _ => rfl

theorem normSeqStmt_normU8Band_comm (s : Stmt) :
    normSeqStmt (normU8BandStmt s) = normU8BandStmt (normSeqStmt s) := by
  induction s with
  | seq a b iha ihb =>
    simp only [normU8BandStmt, normSeqStmt, iha, ihb, normSeqAppend_normU8Band]
  | cond c a b iha ihb => simp [normU8BandStmt, normSeqStmt, iha, ihb]
  | forN x b body ih => simp [normU8BandStmt, normSeqStmt, ih]
  | forW x b g body ih => simp [normU8BandStmt, normSeqStmt, ih]
  | ret o => cases o <;> rfl
  | _ => rfl

theorem normSeqFun_normU8Band_comm (fd : FunDef) :
    normSeqFun (normU8BandFun fd) = normU8BandFun (normSeqFun fd) := by
  simp only [normSeqFun, normU8BandFun, normSeqStmt_normU8Band_comm]

/-- `normSeq` and `normU8Band` commute on any program. -/
theorem normSeq_normU8Band_comm (p : Program) :
    normSeq (normU8Band p) = normU8Band (normSeq p) := by
  simp only [normSeq, normU8Band, List.map_map, Function.comp_def, normSeqFun_normU8Band_comm]

/-- Combined print-parse normal form: right-associates `.seq` and normalizes `u8` band casts. -/
def normPrint (p : Program) : Program :=
  normSeq (normU8Band p)

theorem normPrint_callAt (p : Program) (d : Nat) (m : Mem) (f : Ident) (args : List Value) :
    Amcc.Logic.callAt (normPrint p) d m f args = Amcc.Logic.callAt p d m f args := by
  rw [normPrint, normSeq_callAt, normU8Band_callAt]

theorem normPrint_callFun (p : Program) (m : Mem) (f : Ident) (args : List Value) :
    callFun (normPrint p) m f args = callFun p m f args := by
  rw [normPrint, normSeq_callFun, normU8Band_callFun]

theorem normPrint_wf {p : Program} (hwf : p.wf = true) : (normPrint p).wf = true :=
  normSeq_wf (normU8Band_wf hwf)

theorem normPrint_c17Ok {p : Program} (hok : CCompileProof.C17Ok p = true) :
    CCompileProof.C17Ok (normPrint p) = true :=
  normSeq_c17Ok (normU8Band_c17Ok hok)

theorem normPrint_headerBody (p : Program) :
    Parse.headerBody (Codegen.header (normPrint p)) = Parse.headerBody (Codegen.header p) := by
  rw [normPrint, normSeq_headerBody, normU8Band_headerBody]

theorem normPrint_implBody (ss : List StructDef) (p : Program) :
    Parse.implBody ss (Codegen.impl (normPrint p)) = Parse.implBody ss (Codegen.impl p) := by
  rw [normPrint, normSeq_implBody, normU8Band_implBody]

/-- **COMBINED NORMALIZED ROUND-TRIP COROLLARY (`normPrint := normSeq ∘ normU8Band`)**. -/
theorem program2_print_normPrint_roundtrip {p : Program}
    (hwf : p.wf = true) (hpr : PrintableOk (normPrint p) = true) :
    Parse.program2 p.hosts (Parse.headerBody (Codegen.header p))
      (Parse.implBody p.structs (Codegen.impl p)) = some (normPrint p) := by
  rw [← normPrint_headerBody p, ← normPrint_implBody p.structs p]
  exact program2_print_roundtrip (p := normPrint p) (normPrint_wf hwf) hpr

end PrintParseProof
end Codegen
