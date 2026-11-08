import Amcc.Gen.Basic

/-!
# `Charset`: a set of characters, matched by range tests (card `tier4`)

`amc`'s `Charset` field (`cpp/amc/charset.cpp`) names a set of characters
(`dmmeta.charset expr`, read as `Dmmeta.charsetRuns` says) and generates
`bool <f>Q(u32 ch)`. With `calc:Y` that function tests each maximal run of
the set's bitmap (`ret |= ch == c` or `ret |= (ch - lo) < n`); with `calc:N`
it reads a 256-bit table kept in the database (`ch_GetBit`), filled by an
`Init`. AMCC always emits the tests, one per run the expression writes, as a
disjunction (`lo <= ch && ch <= hi`, or `ch == c` for one character): the
same answer for every `ch`, no table and no `Init`, and no unsigned
wrap-around to reason about. The function takes no parent and is named
`<Owner>_<f>_Match`.
-/

namespace Amcc.Gen.Charset

open CSubset Amcc.Gen

/-- One run's test on `ch`. -/
def test (r : Nat × Nat) : Expr :=
  if r.1 = r.2 then eq (rv "ch") (u32l r.1) else land (le (u32l r.1) (rv "ch")) (le (rv "ch") (u32l r.2))

/-- Whether `ch` is in one of the runs. -/
def anyE : List (Nat × Nat) → Expr
  | [] => bl false
  | r :: rs => lor (test r) (anyE rs)

variable (c : FieldCtx) (rs : List (Nat × Nat))

/-- `bool Match(u32 ch)`. -/
def matchDef : FunDef :=
  c.fnR "Match" [("ch", .scalar .u32)] (some (.scalar .bool)) [] [ret (anyE rs)]

def emit : Emit where
  ownerFields := []
  elemFields := []
  funs := [matchDef c rs]

end Amcc.Gen.Charset
