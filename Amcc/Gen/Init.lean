import Amcc.Gen.Basic

/-!
# `Ctype.Init`: a ctype's defaults (card `t6a`)

`amc` gives every ctype an `Init` (`cpp/amc/ctype.cpp`, `tfunc_Ctype_Init`)
that its constructor calls: each field's own `Init`, which for a `Val` is
`parent.f = dflt`. AMCC's rows start cleared (`amcc_alloc` zeroes them, the
pools clear a reused row) and every allocation theorem says so; that is
unchanged. A ctype with a field whose `dmmeta.field dflt:` is not zero gets
instead an explicit

* `void <C>_Init(C *parent)` (under the root: `<Root>_Init()`), writing each
  such field's default, in declaration order,

which the client calls after `Alloc`. The fields are scalar `Val`s (`u8`,
`u32`, `u64`, `bool`); a zero default writes nothing, since the row already
holds it.
-/

namespace Amcc.Gen.Init

open CSubset Amcc.Gen

/-- One ctype's `Init`: the owner (`c.fld` unused) and its non-zero defaults,
each a field, its type and its value. -/
structure In where
  c : FieldCtx
  fs : List (Ident × ScalarTy × Nat)
  deriving Repr, Inhabited, DecidableEq

variable (q : In)

/-- `<C>_Init`. -/
def In.name : Ident := s!"{q.c.owner}_Init"

/-- The body: `parent->f = dflt;` per field. -/
def body : List Stmt := q.fs.map (fun (f, t, n) => set (fx "parent" f) (litOf t n))

/-- `void Init()`. -/
def initDef : FunDef := { q.c.fnP "Init" [] none [] (body q) with name := q.name }

end Amcc.Gen.Init
