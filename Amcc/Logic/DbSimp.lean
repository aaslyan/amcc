import Lean

/-! The simp set `db_simp`: a client's representation of its database block,
reduced through the client's own update functions (each keeps the block the
`db` argument points at). The tactic `db_rfl` (`Amcc/Logic/Basic.lean`)
uses it; a client tags its own lemmas `@[db_simp]`. -/

register_simp_attr db_simp
