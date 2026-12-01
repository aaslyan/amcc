import Amcc.Generated.ManyView

/-!
# Round 3's acceptance shape, on `many.ssim`

A client's block, two statements: append order `o` to book `b`'s list (the
generated `Book_zd_ord_Insert`) and point the order at the book. Its proof
uses the view's rules only: no memory, no path, no frame.
-/

namespace Generated.many

open CSubset Amcc.Gen Amcc.View Amcc.Exec Amcc.Logic

/-- The client's block. -/
def push : List Stmt := [call "Book_zd_ord_Insert" [rv "b", rv "o"], set (fx "o" "p_book") (rv "b")]

theorem push_spec {s : State view.np view.ni} {bk o d : Nat} {loc : Env}
    (hbk : bk ∈ s.live p_Book (.glob view.g)) (ho : o ∈ s.live p_Ord (.glob view.g)) (hout : ∀ x, o ∉ s.ix i_Book_zd_ord x)
    (hlen : (s.ix i_Book_zd_ord (.row bk)).length + 3 < 2 ^ 29)
    (hb : loc.get? "b" = some (.ptr (Tpool.rowP bk))) (ho' : loc.get? "o" = some (.ptr (Tpool.rowP o))) :
    view.VEx program (cl program (d + 0 + 1)) push s loc (fun s' _ _ =>
      s' = (s.setIx i_Book_zd_ord (.row bk) (s.ix i_Book_zd_ord (.row bk) ++ [o])).setVal (.row o) "p_book"
        (.ptr (Tpool.rowP bk))) := by
  refine vex_insert view_names ⟨rfl, fun _ _ h => h⟩ (k := i_Book_zd_ord) (o := .row bk) (b := o) ⟨bk, hbk, rfl⟩ ho hout
    (fun _ _ => trivial) hlen (Or.inr ⟨_, rfl, by omega⟩) rfl (vargs_cons (veval_var hb) (vargs_cons (veval_var ho') vargs_nil)) ?_
  refine vex_set view_names (y := .row o) ho' ⟨p_Ord, ho, by decide⟩ (view.fieldFree_of (by decide))
    (veval_var hb) ?_
  exact vex_nil rfl

end Generated.many
