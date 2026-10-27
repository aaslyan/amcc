import Amcc.Generated.ManySpecs
import Amcc.View.Triple

/-! # `many`: the database view (hand-written prototype of the generated file) -/

namespace Generated.many

open CSubset Amcc.Gen Amcc.View

def ixc : Fin 2 → FieldCtx
  | ⟨0, _⟩ => ctx_Book_zd_ord
  | ⟨_ + 1, _⟩ => ctx_Book_rb_ord

def ixv : (k : Fin 2) → VIx program (ixc k)
  | ⟨0, _⟩ => llistV ctx_Book_zd_ord program Book_zd_ord_valid Book_zd_ord_lk_Insert Book_zd_ord_lk_Remove
  | ⟨_ + 1, _⟩ => rbtreeV tr_Book_rb_ord program Book_rb_ord_valid Book_rb_ord_names Book_rb_ord_lk_InsertImpl
      Book_rb_ord_lk_Insert Book_rb_ord_lk_RemoveImpl Book_rb_ord_lk_Remove

def u64N : Value → Nat
  | .u64 x => x.toNat
  | _ => 0

def view : VSch program where
  g := "g_Venue"
  np := 2
  pool := fun t => if t.val = 0 then ctx_Venue_book_pool else ctx_Venue_ord_pool
  structs := structs
  ni := 2
  ixc := ixc
  ix := ixv
  own := fun _ => .rows 0
  elem := fun _ => 1
  keyF := fun k => if k.val = 0 then none else some "px"
  keyN := fun _ => u64N
  rootVals := []
  rowVals := fun t => if t.val = 0 then ["id"] else ["id", "px", "p_book"]
  inls := fun _ => []
  inlVals := fun _ _ => []

theorem view_names : view.NamesOk := view.namesOk_of (by decide)

/-- The pools and indexes, by name. -/
def tBook : Fin view.np := ⟨0, by decide⟩
def tOrd : Fin view.np := ⟨1, by decide⟩
def iZdOrd : Fin view.ni := ⟨0, by decide⟩
def iRbOrd : Fin view.ni := ⟨1, by decide⟩

/-- A client's block: put order `o` at the end of book `b`'s list, and point it at the book. -/
def push : List Stmt := [call "Book_zd_ord_Insert" [rv "b", rv "o"], set (fx "o" "p_book") (rv "b")]

open Amcc.Exec Amcc.Logic in
/-- **The acceptance shape**: proved from the view's rules alone; no memory, no paths. -/
theorem push_spec {s : State view.np view.ni} {bk o d : Nat} {loc : Env}
    (hbk : bk ∈ s.live tBook) (ho : o ∈ s.live tOrd) (hout : ∀ x, o ∉ s.ix iZdOrd x)
    (hlen : (s.ix iZdOrd (.row bk)).length + 3 < 2 ^ 29)
    (hb : loc.get? "b" = some (.ptr (Tpool.rowP bk))) (ho' : loc.get? "o" = some (.ptr (Tpool.rowP o))) :
    view.VEx (cl program (d + 0 + 1)) push s loc (fun s' _ _ =>
      s' = (s.setIx iZdOrd (.row bk) (s.ix iZdOrd (.row bk) ++ [o])).setVal (.row o) "p_book" (.ptr (Tpool.rowP bk))) := by
  refine vex_insert view_names (k := iZdOrd) (o := .row bk) (b := o) ⟨bk, hbk, rfl⟩ ho hout (fun _ _ => trivial) hlen
    rfl (fun _ => args2 (ev_var hb) (ev_var ho')) ?_
  refine vex_set view_names (y := .row o) ho' ⟨tOrd, ho, by decide⟩
    (view.fieldFree_of (by decide)) (fun _ => ev_var hb) ?_
  exact vex_nil rfl

end Generated.many


