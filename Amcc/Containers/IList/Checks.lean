import Amcc.Containers.IList.Template
import Amcc.Containers.IList.Proof
import Amcc.CSubset.Wf

/-!
# `IList`: the exchange's two lists, printed byte for byte

The multi-asset exchange's FIFO per level (parent the level row, with the
back pointer `q_lvl` and the visible total) and its stop list (parent the
database row), as `IList` layouts. Their printed C is compared with the
exchange's goldens (`scripts/exchange-gen/`, read verbatim from its shipped
`engine/store_gen.c`) by compiled `#guard`s.
-/

namespace Amcc.Containers.IList.Checks

open CSubset Codegen Amcc.Logic

/-- The FIFO of orders per price level. -/
def queue : Layout :=
  { elem := "me_ord", next := "q_next", prev := "q_prev", inl := "q_in",
    par := "me_lvl", parVar := "l", head := "q_head", tail := "q_tail", n := "q_n",
    back := some "q_lvl", agg := some ("total", "visible_qty"),
    insertName := "db_q_insert_tail", removeName := "db_q_remove", setValName := "db_o_set_visible" }

/-- The stop orders, headed on the database. -/
def stops : Layout :=
  { elem := "me_ord", next := "s_next", prev := "s_prev", inl := "s_in",
    par := "me_db", parVar := "db", head := "stops_head", tail := "stops_tail", n := "stops_n",
    insertName := "db_stop_insert_tail", removeName := "db_stop_remove" }

#guard Print.funDef queue.insertFn == include_str "../../../scripts/exchange-gen/db_q_insert_tail.c"
#guard Print.funDef queue.removeFn == include_str "../../../scripts/exchange-gen/db_q_remove.c"
#guard queue.funs.map Print.funDef ==
  [include_str "../../../scripts/exchange-gen/db_q_insert_tail.c",
   include_str "../../../scripts/exchange-gen/db_q_remove.c",
   include_str "../../../scripts/exchange-gen/db_o_set_visible.c"]
#guard stops.funs.map Print.funDef ==
  [include_str "../../../scripts/exchange-gen/db_stop_insert_tail.c",
   include_str "../../../scripts/exchange-gen/db_stop_remove.c"]

/-- Both layouts are usable (distinct fields, a parent parameter that is not
one of the template's names).

checked by: `lake build` -/
example : queue.Valid ∧ stops.Valid := by decide

/-- Every field the stop list writes is outside what a queue reads, and the
other way round: the two lists share rows, never fields. -/
theorem queue_stops_fields_disjoint :
    ∀ f, f ∈ stops.allFields → f ∉ queue.listFields := by decide

/-- **One row in two lists.** Inserting an order into the stop list keeps
every level's queue: `Lens.frame_disjoint`, with the stop list's writes
(its fields of the order, the database and the old tail) disjoint from what
the queue reads (the queue's fields of the level and its orders). -/
theorem stopInsert_keeps_queue {p : Program} (hlk : lookupFun p stops.insertName = .ok stops.insertFn)
    {m : Mem} (hfr : m.Fresh) {db o l : H} {sts qs : List H}
    (hs : stops.Rep m db sts) (hq : queue.Rep m l qs) (hno : o ∉ sts) (hk : ∃ k, stops.EncE m o k)
    (d : Nat) :
    ∃ m', callAt p d m stops.insertName [encP (some db), encP (some o)] = .ok (m', none) ∧
      stops.Rep m' db (sts ++ [o]) ∧ queue.Rep m' l qs := by
  obtain ⟨m', hc, hs', hw, -, -⟩ := Layout.rep_insert (Layout.Valid.distinct (by decide)) hlk hs hno hk
    (fun _ e => by cases e) (fun _ _ e => by cases e) d
  refine ⟨m', hc, hs', Lens.frame_disjoint hw (Layout.rep_reads l qs) ?_ ?_ (fun _ h => h.elim)
    hq⟩
  · refine ⟨fun b f h1 h2 => queue_stops_fields_disjoint f h1.2 h2.2, fun _ h => h.elim,
      fun _ _ h => h.elim, fun _ _ h => h.elim⟩
  · intro b f hbf
    rcases hbf.1 with rfl | hb
    · exact (hq.lt hfr).1
    · exact (hq.lt hfr).2 b hb

end Amcc.Containers.IList.Checks
