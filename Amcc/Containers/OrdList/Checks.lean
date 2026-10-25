import Amcc.Containers.OrdList.Template
import Amcc.Containers.OrdList.Proof

/-!
# `OrdList`: the exchange's two sides, printed byte for byte

The multi-asset exchange's bids and asks: one layout, computed from the
side (its names, and the direction `wantSucc = (s = sell)`), never chosen by
a branch. Their printed C is compared with the exchange's goldens
(`scripts/exchange-gen/`, read verbatim from its shipped
`engine/store_gen.c`) by compiled `#guard`s.
-/

namespace Amcc.Containers.OrdList.Checks

open CSubset Codegen

/-- A side of the book, as the exchange has it. -/
inductive Side where
  | buy
  | sell
  deriving DecidableEq, Repr

/-- The side's name in the printed C. -/
def Side.name : Side → String
  | .buy => "bids"
  | .sell => "asks"

/-- **The side layout**, a function of the side: names from `s.name`, and
the direction from one comparison (a sell side runs by ascending price). -/
def side (s : Side) : Layout :=
  { pfx := s!"db_{s.name}", elem := "me_lvl", par := "me_db",
    root := s!"{s.name}_root", cnt := s!"{s.name}_n", head := s!"{s.name}_head", tail := s!"{s.name}_tail",
    key := "price", left := "t_left", right := "t_right", parent := "t_parent", red := "t_red",
    next := "side_next", prev := "side_prev", inl := "side_in",
    wantSucc := decide (s = .sell) }

/-- The exchange's order of a side's functions. -/
def goldNames (s : Side) : List String :=
  ["rot_left", "rot_right", "ins_fix", "place", "transplant", "min", "del_fix", "tree_remove",
   "find", "insert", "remove"].map (fun n => s!"db_{s.name}_{n}")

#guard (side .buy).allFuns.map (·.name) == goldNames .buy
#guard (side .sell).allFuns.map (·.name) == goldNames .sell

#guard (side .buy).allFuns.map Print.funDef ==
  [include_str "../../../scripts/exchange-gen/db_bids_rot_left.c",
   include_str "../../../scripts/exchange-gen/db_bids_rot_right.c",
   include_str "../../../scripts/exchange-gen/db_bids_ins_fix.c",
   include_str "../../../scripts/exchange-gen/db_bids_place.c",
   include_str "../../../scripts/exchange-gen/db_bids_transplant.c",
   include_str "../../../scripts/exchange-gen/db_bids_min.c",
   include_str "../../../scripts/exchange-gen/db_bids_del_fix.c",
   include_str "../../../scripts/exchange-gen/db_bids_tree_remove.c",
   include_str "../../../scripts/exchange-gen/db_bids_find.c",
   include_str "../../../scripts/exchange-gen/db_bids_insert.c",
   include_str "../../../scripts/exchange-gen/db_bids_remove.c"]

#guard (side .sell).allFuns.map Print.funDef ==
  [include_str "../../../scripts/exchange-gen/db_asks_rot_left.c",
   include_str "../../../scripts/exchange-gen/db_asks_rot_right.c",
   include_str "../../../scripts/exchange-gen/db_asks_ins_fix.c",
   include_str "../../../scripts/exchange-gen/db_asks_place.c",
   include_str "../../../scripts/exchange-gen/db_asks_transplant.c",
   include_str "../../../scripts/exchange-gen/db_asks_min.c",
   include_str "../../../scripts/exchange-gen/db_asks_del_fix.c",
   include_str "../../../scripts/exchange-gen/db_asks_tree_remove.c",
   include_str "../../../scripts/exchange-gen/db_asks_find.c",
   include_str "../../../scripts/exchange-gen/db_asks_insert.c",
   include_str "../../../scripts/exchange-gen/db_asks_remove.c"]

/-- Both sides' layouts are usable: their twelve fields are distinct.

checked by: `lake build` -/
example : (side .buy).Valid ∧ (side .sell).Valid := by decide

end Amcc.Containers.OrdList.Checks
