import Amcc.Containers.HashIdx.Template
import Amcc.Containers.HashIdx.Proof

/-!
# `HashIdx`: the exchange's order index, printed byte for byte

The multi-asset exchange's index of orders by id, as a `HashIdx` layout,
compared with its goldens (`scripts/exchange-gen/`).
-/

namespace Amcc.Containers.HashIdx.Checks

open CSubset Codegen

/-- The order index. -/
def orderIndex : Layout :=
  { pfx := "db_index", elem := "me_ord", par := "me_db", key := "id", hash := "ix_hash", inl := "h_in",
    tab := "ix_tab", mask := "ix_mask", n := "index_n", tabLen := 2147483648 }

#guard orderIndex.funs.map Print.funDef ==
  [include_str "../../../scripts/exchange-gen/db_index_find.c",
   include_str "../../../scripts/exchange-gen/db_index_slot.c",
   include_str "../../../scripts/exchange-gen/db_index_insert.c",
   include_str "../../../scripts/exchange-gen/db_index_remove.c"]

/-- The order index's layout is usable.

checked by: `lake build` -/
example : orderIndex.Valid := by decide

end Amcc.Containers.HashIdx.Checks
