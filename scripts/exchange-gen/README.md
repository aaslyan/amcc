# The exchange's printed data layer, as goldens

One file per function of the multi-asset exchange's `gen/DataLayer.lean`
(`dataLayer.funs`), printed by `Codegen.Print.funDef`, read at exchange
commit `caee8c5` (2026-10-25). Every file appears verbatim in the exchange's
shipped `engine/store_gen.c`.

The checks of the earlier exchange round's copies (`Amcc/Containers/*/Checks.lean`)
`include_str` them. That round's direction is retired (`docs/ROUND-1.md`): the
exchange will take amc's generated code, so byte-identity with these files is
no longer a requirement. `IList` and `OrdList` are folded into `Llist` and `Rbtree` and their goldens
are gone; the four `db_index_*` files remain for `Containers/HashIdx/Checks.lean`
and go with it when `Thash` is ported.
