# The exchange's printed data layer, as goldens

One file per function of the multi-asset exchange's `gen/DataLayer.lean`
(`dataLayer.funs`), printed by `Codegen.Print.funDef`, read at exchange
commit `caee8c5` (2026-10-25). Every file appears verbatim in the exchange's
shipped `engine/store_gen.c`.

A template moved here must print these bytes (`docs/EXCHANGE-ROUND.md`,
"Templates"); the checks `include_str` them. A deliberate change edits the
golden in the same commit and is listed in `docs/EXCHANGE-API.md`.
