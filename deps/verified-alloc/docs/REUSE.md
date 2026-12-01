# Reuse

This project depends on nothing. Others depend on it.

## Releases

| Version | Tag | Contents |
|---|---|---|
| 0.1.0 | `v0.1.0` | TLSF heap and pool: laws, model, `alloc.h`, refinement |

What 0.1.0 proves and assumes is in `docs/TRUSTED.md`. In short:
- `alloc.h`'s heap functions and the pool's `pool_alloc`, `pool_free`,
  `pool_new_chunk`, `pool_avail_upto`, `pool_reserve` and `pool_destroy`
  refine the model, which meets every law;
- `pool_setup` and `pool_avail` are not refined;
- the pool's counts are assumed to fit in 64 bits.

## How another project uses it

- **C:** copy `alloc.h` from the tag and supply the region-source
  function (for example `malloc`). The C++ wrapper is in `compat/`.
- **Lean:** require the package at the tag, with the same toolchain
  (`leanprover/lean4:v4.26.0`):

  ```toml
  [[require]]
  name = "valloc"
  path = "../verified-alloc"   # or: git = "<url>", rev = "v0.1.0"
  ```

  Then `import Valloc.Contract` and `import Valloc.Instances` and cite the
  laws. A user's proofs take a `[Heap H]` or `[Pool P H]` instance and never
  open the model or the C semantics.

## First user: the multi-asset exchange

`~/universal/multi-asset-exchange`. Its Lean package is `spec/`, with
toolchain `leanprover/lean4:v4.26.0`. Use the same toolchain so it can
require this package directly.

- Its `spec/Mem/Contract.lean` is where these laws came from. Once this
  package is released, that file becomes an import plus re-exports, so the
  exchange's statements keep their text.
- Its runtime grows its row pools with `malloc` today, and will switch to
  `alloc.h`.
- That integration happens in the exchange's repository, under its rules.
  Nothing here should know about the exchange.

## Keep the hand-off cheap

- Namespace `Valloc`.
- `Valloc.Contract` and `Valloc.Instances` are small and import nothing
  heavy. The refinement proofs live in modules users don't import, so a
  user's build grows by seconds, not minutes. Measured for 0.1.0 from a
  clean checkout: the two modules and the model they need (17 modules, no
  C semantics, no refinement) build in about 6 s on the laptop.
