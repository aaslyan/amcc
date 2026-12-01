# What is not proved

- **The region source.** Modelled as an oracle: it returns `NULL`, or new
  memory of at least the size asked, aligned to 16, disjoint from every
  region the heap has. Memory passed to `tlsf_add_region` directly carries
  the same promise from the caller.
- **The C compiler and the match between C and the Lean semantics.** The
  semantics is this project's own; tests build with gcc and clang at `-O0`
  and `-O2` under ASan/UBSan.
- **Pointer-to-integer conversion.** `(uintptr_t)p & (a - 1)` is assumed to
  give the address's low bits, with `uintptr_t(base + o) = uintptr_t(base) + o`
  (true on every flat-address LP64 target).
- **The typed layer** (`tlsf_new`, `POOL_DEFINE`) and the C++ wrapper in
  `compat/`: tests and sanitizers only.
- **Callers keep the preconditions:** free only live blocks and rows, once;
  one thread per heap.
- **Pool counts fit in 64 bits.** `pool_reserve` is proved for
  `(chunks + k + 1) · rows < 2^64`, and `pool_new_chunk` / `pool_alloc` for
  `chunks + 1 < 2^64`. No real address space can break this. It could be
  derived by having the source return memory below 2^64; that is not done.
- **Not refined:** `pool_setup` and `pool_avail` (a single call to
  `pool_avail_upto`, which is proved), and no top-level theorem joins the
  per-function results. The functions proved against the model are:
  `tlsf_init`, `tlsf_alloc` (with growth), `tlsf_free`, `tlsf_add_region`,
  `pool_alloc`, `pool_free`, `pool_new_chunk`, `pool_avail_upto`,
  `pool_reserve` and `pool_destroy`.
