# Working rules

- **Commits:** plain messages. No co-author trailers and no reference to
  Claude or AI.
- **`reference/` is read-only.** Never edit it.
- **No `sorry`, `admit` or `native_decide`.** Standard axioms only, checked
  by script.
- **Statements are stable.** A change to a law or headline theorem is a
  decision: record it in `docs/CONTRACT.md` with the reason, and update
  `docs/fingerprints.txt`.
- **Profiling:** gprof only.
- **Machines:**
  - `server` is Linux, the build machine: `export PATH=$HOME/.elan/bin:$PATH`.
  - `mini` is a Mac mini M5 Pro, for benchmarks:
    `export PATH=$HOME/.elan/bin:/opt/homebrew/bin:$PATH`.
  - Full Lean builds run on the server. Seed a new checkout's `.lake` by
    copying an existing one, and never `rsync --delete` over `.lake`.
- **Agents:** at most about two in parallel, with no overlapping files. No
  long polling or wait loops; run builds in the foreground or check once.
- **Updates:** short and plain. Decide minor things and record them; ask
  only when a decision weakens a proved statement, changes behaviour, costs
  real performance, or touches someone else's files.
- **C style** follows the basis (`reference/tlsf-allocator`):
  single-entry/single-exit and explicit casts.
