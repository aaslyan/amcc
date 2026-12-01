#!/usr/bin/env bash
# Differential smoke test: the printed C, compiled by a real C compiler,
# must answer the ArrayTableChecks call sequences exactly as the Lean
# semantics does. This is the check `lake build` cannot run (it needs a C
# toolchain), and it is the entire empirical link between `execStmt` and
# the C the generator ships.
#
# Three things are checked per template:
#   1. single-file mode  — one translation unit, compiled with its driver
#   2. split mode        — <name>_gen.c compiled with -I on the header dir
#   3. header-alone      — a translation unit that includes ONLY the header,
#                          which is what makes the header a usable interface
#                          rather than a fragment of the implementation
# All three pass -Wall -Wextra -Werror. Modes 1 and 2 must produce byte-identical
# output, and both must match the transcribed expectations.
#
# The split files are also diffed against the goldens under scripts/gen/, so a
# change in the emitted layout shows up as a reviewable diff rather than as
# nothing at all.
set -euo pipefail
cd "$(dirname "$0")/.."

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

CFLAGS=(-std=c11 -Wall -Wextra -Werror)

lake build amcc >/dev/null

# --- the split output, once, for every template ------------------------------
lake exe amcc all --out "$tmp/gen" 2>/dev/null
diff -r scripts/gen "$tmp/gen"
echo "smoke: gen    OK — the split output matches the goldens under scripts/gen"

# check <name>: run the single-file build, the split build and the header-alone
# build, and diff every answer against the transcribed expectations.
check() {
  local name="$1" driver="$2" expected="$3" blurb="$4"

  # 1. single file, on stdout — the original mode
  lake exe amcc "$name" > "$tmp/$name.c"
  cc "${CFLAGS[@]}" -o "$tmp/${name}_one" "$tmp/$name.c" "$driver"
  "$tmp/${name}_one" > "$tmp/${name}_one.txt"
  diff "$expected" "$tmp/${name}_one.txt"

  # 2. the split build: the .c includes the .h, found via -I
  cc "${CFLAGS[@]}" -I"$tmp/gen" -o "$tmp/${name}_split" \
    "$tmp/gen/${name}_gen.c" "$driver"
  "$tmp/${name}_split" > "$tmp/${name}_split.txt"
  diff "$expected" "$tmp/${name}_split.txt"

  # ...and the two modes must agree with each other, not merely each with the
  # expectations, so a change that broke both identically still shows up above.
  diff "$tmp/${name}_one.txt" "$tmp/${name}_split.txt"

  # 3. the header alone: nothing but the #include, compiled to an object.
  printf '#include "%s_gen.h"\n' "$name" > "$tmp/${name}_hdr_only.c"
  cc "${CFLAGS[@]}" -I"$tmp/gen" -c -o "$tmp/${name}_hdr_only.o" \
    "$tmp/${name}_hdr_only.c"

  echo "smoke: ${name} OK — $blurb"
}

check orders scripts/orders_driver.c scripts/orders_expected.txt \
  "compiled C agrees with the Lean semantics; header stands alone"
check pool scripts/pool_driver.c scripts/pool_expected.txt \
  "allocation, reuse and exhaustion behave as proved; header stands alone"
check upptr scripts/upptr_driver.c scripts/upptr_expected.txt \
  "read-back and frame hold in the compiled C; header stands alone"
# Keys 1, 9 and 17 collide, so the chain cases are real.

# The dead byte `ch[N]` is checked too: `Add` guards on `< N` against an array
# of `N + 1`, so the last element is out of its reach and stays whatever the
# driver put there before `Init`.
check smallstr scripts/smallstr_driver.c scripts/smallstr_expected.txt \
  "rpascal Init/N/Max/Add behave as stated, and ch[N] stays dead; header stands alone"

# --- the schemas that used to break the generator ---------------------------
# An element ctype with a record-typed field, and a ctype indexing itself. Both
# are accepted by Dmmeta.check and both used to emit a program CSubset.Wf.check
# rejects; there is no driver for them, so what is checked is that the emitted
# C compiles and that the header stands alone.

# --- the ssim front end ------------------------------------------------------
# Two diffs per schema, and both are needed.
#
#   1. text -> Db -> text must be the identity, or the reader is dropping
#      something the printer cannot invent back.
#   2. the checked-in text must be what the *built-in* schema prints to. Without
#      this the round trip only says the reader and the printer agree with each
#      other; with it, the file on disk is the schema the templates are proved
#      about.
for name in pool upptr smallstr; do
  lake exe amcc --ssim "scripts/ssim/$name.ssim" > "$tmp/$name.ssim"
  diff "scripts/ssim/$name.ssim" "$tmp/$name.ssim"
  lake exe amcc --ssim-of "$name" > "$tmp/$name.of.ssim"
  diff "scripts/ssim/$name.ssim" "$tmp/$name.of.ssim"
done
echo "smoke: ssim   OK — the front end round-trips, and reads the proved schemas"

# --- a whole schema: generate, compile, parse back ----------------------------
# docs/METHODOLOGY.md §1 and §6. The generated pair must compile on its own and
# with only the header, and the files on disk must parse back to the term the
# generator built (the printer is trusted; this check is what shrinks that).
for spec in scripts/ssim/round1.ssim scripts/ssim/wide.ssim scripts/ssim/many.ssim; do
  stem="$(basename "$spec" .ssim)"
  lake exe amcc --ssim "$spec" > "$tmp/$stem.rt1.ssim"
  lake exe amcc --ssim "$tmp/$stem.rt1.ssim" > "$tmp/$stem.rt2.ssim"
  diff "$tmp/$stem.rt1.ssim" "$tmp/$stem.rt2.ssim"
  lake exe amcc --ssim "$spec" --out "$tmp/s_$stem" 2>/dev/null
  cc "${CFLAGS[@]}" -O2 -Iruntime -I"$tmp/s_$stem" -c -o "$tmp/$stem.o" "$tmp/s_$stem/${stem}_gen.c"
  printf '#include "%s_gen.h"\n' "$stem" > "$tmp/${stem}_hdr_only.c"
  cc "${CFLAGS[@]}" -Iruntime -I"$tmp/s_$stem" -c -o "$tmp/${stem}_hdr_only.o" "$tmp/${stem}_hdr_only.c"
  lake exe amcc --parse-back "$spec" "$tmp/s_$stem" 2>/dev/null
  # the Lean file lake build checks is the one the generator writes
  mod="$(echo "${stem:0:1}" | tr a-z A-Z)${stem:1}"
  # the Lean files lake build checks are the ones the generator writes
  for f in "$tmp/s_$stem"/*.lean; do diff "$f" "Amcc/Generated/$(basename "$f")"; done
  for f in Amcc/Generated/${mod}.lean Amcc/Generated/${mod}Spec*.lean Amcc/Generated/${mod}Check.lean; do
    [ -f "$tmp/s_$stem/$(basename "$f")" ] || { echo "smoke: $f is not generated any more"; exit 1; }
  done
  # the program in them is the generator's (the slow re-run, kept out of lake build)
  lake build "Amcc.Generated.${mod}Specs" >/dev/null
  lake env lean "Amcc/Generated/${mod}Check.lean"
  echo "smoke: $stem OK — reads and round-trips; generated C compiles, header alone too; parses back to the term; its Lean files are the checked-in ones and their program the generator's"
done

# --- two-unit runtime allocator test under AddressSanitizer -------------------
# Verifies that runtime/amcc_alloc.h + runtime/amcc_region.c share exactly one
# program-wide allocator state (`amcc_g`) across translation units: unit A
# allocates a row and an array, unit B verifies the shared state/counters and
# frees both, then re-allocates from unit B and observes reuse of the same pool
# slot and heap without UB or ASan errors.
cat > "$tmp/tu_alloc.c" << 'EOF'
#include <assert.h>
#include <stdint.h>
#include "amcc_alloc.h"

struct test_row {
  uint64_t a;
  uint64_t b;
  uint64_t c;
};

struct alloc_obs {
  void *state_addr;
  void *pool_addr;
  unsigned npools;
  struct test_row *row;
  uint64_t *arr;
};

void tu_do_alloc(struct alloc_obs *out) {
  struct test_row *r = (struct test_row *)amcc_alloc(sizeof(struct test_row));
  uint64_t *arr = (uint64_t *)amcc_alloc_n(16u, sizeof(uint64_t));
  assert(r != NULL && arr != NULL);
  assert(r->a == 0 && r->b == 0 && r->c == 0);
  for (size_t i = 0; i < 16u; i++) assert(arr[i] == 0);
  r->a = 0x1122334455667788ull;
  r->b = 0x99aabbccddeeff00ull;
  r->c = 42ull;
  arr[0] = 0xdeadbeefull;
  arr[15] = 0xcafebabeull;
  out->state_addr = (void *)&amcc_g;
  out->pool_addr = (void *)amcc_g.fast[sizeof(struct test_row) >> 3];
  out->npools = amcc_g.npools;
  out->row = r;
  out->arr = arr;
}
EOF

cat > "$tmp/tu_free.c" << 'EOF'
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include "amcc_alloc.h"

struct test_row {
  uint64_t a;
  uint64_t b;
  uint64_t c;
};

struct alloc_obs {
  void *state_addr;
  void *pool_addr;
  unsigned npools;
  struct test_row *row;
  uint64_t *arr;
};

void tu_do_alloc(struct alloc_obs *out);

int main(void) {
  struct alloc_obs obs;
  tu_do_alloc(&obs);

  /* Both translation units observe the exact same amcc_g, pool, and counter. */
  assert(obs.state_addr == (void *)&amcc_g);
  assert(amcc_g.ready == 1);
  assert(obs.npools == 1u && amcc_g.npools == 1u);
  assert(obs.pool_addr != NULL);
  assert(obs.pool_addr == (void *)amcc_g.fast[sizeof(struct test_row) >> 3]);
  assert(obs.row->a == 0x1122334455667788ull && obs.row->c == 42ull);
  assert(obs.arr[0] == 0xdeadbeefull && obs.arr[15] == 0xcafebabeull);

  /* Free in unit B the row and array allocated in unit A. */
  struct test_row *orig_row = obs.row;
  amcc_free(obs.row, sizeof(struct test_row));
  amcc_free_n(obs.arr);

  /* Re-allocate in unit B: must pop the same pool slot (zeroed) from the same heap. */
  struct test_row *r2 = (struct test_row *)amcc_alloc(sizeof(struct test_row));
  assert(r2 == orig_row);
  assert(r2->a == 0 && r2->b == 0 && r2->c == 0);
  assert(amcc_g.npools == 1u);
  uint64_t *arr2 = (uint64_t *)amcc_alloc_n(16u, sizeof(uint64_t));
  assert(arr2 != NULL && arr2[0] == 0 && arr2[15] == 0);
  amcc_free(r2, sizeof(struct test_row));
  amcc_free_n(arr2);
  return 0;
}
EOF

SAN_FLAGS=(-std=c17 -g -O1 -Wall -Wextra -Werror -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer)
cc "${SAN_FLAGS[@]}" -Iruntime -c -o "$tmp/tu_alloc.o" "$tmp/tu_alloc.c"
cc "${SAN_FLAGS[@]}" -Iruntime -c -o "$tmp/tu_free.o" "$tmp/tu_free.c"
cc "${SAN_FLAGS[@]}" -Iruntime -c -o "$tmp/amcc_region.o" runtime/amcc_region.c
cc "${SAN_FLAGS[@]}" -o "$tmp/multi_tu_test" "$tmp/tu_alloc.o" "$tmp/tu_free.o" "$tmp/amcc_region.o"
"$tmp/multi_tu_test"
echo "smoke: alloc  OK — two-unit alloc/free shares one amcc_g state, pool, and heap under ASan/UBSan"
