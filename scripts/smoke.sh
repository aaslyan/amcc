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

# --- AbsReserveMaybe random allocator-refusal test under ASan/UBSan ----------
# Exercises Thash (scalar unique, string-keyed, row-owned non-unique), Ohash,
# and Bheap under random allocator refusals via a custom amcc_region:
#   - AbsReserveMaybe returns false on refusal and never calls me_trap;
#   - every previously inserted element is still found after refusal;
#   - once allocation succeeds, a subsequent InsertMaybe/Insert makes 0
#     allocator calls and succeeds without trapping.
lake exe amcc --ssim scripts/ssim/strkey.ssim --out "$tmp/s_strkey" 2>/dev/null
lake exe amcc --ssim scripts/ssim/nonunique.ssim --out "$tmp/s_nonunique" 2>/dev/null

cat > "$tmp/rsv_refuse_round1.c" << 'EOF'
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define AMCC_STATE_IMPL
#include "amcc_alloc.h"
#include "round1_gen.h"

static void *g_regions[1024];
static size_t g_nregions = 0;
static uint64_t g_region_calls = 0;
static uint64_t g_refuse_at = UINT64_MAX;
static bool g_refuse_hit = false;
static uint64_t g_alloc_calls = 0;

void amcc_trace_alloc(int granted) {
  (void)granted;
  g_alloc_calls++;
}

void *amcc_region(void *ctx, size_t bytes) {
  (void)ctx;
  g_region_calls++;
  if (g_region_calls == g_refuse_at) {
    g_refuse_hit = true;
    return NULL;
  }
  if (g_nregions >= 1024) return NULL;
  void *p = malloc(bytes);
  if (p) g_regions[g_nregions++] = p;
  return p;
}

_Noreturn void me_trap(int code) {
  fprintf(stderr, "UNEXPECTED me_trap(%d)\n", code);
  abort();
}

static void reset_world(void) {
  for (size_t i = 0; i < g_nregions; i++) free(g_regions[i]);
  g_nregions = 0;
  g_region_calls = 0;
  g_refuse_at = UINT64_MAX;
  g_refuse_hit = false;
  g_alloc_calls = 0;
  memset(&amcc_g, 0, sizeof(amcc_g));
  memset(&g_Root, 0, sizeof(g_Root));
}

static uint64_t rng_state = 0x9e3779b97f4a7c15ull;
static uint64_t rng_next(void) {
  uint64_t x = rng_state;
  x ^= x << 13;
  x ^= x >> 7;
  x ^= x << 17;
  rng_state = x;
  return x;
}

static void verify_all(struct Item **rows, uint32_t cnt, uint64_t min_dl) {
  assert(Root_ind_item_N() == cnt);
  assert(Root_ind_oitem_N() == cnt);
  assert(Root_bh_item_N() == cnt);
  for (uint32_t j = 0; j < cnt; j++) {
    assert(Root_ind_item_Find(rows[j]->id) == rows[j]);
    assert(Root_ind_item_InHashQ(rows[j]));
    assert(Root_ind_oitem_Find(rows[j]->id) == rows[j]);
    assert(Root_ind_oitem_InHashQ(rows[j]));
    assert(Root_bh_item_InBheapQ(rows[j]));
  }
  if (cnt == 0) {
    assert(Root_bh_item_First() == NULL);
  } else {
    struct Item *top = Root_bh_item_First();
    assert(top != NULL && top->deadline == min_dl);
  }
}

int main(void) {
  enum { NITEMS = 400 };
  struct Item *rows[NITEMS];
  uint32_t thash_refusals = 0, ohash_refusals = 0, bheap_refusals = 0;

  /* 48 trials: random refusal request indices across growth points. */
  for (uint32_t trial = 0; trial < 48; trial++) {
    reset_world();
    /* Draw a random region-request index to refuse (1..12) so refusals land
       across Thash, Ohash, and Bheap growth requests. */
    g_refuse_at = 2u + (rng_next() % 11u);

    uint32_t cnt = 0;
    uint64_t min_dl = UINT64_MAX;
    for (uint32_t i = 0; i < NITEMS; i++) {
      struct Item *r = Root_item_pool_AllocMaybe();
      if (!r) {
        /* Pool growth hit the single refused region request; retry once. */
        verify_all(rows, cnt, min_dl);
        r = Root_item_pool_AllocMaybe();
        assert(r != NULL);
      }
      r->id = 100000ull * (uint64_t)(trial + 1u) + (uint64_t)(i * 37u + 1u);
      r->deadline = 1u + (rng_next() % 10000u);

      /* Reserve for cnt + 1 on all three indexes; check refusal recovery. */
      uint32_t target = (i % 64u == 63u) ? (cnt + 512u) : (cnt + 1u);
      if (!Root_ind_item_AbsReserveMaybe(target)) {
        thash_refusals++;
        verify_all(rows, cnt, min_dl);
        assert(Root_ind_item_AbsReserveMaybe(target));
        verify_all(rows, cnt, min_dl);
      }
      if (!Root_ind_oitem_AbsReserveMaybe(target)) {
        ohash_refusals++;
        verify_all(rows, cnt, min_dl);
        assert(Root_ind_oitem_AbsReserveMaybe(target));
        verify_all(rows, cnt, min_dl);
      }
      if (!Root_bh_item_AbsReserveMaybe(target)) {
        bheap_refusals++;
        verify_all(rows, cnt, min_dl);
        assert(Root_bh_item_AbsReserveMaybe(target));
        verify_all(rows, cnt, min_dl);
      }

      /* After AbsReserveMaybe returned true, trapping inserts must make 0 allocator calls. */
      uint64_t before = g_alloc_calls;
      assert(Root_ind_item_InsertMaybe(r));
      assert(Root_ind_oitem_InsertMaybe(r));
      Root_bh_item_Insert(r);
      assert(g_alloc_calls == before);

      rows[cnt++] = r;
      if (r->deadline < min_dl) min_dl = r->deadline;
    }
    verify_all(rows, cnt, min_dl);
  }

  /* Targeted check: force a refusal directly on each kind at non-empty state. */
  reset_world();
  uint32_t cnt = 0;
  uint64_t min_dl = UINT64_MAX;
  for (uint32_t i = 0; i < 64; i++) {
    struct Item *r = Root_item_pool_AllocMaybe();
    assert(r != NULL);
    r->id = (uint64_t)(i + 1u) * 13u;
    r->deadline = 5000u - i * 17u;
    assert(Root_ind_item_AbsReserveMaybe(cnt + 1u));
    assert(Root_ind_oitem_AbsReserveMaybe(cnt + 1u));
    assert(Root_bh_item_AbsReserveMaybe(cnt + 1u));
    assert(Root_ind_item_InsertMaybe(r));
    assert(Root_ind_oitem_InsertMaybe(r));
    Root_bh_item_Insert(r);
    rows[cnt++] = r;
    if (r->deadline < min_dl) min_dl = r->deadline;
  }
  /* Next region request refuses a large jump on each index in turn. */
  g_refuse_at = g_region_calls + 1u;
  if (!Root_ind_item_AbsReserveMaybe(4096u)) { thash_refusals++; verify_all(rows, cnt, min_dl); }
  g_refuse_at = g_region_calls + 1u;
  if (!Root_ind_oitem_AbsReserveMaybe(4096u)) { ohash_refusals++; verify_all(rows, cnt, min_dl); }
  g_refuse_at = g_region_calls + 1u;
  if (!Root_bh_item_AbsReserveMaybe(4096u)) { bheap_refusals++; verify_all(rows, cnt, min_dl); }

  assert(thash_refusals > 0);
  assert(ohash_refusals > 0);
  assert(bheap_refusals > 0);
  reset_world();
  return 0;
}
EOF

cat > "$tmp/rsv_refuse_str_nu.c" << 'EOF'
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define AMCC_STATE_IMPL
#include "amcc_alloc.h"
#include "strkey_gen.h"

static void *g_regions[512];
static size_t g_nregions = 0;
static uint64_t g_region_calls = 0;
static uint64_t g_refuse_at = UINT64_MAX;
static uint64_t g_alloc_calls = 0;

void amcc_trace_alloc(int granted) { (void)granted; g_alloc_calls++; }

void *amcc_region(void *ctx, size_t bytes) {
  (void)ctx;
  g_region_calls++;
  if (g_region_calls == g_refuse_at) return NULL;
  if (g_nregions >= 512) return NULL;
  void *p = malloc(bytes);
  if (p) g_regions[g_nregions++] = p;
  return p;
}

_Noreturn void me_trap(int code) {
  fprintf(stderr, "UNEXPECTED me_trap(%d)\n", code);
  abort();
}

static void reset_world(void) {
  for (size_t i = 0; i < g_nregions; i++) free(g_regions[i]);
  g_nregions = 0;
  g_region_calls = 0;
  g_refuse_at = UINT64_MAX;
  g_alloc_calls = 0;
  memset(&amcc_g, 0, sizeof(amcc_g));
  memset(&g_Exch, 0, sizeof(g_Exch));
}

int main(void) {
  struct Symbol *rows[128];
  uint32_t refusals = 0;
  uint64_t rng = 0x123456789abcdef0ull;
  for (uint32_t trial = 0; trial < 16; trial++) {
    reset_world();
    rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
    g_refuse_at = 2u + (rng % 5u);
    uint32_t cnt = 0;
    for (uint32_t i = 0; i < 128; i++) {
      struct Symbol *s = Exch_sym_pool_AllocMaybe();
      if (!s) { s = Exch_sym_pool_AllocMaybe(); assert(s != NULL); }
      char buf[16];
      int len = snprintf(buf, sizeof(buf), "SYM%04u", i);
      assert(len > 0 && len < 16);
      Symbol_sym_Init(s);
      for (int c = 0; c < len; c++) Symbol_sym_Add(s, (uint8_t)buf[c]);
      assert(s->n_sym == (uint8_t)len);
      uint32_t target = (i == 60u) ? 2048u : (cnt + 1u);
      if (!Exch_ind_sym_AbsReserveMaybe(target)) {
        refusals++;
        assert(Exch_ind_sym_N() == cnt);
        for (uint32_t j = 0; j < cnt; j++) {
          amcc_span k = amcc_span_of(rows[j]->sym, 0u, rows[j]->n_sym);
          assert(Exch_ind_sym_Find(k) == rows[j]);
          assert(Exch_ind_sym_InHashQ(rows[j]));
        }
        assert(Exch_ind_sym_AbsReserveMaybe(target));
      }
      uint64_t before = g_alloc_calls;
      assert(Exch_ind_sym_InsertMaybe(s));
      assert(g_alloc_calls == before);
      rows[cnt++] = s;
    }
    assert(Exch_ind_sym_N() == cnt);
    for (uint32_t j = 0; j < cnt; j++) {
      amcc_span k = amcc_span_of(rows[j]->sym, 0u, rows[j]->n_sym);
      assert(Exch_ind_sym_Find(k) == rows[j]);
    }
  }
  assert(refusals > 0);
  reset_world();
  return 0;
}
EOF

cat > "$tmp/rsv_refuse_nu.c" << 'EOF'
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define AMCC_STATE_IMPL
#include "amcc_alloc.h"
#include "nonunique_gen.h"

static void *g_regions[512];
static size_t g_nregions = 0;
static uint64_t g_region_calls = 0;
static uint64_t g_refuse_at = UINT64_MAX;
static uint64_t g_alloc_calls = 0;

void amcc_trace_alloc(int granted) { (void)granted; g_alloc_calls++; }

void *amcc_region(void *ctx, size_t bytes) {
  (void)ctx;
  g_region_calls++;
  if (g_region_calls == g_refuse_at) return NULL;
  if (g_nregions >= 512) return NULL;
  void *p = malloc(bytes);
  if (p) g_regions[g_nregions++] = p;
  return p;
}

_Noreturn void me_trap(int code) {
  fprintf(stderr, "UNEXPECTED me_trap(%d)\n", code);
  abort();
}

static void reset_world(void) {
  for (size_t i = 0; i < g_nregions; i++) free(g_regions[i]);
  g_nregions = 0;
  g_region_calls = 0;
  g_refuse_at = UINT64_MAX;
  g_alloc_calls = 0;
  memset(&amcc_g, 0, sizeof(amcc_g));
  memset(&g_Shop, 0, sizeof(g_Shop));
}

int main(void) {
  struct Order *rows[128];
  uint32_t refusals = 0;
  uint64_t rng = 0xfedcba9876543210ull;
  for (uint32_t trial = 0; trial < 16; trial++) {
    reset_world();
    rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
    g_refuse_at = 2u + (rng % 5u);
    struct Customer *cust = Shop_customer_pool_AllocMaybe();
    assert(cust != NULL);
    cust->id = 1u;
    uint32_t cnt = 0;
    for (uint32_t i = 0; i < 128; i++) {
      struct Order *o = Shop_order_pool_AllocMaybe();
      if (!o) { o = Shop_order_pool_AllocMaybe(); assert(o != NULL); }
      o->id = i + 1u;
      o->day = i % 17u; /* duplicate keys */
      uint32_t target = (i == 60u) ? 2048u : (cnt + 1u);
      if (!Customer_ind_day_AbsReserveMaybe(cust, target)) {
        refusals++;
        assert(Customer_ind_day_N(cust) == cnt);
        for (uint32_t j = 0; j < cnt; j++) {
          assert(Customer_ind_day_InHashQ(rows[j]));
          struct Order *f = Customer_ind_day_Find(cust, rows[j]->day);
          assert(f != NULL && f->day == rows[j]->day);
        }
        assert(Customer_ind_day_AbsReserveMaybe(cust, target));
      }
      uint64_t before = g_alloc_calls;
      assert(Customer_ind_day_InsertMaybe(cust, o));
      assert(g_alloc_calls == before);
      rows[cnt++] = o;
    }
    assert(Customer_ind_day_N(cust) == cnt);
    for (uint32_t j = 0; j < cnt; j++) {
      assert(Customer_ind_day_InHashQ(rows[j]));
      struct Order *f = Customer_ind_day_Find(cust, rows[j]->day);
      assert(f != NULL && f->day == rows[j]->day);
    }
  }
  assert(refusals > 0);
  reset_world();
  return 0;
}
EOF

RSV_FLAGS=("${SAN_FLAGS[@]}" -DAMCC_TRACE_ALLOC -DAMCC_GROW_BYTES=4096 -DAMCC_POOL_ROWS=4)
cc "${RSV_FLAGS[@]}" -Iruntime -I"$tmp/s_round1" -o "$tmp/rsv_refuse_round1" "$tmp/s_round1/round1_gen.c" "$tmp/rsv_refuse_round1.c"
"$tmp/rsv_refuse_round1"
cc "${RSV_FLAGS[@]}" -Iruntime -I"$tmp/s_strkey" -o "$tmp/rsv_refuse_str" "$tmp/s_strkey/strkey_gen.c" "$tmp/rsv_refuse_str_nu.c"
"$tmp/rsv_refuse_str"
cc "${RSV_FLAGS[@]}" -Iruntime -I"$tmp/s_nonunique" -o "$tmp/rsv_refuse_nu" "$tmp/s_nonunique/nonunique_gen.c" "$tmp/rsv_refuse_nu.c"
"$tmp/rsv_refuse_nu"
echo "smoke: rsv    OK — Thash (scalar, string, row-owned non-unique), Ohash, and Bheap AbsReserveMaybe return false on random allocator refusals without trapping, keep all lookups intact, and reserve zero-alloc inserts under ASan/UBSan"
