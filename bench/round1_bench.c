/*
 * round1_bench.c -- ns/op for round1.ssim's generated code on the
 * verified-allocator runtime (amcc_alloc.h, amcc_region.c).
 *
 *   round1_bench N      one line per operation: "<op> <N> <ns/op>"
 *
 * Every index is measured at size N: filled with N rows (not timed), then in
 * rounds a window of M = max(N/10, 1) distinct random rows is taken out
 * (timed: remove) and put back (timed: insert), until at least OPS operations
 * of each kind have run. Lookups and iterations run at size N. Each section
 * seeds the PRNG deterministically so this driver and bench/amc/amcc_bench.cpp
 * execute identical key sequences, permutations, and steady-state windows.
 *
 * Build with -DAMCC_SINGLE_TU to include round1_gen.c in the same translation
 * unit; otherwise compile and link round1_gen.c separately (with or without
 * -flto). Always link runtime/amcc_region.c, which supplies amcc_region() and
 * the single AMCC_STATE_IMPL definition of amcc_g. Built by scripts/bench.sh
 * and scripts/bench-compare.sh.
 */
#define _POSIX_C_SOURCE 199309L
#ifdef AMCC_SINGLE_TU
#include "round1_gen.c"
#else
#include "round1_gen.h"
#endif
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

_Noreturn void me_trap(int code) { fprintf(stderr, "trap %d\n", code); exit(1); }

#ifndef OPS
#define OPS 1000000ul
#endif

static uint64_t rng;
static void seed_rng(uint64_t sec) {
  rng = 0x9e3779b97f4a7c15ull ^ (sec * 0x517cc1b727220a95ull);
  if (rng == 0) rng = 0x9e3779b97f4a7c15ull;
}
static uint64_t rnd(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }

static double now_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
}

static unsigned long N, M, ROUNDS;
static Item **it;      /* the rows of the current test */
static uint32_t *perm; /* a random permutation of 0..N-1 */
static volatile uintptr_t sink;

static void report(const char *op, double ns, unsigned long ops) {
  printf("%s %lu %.1f\n", op, N, ns / (double)ops);
}

/* N fresh rows with deterministic ids and random keys (not timed). */
static void fresh_rows(uint64_t id_base) {
  for (unsigned long i = 0; i < N; i++) {
    Item *r = Root_item_pool_Alloc();
    r->id = id_base + i;
    r->qty = rnd() % (4 * N + 1);
    r->deadline = 1 + rnd() % (4 * N + 1);
    it[i] = r;
  }
}

/* The k-th row of the round's window. */
static inline Item *win(unsigned long s, unsigned long k) { return it[perm[(s + k) % N]]; }

/* Direct-call steady-state window loop (no indirect function pointer call). */
#define TIMED_ROUNDS(rem_name, rem_stmt, ins_name, ins_stmt, do_rekey, prep_stmt) \
  do {                                                                            \
    double tr = 0.0, ti = 0.0;                                                    \
    for (unsigned long r = 0; r < ROUNDS; r++) {                                  \
      unsigned long s = rnd() % N;                                                \
      double t0 = now_ns();                                                       \
      for (unsigned long k = 0; k < M; k++) {                                     \
        Item *row = win(s, k);                                                    \
        rem_stmt;                                                                 \
      }                                                                           \
      double t1 = now_ns();                                                       \
      if (do_rekey) {                                                             \
        for (unsigned long k = 0; k < M; k++) {                                   \
          Item *row = win(s, k);                                                  \
          row->qty = rnd() % (4 * N + 1);                                         \
          row->deadline = 1 + rnd() % (4 * N + 1);                                \
        }                                                                         \
      }                                                                           \
      for (unsigned long k = 0; k < M; k++) {                                     \
        Item *row = win(s, k);                                                    \
        (void)row;                                                                \
        prep_stmt;                                                                \
      }                                                                           \
      double t2 = now_ns();                                                       \
      for (unsigned long k = 0; k < M; k++) {                                     \
        Item *row = win(s, k);                                                    \
        ins_stmt;                                                                 \
      }                                                                           \
      double t3 = now_ns();                                                       \
      tr += t1 - t0;                                                              \
      ti += t3 - t2;                                                              \
    }                                                                             \
    report(rem_name, tr, ROUNDS * M);                                             \
    report(ins_name, ti, ROUNDS * M);                                             \
  } while (0)

/* ---- Tpool: Root.item_pool ---- */
static void tpool(void) {
  seed_rng(1);
  double t0 = now_ns();
  for (unsigned long i = 0; i < N; i++) it[i] = Root_item_pool_Alloc();
  double t1 = now_ns();
  report("tpool_Alloc_new", t1 - t0, N);
  double td = 0.0, ta = 0.0;
  for (unsigned long r = 0; r < ROUNDS; r++) {
    unsigned long s = rnd() % N;
    double a = now_ns();
    for (unsigned long k = 0; k < M; k++) Root_item_pool_Delete(win(s, k));
    double b = now_ns();
    for (unsigned long k = 0; k < M; k++) it[perm[(s + k) % N]] = Root_item_pool_Alloc();
    double c = now_ns();
    td += b - a;
    ta += c - b;
  }
  report("tpool_Delete", td, ROUNDS * M);
  report("tpool_Alloc_free", ta, ROUNDS * M);
}

/* ---- Llist: Root.zd_parked ---- */
static void llist(void) {
  seed_rng(2);
  fresh_rows(2 * (N + 1) + 1);
  for (unsigned long i = 0; i < N; i++) Root_zd_parked_Insert(it[i]);
  TIMED_ROUNDS("llist_Remove", Root_zd_parked_Remove(row),
               "llist_Insert", Root_zd_parked_Insert(row), 0, (void)0);
  unsigned long walks = (OPS + N - 1) / N;
  unsigned long visited = 0;
  uintptr_t acc = 0;
  double t0 = now_ns();
  for (unsigned long w = 0; w < walks; w++) {
    for (Item *p = Root_zd_parked_First(); p; p = Root_zd_parked_Next(p)) {
      acc += (uintptr_t)p;
      visited++;
    }
  }
  double t1 = now_ns();
  if (visited != walks * N) me_trap(103);
  sink += acc;
  report("llist_Iter", t1 - t0, visited);
  for (unsigned long i = 0; i < N; i++) Root_zd_parked_Remove(it[i]);
}

/* ---- Sorted tree: Root.rb_item (Rbtree), by qty ---- */
static void tree(void) {
  seed_rng(3);
  fresh_rows(3 * (N + 1) + 1);
  for (unsigned long i = 0; i < N; i++) Root_rb_item_Insert(it[i]);
  TIMED_ROUNDS("tree_Remove", Root_rb_item_Remove(row),
               "tree_Insert", Root_rb_item_Insert(row), 1, (void)0);
  unsigned long ops = ROUNDS * M;
  uint64_t *keys = malloc(ops * sizeof *keys);
  for (unsigned long k = 0; k < ops; k++) keys[k] = it[rnd() % N]->qty;
  uintptr_t af = 0;
  double t0 = now_ns();
  for (unsigned long k = 0; k < ops; k++) af += (uintptr_t)Root_rb_item_Find(keys[k]);
  double t1 = now_ns();
  for (unsigned long k = 0; k < ops; k++) sink += (uintptr_t)Root_rb_item_First();
  double t2 = now_ns();
  sink += af;
  report("tree_Find", t1 - t0, ops);
  report("tree_First", t2 - t1, ops);
  free(keys);
  unsigned long walks = (OPS + N - 1) / N;
  unsigned long visited = 0;
  uintptr_t ai = 0;
  double t3 = now_ns();
  for (unsigned long w = 0; w < walks; w++) {
    for (Item *p = Root_rb_item_First(); p; p = Root_rb_item_Next(p)) {
      ai += (uintptr_t)p;
      visited++;
    }
  }
  double t4 = now_ns();
  if (visited != walks * N) me_trap(104);
  sink += ai;
  report("tree_Iter", t4 - t3, visited);
  for (unsigned long i = 0; i < N; i++) Root_rb_item_Remove(it[i]);
}

/* ---- Chained Thash: Root.ind_item, by id ---- */
static void thash(void) {
  seed_rng(4);
  fresh_rows(4 * (N + 1) + 1);
  unsigned long ok = 0;
  for (unsigned long i = 0; i < N; i++) ok += Root_ind_item_InsertMaybe(it[i]);
  if (ok != N) me_trap(105);
  ok = 0;
  TIMED_ROUNDS("thash_Remove", Root_ind_item_Remove(row),
               "thash_InsertMaybe", ok += Root_ind_item_InsertMaybe(row), 0, (void)0);
  if (ok != ROUNDS * M) me_trap(106);
  unsigned long ops = ROUNDS * M;
  uint64_t *keys = malloc(ops * sizeof *keys);
  uint64_t *mkeys = malloc(ops * sizeof *mkeys);
  for (unsigned long k = 0; k < ops; k++) keys[k] = it[rnd() % N]->id;
  for (unsigned long k = 0; k < ops; k++) mkeys[k] = rnd() | (1ull << 63);
  uintptr_t ah = 0, am = 0;
  double t0 = now_ns();
  for (unsigned long k = 0; k < ops; k++) ah += (uintptr_t)Root_ind_item_Find(keys[k]);
  double t1 = now_ns();
  for (unsigned long k = 0; k < ops; k++) am += (uintptr_t)Root_ind_item_Find(mkeys[k]);
  double t2 = now_ns();
  if (am != 0) me_trap(107);
  sink += ah + am;
  report("thash_Find_hit", t1 - t0, ops);
  report("thash_Find_miss", t2 - t1, ops);
  free(keys);
  free(mkeys);
  for (unsigned long i = 0; i < N; i++) Root_ind_item_Remove(it[i]);
}

/* ---- Open-addressed Thash: Root.ind_oitem, exact same seed & keys as thash ---- */
static void ohash(void) {
  seed_rng(4);
  fresh_rows(4 * (N + 1) + 1);
  unsigned long ok = 0;
  for (unsigned long i = 0; i < N; i++) ok += Root_ind_oitem_InsertMaybe(it[i]);
  if (ok != N) me_trap(108);
  ok = 0;
  TIMED_ROUNDS("ohash_Remove", Root_ind_oitem_Remove(row),
               "ohash_InsertMaybe", ok += Root_ind_oitem_InsertMaybe(row), 0, (void)0);
  if (ok != ROUNDS * M) me_trap(109);
  unsigned long ops = ROUNDS * M;
  uint64_t *keys = malloc(ops * sizeof *keys);
  uint64_t *mkeys = malloc(ops * sizeof *mkeys);
  for (unsigned long k = 0; k < ops; k++) keys[k] = it[rnd() % N]->id;
  for (unsigned long k = 0; k < ops; k++) mkeys[k] = rnd() | (1ull << 63);
  uintptr_t ah = 0, am = 0;
  double t0 = now_ns();
  for (unsigned long k = 0; k < ops; k++) ah += (uintptr_t)Root_ind_oitem_Find(keys[k]);
  double t1 = now_ns();
  for (unsigned long k = 0; k < ops; k++) am += (uintptr_t)Root_ind_oitem_Find(mkeys[k]);
  double t2 = now_ns();
  if (am != 0) me_trap(110);
  sink += ah + am;
  report("ohash_Find_hit", t1 - t0, ops);
  report("ohash_Find_miss", t2 - t1, ops);
  free(keys);
  free(mkeys);
  for (unsigned long i = 0; i < N; i++) Root_ind_oitem_Remove(it[i]);
}

/* ---- Chained Thash (random 63-bit keys): Root.ind_item, by id ---- */
static void thash_rand(void) {
  seed_rng(9);
  fresh_rows(9 * (N + 1) + 1);
  for (unsigned long i = 0; i < N; i++) {
    do { it[i]->id = (rnd() & ~(1ull << 63)) | 1ull; } while (!Root_ind_item_InsertMaybe(it[i]));
  }
  unsigned long ok = 0;
  TIMED_ROUNDS("thash_rand_Remove", Root_ind_item_Remove(row),
               "thash_rand_InsertMaybe", ok += Root_ind_item_InsertMaybe(row), 0, (void)0);
  if (ok != ROUNDS * M) me_trap(113);
  unsigned long ops = ROUNDS * M;
  uint64_t *keys = malloc(ops * sizeof *keys);
  uint64_t *mkeys = malloc(ops * sizeof *mkeys);
  for (unsigned long k = 0; k < ops; k++) keys[k] = it[rnd() % N]->id;
  for (unsigned long k = 0; k < ops; k++) mkeys[k] = rnd() | (1ull << 63);
  uintptr_t ah = 0, am = 0;
  double t0 = now_ns();
  for (unsigned long k = 0; k < ops; k++) ah += (uintptr_t)Root_ind_item_Find(keys[k]);
  double t1 = now_ns();
  for (unsigned long k = 0; k < ops; k++) am += (uintptr_t)Root_ind_item_Find(mkeys[k]);
  double t2 = now_ns();
  if (am != 0) me_trap(114);
  sink += ah + am;
  report("thash_rand_Find_hit", t1 - t0, ops);
  report("thash_rand_Find_miss", t2 - t1, ops);
  free(keys);
  free(mkeys);
  for (unsigned long i = 0; i < N; i++) Root_ind_item_Remove(it[i]);
}

/* ---- Open-addressed Thash (random 63-bit keys): exact same seed & keys as thash_rand ---- */
static void ohash_rand(void) {
  seed_rng(9);
  fresh_rows(9 * (N + 1) + 1);
  for (unsigned long i = 0; i < N; i++) {
    do { it[i]->id = (rnd() & ~(1ull << 63)) | 1ull; } while (!Root_ind_oitem_InsertMaybe(it[i]));
  }
  unsigned long ok = 0;
  TIMED_ROUNDS("ohash_rand_Remove", Root_ind_oitem_Remove(row),
               "ohash_rand_InsertMaybe", ok += Root_ind_oitem_InsertMaybe(row), 0, (void)0);
  if (ok != ROUNDS * M) me_trap(115);
  unsigned long ops = ROUNDS * M;
  uint64_t *keys = malloc(ops * sizeof *keys);
  uint64_t *mkeys = malloc(ops * sizeof *mkeys);
  for (unsigned long k = 0; k < ops; k++) keys[k] = it[rnd() % N]->id;
  for (unsigned long k = 0; k < ops; k++) mkeys[k] = rnd() | (1ull << 63);
  uintptr_t ah = 0, am = 0;
  double t0 = now_ns();
  for (unsigned long k = 0; k < ops; k++) ah += (uintptr_t)Root_ind_oitem_Find(keys[k]);
  double t1 = now_ns();
  for (unsigned long k = 0; k < ops; k++) am += (uintptr_t)Root_ind_oitem_Find(mkeys[k]);
  double t2 = now_ns();
  if (am != 0) me_trap(116);
  sink += ah + am;
  report("ohash_rand_Find_hit", t1 - t0, ops);
  report("ohash_rand_Find_miss", t2 - t1, ops);
  free(keys);
  free(mkeys);
  for (unsigned long i = 0; i < N; i++) Root_ind_oitem_Remove(it[i]);
}

/* ---- Bheap: Root.bh_item, by deadline ---- */
static void bheap(void) {
  seed_rng(5);
  fresh_rows(5 * (N + 1) + 1);
  for (unsigned long i = 0; i < N; i++) Root_bh_item_Insert(it[i]);
  double tr = 0.0, ti = 0.0;
  Item **out = malloc(M * sizeof *out);
  for (unsigned long r = 0; r < ROUNDS; r++) {
    double t0 = now_ns();
    for (unsigned long k = 0; k < M; k++) out[k] = Root_bh_item_RemoveFirst();
    double t1 = now_ns();
    for (unsigned long k = 0; k < M; k++) out[k]->deadline = 1 + rnd() % (4 * N + 1);
    double t2 = now_ns();
    for (unsigned long k = 0; k < M; k++) Root_bh_item_Insert(out[k]);
    double t3 = now_ns();
    tr += t1 - t0;
    ti += t3 - t2;
  }
  report("bheap_RemoveFirst", tr, ROUNDS * M);
  report("bheap_Insert", ti, ROUNDS * M);
  free(out);
  /* Remove an arbitrary element at steady state N. */
  double trem = 0.0;
  for (unsigned long r = 0; r < ROUNDS; r++) {
    unsigned long s = rnd() % N;
    double t0 = now_ns();
    for (unsigned long k = 0; k < M; k++) Root_bh_item_Remove(win(s, k));
    double t1 = now_ns();
    for (unsigned long k = 0; k < M; k++) {
      Item *row = win(s, k);
      row->deadline = 1 + rnd() % (4 * N + 1);
      Root_bh_item_Insert(row);
    }
    trem += t1 - t0;
  }
  report("bheap_Remove", trem, ROUNDS * M);
  Root_bh_item_RemoveAll();
}

/* ---- Tary: Root.record (Reserve, RemoveLast, Alloc, qFind, Find) ---- */
static void tary(void) {
  seed_rng(6);
  unsigned long reps = (OPS + N - 1) / N;
  double trsv = 0.0;
  for (unsigned long rep = 0; rep < reps; rep++) {
    Root_record_Release();
    unsigned long added = 0;
    while (added < N) {
      unsigned long chunk = (N - added < M) ? (N - added) : M;
      double t0 = now_ns();
      Root_record_Reserve((uint32_t)chunk);
      double t1 = now_ns();
      trsv += t1 - t0;
      for (unsigned long k = 0; k < chunk; k++) {
        Record *rec = Root_record_Alloc();
        rec->a = added + k + 1;
        rec->b = added + k;
      }
      added += chunk;
    }
  }
  report("tary_Reserve", trsv, reps * N);
  double treml = 0.0, talloc = 0.0;
  uintptr_t aa = 0;
  for (unsigned long r = 0; r < ROUNDS; r++) {
    double t0 = now_ns();
    for (unsigned long k = 0; k < M; k++) Root_record_RemoveLast();
    double t1 = now_ns();
    for (unsigned long k = 0; k < M; k++) {
      Record *rec = Root_record_Alloc();
      aa += (uintptr_t)rec + rec->a;
    }
    double t2 = now_ns();
    treml += t1 - t0;
    talloc += t2 - t1;
  }
  if (Root_record_N() != (uint32_t)N) me_trap(111);
  sink += aa;
  report("tary_RemoveLast", treml, ROUNDS * M);
  report("tary_Alloc", talloc, ROUNDS * M);
  for (unsigned long i = 0; i < N; i++) Root_record_qFind((uint32_t)i)->a = i + 1;
  unsigned long ops = ROUNDS * M;
  uint32_t *idx = malloc(ops * sizeof *idx);
  for (unsigned long k = 0; k < ops; k++) idx[k] = (uint32_t)(rnd() % N);
  uintptr_t aq = 0, af = 0;
  double t0 = now_ns();
  for (unsigned long k = 0; k < ops; k++) aq += Root_record_qFind(idx[k])->a;
  double t1 = now_ns();
  for (unsigned long k = 0; k < ops; k++) {
    Record *rec = Root_record_Find(idx[k]);
    if (rec) af += rec->a;
  }
  double t2 = now_ns();
  if (aq != af) me_trap(112);
  sink += aq + af;
  report("tary_qFind", t1 - t0, ops);
  report("tary_Find", t2 - t1, ops);
  free(idx);
  Root_record_Release();
}

/* ---- xref: Item in five indexes (ind_item, Bucket.zd_item, Owner.zd_item,
 *      bh_item, rb_item; zd_parked's inscond is false) ---- */
static Bucket **bs;
static Owner **os;
static unsigned long nb, no;
/* Unxref clears the up-pointers (the vias): set them again. */
static inline void xref_prep(Item *r) {
  r->p_bucket = bs[rnd() % nb];
  r->p_owner = os[rnd() % no];
}
static void xref(void) {
  seed_rng(7);
  nb = N / 16 + 1;
  no = N / 16 + 1;
  bs = malloc(nb * sizeof *bs);
  os = malloc(no * sizeof *os);
  for (unsigned long i = 0; i < nb; i++) { bs[i] = Root_bucket_pool_Alloc(); bs[i]->key = i; }
  for (unsigned long i = 0; i < no; i++) { os[i] = Root_owner_pool_Alloc(); os[i]->id = i + 1; }
  fresh_rows(7 * (N + 1) + 1);
  for (unsigned long i = 0; i < N; i++) {
    xref_prep(it[i]);
    if (!Item_XrefMaybe(it[i])) me_trap(100);
  }
  TIMED_ROUNDS("xref_Unxref", Item_Unxref(row),
               "xref_XrefMaybe", if (!Item_XrefMaybe(row)) me_trap(100), 1, xref_prep(row));
  for (unsigned long i = 0; i < N; i++) Item_Unxref(it[i]);
  free(bs);
  free(os);
}

/* ---- Bare verified pool comparison (AMCC-only diagnostic) ---- */
#ifndef NO_BARE
static void bare(void) {
  seed_rng(8);
  pool_t p;
  if (!pool_init(&p, tlsf_chunk_source(&amcc_st()->heap), sizeof(Item), AMCC_ALIGN, AMCC_POOL_ROWS)) me_trap(101);
  void **rows = malloc(N * sizeof *rows);
  double t0 = now_ns();
  for (unsigned long i = 0; i < N; i++) rows[i] = pool_alloc(&p);
  double t1 = now_ns();
  report("bare_pool_alloc_new", t1 - t0, N);
  pool_t p2;
  if (!pool_init(&p2, tlsf_chunk_source(&amcc_st()->heap), sizeof(Item), AMCC_ALIGN, AMCC_POOL_ROWS)) me_trap(102);
  uintptr_t ap = 0;
  t0 = now_ns();
  for (unsigned long i = 0; i < N; i++) { void *r = pool_alloc(&p2); memset(r, 0, sizeof(Item)); ap += (uintptr_t)r; }
  t1 = now_ns();
  sink += ap;
  report("bare_pool_alloc_memset_new", t1 - t0, N);
  double tf = 0.0, ta = 0.0;
  for (unsigned long r = 0; r < ROUNDS; r++) {
    unsigned long s = rnd() % N;
    double a = now_ns();
    for (unsigned long k = 0; k < M; k++) pool_free(&p, rows[perm[(s + k) % N]]);
    double b = now_ns();
    for (unsigned long k = 0; k < M; k++) rows[perm[(s + k) % N]] = pool_alloc(&p);
    double c = now_ns();
    tf += b - a;
    ta += c - b;
  }
  report("bare_pool_free", tf, ROUNDS * M);
  report("bare_pool_alloc_free", ta, ROUNDS * M);
  t0 = now_ns();
  for (unsigned long i = 0; i < N; i++) rows[i] = amcc_alloc(sizeof(Item));
  t1 = now_ns();
  report("bare_amcc_alloc_new", t1 - t0, N);
  free(rows);
}
#endif

int main(int argc, char **argv) {
  N = argc > 1 ? strtoul(argv[1], NULL, 10) : 1000;
  M = N / 10 ? N / 10 : 1;
  ROUNDS = (OPS + M - 1) / M;
  it = malloc(N * sizeof *it);
  perm = malloc(N * sizeof *perm);
  seed_rng(0);
  for (unsigned long i = 0; i < N; i++) perm[i] = (uint32_t)i;
  for (unsigned long i = N - 1; i > 0; i--) {
    unsigned long j = rnd() % (i + 1);
    uint32_t t = perm[i]; perm[i] = perm[j]; perm[j] = t;
  }
  if (N == 1000) fprintf(stderr, "AMCC sizeof(Item)=%zu sizeof(Record)=%zu\n", sizeof(Item), sizeof(Record));
  tpool();
  llist();
  tree();
  thash();
  ohash();
  thash_rand();
  ohash_rand();
  bheap();
  tary();
  xref();
#ifndef NO_BARE
  bare();
#endif
  free(it);
  free(perm);
  return (int)(sink & 0);
}
