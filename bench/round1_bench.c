/*
 * round1_bench.c -- ns/op for the hot operations of round1.ssim's generated
 * code, on the verified-allocator runtime (amcc_alloc.h, amcc_region.c).
 *
 *   round1_bench N      one line per operation: "<op> <N> <ns/op>"
 *
 * Every structure is measured at size N: it is filled with N rows (not
 * timed), then in rounds a window of M = max(N/10, 1) distinct random rows
 * is taken out (timed: the remove operation) and put back (timed: the
 * insert), until at least OPS operations of each kind have run. Lookups
 * are timed at size N on random existing keys. One process per N: the
 * generated code keeps its state in g_Root, and rows never leave their pool.
 * Built by scripts/bench.sh.
 */
#define _POSIX_C_SOURCE 199309L
#include "round1_gen.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

_Noreturn void me_trap(int code) { fprintf(stderr, "trap %d\n", code); exit(1); }

#ifndef OPS
#define OPS 1000000ul
#endif

static uint64_t rng = 0x9e3779b97f4a7c15ull;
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

static void report(const char *op, double ns, unsigned long ops) { printf("%s %lu %.1f\n", op, N, ns / (double)ops); }

/* N fresh rows with distinct ids and random keys (not timed). */
static void fresh_rows(void) {
  static uint64_t next_id = 1;
  for (unsigned long i = 0; i < N; i++) {
    Item *r = Root_item_pool_Alloc();
    r->id = next_id++;
    r->qty = rnd() % (4 * N + 1);
    r->deadline = 1 + rnd() % (4 * N + 1);
    it[i] = r;
  }
}

/* The k-th row of the round's window. */
static Item *win(unsigned long s, unsigned long k) { return it[perm[(s + k) % N]]; }

typedef void (*rowop)(Item *);

/* Rounds of remove-a-window, insert-it-back; `rekey` gives the rows new
 * random keys before they go back, and `prep` (if any) runs on each row
 * then, untimed. */
static rowop prep;
static void rounds(const char *rem_name, rowop rem, const char *ins_name, rowop ins, int rekey) {
  double tr = 0, ti = 0;
  for (unsigned long r = 0; r < ROUNDS; r++) {
    unsigned long s = rnd() % N;
    double t0 = now_ns();
    for (unsigned long k = 0; k < M; k++) rem(win(s, k));
    double t1 = now_ns();
    if (rekey)
      for (unsigned long k = 0; k < M; k++) {
        win(s, k)->qty = rnd() % (4 * N + 1);
        win(s, k)->deadline = 1 + rnd() % (4 * N + 1);
      }
    if (prep)
      for (unsigned long k = 0; k < M; k++) prep(win(s, k));
    double t2 = now_ns();
    for (unsigned long k = 0; k < M; k++) ins(win(s, k));
    double t3 = now_ns();
    tr += t1 - t0;
    ti += t3 - t2;
  }
  report(rem_name, tr, ROUNDS * M);
  report(ins_name, ti, ROUNDS * M);
}

/* ---- Llist: Root.zd_parked ---- */
static void llist(void) {
  fresh_rows();
  for (unsigned long i = 0; i < N; i++) Root_zd_parked_Insert(it[i]);
  rounds("llist_Remove", Root_zd_parked_Remove, "llist_Insert", Root_zd_parked_Insert, 0);
  for (unsigned long i = 0; i < N; i++) Root_zd_parked_Remove(it[i]);
}

/* ---- Rbtree: Root.rb_item, by qty ---- */
static void rbtree(void) {
  fresh_rows();
  for (unsigned long i = 0; i < N; i++) Root_rb_item_Insert(it[i]);
  rounds("rbtree_Remove", Root_rb_item_Remove, "rbtree_Insert", Root_rb_item_Insert, 1);
  unsigned long ops = ROUNDS * M;
  uint64_t *keys = malloc(ops * sizeof *keys);
  for (unsigned long k = 0; k < ops; k++) keys[k] = it[rnd() % N]->qty;
  double t0 = now_ns();
  for (unsigned long k = 0; k < ops; k++) sink += (uintptr_t)Root_rb_item_Find(keys[k]);
  double t1 = now_ns();
  for (unsigned long k = 0; k < ops; k++) sink += (uintptr_t)Root_rb_item_First();
  double t2 = now_ns();
  report("rbtree_Find", t1 - t0, ops);
  report("rbtree_First", t2 - t1, ops);
  free(keys);
  for (unsigned long i = 0; i < N; i++) Root_rb_item_Remove(it[i]);
}

/* ---- Thash: Root.ind_item, by id ---- */
static void ins_hash(Item *r) { sink += Root_ind_item_InsertMaybe(r); }
static void thash(void) {
  fresh_rows();
  for (unsigned long i = 0; i < N; i++) ins_hash(it[i]);
  rounds("thash_Remove", Root_ind_item_Remove, "thash_InsertMaybe", ins_hash, 0);
  unsigned long ops = ROUNDS * M;
  uint64_t *keys = malloc(ops * sizeof *keys);
  for (unsigned long k = 0; k < ops; k++) keys[k] = it[rnd() % N]->id;
  double t0 = now_ns();
  for (unsigned long k = 0; k < ops; k++) sink += (uintptr_t)Root_ind_item_Find(keys[k]);
  double t1 = now_ns();
  report("thash_Find", t1 - t0, ops);
  free(keys);
  for (unsigned long i = 0; i < N; i++) Root_ind_item_Remove(it[i]);
}

/* ---- Thash, open-addressed: Root.ind_oitem, by id, the same keys ---- */
static void ins_ohash(Item *r) { sink += Root_ind_oitem_InsertMaybe(r); }
static void ohash(void) {
  fresh_rows();
  for (unsigned long i = 0; i < N; i++) ins_ohash(it[i]);
  rounds("ohash_Remove", Root_ind_oitem_Remove, "ohash_InsertMaybe", ins_ohash, 0);
  unsigned long ops = ROUNDS * M;
  uint64_t *keys = malloc(ops * sizeof *keys);
  for (unsigned long k = 0; k < ops; k++) keys[k] = it[rnd() % N]->id;
  double t0 = now_ns();
  for (unsigned long k = 0; k < ops; k++) sink += (uintptr_t)Root_ind_oitem_Find(keys[k]);
  double t1 = now_ns();
  report("ohash_Find", t1 - t0, ops);
  free(keys);
  for (unsigned long i = 0; i < N; i++) Root_ind_oitem_Remove(it[i]);
}

/* ---- Bheap: Root.bh_item, by deadline ---- */
static void bheap(void) {
  fresh_rows();
  for (unsigned long i = 0; i < N; i++) Root_bh_item_Insert(it[i]);
  double tr = 0, ti = 0;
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
  for (unsigned long i = 0; i < N; i++) Root_bh_item_Remove(it[i]);
}

/* ---- xref: Item in five indexes (ind_item, Bucket.zd_item, Owner.zd_item,
 *      bh_item, rb_item; zd_parked's inscond is false) ---- */
static Bucket **bs;
static Owner **os;
static unsigned long nb, no;
static void xref_ins(Item *r) { if (!Item_XrefMaybe(r)) me_trap(100); }
/* Unxref clears the up-pointers (the vias): set them again. */
static void xref_prep(Item *r) {
  r->p_bucket = bs[rnd() % nb];
  r->p_owner = os[rnd() % no];
}
static void xref(void) {
  nb = N / 16 + 1;
  no = N / 16 + 1;
  bs = malloc(nb * sizeof *bs);
  os = malloc(no * sizeof *os);
  for (unsigned long i = 0; i < nb; i++) { bs[i] = Root_bucket_pool_Alloc(); bs[i]->key = i; }
  for (unsigned long i = 0; i < no; i++) { os[i] = Root_owner_pool_Alloc(); os[i]->id = i + 1; }
  fresh_rows();
  for (unsigned long i = 0; i < N; i++) {
    xref_prep(it[i]);
    xref_ins(it[i]);
  }
  prep = xref_prep;
  rounds("xref_Unxref", Item_Unxref, "xref_XrefMaybe", xref_ins, 1);
  prep = 0;
  for (unsigned long i = 0; i < N; i++) Item_Unxref(it[i]);
  free(bs);
  free(os);
}

/* ---- Tpool: Root.item_pool; and the bare pool it is built on ---- */

/* Rounds of Delete-a-window, Alloc-it-back (Alloc takes no row). */
static void tpool_rounds(void) {
  double td = 0, ta = 0;
  for (unsigned long r = 0; r < ROUNDS; r++) {
    unsigned long s = rnd() % N;
    double t0 = now_ns();
    for (unsigned long k = 0; k < M; k++) Root_item_pool_Delete(win(s, k));
    double t1 = now_ns();
    for (unsigned long k = 0; k < M; k++) it[perm[(s + k) % N]] = Root_item_pool_Alloc();
    double t2 = now_ns();
    td += t1 - t0;
    ta += t2 - t1;
  }
  report("tpool_Delete", td, ROUNDS * M);
  report("tpool_Alloc_free", ta, ROUNDS * M);
}

static void tpool(void) {
  /* Alloc of a new row: each row its own block from the size's pool */
  double t0 = now_ns();
  for (unsigned long i = 0; i < N; i++) it[i] = Root_item_pool_Alloc();
  double t1 = now_ns();
  report("tpool_Alloc_new", t1 - t0, N);
  /* Delete, then Alloc off the free list (the row is in no index) */
  tpool_rounds();
}

/* The bare verified pool for rows of sizeof(Item) bytes, its own instance on
 * the same heap: pool_alloc of a new row, pool_free + pool_alloc steady; and
 * amcc_alloc (routing + memset) for the same size. */
static void bare(void) {
  pool_t p;
  if (!pool_init(&p, tlsf_chunk_source(&amcc_st()->heap), sizeof(Item), AMCC_ALIGN, AMCC_POOL_ROWS)) me_trap(101);
  void **rows = malloc(N * sizeof *rows);
  double t0 = now_ns();
  for (unsigned long i = 0; i < N; i++) rows[i] = pool_alloc(&p);
  double t1 = now_ns();
  report("bare_pool_alloc_new", t1 - t0, N);
  /* the same, touching the row as amcc_alloc does (fresh memory is first
   * written here: the page faults belong to any allocator) */
  pool_t p2;
  if (!pool_init(&p2, tlsf_chunk_source(&amcc_st()->heap), sizeof(Item), AMCC_ALIGN, AMCC_POOL_ROWS)) me_trap(102);
  t0 = now_ns();
  for (unsigned long i = 0; i < N; i++) { void *r = pool_alloc(&p2); memset(r, 0, sizeof(Item)); sink += (uintptr_t)r; }
  t1 = now_ns();
  report("bare_pool_alloc_memset_new", t1 - t0, N);
  double tf = 0, ta = 0;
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

int main(int argc, char **argv) {
  N = argc > 1 ? strtoul(argv[1], NULL, 10) : 1000;
  M = N / 10 ? N / 10 : 1;
  ROUNDS = (OPS + M - 1) / M;
  it = malloc(N * sizeof *it);
  perm = malloc(N * sizeof *perm);
  for (unsigned long i = 0; i < N; i++) perm[i] = (uint32_t)i;
  for (unsigned long i = N - 1; i > 0; i--) {
    unsigned long j = rnd() % (i + 1);
    uint32_t t = perm[i]; perm[i] = perm[j]; perm[j] = t;
  }
  if (N == 1000) fprintf(stderr, "sizeof(Item) = %zu bytes\n", sizeof(Item));
  tpool();
  llist();
  rbtree();
  thash();
  ohash();
  bheap();
  xref();
  bare();
  return (int)(sink & 0);
}
