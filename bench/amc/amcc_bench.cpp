/*
 * amcc_bench.cpp -- OpenACR amc counterpart to bench/round1_bench.c.
 *
 * Performs the exact same workload (sizes, PRNG, per-section seeds,
 * key sequences, steady-state windows, and CLOCK_MONOTONIC timing) against
 * amc-generated C++ for the amcc_bench namespace (bench/amc/amcc_bench.ssim).
 *
 *   amcc_bench N        one line per operation: "<op> <N> <ns/op>"
 */
#include "include/amcc_bench.h"
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>

#ifndef OPS
#define OPS 1000000ul
#endif

static void bench_fail(int code) {
    fprintf(stderr, "bench_fail %d\n", code);
    exit(1);
}

static uint64_t rng;
static void seed_rng(uint64_t sec) {
    rng = 0x9e3779b97f4a7c15ull ^ (sec * 0x517cc1b727220a95ull);
    if (rng == 0) rng = 0x9e3779b97f4a7c15ull;
}
static uint64_t rnd(void) {
    rng ^= rng << 13;
    rng ^= rng >> 7;
    rng ^= rng << 17;
    return rng;
}

static double now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
}

static unsigned long N, M, ROUNDS;
static amcc_bench::FItem **it;
static uint32_t *perm;
static volatile uintptr_t sink;

static void bench_report(const char *op, double ns, unsigned long ops) {
    printf("%s %lu %.1f\n", op, N, ns / (double)ops);
}

static void fresh_rows(uint64_t id_base) {
    for (unsigned long i = 0; i < N; i++) {
        amcc_bench::FItem *r = &amcc_bench::item_pool_Alloc();
        r->id = id_base + i;
        r->qty = rnd() % (4 * N + 1);
        r->deadline = 1 + rnd() % (4 * N + 1);
        it[i] = r;
    }
}

static inline amcc_bench::FItem *win(unsigned long s, unsigned long k) {
    return it[perm[(s + k) % N]];
}

#define TIMED_ROUNDS(rem_name, rem_stmt, ins_name, ins_stmt, do_rekey, prep_stmt) \
    do {                                                                          \
        double tr = 0.0, ti = 0.0;                                                \
        for (unsigned long r = 0; r < ROUNDS; r++) {                              \
            unsigned long s = rnd() % N;                                          \
            double t0 = now_ns();                                                 \
            for (unsigned long k = 0; k < M; k++) {                               \
                amcc_bench::FItem *row = win(s, k);                               \
                rem_stmt;                                                         \
            }                                                                     \
            double t1 = now_ns();                                                 \
            if (do_rekey) {                                                       \
                for (unsigned long k = 0; k < M; k++) {                           \
                    amcc_bench::FItem *row = win(s, k);                           \
                    row->qty = rnd() % (4 * N + 1);                               \
                    row->deadline = 1 + rnd() % (4 * N + 1);                      \
                }                                                                 \
            }                                                                     \
            for (unsigned long k = 0; k < M; k++) {                               \
                amcc_bench::FItem *row = win(s, k);                               \
                (void)row;                                                        \
                prep_stmt;                                                        \
            }                                                                     \
            double t2 = now_ns();                                                 \
            for (unsigned long k = 0; k < M; k++) {                               \
                amcc_bench::FItem *row = win(s, k);                               \
                ins_stmt;                                                         \
            }                                                                     \
            double t3 = now_ns();                                                 \
            tr += t1 - t0;                                                        \
            ti += t3 - t2;                                                        \
        }                                                                         \
        bench_report(rem_name, tr, ROUNDS * M);                                         \
        bench_report(ins_name, ti, ROUNDS * M);                                         \
    } while (0)

/* ---- Tpool: FDb.item_pool ---- */
static void bench_tpool(void) {
    seed_rng(1);
    double t0 = now_ns();
    for (unsigned long i = 0; i < N; i++) it[i] = &amcc_bench::item_pool_Alloc();
    double t1 = now_ns();
    bench_report("tpool_Alloc_new", t1 - t0, N);
    double td = 0.0, ta = 0.0;
    for (unsigned long r = 0; r < ROUNDS; r++) {
        unsigned long s = rnd() % N;
        double a = now_ns();
        for (unsigned long k = 0; k < M; k++) amcc_bench::item_pool_Delete(*win(s, k));
        double b = now_ns();
        for (unsigned long k = 0; k < M; k++) it[perm[(s + k) % N]] = &amcc_bench::item_pool_Alloc();
        double c = now_ns();
        td += b - a;
        ta += c - b;
    }
    bench_report("tpool_Delete", td, ROUNDS * M);
    bench_report("tpool_Alloc_free", ta, ROUNDS * M);
}

/* ---- Llist: FDb.zd_parked ---- */
static void bench_llist(void) {
    seed_rng(2);
    fresh_rows(2 * (N + 1) + 1);
    for (unsigned long i = 0; i < N; i++) amcc_bench::zd_parked_Insert(*it[i]);
    TIMED_ROUNDS("llist_Remove", amcc_bench::zd_parked_Remove(*row),
                 "llist_Insert", amcc_bench::zd_parked_Insert(*row), 0, (void)0);
    unsigned long walks = (OPS + N - 1) / N;
    unsigned long visited = 0;
    uintptr_t acc = 0;
    double t0 = now_ns();
    for (unsigned long w = 0; w < walks; w++) {
        for (amcc_bench::FItem *p = amcc_bench::zd_parked_First(); p; p = amcc_bench::zd_parked_Next(*p)) {
            acc += (uintptr_t)p;
            visited++;
        }
    }
    double t1 = now_ns();
    if (visited != walks * N) bench_fail(103);
    sink += acc;
    bench_report("llist_Iter", t1 - t0, visited);
    for (unsigned long i = 0; i < N; i++) amcc_bench::zd_parked_Remove(*it[i]);
}

/* ---- Sorted tree: FDb.tr_item (Atree), by qty ---- */
static void bench_tree(void) {
    seed_rng(3);
    fresh_rows(3 * (N + 1) + 1);
    for (unsigned long i = 0; i < N; i++) amcc_bench::tr_item_Insert(*it[i]);
    TIMED_ROUNDS("tree_Remove", amcc_bench::tr_item_Remove(*row),
                 "tree_Insert", amcc_bench::tr_item_Insert(*row), 1, (void)0);
    unsigned long ops = ROUNDS * M;
    uint64_t *keys = (uint64_t *)malloc(ops * sizeof *keys);
    for (unsigned long k = 0; k < ops; k++) keys[k] = it[rnd() % N]->qty;
    uintptr_t af = 0;
    double t0 = now_ns();
    for (unsigned long k = 0; k < ops; k++) {
        amcc_bench::FItem *res = amcc_bench::tr_item_FirstGe(keys[k]);
        if (res && res->qty != keys[k]) res = NULL;
        af += (uintptr_t)res;
    }
    double t1 = now_ns();
    for (unsigned long k = 0; k < ops; k++) sink += (uintptr_t)amcc_bench::tr_item_First();
    double t2 = now_ns();
    sink += af;
    bench_report("tree_Find", t1 - t0, ops);
    bench_report("tree_First", t2 - t1, ops);
    free(keys);
    unsigned long walks = (OPS + N - 1) / N;
    unsigned long visited = 0;
    uintptr_t ai = 0;
    double t3 = now_ns();
    for (unsigned long w = 0; w < walks; w++) {
        for (amcc_bench::FItem *p = amcc_bench::tr_item_First(); p; p = amcc_bench::tr_item_Next(*p)) {
            ai += (uintptr_t)p;
            visited++;
        }
    }
    double t4 = now_ns();
    if (visited != walks * N) bench_fail(104);
    sink += ai;
    bench_report("tree_Iter", t4 - t3, visited);
    for (unsigned long i = 0; i < N; i++) amcc_bench::tr_item_Remove(*it[i]);
}

/* ---- Chained Thash: FDb.ind_item, by id ---- */
static void bench_thash(void) {
    seed_rng(4);
    fresh_rows(4 * (N + 1) + 1);
    unsigned long ok = 0;
    for (unsigned long i = 0; i < N; i++) ok += amcc_bench::ind_item_InsertMaybe(*it[i]);
    if (ok != N) bench_fail(105);
    ok = 0;
    TIMED_ROUNDS("thash_Remove", amcc_bench::ind_item_Remove(*row),
                 "thash_InsertMaybe", ok += amcc_bench::ind_item_InsertMaybe(*row), 0, (void)0);
    if (ok != ROUNDS * M) bench_fail(106);
    unsigned long ops = ROUNDS * M;
    uint64_t *keys = (uint64_t *)malloc(ops * sizeof *keys);
    uint64_t *mkeys = (uint64_t *)malloc(ops * sizeof *mkeys);
    for (unsigned long k = 0; k < ops; k++) keys[k] = it[rnd() % N]->id;
    for (unsigned long k = 0; k < ops; k++) mkeys[k] = rnd() | (1ull << 63);
    uintptr_t ah = 0, am = 0;
    double t0 = now_ns();
    for (unsigned long k = 0; k < ops; k++) ah += (uintptr_t)amcc_bench::ind_item_Find(keys[k]);
    double t1 = now_ns();
    for (unsigned long k = 0; k < ops; k++) am += (uintptr_t)amcc_bench::ind_item_Find(mkeys[k]);
    double t2 = now_ns();
    if (am != 0) bench_fail(107);
    sink += ah + am;
    bench_report("thash_Find_hit", t1 - t0, ops);
    bench_report("thash_Find_miss", t2 - t1, ops);
    free(keys);
    free(mkeys);
    for (unsigned long i = 0; i < N; i++) amcc_bench::ind_item_Remove(*it[i]);
}

/* ---- Chained Thash (random 63-bit keys): FDb.ind_item, by id ---- */
static void bench_thash_rand(void) {
    seed_rng(9);
    fresh_rows(9 * (N + 1) + 1);
    for (unsigned long i = 0; i < N; i++) {
        do { it[i]->id = (rnd() & ~(1ull << 63)) | 1ull; } while (!amcc_bench::ind_item_InsertMaybe(*it[i]));
    }
    unsigned long ok = 0;
    TIMED_ROUNDS("thash_rand_Remove", amcc_bench::ind_item_Remove(*row),
                 "thash_rand_InsertMaybe", ok += amcc_bench::ind_item_InsertMaybe(*row), 0, (void)0);
    if (ok != ROUNDS * M) bench_fail(113);
    unsigned long ops = ROUNDS * M;
    uint64_t *keys = (uint64_t *)malloc(ops * sizeof *keys);
    uint64_t *mkeys = (uint64_t *)malloc(ops * sizeof *mkeys);
    for (unsigned long k = 0; k < ops; k++) keys[k] = it[rnd() % N]->id;
    for (unsigned long k = 0; k < ops; k++) mkeys[k] = rnd() | (1ull << 63);
    uintptr_t ah = 0, am = 0;
    double t0 = now_ns();
    for (unsigned long k = 0; k < ops; k++) ah += (uintptr_t)amcc_bench::ind_item_Find(keys[k]);
    double t1 = now_ns();
    for (unsigned long k = 0; k < ops; k++) am += (uintptr_t)amcc_bench::ind_item_Find(mkeys[k]);
    double t2 = now_ns();
    if (am != 0) bench_fail(114);
    sink += ah + am;
    bench_report("thash_rand_Find_hit", t1 - t0, ops);
    bench_report("thash_rand_Find_miss", t2 - t1, ops);
    free(keys);
    free(mkeys);
    for (unsigned long i = 0; i < N; i++) amcc_bench::ind_item_Remove(*it[i]);
}

/* ---- Bheap: FDb.bh_item, by deadline ---- */
static void bench_bheap(void) {
    seed_rng(5);
    fresh_rows(5 * (N + 1) + 1);
    for (unsigned long i = 0; i < N; i++) amcc_bench::bh_item_Insert(*it[i]);
    double tr = 0.0, ti = 0.0;
    amcc_bench::FItem **out = (amcc_bench::FItem **)malloc(M * sizeof *out);
    for (unsigned long r = 0; r < ROUNDS; r++) {
        double t0 = now_ns();
        for (unsigned long k = 0; k < M; k++) out[k] = amcc_bench::bh_item_RemoveFirst();
        double t1 = now_ns();
        for (unsigned long k = 0; k < M; k++) out[k]->deadline = 1 + rnd() % (4 * N + 1);
        double t2 = now_ns();
        for (unsigned long k = 0; k < M; k++) amcc_bench::bh_item_Insert(*out[k]);
        double t3 = now_ns();
        tr += t1 - t0;
        ti += t3 - t2;
    }
    bench_report("bheap_RemoveFirst", tr, ROUNDS * M);
    bench_report("bheap_Insert", ti, ROUNDS * M);
    free(out);
    /* Remove an arbitrary element at steady state N. */
    double trem = 0.0;
    for (unsigned long r = 0; r < ROUNDS; r++) {
        unsigned long s = rnd() % N;
        double t0 = now_ns();
        for (unsigned long k = 0; k < M; k++) amcc_bench::bh_item_Remove(*win(s, k));
        double t1 = now_ns();
        for (unsigned long k = 0; k < M; k++) {
            amcc_bench::FItem *row = win(s, k);
            row->deadline = 1 + rnd() % (4 * N + 1);
            amcc_bench::bh_item_Insert(*row);
        }
        trem += t1 - t0;
    }
    bench_report("bheap_Remove", trem, ROUNDS * M);
    amcc_bench::bh_item_RemoveAll();
}

/* ---- Tary: FDb.record (Reserve, RemoveLast, Alloc, qFind, Find) ---- */
static void record_release_untimed(void) {
    amcc_bench::record_RemoveAll();
    if (amcc_bench::_db.record_elems) {
        algo_lib::malloc_FreeMem(amcc_bench::_db.record_elems,
                                 sizeof(amcc_bench::Record) * amcc_bench::_db.record_max);
        amcc_bench::_db.record_elems = NULL;
        amcc_bench::_db.record_max = 0;
    }
}

static void bench_tary(void) {
    seed_rng(6);
    unsigned long reps = (OPS + N - 1) / N;
    double trsv = 0.0;
    for (unsigned long rep = 0; rep < reps; rep++) {
        record_release_untimed();
        unsigned long added = 0;
        while (added < N) {
            unsigned long chunk = (N - added < M) ? (N - added) : M;
            double t0 = now_ns();
            amcc_bench::record_Reserve((int)chunk);
            double t1 = now_ns();
            trsv += t1 - t0;
            for (unsigned long k = 0; k < chunk; k++) {
                amcc_bench::Record &rec = amcc_bench::record_Alloc();
                rec.a = added + k + 1;
                rec.b = added + k;
            }
            added += chunk;
        }
    }
    bench_report("tary_Reserve", trsv, reps * N);
    double treml = 0.0, talloc = 0.0;
    uintptr_t aa = 0;
    for (unsigned long r = 0; r < ROUNDS; r++) {
        double t0 = now_ns();
        for (unsigned long k = 0; k < M; k++) amcc_bench::record_RemoveLast();
        double t1 = now_ns();
        for (unsigned long k = 0; k < M; k++) {
            amcc_bench::Record &rec = amcc_bench::record_Alloc();
            aa += (uintptr_t)&rec + rec.a;
        }
        double t2 = now_ns();
        treml += t1 - t0;
        talloc += t2 - t1;
    }
    if ((unsigned long)amcc_bench::record_N() != N) bench_fail(111);
    sink += aa;
    bench_report("tary_RemoveLast", treml, ROUNDS * M);
    bench_report("tary_Alloc", talloc, ROUNDS * M);
    for (unsigned long i = 0; i < N; i++) amcc_bench::record_qFind(i).a = i + 1;
    unsigned long ops = ROUNDS * M;
    uint32_t *idx = (uint32_t *)malloc(ops * sizeof *idx);
    for (unsigned long k = 0; k < ops; k++) idx[k] = (uint32_t)(rnd() % N);
    uintptr_t aq = 0, af = 0;
    double t0 = now_ns();
    for (unsigned long k = 0; k < ops; k++) aq += amcc_bench::record_qFind(idx[k]).a;
    double t1 = now_ns();
    for (unsigned long k = 0; k < ops; k++) {
        amcc_bench::Record *rec = amcc_bench::record_Find(idx[k]);
        if (rec) af += rec->a;
    }
    double t2 = now_ns();
    if (aq != af) bench_fail(112);
    sink += aq + af;
    bench_report("tary_qFind", t1 - t0, ops);
    bench_report("tary_Find", t2 - t1, ops);
    free(idx);
    record_release_untimed();
}

/* ---- xref: FItem in five indexes (ind_item, FBucket.zd_item, FOwner.zd_item,
 *      bh_item, tr_item; zd_parked's inscond is false) ---- */
static amcc_bench::FBucket **bs;
static amcc_bench::FOwner **os;
static unsigned long nb, no;
static inline void xref_prep(amcc_bench::FItem *r) {
    r->p_bucket = bs[rnd() % nb];
    r->p_owner = os[rnd() % no];
}
static void bench_xref(void) {
    seed_rng(7);
    nb = N / 16 + 1;
    no = N / 16 + 1;
    bs = (amcc_bench::FBucket **)malloc(nb * sizeof *bs);
    os = (amcc_bench::FOwner **)malloc(no * sizeof *os);
    for (unsigned long i = 0; i < nb; i++) {
        bs[i] = &amcc_bench::bucket_pool_Alloc();
        bs[i]->key = i;
    }
    for (unsigned long i = 0; i < no; i++) {
        os[i] = &amcc_bench::owner_pool_Alloc();
        os[i]->id = i + 1;
    }
    fresh_rows(7 * (N + 1) + 1);
    for (unsigned long i = 0; i < N; i++) {
        xref_prep(it[i]);
        if (!amcc_bench::item_pool_XrefMaybe(*it[i])) bench_fail(100);
    }
    TIMED_ROUNDS("xref_Unxref", amcc_bench::FItem_Uninit(*row),
                 "xref_XrefMaybe", if (!amcc_bench::item_pool_XrefMaybe(*row)) bench_fail(100), 1, xref_prep(row));
    for (unsigned long i = 0; i < N; i++) amcc_bench::FItem_Uninit(*it[i]);
    free(bs);
    free(os);
}

int main(int argc, char **argv) {
    lib_json::FDb_Init();
    algo_lib::FDb_Init();
    amcc_bench::FDb_Init();
    N = argc > 1 ? strtoul(argv[1], NULL, 10) : 1000;
    M = N / 10 ? N / 10 : 1;
    ROUNDS = (OPS + M - 1) / M;
    it = (amcc_bench::FItem **)malloc(N * sizeof *it);
    perm = (uint32_t *)malloc(N * sizeof *perm);
    seed_rng(0);
    for (unsigned long i = 0; i < N; i++) perm[i] = (uint32_t)i;
    for (unsigned long i = N - 1; i > 0; i--) {
        unsigned long j = rnd() % (i + 1);
        uint32_t t = perm[i];
        perm[i] = perm[j];
        perm[j] = t;
    }
    if (N == 1000) {
        fprintf(stderr, "amc  sizeof(FItem)=%zu sizeof(Record)=%zu\n",
                sizeof(amcc_bench::FItem), sizeof(amcc_bench::Record));
    }
    bench_tpool();
    bench_llist();
    bench_tree();
    bench_thash();
    bench_thash_rand();
    bench_bheap();
    bench_tary();
    bench_xref();
    free(it);
    free(perm);
    return (int)(sink & 0);
}
