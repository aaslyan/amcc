/* Differential test, C side: runs an operation stream (see
 * tools/DiffModel.lean for the format) against alloc.h and prints one line
 * per result. Addresses print as "region offset". Regions come from
 * aligned_alloc(4096), so every alignment up to 4096 sees the same residues
 * as the model's abstract bases. */
#include "../alloc.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXREG 100000
#define MAXLIVE 1000000
#define MAXPOOL 64

static unsigned char* reg_base[MAXREG];
static size_t reg_size[MAXREG];
static size_t nreg = 0;
static size_t fails = 0;

static void* source(void* ctx, size_t bytes)
{
    void* r = NULL;
    (void)ctx;
    if (fails > 0) {
        fails--;
    } else if (nreg < MAXREG) {
        size_t sz = (bytes + 4095u) & ~(size_t)4095u;
        r = aligned_alloc(4096, sz);
        if (r != NULL) {
            reg_base[nreg] = (unsigned char*)r;
            reg_size[nreg] = sz;
            nreg++;
        }
    }
    return r;
}

static void show(const void* p)
{
    if (p == NULL) {
        printf("null\n");
    } else {
        const unsigned char* q = (const unsigned char*)p;
        size_t k;
        for (k = 0; k < nreg; k++) {
            if (q >= reg_base[k] && q < reg_base[k] + reg_size[k]) {
                printf("%zu %zu\n", k, (size_t)(q - reg_base[k]));
                return;
            }
        }
        printf("bad\n");
    }
}

typedef struct {
    void** v;
    size_t n;
} handles;

static void push(handles* h, void* p)
{
    if (h->n < MAXLIVE) {
        h->v[h->n++] = p;
    }
}

static void* take(handles* h, size_t i)
{
    size_t j = i % h->n;
    void* p = h->v[j];
    h->v[j] = h->v[h->n - 1];
    h->n--;
    return p;
}

int main(void)
{
    static tlsf_t g, hp;
    static pool_t pools[MAXPOOL];
    static handles rows[MAXPOOL];
    size_t npools = 0;
    handles glive = { malloc(sizeof(void*) * MAXLIVE), 0 };
    handles plive = { malloc(sizeof(void*) * MAXLIVE), 0 };
    char line[256];
    tlsf_init(&g, source, NULL, 0);
    tlsf_init(&hp, NULL, NULL, 0);
    while (fgets(line, sizeof line, stdin) != NULL) {
        char op[8];
        size_t x = 0, y = 0, z = 0;
        int k = sscanf(line, "%7s %zu %zu %zu", op, &x, &y, &z);
        if (k < 1) continue;
        if (strcmp(op, "init") == 0) {
            g.grow_bytes = x == 0 ? TLSF_MAX_REGION : x;
        } else if (strcmp(op, "fail") == 0) {
            fails = x;
        } else if (strcmp(op, "a") == 0) {
            void* p = tlsf_alloc(&g, x, y);
            show(p);
            if (p != NULL) push(&glive, p);
        } else if (strcmp(op, "f") == 0) {
            if (glive.n > 0) tlsf_free(&g, take(&glive, x));
        } else if (strcmp(op, "r") == 0) {
            size_t sz = (x + y + 4095u) & ~(size_t)4095u;
            unsigned char* m = aligned_alloc(4096, sz == 0 ? 4096 : sz);
            reg_base[nreg] = m;
            reg_size[nreg] = sz == 0 ? 4096 : sz;
            nreg++;
            tlsf_add_region(&hp, m + y, x);
        } else if (strcmp(op, "pa") == 0) {
            void* p = tlsf_alloc(&hp, x, y);
            show(p);
            if (p != NULL) push(&plive, p);
        } else if (strcmp(op, "pf") == 0) {
            if (plive.n > 0) tlsf_free(&hp, take(&plive, x));
        } else if (strcmp(op, "new") == 0) {
            if (npools < MAXPOOL && pool_init(&pools[npools], tlsf_chunk_source(&hp), x, y, z)) {
                rows[npools].v = malloc(sizeof(void*) * MAXLIVE);
                rows[npools].n = 0;
                npools++;
            } else {
                printf("badpool\n");
            }
        } else if (strcmp(op, "qa") == 0) {
            if (x >= npools) { printf("nopool\n"); continue; }
            void* p = pool_alloc(&pools[x]);
            show(p);
            if (p != NULL) push(&rows[x], p);
        } else if (strcmp(op, "qf") == 0) {
            if (x >= npools) { printf("nopool\n"); continue; }
            if (rows[x].n > 0) pool_free(&pools[x], take(&rows[x], y));
        } else if (strcmp(op, "qr") == 0) {
            if (x >= npools) { printf("nopool\n"); continue; }
            printf("%u\n", pool_reserve(&pools[x], y));
        } else if (strcmp(op, "qd") == 0) {
            if (x >= npools) { printf("nopool\n"); continue; }
            pool_destroy(&pools[x]);
            rows[x].n = 0;
        } else {
            printf("badop\n");
        }
    }
    return 0;
}
