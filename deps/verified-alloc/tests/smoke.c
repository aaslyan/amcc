#include "../alloc.h"
#include <stdio.h>
#include <stdlib.h>
static void* src(void* ctx, size_t n) { (void)ctx; return malloc(n); }
typedef struct { double d[3]; } Row;
POOL_DEFINE(Row)
int main(void)
{
    static tlsf_t h;
    int bad = 0;
    tlsf_init(&h, src, NULL, 1u << 20);
    void* ps[1000];
    for (int i = 0; i < 1000; i++) {
        size_t al = (size_t)1 << (i % 8);
        ps[i] = tlsf_alloc(&h, (size_t)(1 + (i * 37) % 3000), al);
        if (ps[i] == NULL || ((uintptr_t)ps[i] & (al - 1)) != 0) bad++;
        memset(ps[i], 0xab, (size_t)(1 + (i * 37) % 3000));
    }
    for (int i = 0; i < 1000; i += 2) tlsf_free(&h, ps[i]);
    for (int i = 1; i < 1000; i += 2) tlsf_free(&h, ps[i]);
    Row_pool rp;
    Row_pool_init(&rp, tlsf_chunk_source(&h), 16);
    Row_pool_reserve(&rp, 40);
    Row* rs[100];
    for (int i = 0; i < 100; i++) { rs[i] = Row_pool_alloc(&rp); if (!rs[i]) bad++; rs[i]->d[0] = i; }
    for (int i = 0; i < 100; i++) if (rs[i]->d[0] != i) bad++;
    for (int i = 0; i < 100; i++) Row_pool_free(&rp, rs[i]);
    Row_pool_destroy(&rp);
    printf("%s\n", bad ? "FAIL" : "ok");
    return bad != 0;
}
