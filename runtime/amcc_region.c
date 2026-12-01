/*
 * amcc_region.c -- default region source (on malloc) and the single definition
 * of the program-wide allocator state `amcc_g` for amcc_alloc.h.
 *
 * The verified heap grows by asking the region source for at least
 * AMCC_GROW_BYTES at a time and never gives a region back. This is the only
 * place a program built on AMCC calls malloc; replace it to put the heap
 * anywhere else (a static arena, huge pages, a partition's memory) — in your
 * replacement translation unit, define AMCC_STATE_IMPL before including
 * "amcc_alloc.h".
 */
#include <stdlib.h>
#define AMCC_STATE_IMPL
#include "amcc_alloc.h"

void *amcc_region(void *ctx, size_t bytes) {
  (void)ctx;
  return malloc(bytes);
}
