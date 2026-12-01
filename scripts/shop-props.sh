#!/usr/bin/env bash
# Counterexample & Property Gate for ShopCheckout (scripts/ssim/shop.ssim):
#
# 1. Generates shop_gen.h / shop_gen.c from scripts/ssim/shop.ssim.
# 2. Extracts the exact C code of Shop_CheckCart, Shop_PlaceOrder, and
#    Shop_CancelOrder from Amcc/View/ShopCheckout.lean via Codegen.Print.funDef.
# 3. Verifies that the property harness immediately flags the business bugs of
#    the unfixed functions: CancelOrder's order row leak and 64-bit refund wrap,
#    and PlaceOrder's 64-bit price * qty wrap.
# 4. Runs 50,000 random operations + near-UINT64_MAX boundary sweeps against
#    the proved C functions, checking:
#      - Property 1: Cancelled order is unlinked and its row is freed to
#        g_Storefront.ord_pool_free (active_count + free_list_len == MAX_ORD_SLAB).
#      - Property 2: Exact __uint128_t conservation of stock and balances across
#        all PlaceOrder and CancelOrder operations.
#      - Property 3: Balances and stocks never wrap modulo 2^64.
#      - Property 4: Shop_CheckCart agrees with the reference cart predicate.
#      - Property 5: A placed order's total is price * qty in unbounded (128-bit)
#        arithmetic; an order whose total does not fit in 64 bits is refused.
set -euo pipefail
cd "$(dirname "$0")/.."

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

CFLAGS=(-std=c11 -Wall -Wextra -Werror -O2)

lake build amcc Amcc.View.ShopCheckout >/dev/null
lake exe amcc --ssim scripts/ssim/shop.ssim --out "$tmp/gen" 2>/dev/null

cat > "$tmp/EmitClient.lean" << 'EOF'
import Amcc.View.ShopCheckout
import Amcc.Codegen.Print

open Generated.shop CSubset Codegen.Print

def main : IO Unit := do
  IO.println "#include \"shop_gen.h\""
  IO.println ""
  IO.println (funDef (Env.ofProgram Generated.shop.program) checkCartDef)
  IO.println (funDef (Env.ofProgram Generated.shop.program) placeOrderDef)
  IO.println (funDef (Env.ofProgram Generated.shop.program) cancelOrderDef)
EOF

lake env lean --run "$tmp/EmitClient.lean" > "$tmp/shop_client.c"

cat > "$tmp/shop_props_driver.c" << 'EOF'
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define AMCC_STATE_IMPL
#include "amcc_alloc.h"
#include "shop_gen.h"

bool Shop_CheckCart(struct Customer *cust);
struct ShopOrder *Shop_PlaceOrder(uint64_t cust_id, uint64_t prod_id, uint64_t ord_id, uint64_t qty);
bool Shop_CancelOrder(struct Customer *cust, struct ShopOrder *ord);

#define MAX_ORD_SLAB 16

void *amcc_region(void *ctx, size_t bytes) {
    (void)ctx;
    return malloc(bytes);
}

_Noreturn void me_trap(int code) {
    fprintf(stderr, "me_trap(%d)\n", code);
    abort();
}

static size_t free_list_len(void) {
    size_t n = 0;
    struct ShopOrder *cur = g_Storefront.ord_pool_free;
    while (cur != NULL) {
        n++;
        assert(n <= MAX_ORD_SLAB * 4);
        cur = cur->ord_pool_next;
    }
    return n;
}

static void reset_db(void) {
    memset(&g_Storefront, 0, sizeof(g_Storefront));
    Storefront_ind_cust_AbsReserve(16);
    Storefront_ind_prod_AbsReserve(16);
    Storefront_ord_pool_Reserve(MAX_ORD_SLAB);
}

/* Buggy versions of CancelOrder to confirm the gate catches both bugs */
static bool BuggyCancel_RowLeak(struct Customer *cust, struct ShopOrder *ord) {
    struct Product *prod = Storefront_ind_prod_Find(ord->prod_id);
    if (prod == NULL) return false;
    prod->stock = prod->stock + ord->qty;
    cust->balance = cust->balance + ord->total;
    Customer_zd_ord_Remove(cust, ord);
    /* BUG 1: Missing Storefront_ord_pool_Delete(ord) */
    return true;
}

static bool BuggyCancel_OverflowWrap(struct Customer *cust, struct ShopOrder *ord) {
    struct Product *prod = Storefront_ind_prod_Find(ord->prod_id);
    if (prod == NULL) return false;
    /* BUG 2: Missing 64-bit unsigned overflow checks before refunding */
    prod->stock = prod->stock + ord->qty;
    cust->balance = cust->balance + ord->total;
    Customer_zd_ord_Remove(cust, ord);
    Storefront_ord_pool_Delete(ord);
    return true;
}

/* PlaceOrder as first written: the total wraps when price * qty exceeds 2^64. */
static struct ShopOrder *BuggyPlace_MulWrap(uint64_t cust_id, uint64_t prod_id, uint64_t ord_id,
                                            uint64_t qty) {
    struct Customer *c = Storefront_ind_cust_Find(cust_id);
    if (c == NULL) return NULL;
    struct Product *p = Storefront_ind_prod_Find(prod_id);
    if (p == NULL || p->stock < qty) return NULL;
    uint64_t total = p->price * qty;
    if (c->balance < total) return NULL;
    p->stock -= qty;
    c->balance -= total;
    struct ShopOrder *o = Storefront_ord_pool_Alloc();
    o->id = ord_id;
    o->prod_id = prod_id;
    o->qty = qty;
    o->total = total;
    o->p_cust = c;
    Customer_zd_ord_Insert(c, o);
    return o;
}

/* Verify that the gate catches Bug 1 (row leak), Bug 2 (refund wrap), Bug 3 (price * qty wrap) */
static void test_bug_detection_gate(void) {
    /* 1. Check that BuggyCancel_RowLeak is caught by pool conservation + free-list check */
    reset_db();
    size_t initial_free = free_list_len();
    assert(initial_free == MAX_ORD_SLAB);

    struct Customer *c = Storefront_cust_pool_Alloc();
    c->id = 1;
    c->balance = 1000000;
    Storefront_ind_cust_InsertMaybe(c);

    struct Product *p = Storefront_prod_pool_Alloc();
    p->id = 10;
    p->price = 50;
    p->stock = 1000;
    Storefront_ind_prod_InsertMaybe(p);

    struct ShopOrder *o = Shop_PlaceOrder(1, 10, 100, 2);
    assert(o != NULL && free_list_len() == initial_free - 1);
    BuggyCancel_RowLeak(c, o);
    bool caught_leak = (g_Storefront.ord_pool_free != o) && (free_list_len() != initial_free);
    assert(caught_leak && "Counterexample gate must flag order row leak");

    /* 2. Check that BuggyCancel_OverflowWrap is caught by __uint128_t conservation */
    reset_db();
    c = Storefront_cust_pool_Alloc();
    c->id = 1;
    c->balance = 1000;
    Storefront_ind_cust_InsertMaybe(c);

    p = Storefront_prod_pool_Alloc();
    p->id = 10;
    p->price = 100;
    p->stock = 50;
    Storefront_ind_prod_InsertMaybe(p);

    o = Shop_PlaceOrder(1, 10, 500, 5);
    assert(o != NULL && o->total == 500);
    /* Customer receives an external deposit bringing balance near UINT64_MAX */
    c->balance = UINT64_MAX - 100;
    __uint128_t bal_before = (__uint128_t)c->balance + (__uint128_t)o->total;
    bool ok = BuggyCancel_OverflowWrap(c, o);
    __uint128_t bal_after = (__uint128_t)c->balance;
    bool caught_wrap = (ok && bal_after != bal_before);
    assert(caught_wrap && "Counterexample gate must flag 64-bit refund wrap");

    /* 3. Check that BuggyPlace_MulWrap is caught by Property 5, and that the proved
       Shop_PlaceOrder refuses the same order without touching state. */
    reset_db();
    c = Storefront_cust_pool_Alloc();
    c->id = 1;
    c->balance = 1000;
    Storefront_ind_cust_InsertMaybe(c);
    p = Storefront_prod_pool_Alloc();
    p->id = 10;
    p->price = UINT64_MAX / 2 + 1; /* price * 2 == 2^64: wraps to 0 */
    p->stock = 50;
    Storefront_ind_prod_InsertMaybe(p);
    o = Shop_PlaceOrder(1, 10, 600, 2);
    assert(o == NULL && c->balance == 1000 && p->stock == 50 &&
           "the proved PlaceOrder must refuse a total that does not fit in 64 bits");
    o = BuggyPlace_MulWrap(1, 10, 600, 2);
    bool caught_mul = (o != NULL) && ((__uint128_t)o->total != (__uint128_t)p->price * 2);
    assert(caught_mul && "Counterexample gate must flag the price * qty wrap");
}

/* PRNG (xorshift64*) for reproducible random operation sequences */
static uint64_t rng_state = 0x853c49e6748fea9bULL;
static uint64_t rng_next(void) {
    uint64_t x = rng_state;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    rng_state = x;
    return x * 0x2545F4914F6CDD1DULL;
}

#define N_CUST 4
#define N_PROD 4

struct ActiveOrd {
    bool active;
    struct ShopOrder *ptr;
    size_t cust_idx;
    size_t prod_idx;
    uint64_t qty;
    uint64_t total;
};

static bool ord_in_cust_list(struct Customer *c, struct ShopOrder *target) {
    for (struct ShopOrder *it = Customer_zd_ord_First(c); it != NULL; it = Customer_zd_ord_Next(it)) {
        if (it == target) return true;
    }
    return false;
}

static void run_random_session(uint64_t seed, size_t n_ops) {
    rng_state = seed ? seed : 1;
    reset_db();

    struct Customer *custs[N_CUST];
    struct Product *prods[N_PROD];
    struct ActiveOrd ords[MAX_ORD_SLAB];
    memset(ords, 0, sizeof(ords));

    __uint128_t total_money_invariant = 0;
    __uint128_t total_stock_invariant = 0;

    for (size_t i = 0; i < N_CUST; i++) {
        custs[i] = Storefront_cust_pool_Alloc();
        custs[i]->id = 100 + i;
        custs[i]->balance = 10000 + (rng_next() % 50000);
        Storefront_ind_cust_InsertMaybe(custs[i]);
        total_money_invariant += (__uint128_t)custs[i]->balance;
    }

    for (size_t i = 0; i < N_PROD; i++) {
        prods[i] = Storefront_prod_pool_Alloc();
        prods[i]->id = 200 + i;
        prods[i]->price = 10 + (rng_next() % 500);
        prods[i]->stock = 100 + (rng_next() % 500);
        Storefront_ind_prod_InsertMaybe(prods[i]);
        total_stock_invariant += (__uint128_t)prods[i]->stock;
    }

    /* Populate cart items on customers for Shop_CheckCart verification */
    for (size_t i = 0; i < N_CUST; i++) {
        size_t n_items = rng_next() % 4;
        for (size_t j = 0; j < n_items; j++) {
            struct CartItem *ci = Storefront_cart_pool_Alloc();
            ci->id = (i * 10) + j + 1;
            /* Occasionally pick a non-existent product id to test missing-product path */
            ci->prod_id = (rng_next() % 8 == 0) ? 9999 : prods[rng_next() % N_PROD]->id;
            ci->qty = 1 + (rng_next() % 300);
            Customer_zd_cart_Insert(custs[i], ci);
        }
    }

    size_t active_count = 0;

    for (size_t step = 0; step < n_ops; step++) {
        uint64_t op = rng_next() % 100;

        if (op < 45) {
            /* Operation 1: Shop_PlaceOrder */
            size_t ci = rng_next() % N_CUST;
            size_t pi = rng_next() % N_PROD;
            uint64_t qty = 1 + (rng_next() % 50);
            uint64_t ord_id = (uint64_t)(step + 1);

            struct Customer *c = custs[ci];
            struct Product *p = prods[pi];
            uint64_t old_bal = c->balance;
            uint64_t old_stock = p->stock;
            /* With 15% probability, spike the price so that price * qty wraps 2^64 to a
               small number (a 64-bit reference would wrongly accept the order). */
            uint64_t old_price = p->price;
            if (rng_next() % 100 < 15) p->price = UINT64_MAX / qty + 1 + (rng_next() % 4);
            /* The requirement, in unbounded arithmetic: the customer pays price * qty. */
            __uint128_t expected_total = (__uint128_t)p->price * qty;

            bool can_place = (active_count < MAX_ORD_SLAB) &&
                             (qty <= old_stock) &&
                             (expected_total <= (__uint128_t)UINT64_MAX) &&
                             (expected_total <= (__uint128_t)old_bal);

            if (active_count < MAX_ORD_SLAB) {
                struct ShopOrder *o = Shop_PlaceOrder(c->id, p->id, ord_id, qty);
                if (can_place) {
                    assert(o != NULL);
                    /* Property 3: No 64-bit underflow wrap on PlaceOrder */
                    assert(c->balance <= old_bal);
                    assert(p->stock <= old_stock);
                    assert((__uint128_t)c->balance + (__uint128_t)o->total == (__uint128_t)old_bal);
                    assert((__uint128_t)p->stock + (__uint128_t)o->qty == (__uint128_t)old_stock);
                    assert(ord_in_cust_list(c, o));
                    /* Property 5: the total is price * qty, unbounded */
                    assert((__uint128_t)o->total == expected_total);

                    size_t slot = 0;
                    while (slot < MAX_ORD_SLAB && ords[slot].active) slot++;
                    assert(slot < MAX_ORD_SLAB);
                    ords[slot] = (struct ActiveOrd){
                        .active = true, .ptr = o, .cust_idx = ci, .prod_idx = pi,
                        .qty = o->qty, .total = o->total
                    };
                    active_count++;
                } else {
                    assert(o == NULL);
                    assert(c->balance == old_bal);
                    assert(p->stock == old_stock);
                }
            }
            p->price = old_price;
        } else if (op < 80) {
            /* Operation 2: Shop_CancelOrder (including adversarial near-UINT64_MAX tests) */
            if (active_count > 0) {
                size_t k = rng_next() % MAX_ORD_SLAB;
                while (!ords[k].active) k = (k + 1) % MAX_ORD_SLAB;

                struct ActiveOrd ao = ords[k];
                struct Customer *c = custs[ao.cust_idx];
                struct Product *p = prods[ao.prod_idx];

                /* With 20% probability, temporarily spike balance or stock near UINT64_MAX
                   to test overflow rejection in Shop_CancelOrder */
                bool spike_bal = (rng_next() % 10 == 0) && (ao.total > 0);
                bool spike_stock = (!spike_bal) && (rng_next() % 10 == 0) && (ao.qty > 0);
                uint64_t saved_bal = c->balance;
                uint64_t saved_stock = p->stock;

                if (spike_bal) {
                    uint64_t spike = UINT64_MAX - (ao.total / 2);
                    total_money_invariant += (__uint128_t)spike - (__uint128_t)saved_bal;
                    c->balance = spike;
                }
                if (spike_stock) {
                    uint64_t spike = UINT64_MAX - (ao.qty / 2);
                    total_stock_invariant += (__uint128_t)spike - (__uint128_t)saved_stock;
                    p->stock = spike;
                }

                uint64_t old_bal = c->balance;
                uint64_t old_stock = p->stock;
                bool would_overflow =
                    ((__uint128_t)old_bal + (__uint128_t)ao.total > (__uint128_t)UINT64_MAX) ||
                    ((__uint128_t)old_stock + (__uint128_t)ao.qty > (__uint128_t)UINT64_MAX);

                bool ok = Shop_CancelOrder(c, ao.ptr);
                if (would_overflow) {
                    /* Property 3: Overflow must be rejected without mutating state or leaking */
                    assert(!ok);
                    assert(c->balance == old_bal);
                    assert(p->stock == old_stock);
                    assert(ord_in_cust_list(c, ao.ptr));
                } else {
                    assert(ok);
                    /* Property 1: Order is gone from customer list and sits at head of free list */
                    assert(!ord_in_cust_list(c, ao.ptr));
                    assert(g_Storefront.ord_pool_free == ao.ptr);
                    /* Property 2 & 3: Exact conservation and no 64-bit wrap */
                    assert(c->balance >= old_bal);
                    assert(p->stock >= old_stock);
                    assert((__uint128_t)c->balance == (__uint128_t)old_bal + (__uint128_t)ao.total);
                    assert((__uint128_t)p->stock == (__uint128_t)old_stock + (__uint128_t)ao.qty);
                    ords[k].active = false;
                    active_count--;
                }

                if (spike_bal) {
                    total_money_invariant -= (__uint128_t)c->balance;
                    c->balance = saved_bal + (ok ? ao.total : 0);
                    total_money_invariant += (__uint128_t)c->balance;
                }
                if (spike_stock) {
                    total_stock_invariant -= (__uint128_t)p->stock;
                    p->stock = saved_stock + (ok ? ao.qty : 0);
                    total_stock_invariant += (__uint128_t)p->stock;
                }
            }
        } else {
            /* Operation 3: Shop_CheckCart */
            size_t ci = rng_next() % N_CUST;
            struct Customer *c = custs[ci];
            bool expected_ok = true;
            for (struct CartItem *it = Customer_zd_cart_First(c);
                 it != NULL;
                 it = Customer_zd_cart_Next(it)) {
                struct Product *p = Storefront_ind_prod_Find(it->prod_id);
                if (p == NULL || p->stock < it->qty) {
                    expected_ok = false;
                }
            }
            bool actual_ok = Shop_CheckCart(c);
            assert(actual_ok == expected_ok);
        }

        /* Global Invariant A: Exact __uint128_t conservation of money and stock */
        __uint128_t sum_money = 0;
        __uint128_t sum_stock = 0;
        for (size_t i = 0; i < N_CUST; i++) sum_money += (__uint128_t)custs[i]->balance;
        for (size_t i = 0; i < N_PROD; i++) sum_stock += (__uint128_t)prods[i]->stock;
        for (size_t i = 0; i < MAX_ORD_SLAB; i++) {
            if (ords[i].active) {
                sum_money += (__uint128_t)ords[i].total;
                sum_stock += (__uint128_t)ords[i].qty;
            }
        }
        assert(sum_money == total_money_invariant);
        assert(sum_stock == total_stock_invariant);

        /* Global Invariant B: Pool row conservation (active_count + free_list_len == MAX_ORD_SLAB) */
        assert(active_count + free_list_len() == MAX_ORD_SLAB);
    }
}

int main(void) {
    test_bug_detection_gate();
    for (uint64_t seed = 1; seed <= 100; seed++) {
        run_random_session(seed * 0x9e3779b97f4a7c15ULL, 500);
    }
    printf("shop-props: OK — bug gate caught row leak, refund wrap and price * qty wrap; "
           "50,000 random ops passed all 5 business properties\n");
    return 0;
}
EOF

cc "${CFLAGS[@]}" -Iruntime -I"$tmp/gen" \
  -o "$tmp/shop_props" \
  "$tmp/gen/shop_gen.c" "$tmp/shop_client.c" "$tmp/shop_props_driver.c"

"$tmp/shop_props"
