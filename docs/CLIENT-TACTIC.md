# Design Note: Symbolic Execution Tactic and Cursor Loop Rules for Client Code

## 1. Problem & Baseline Measurement

AMCC generates C data structures (`Tpool`, `Thash`, `Ohash`, `Zdlist`, `Atree`, `Bheap`, `Inlary`, `Tary`) together with their memory-abstraction proofs (`V.Abs m s`) and per-operation database specs (`<Ctype>_<field>_Find_spec`, `Alloc_spec`, `Insert_spec`, `Remove_spec`, `First_spec`, `Next_spec`) in `<Stem>Model.lean`.

However, proving **client business functions** written against those generated operations is currently ~20 lines of Lean proof per line of C. In `Amcc/View/ShopCheckout.lean` (809 lines total for ~35 lines of C across `Shop_CheckCart` and `Shop_PlaceOrder`), the line count breaks down as follows:

| Component in `ShopCheckout.lean` | Lines | Share | Root Cause of Proof Volume |
| :--- | :---: | :---: | :--- |
| Pure spec (`cartItemOk`, `checkCartList`, `placeOrderDb`, `tryPlaceOrder`, `tryPlaceOrder_sound`) | 90 | 11% | Essential specification & business safety theorem |
| C AST & frame definitions (`checkCartDef`, `placeOrderDef`) | 85 | 11% | Hand-written CSubset AST (to be emitted by `c2cs` in Step 2) |
| Manual `placeOrderDb` frame lemmas & `DbTyped` boilerplate | 162 | 20% | Missing automatic `s.val` / `ValAt` / `FieldFree` / `WriteOk` discharge across intermediate states |
| **`Shop_CheckCart` proof** (12 lines of C) | **234** | **29%** | Manual `forN` loop invariant with 7 `Env.get?` conjuncts re-proved across 4 branches (`Env.get?_set_ne`), plus manual `nextAfter` / `take` / `drop` list plumbing |
| **`Shop_PlaceOrder` proofs** (25 lines of C) | **238** | **29%** | Manual statement-by-statement `vex_cond`, `vex_svar`, `vex_set`, `vex_setW`, `veval_bin`, `veval_fld_eq`, repeated 3 times for `ok`, `insufficient_stock`, and `insufficient_balance` |

**Target:** Reduce `ShopCheckout.lean` from **809 lines to < 150 lines** (< 3:1 proof-to-code ratio), with a business-rule change costing a few lines of proof rather than hundreds.

---

## 2. Design of the Symbolic Execution Tactic (`Amcc/View/Tactic.lean`)

Client proofs operate on two database-level Hoare judgments in `Amcc/View/Triple.lean` and `Amcc/View/ReadOnly.lean`:
* `V.VEx q c ss s loc Q T` — mutating statement list `ss` starting from database `s` and local environment `loc`;
* `V.VExR q c ss s loc Q` — read-only statement list `ss` starting from database `s` and local environment `loc`.

### 2.1 Concrete `Env` Evaluation (`rfl` Instead of `Env.get?_set_ne`)
When `loc : Env` is kept as a concrete association list `[("cust_id", v₁), ("cust", v₂), ...]` with string-literal keys:
* `loc.get? "x"` reduces **definitionally (`rfl`)** to `some v`;
* `(loc.get? "x").isSome` reduces **definitionally (`rfl`)** to `true`;
* `loc.set "x" w` reduces **definitionally (`rfl`)** to the updated concrete list.

Maintaining `loc` in concrete form eliminates all `Env.get?_set_ne` and `Env.isSome_get?_set` subproofs.

### 2.2 Syntax-Directed Expression & Argument Evaluation (`veval_tac`, `vargs_tac`)
Given a goal `V.VEval s loc e ?v`:
1. **Literals & Null (`.lit _`, `.null _`):** Discharged by `veval_of (fun _ => rfl)`.
2. **Local variables (`.rd (.var x)`):** Discharged by `veval_var rfl`.
3. **Field reads (`.rd (.fld (.deref x) f)`):**
   Applied via `veval_fld_eq`:
   * Pointer resolution `loc.get? x = some (.ptr (Obj.row b).path)` is `rfl`.
   * Liveness `V.ValAt s (.row b) f` (`∃ t, b ∈ s.live t ∧ f ∈ V.rowVals t`) is discharged by `⟨_, by simp [*], by decide⟩` using `@[simp]` liveness preservation across `setVal`, `setIx`, and `alloc`.
   * Typed value lookup `s.val (.row b) f = .u64 ((get<Row> s₀ b).<fld>)` is discharged by `simp [*, State.setVal_same, State.setVal_other_fld, State.setVal_row_ne]` using `DbTyped s₀` on the initial state `s₀`.
4. **Binary, Unary, Cast, Ternary (`.bin`, `.un`, `.cast`, `.cond`):**
   Recursively runs `veval_tac` on sub-expressions, then discharges `evalBin` / `evalUn` / `evalCast` via `by simp [evalBin, evalUn, evalCast, *]`.
5. **Argument lists (`V.VArgs s loc es ?vs`):**
   `vargs_tac` applies `vargs_cons` + `veval_tac` on each argument and closes `[]` with `vargs_nil`.

### 2.3 Automatic Statement Stepping (`vstep`, `vsteps`, `vcall`)
`vstep` inspects the head statement of `V.VEx` or `V.VExR`:
1. **`.skip` / `.block ss`:** Applies `vex_skip` / `vexr_skip` or `vex_blk` / `vexr_blk` + `simp only [List.cons_append, List.nil_append]`.
2. **Local assignment (`.assign (.var x) e`):** Applies `vex_svar rfl (by veval_tac) ?_` (or `vexr_svar`).
3. **Field assignment (`.assign (.fld (.deref x) f) e`):**
   * First tries non-key field write `vex_set view_names rfl ⟨_, by simp [*], by decide⟩ (view.fieldFree_of (by decide)) (by veval_tac) ?_`.
   * If `f` is an index key field on a unindexed/freshly allocated row `b`, applies `vex_setW view_names rfl ⟨_, by simp [*], by decide⟩ (view.writeOk_u64 (by decide) (fun _ _ => rfl) (fun k _ o => by simp [*]) _) (by veval_tac) ?_`.
4. **Conditional (`.cond e a b`):**
   Applies `vex_cond (by veval_tac) ?_` (or `vexr_cond`). When the condition's boolean value reduces to `true` or `false` under the current hypotheses (`simp only [if_true, if_false, Bool.false_eq_true, decide_true, decide_false]`), execution continues straight through the taken branch.
5. **Return (`.ret (some e)`) / End of block (`[]`):**
   Applies `vex_ret (by veval_tac) (by simp [*])` (or `vexr_ret` / `vex_nil` / `vexr_nil`).
6. **Generated function call (`.call dst fn args`):**
   `vcall spec` steps any preceding straight-line statements with `vsteps`, then applies `vex_call_read`, `vexr_call_read`, `vex_call_some`, or `vex_call_none` with `vargs_tac` and the supplied `spec`.

---

## 3. Standard Cursor Loop Rules (`Amcc/View/Tactic.lean`)

Most business loops walk an index from `First` until `NULL`:
```c
it = <Ix>_First(owner);
while (it != NULL) {
  if (ok) {
    <check_body(it)>
  }
  it = <Ix>_Next(it);
}
return ok;
```

Instead of forcing every client function to pass the list length `n` as an extra parameter, re-state a 7-clause `Env` invariant, and re-prove `List.take_add_one`, `drop_head?_of_lt`, and `nextAfter_getElem_of_nodup`, `Amcc/View/Tactic.lean` provides two reusable cursor-loop rules:

### `vexr_cursor_while` (`First`-to-`NULL` `forW` Cursor Loop — No `n` Parameter)
Given:
* A nodup element list `cs : List Nat` with `cs.length ≤ B` (e.g., `B = 2 ^ 29`);
* A concrete frame constructor `envOf : Value → Value → Value → Value → Env` parameterized by `(sc, okV, itV, iV)` where reading/setting `okVar`, `itVar`, `iVar` reduces by `rfl` (discharged automatically via `by intros; rfl` autoParams);
* A boolean predicate `P : Nat → Bool` on element rows;
* A proof that for a single live row `ci ∈ cs`, running `body` from `envOf sc (.bool true) (.ptr (rowP ci)) iV` terminates normally in `envOf sc' (.bool (P ci)) (.ptr (rowP ci)) iV`;

`vexr_cursor_while` discharges the entire `forW` (`while (it != NULL)`) + `Next` + `ret` sequence and proves that the function returns `.bool (cs.all P)`. (`vexr_cursor_all` provides the corresponding rule for `forN` counted loops.)

**What the user proves:** Only the per-row step on a single live row `ci`, starting from a concrete `Env` where `it = .ptr (rowP ci)` and `ok = .bool true`.

---

### Cursor loops bounded by the index's count (`Amcc/View/Count.lean`)

A C programmer writes the walk without a bound or a counter:

```c
for (struct CartItem *it = Customer_zd_cart_First(cust); it != NULL; it = Customer_zd_cart_Next(it)) { ... }
```

A front end (the exchange's `c2cs`) reads it with the index's count as the bound: `it = First(o); _n = o->zd_cart_n; forW _i _n (it != NULL) { ...; it = Next(it) }`. Two facts prove such a loop on the database:

* **The count is the list's length.** `abs_cnt`: under `Abs`, an index's count field (`VIx.cntF`) at each owner holds `(s.ix k o).length`, from each index kind's `VIx.cntRead`. As client rules: `veval_cnt` (`cust->zd_cart_n`, through a pointer to the owner) and `veval_cnt_root` (`g_Storefront.rb_prod_n`, an index the root owns).
* **`vexr_walk`**: a read-only walk over a list (no row twice: `llist_ix_nodup` for a list, `rbtree_ix_nodup` for a tree) by an invariant `A i loc` on the locals after the first `i` rows, with the cursor at the row after them. Any body: unlike `vexr_cursor_while`, nothing is assumed of its shape.

`veval_tac` also evaluates `||` and `&&` now (`veval_lor_true`, `veval_lor_false`, `veval_land_false`, `veval_land_true`: the left operand's value decides which applies), so `vstep` goes through `if (prod == NULL || it->qty > prod->stock)`.

The worked example is `Amcc/View/ShopCursor.lean`: `Shop_CheckCart_Cursor` (the cart check as a cursor loop with `||`) computes `checkCartList`, as `Shop_CheckCart` does; `Shop_CountOrders` returns the number of the customer's orders, and `Shop_CountProducts` (a walk over the price tree the root owns) the number of products.

## 4. Measured Results on `ShopCheckout.lean` (Characters & ≤100-Col Lines)

Every line in `Amcc/View/ShopCheckout.lean` is ≤ 100 characters (`max = 100`), and measurements are reported in **characters** (and ≤100-col lines):

| Function | Rendered C (`Print.funDef`) | Lean AST + Frame Def | Proof Bodies (`:= by ...`) | Full Theorems (Sig + Proof) | Proof Body / AST Chars |
| :--- | :---: | :---: | :---: | :---: | :---: |
| `Shop_CheckCart` (`_spec` + `_sound`) | 501 chars (21 L) | 1,192 chars (22 L) | 1,872 chars (31 L) | 2,922 chars (48 L) | **1.57 : 1** |
| `Shop_PlaceOrder` (`_ok` + 2 reject specs) | 806 chars (31 L) | 2,408 chars (38 L) | 2,659 chars (39 L) | 4,896 chars (73 L) | **1.10 : 1** |
| `Shop_CancelOrder` (`_ok` + 3 reject specs) | 585 chars (22 L) | 1,676 chars (28 L) | 2,679 chars (44 L) | 5,477 chars (86 L) | **1.60 : 1** |
| **Total (3 functions, 9 specs)** | **1,892 chars (74 L)** | **5,276 chars (88 L)** | **7,210 chars (114 L)** | **13,295 chars (207 L)** | **1.37 : 1** |

* **Reduction by content (characters):** For the original two functions (`Shop_CheckCart` and `Shop_PlaceOrder`), the file shrank from ~41,500 chars (809 lines) to 15,321 chars (all definitions, `DbTyped`, and 5 theorems) — an ~**3.8×–4× content reduction**, with proof bodies alone at **4,531 chars** (**1.26×** the 3,600-char AST definitions).
* **Cost of a business-rule change:** Fixing `Shop_CancelOrder` to check 64-bit unsigned refund overflow on both `stock + qty` and `balance + total` and to free the `ShopOrder` row via `Storefront_ord_pool_Delete` added **0 characters** to the straight-line stepping proof of the existing checks (`vsteps` stepped through both new `if` guards automatically) and **181 characters** (2 lines) for the `Storefront_ord_pool_Delete_spec` call.

---

## 5. Independent Business Properties & Counterexample Gate (`scripts/shop-props.sh`)

Because proving that C matches a model operation (`cancelOrderDb`) only shows the two agree, the methodology pairs cheap symbolic-execution proofs with two independent checks on the spec itself:

1. **Independent business properties in Lean (`Amcc/View/ShopCheckout.lean` §1, 8,315 chars / 152 lines):**
   * `cancelOrderDb_order_gone`: After `cancelOrderDb`, `ord` is removed from `ix_Customer_zd_ord s' cust`, removed from `s'.live p_ShopOrder`, and present in `s'.free p_ShopOrder`.
   * `placeOrderDb_conserves` & `tryCancelOrder_conserves`: In unbounded `Nat` arithmetic (`.toNat`), `stock + ord.qty` and `balance + ord.total` are strictly conserved without 64-bit wraparound (`balance' ≤ balance` on place; `balance ≤ balance'` on cancel).
   * `place_then_cancel_restores`: Placing an order and then cancelling it succeeds (`tryCancelOrder s1 cust ord = some s2`) and restores `stock`, `balance`, `ix_Customer_zd_ord`, and `live p_ShopOrder` to their exact pre-order values.
2. **Executable counterexample & property gate (`scripts/shop-props.sh`):**
   * Prints the proved ASTs (`checkCartDef`, `placeOrderDef`, `cancelOrderDef`) to C via `Codegen.Print.funDef`, links them with the generated `shop_gen.c`, and runs 50,000 random operations + near-`UINT64_MAX` boundary spikes against an independent `__uint128_t` conservation and pool-accounting oracle.
   * First verifies that the unfixed variants (`BuggyCancel_RowLeak`, `BuggyCancel_OverflowWrap`, `BuggyPlace_MulWrap`) are flagged immediately, then verifies that the proved C implementation passes all 5 properties across all 50,000 operations, with 15% of orders priced so that `price * qty` wraps 2^64.

### 5.1 The rule: properties come from the requirement, in unbounded arithmetic

The first set of properties above missed a bug that `Shop_PlaceOrder` and `placeOrderDb` shared: `total = price * qty` wrapped modulo 2^64 in both, so a customer could buy 2^32 units at a price of 2^32 for nothing. Every property still held, because each was stated relative to what the code records (`balance' + ord.total = balance`), and the gate's own reference computed `price * qty` in 64 bits. The property that catches it is the requirement itself, `placeOrderDb_charges`: the order's total is `price.toNat * qty.toNat`, in `Nat`.

So, for every client function and every card:
* State each property from the requirement ("the customer pays price × quantity", "cancel frees the row"), not from what the code computes ("the balance drops by the total").
* State arithmetic in `Nat` (`.toNat`), never in the machine type; a fixed-width model shares the code's overflow.
* The executable oracle computes in a wider type (`__uint128_t`) for the same reason, and the gate includes inputs at the boundaries that make each product or sum overflow.
* Plant the old bug as a variant and check that the gate flags it; a gate that cannot fail the old code tests nothing.
