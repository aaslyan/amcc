import Amcc.Generated.ShopModel

/-!
# End-to-End Business Logic Proofs on `shop` (`ShopModel`)

Proves two business workflows on the `shop` e-commerce schema using the
generated typed model (`ShopModel.lean`) and turnkey `callAt` specs:

1. **`Shop_CheckCart` (loop over `Customer.zd_cart`)**:
   Walks `Customer.zd_cart` via `Customer_zd_cart_First` and `Customer_zd_cart_Next`
   inside a `forN` loop, looks up each item's `prod_id` in `Storefront_ind_prod_Find`,
   and checks `prod->stock >= it->qty`. Proved C-first with `vexr_forN` against the
   pure model predicate `checkCartList s (ix_Customer_zd_cart s cust)`.

2. **`Shop_PlaceOrder` (end-to-end order placement)**:
   Looks up customer and product by ID (`Storefront_ind_cust_Find`,
   `Storefront_ind_prod_Find`), checks stock (`qty ≤ stock`) and customer balance
   (`price * qty ≤ balance`), deducts stock and balance, allocates a new `ShopOrder`
   row (`Storefront_ord_pool_Alloc`), initializes its fields, and appends it to
   `Customer.zd_ord` (`Customer_zd_ord_Insert`). Proved end-to-end against the pure
   database transition `placeOrderDb`, together with pure algebraic theorems on
   `placeOrderDb` that require zero memory reasoning.
-/

namespace Generated.shop

open CSubset Amcc.Logic Amcc.Gen Amcc.View Amcc.Exec
open Amcc.Gen.Tpool (rowP encR)

/-! ## 1. Pure Model Operations and Algebraic Laws -/

/-- A cart item `ci` has sufficient stock if its `prod_id` resolves in `Storefront.ind_prod`
to a product `p` with `(getCartItem s ci).qty ≤ (getProduct s p).stock`. -/
def cartItemOk (s : Db) (ci : CartItemId) : Bool :=
  match find_Storefront_ind_prod s (getCartItem s ci).prod_id with
  | none => false
  | some p => decide ((getCartItem s ci).qty ≤ (getProduct s p).stock)

/-- Every cart item in `cs` has a valid product in `Storefront.ind_prod` with sufficient stock. -/
def checkCartList (s : Db) (cs : List CartItemId) : Bool :=
  cs.all (cartItemOk s)

@[simp] theorem checkCartList_nil (s : Db) : checkCartList s [] = true := rfl

@[simp] theorem checkCartList_cons (s : Db) (ci : CartItemId) (cs : List CartItemId) :
    checkCartList s (ci :: cs) = (cartItemOk s ci && checkCartList s cs) := rfl

@[simp] theorem checkCartList_append (s : Db) (xs ys : List CartItemId) :
    checkCartList s (xs ++ ys) = (checkCartList s xs && checkCartList s ys) := by
  unfold checkCartList; exact List.all_append

theorem cartItemOk_eq_true_iff (s : Db) (ci : CartItemId) :
    cartItemOk s ci = true ↔
      ∃ p, find_Storefront_ind_prod s (getCartItem s ci).prod_id = some p ∧
        (getCartItem s ci).qty ≤ (getProduct s p).stock := by
  unfold cartItemOk
  cases h : find_Storefront_ind_prod s (getCartItem s ci).prod_id with
  | none => simp
  | some p => simp

theorem checkCartList_eq_true_iff (s : Db) (cs : List CartItemId) :
    checkCartList s cs = true ↔
      ∀ ci ∈ cs, ∃ p, find_Storefront_ind_prod s (getCartItem s ci).prod_id = some p ∧
        (getCartItem s ci).qty ≤ (getProduct s p).stock := by
  simp only [checkCartList, List.all_eq_true, cartItemOk_eq_true_iff]

/-- Pure database state transition when customer `cust` places order `ord` (with `ord_id` and `qty`)
for product `prod`:
1. Deduct `qty` from `prod.stock`;
2. Deduct `prod.price * qty` from `cust.balance`;
3. Allocate `ord` from `p_ShopOrder` and set its fields;
4. Append `ord` to `Customer.zd_ord` of `cust`. -/
def placeOrderDb (s : Db) (cust : CustomerId) (prod : ProductId) (ord : ShopOrderId)
    (ord_id qty : UInt64) : Db :=
  let total := (getProduct s prod).price * qty
  let s1 := setProduct_stock s prod ((getProduct s prod).stock - qty)
  let s2 := setCustomer_balance s1 cust ((getCustomer s cust).balance - total)
  let s3 := view.alloc s2 p_ShopOrder ord
  let s4 := setShopOrder_id s3 ord ord_id
  let s5 := setShopOrder_prod_id s4 ord (getProduct s prod).id
  let s6 := setShopOrder_qty s5 ord qty
  let s7 := setShopOrder_total s6 ord total
  let s8 := setShopOrder_p_cust s7 ord (some cust)
  ins_Customer_zd_ord s8 cust ord

/-! ### Pure Algebraic Laws of `placeOrderDb` (Zero Memory Reasoning) -/

@[simp] theorem getProduct_placeOrderDb_self (s : Db) (cust : CustomerId) {prod : ProductId}
    {ord : ShopOrderId} (hne : prod ≠ ord) (ord_id qty : UInt64) :
    getProduct (placeOrderDb s cust prod ord ord_id qty) prod =
      { getProduct s prod with stock := (getProduct s prod).stock - qty } := by
  simp [placeOrderDb, hne]

@[simp] theorem getProduct_placeOrderDb_other (s : Db) (cust : CustomerId) {prod p' : ProductId}
    {ord : ShopOrderId} (hp : p' ≠ prod) (ho : p' ≠ ord) (ord_id qty : UInt64) :
    getProduct (placeOrderDb s cust prod ord ord_id qty) p' = getProduct s p' := by
  simp [placeOrderDb, hp, ho]

@[simp] theorem getCustomer_placeOrderDb_self (s : Db) {cust : CustomerId} (prod : ProductId)
    {ord : ShopOrderId} (hne : cust ≠ ord) (ord_id qty : UInt64) :
    getCustomer (placeOrderDb s cust prod ord ord_id qty) cust =
      { getCustomer s cust with balance := (getCustomer s cust).balance - (getProduct s prod).price * qty } := by
  simp [placeOrderDb, hne]

@[simp] theorem getCustomer_placeOrderDb_other (s : Db) {cust c' : CustomerId} (prod : ProductId)
    {ord : ShopOrderId} (hc : c' ≠ cust) (ho : c' ≠ ord) (ord_id qty : UInt64) :
    getCustomer (placeOrderDb s cust prod ord ord_id qty) c' = getCustomer s c' := by
  simp [placeOrderDb, hc, ho]

@[simp] theorem getShopOrder_placeOrderDb_self (s : Db) (cust : CustomerId) (prod : ProductId)
    (ord : ShopOrderId) (ord_id qty : UInt64) :
    getShopOrder (placeOrderDb s cust prod ord ord_id qty) ord =
      { id := ord_id
        prod_id := (getProduct s prod).id
        qty := qty
        total := (getProduct s prod).price * qty
        p_cust := some cust } := by
  simp [placeOrderDb]

@[simp] theorem ix_Customer_zd_ord_placeOrderDb_self (s : Db) (cust : CustomerId) (prod : ProductId)
    (ord : ShopOrderId) (ord_id qty : UInt64) :
    ix_Customer_zd_ord (placeOrderDb s cust prod ord ord_id qty) cust =
      ix_Customer_zd_ord s cust ++ [ord] := by
  unfold placeOrderDb
  rw [ix_Customer_zd_ord_ins_self]
  rfl

@[simp] theorem ix_Customer_zd_cart_placeOrderDb (s : Db) (cust : CustomerId) (prod : ProductId)
    (ord : ShopOrderId) (ord_id qty : UInt64) (c : CustomerId) :
    ix_Customer_zd_cart (placeOrderDb s cust prod ord ord_id qty) c = ix_Customer_zd_cart s c := by
  unfold placeOrderDb
  rw [ix_Customer_zd_cart_ins_Customer_zd_ord]
  rfl

@[simp] theorem find_Storefront_ind_cust_placeOrderDb (s : Db) (cust : CustomerId) (prod : ProductId)
    {ord : ShopOrderId} (ho : ∀ r ∈ ix_Storefront_ind_cust s, r ≠ ord)
    (ord_id qty : UInt64) (k : UInt64) :
    find_Storefront_ind_cust (placeOrderDb s cust prod ord ord_id qty) k =
      find_Storefront_ind_cust s k := by
  unfold find_Storefront_ind_cust
  have hix : ix_Storefront_ind_cust (placeOrderDb s cust prod ord ord_id qty) = ix_Storefront_ind_cust s := by
    unfold placeOrderDb
    rw [ix_Storefront_ind_cust_ins_Customer_zd_ord]
    rfl
  rw [hix]
  refine find?_congr (fun r hr => ?_)
  have hro : r ≠ ord := ho r hr
  by_cases hrc : r = cust
  · subst hrc; simp [getCustomer_placeOrderDb_self, hro]
  · simp [getCustomer_placeOrderDb_other, hrc, hro]

@[simp] theorem find_Storefront_ind_prod_placeOrderDb (s : Db) (cust : CustomerId) (prod : ProductId)
    {ord : ShopOrderId} (ho : ∀ r ∈ ix_Storefront_ind_prod s, r ≠ ord)
    (ord_id qty : UInt64) (k : UInt64) :
    find_Storefront_ind_prod (placeOrderDb s cust prod ord ord_id qty) k =
      find_Storefront_ind_prod s k := by
  unfold find_Storefront_ind_prod
  have hix : ix_Storefront_ind_prod (placeOrderDb s cust prod ord ord_id qty) = ix_Storefront_ind_prod s := by
    unfold placeOrderDb
    rw [ix_Storefront_ind_prod_ins_Customer_zd_ord]
    rfl
  rw [hix]
  refine find?_congr (fun r hr => ?_)
  have hro : r ≠ ord := ho r hr
  by_cases hrp : r = prod
  · subst hrp; simp [getProduct_placeOrderDb_self, hro]
  · simp [getProduct_placeOrderDb_other, hrp, hro]

/-- Pure high-level `tryPlaceOrder` specification: succeeds iff customer and product exist,
`qty ≤ stock`, and `price * qty ≤ balance`. -/
def tryPlaceOrder (s : Db) (cust_id prod_id ord_id qty : UInt64) : Option (Db × ShopOrderId) :=
  match find_Storefront_ind_cust s cust_id, find_Storefront_ind_prod s prod_id, s.free p_ShopOrder with
  | some cust, some prod, ord :: _ =>
    let total := (getProduct s prod).price * qty
    if qty ≤ (getProduct s prod).stock ∧ total ≤ (getCustomer s cust).balance then
      some (placeOrderDb s cust prod ord ord_id qty, ord)
    else
      none
  | _, _, _ => none

/-- Business safety law: `tryPlaceOrder` only places an order when `qty ≤ stock` and
`price * qty ≤ balance`, and the resulting order is appended to `Customer.zd_ord`. -/
theorem tryPlaceOrder_sound {s s' : Db} {cust_id prod_id ord_id qty : UInt64} {ord : ShopOrderId}
    (h : tryPlaceOrder s cust_id prod_id ord_id qty = some (s', ord)) :
    ∃ cust prod,
      find_Storefront_ind_cust s cust_id = some cust ∧
      find_Storefront_ind_prod s prod_id = some prod ∧
      qty ≤ (getProduct s prod).stock ∧
      (getProduct s prod).price * qty ≤ (getCustomer s cust).balance ∧
      s' = placeOrderDb s cust prod ord ord_id qty ∧
      ord ∈ ix_Customer_zd_ord s' cust := by
  unfold tryPlaceOrder at h
  cases hcust : find_Storefront_ind_cust s cust_id <;>
  cases hprod : find_Storefront_ind_prod s prod_id <;>
  cases hfree : s.free p_ShopOrder <;>
  simp [hcust, hprod, hfree] at h
  case some.some.cons cust prod ord0 rest =>
    obtain ⟨⟨hstock, hbal⟩, rfl, rfl⟩ := h
    refine ⟨cust, prod, rfl, rfl, hstock, hbal, rfl, ?_⟩
    simp [ix_Customer_zd_ord_placeOrderDb_self]

/-! ## 2. Database Typing Invariant for Scalar Fields -/

/-- Well-typed `u64` value fields on live rows of `s`. -/
structure DbTyped (s : Db) : Prop where
  cust_id : ∀ b ∈ s.live p_Customer, s.val (.row b) "id" = .u64 (getCustomer s b).id
  cust_bal : ∀ b ∈ s.live p_Customer, s.val (.row b) "balance" = .u64 (getCustomer s b).balance
  prod_id : ∀ b ∈ s.live p_Product, s.val (.row b) "id" = .u64 (getProduct s b).id
  prod_price : ∀ b ∈ s.live p_Product, s.val (.row b) "price" = .u64 (getProduct s b).price
  prod_stock : ∀ b ∈ s.live p_Product, s.val (.row b) "stock" = .u64 (getProduct s b).stock
  cart_prod_id : ∀ b ∈ s.live p_CartItem, s.val (.row b) "prod_id" = .u64 (getCartItem s b).prod_id
  cart_qty : ∀ b ∈ s.live p_CartItem, s.val (.row b) "qty" = .u64 (getCartItem s b).qty

theorem veval_fld_eq {s : Db} {loc : Env} {x f : Ident} {y : Obj} {v : Value}
    (hx : loc.get? x = some (.ptr y.path)) (hy : view.ValAt s y f) (hv : s.val y f = v) :
    view.VEval s loc (.rd (.fld (.deref x) f)) v :=
  hv ▸ veval_fld hx hy

theorem find_ind_cust_mem {s : Db} {k : UInt64} {cust : CustomerId}
    (h : find_Storefront_ind_cust s k = some cust) :
    cust ∈ ix_Storefront_ind_cust s ∧ (getCustomer s cust).id = k := by
  unfold find_Storefront_ind_cust at h
  exact ⟨List.mem_of_find?_eq_some h, beq_iff_eq.mp (List.find?_some (p := fun b => (getCustomer s b).id == k) h)⟩

theorem find_ind_prod_mem {s : Db} {k : UInt64} {prod : ProductId}
    (h : find_Storefront_ind_prod s k = some prod) :
    prod ∈ ix_Storefront_ind_prod s ∧ (getProduct s prod).id = k := by
  unfold find_Storefront_ind_prod at h
  exact ⟨List.mem_of_find?_eq_some h, beq_iff_eq.mp (List.find?_some (p := fun b => (getProduct s b).id == k) h)⟩

/-! ## 3. C Implementation and Loop Proof of `Shop_CheckCart` -/

/-- Loop body of `Shop_CheckCart`:
```c
if (ok) {
  prod = Storefront_ind_prod_Find(it->prod_id);
  if (prod == NULL) {
    ok = false;
  } else {
    if (prod->stock < it->qty) {
      ok = false;
    }
  }
  it = Customer_zd_cart_Next(it);
}
```
-/
def checkCartStep : List Stmt :=
  [ .cond (.rd (.var "ok"))
      (.block
        [ .call (some "prod") "Storefront_ind_prod_Find" [.rd (.fld (.deref "it") "prod_id")]
        , .cond (.bin .eq (.rd (.var "prod")) (.null (.ptr (.strct "Product"))))
            (.assign (.var "ok") (.lit (.bool false)))
            (.cond (.bin .lt (.rd (.fld (.deref "prod") "stock")) (.rd (.fld (.deref "it") "qty")))
              (.assign (.var "ok") (.lit (.bool false)))
              .skip)
        , .call (some "it") "Customer_zd_cart_Next" [.rd (.var "it")] ])
      .skip ]

/-- Function body of `Shop_CheckCart(Customer *cust, uint32_t n)`. -/
def checkCartStmts : List Stmt :=
  [ .call (some "it") "Customer_zd_cart_First" [.rd (.var "cust")]
  , .forN "i" (.var "n") (.block checkCartStep)
  , .ret (some (.rd (.var "ok"))) ]

/-- `FunDef` for `Shop_CheckCart`. -/
def checkCartDef : FunDef where
  name := "Shop_CheckCart"
  params := [("cust", .ptr (.strct "Customer")), ("n", .scalar .u32)]
  ret := some (.scalar .bool)
  locals :=
    [ { name := "ok", ty := .scalar .bool, init := .lit (.bool true) }
    , { name := "it", ty := .ptr (.strct "CartItem"), init := .null (.ptr (.strct "CartItem")) }
    , { name := "prod", ty := .ptr (.strct "Product"), init := .null (.ptr (.strct "Product")) }
    , { name := "i", ty := .scalar .u32, init := .lit (.u32 0) } ]
  body := .block checkCartStmts

/-- Helper: updating an existing local variable sets its lookup to `some v`. -/
theorem get?_set_of_isSome {e : Env} {x : Ident} (h : (e.get? x).isSome) (v : Value) :
    (e.set x v).get? x = some v := by
  rw [Env.get?_set_self]
  cases hg : e.get? x <;> simp_all

/-- Loop invariant for `Shop_CheckCart` at iteration `i`:
* `ok` holds `checkCartList s (cs.take i)`
* Whenever `checkCartList s (cs.take i) = true`, `it` holds `encR (cs.drop i).head?`. -/
def checkCartInv (s : Db) (cust : CustomerId) (i : Nat) (loc : Env) : Prop :=
  let cs := ix_Customer_zd_cart s cust
  loc.get? "cust" = some (.ptr (rowP cust)) ∧
  loc.get? "n" = some (.u32 (UInt32.ofNat cs.length)) ∧
  loc.get? "ok" = some (.bool (checkCartList s (cs.take i))) ∧
  (loc.get? "prod").isSome ∧
  (loc.get? "i").isSome ∧
  (loc.get? "it").isSome ∧
  (checkCartList s (cs.take i) = true → loc.get? "it" = some (encR (cs.drop i).head?))

theorem checkCartStep_vexr {q : Program} (hE : ExtOf program q) {d : Nat}
    {s : Db} (hT : DbTyped s) {cust : CustomerId} (hcust : cust ∈ s.live p_Customer)
    (hnd : (ix_Customer_zd_cart s cust).Nodup)
    (hlive_ci : ∀ ci ∈ ix_Customer_zd_cart s cust, ci ∈ s.live p_CartItem)
    (hlive_pr : ∀ pr ∈ ix_Storefront_ind_prod s, pr ∈ s.live p_Product)
    {i : Nat} {loc : Env} (hi : i < (ix_Customer_zd_cart s cust).length)
    (hI : checkCartInv s cust i loc) :
    view.VExR q (cl q (d + 2)) checkCartStep s (loc.set "i" (.u32 (UInt32.ofNat i)))
      (fun loc' o => o = .normal ∧ checkCartInv s cust (i + 1) loc') := by
  obtain ⟨hloc_c, hloc_n, hloc_ok, hloc_pr, hloc_i, hloc_it, hloc_cur⟩ := hI
  let cs := ix_Customer_zd_cart s cust
  let loc0 := loc.set "i" (.u32 (UInt32.ofNat i))
  have h0_ok : loc0.get? "ok" = some (.bool (checkCartList s (cs.take i))) := by
    simpa [loc0, Env.get?_set_ne] using hloc_ok
  unfold checkCartStep
  refine vexr_cond (veval_var h0_ok) ?_
  cases hok : checkCartList s (cs.take i) with
  | false =>
    simp only [Bool.false_eq_true, if_false]
    refine vexr_skip (vexr_nil ⟨rfl, ?_⟩)
    have htake1 : checkCartList s (cs.take (i + 1)) = false := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, checkCartList_append, hok]
      rfl
    refine ⟨by simpa [loc0, Env.get?_set_ne] using hloc_c,
            by simpa [loc0, Env.get?_set_ne] using hloc_n,
            by rw [htake1, ← hok]; exact h0_ok,
            by simpa [loc0, Env.isSome_get?_set] using hloc_pr,
            by simpa [loc0, Env.isSome_get?_set] using hloc_i,
            by simpa [loc0, Env.isSome_get?_set] using hloc_it,
            fun h => by rw [htake1] at h; cases h⟩
  | true =>
    simp only [if_true]
    refine vexr_blk ?_
    simp only [List.cons_append, List.nil_append]
    let ci := cs[i]
    have hci_mem : ci ∈ cs := List.getElem_mem hi
    have hci_live : ci ∈ s.live p_CartItem := hlive_ci ci hci_mem
    have hit_eq : loc0.get? "it" = some (.ptr (Obj.row ci).path) := by
      have h1 := hloc_cur hok
      rw [drop_head?_of_lt hi] at h1
      simpa [loc0, Env.get?_set_ne, encR, Obj.path] using h1
    have hval_pid : view.ValAt s (.row ci) "prod_id" := ⟨p_CartItem, hci_live, by decide⟩
    have hval_qty : view.ValAt s (.row ci) "qty" := ⟨p_CartItem, hci_live, by decide⟩
    have hev_pid : view.VEval s loc0 (.rd (.fld (.deref "it") "prod_id")) (.u64 (getCartItem s ci).prod_id) :=
      veval_fld_eq hit_eq hval_pid (hT.cart_prod_id ci hci_live)
    have h0_pr : (loc0.get? "prod").isSome := by simpa [loc0, Env.isSome_get?_set] using hloc_pr
    refine vexr_call_read hE (d := d + 1) h0_pr (vargs_cons hev_pid vargs_nil)
      (fun m hA => Storefront_ind_prod_Find_spec hA (getCartItem s ci).prod_id d) ?_
    let loc1 := loc0.set "prod" (encR (find_Storefront_ind_prod s (getCartItem s ci).prod_id))
    change view.VExR q (cl q (d + 2)) _ s loc1 _
    cases hfind : find_Storefront_ind_prod s (getCartItem s ci).prod_id with
    | none =>
      have h1_pr : loc1.get? "prod" = some .null := by
        simpa [loc1, hfind, encR] using get?_set_of_isSome h0_pr (encR none)
      refine vexr_cond (β := true)
        (veval_bin (by decide) (by decide) (veval_var h1_pr) (veval_of (fun _ => rfl)) rfl) ?_
      simp only [if_true]
      have h1_ok : (loc1.get? "ok").isSome := by
        have hok_some : (loc.get? "ok").isSome := by rw [hloc_ok]; rfl
        simpa [loc1, loc0, Env.isSome_get?_set] using hok_some
      refine vexr_svar h1_ok (veval_of (fun _ => rfl)) ?_
      let loc2 := loc1.set "ok" (.bool false)
      have h2_it : loc2.get? "it" = some (.ptr (rowP ci)) := by
        simpa [loc2, loc1, Env.get?_set_ne, Obj.path] using hit_eq
      refine vexr_call_read hE (d := d + 1) (by rw [h2_it]; rfl) (vargs_cons (veval_var h2_it) vargs_nil)
        (fun m hA => Customer_zd_cart_Next_spec hA hcust hci_mem (d + 1)) ?_
      refine vexr_nil ⟨rfl, ?_⟩
      have hci_ok : cartItemOk s ci = false := by simp [cartItemOk, hfind]
      have htake1 : checkCartList s (cs.take (i + 1)) = false := by
        rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, checkCartList_append,
            hok, checkCartList_cons, hci_ok]
        rfl
      refine ⟨by simpa [loc2, loc1, loc0, Env.get?_set_ne] using hloc_c,
              by simpa [loc2, loc1, loc0, Env.get?_set_ne] using hloc_n,
              by change (loc2.set "it" _).get? "ok" = some (.bool (checkCartList s (cs.take (i + 1))))
                 rw [htake1]
                 simpa [loc2, Env.get?_set_ne] using get?_set_of_isSome h1_ok (.bool false),
              by simpa [loc2, loc1, loc0, Env.isSome_get?_set] using hloc_pr,
              by simpa [loc2, loc1, loc0, Env.isSome_get?_set] using hloc_i,
              by simpa [loc2, loc1, loc0, Env.isSome_get?_set] using hloc_it,
              fun h => by rw [htake1] at h; cases h⟩
    | some pr =>
      have h1_pr : loc1.get? "prod" = some (.ptr (Obj.row pr).path) := by
        simpa [loc1, hfind, encR, Obj.path] using get?_set_of_isSome h0_pr (encR (some pr))
      have hpr_live : pr ∈ s.live p_Product := hlive_pr pr (find_ind_prod_mem hfind).1
      refine vexr_cond (β := false)
        (veval_bin (by decide) (by decide) (veval_var h1_pr) (veval_of (fun _ => rfl)) rfl) ?_
      simp only [Bool.false_eq_true, if_false]
      have h1_it : loc1.get? "it" = some (.ptr (Obj.row ci).path) := by
        simpa [loc1, Env.get?_set_ne] using hit_eq
      have hev_stock : view.VEval s loc1 (.rd (.fld (.deref "prod") "stock")) (.u64 (getProduct s pr).stock) :=
        veval_fld_eq h1_pr ⟨p_Product, hpr_live, by decide⟩ (hT.prod_stock pr hpr_live)
      have hev_qty : view.VEval s loc1 (.rd (.fld (.deref "it") "qty")) (.u64 (getCartItem s ci).qty) :=
        veval_fld_eq h1_it hval_qty (hT.cart_qty ci hci_live)
      refine vexr_cond
        (veval_bin (by decide) (by decide) hev_stock hev_qty rfl) ?_
      by_cases hlt : (getProduct s pr).stock < (getCartItem s ci).qty
      · simp only [hlt, decide_true, if_true]
        have h1_ok : (loc1.get? "ok").isSome := by
          have hok_some : (loc.get? "ok").isSome := by rw [hloc_ok]; rfl
          simpa [loc1, loc0, Env.isSome_get?_set] using hok_some
        refine vexr_svar h1_ok (veval_of (fun _ => rfl)) ?_
        let loc2 := loc1.set "ok" (.bool false)
        have h2_it : loc2.get? "it" = some (.ptr (rowP ci)) := by
          simpa [loc2, Env.get?_set_ne, Obj.path] using h1_it
        refine vexr_call_read hE (d := d + 1) (by rw [h2_it]; rfl) (vargs_cons (veval_var h2_it) vargs_nil)
          (fun m hA => Customer_zd_cart_Next_spec hA hcust hci_mem (d + 1)) ?_
        refine vexr_nil ⟨rfl, ?_⟩
        have hle : ¬ ((getCartItem s ci).qty ≤ (getProduct s pr).stock) := Nat.not_le_of_gt hlt
        have hci_ok : cartItemOk s ci = false := by simp [cartItemOk, hfind, hle]
        have htake1 : checkCartList s (cs.take (i + 1)) = false := by
          rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, checkCartList_append,
              hok, checkCartList_cons, hci_ok]
          rfl
        refine ⟨by simpa [loc2, loc1, loc0, Env.get?_set_ne] using hloc_c,
                by simpa [loc2, loc1, loc0, Env.get?_set_ne] using hloc_n,
                by change (loc2.set "it" _).get? "ok" = some (.bool (checkCartList s (cs.take (i + 1))))
                   rw [htake1]
                   simpa [loc2, Env.get?_set_ne] using get?_set_of_isSome h1_ok (.bool false),
                by simpa [loc2, loc1, loc0, Env.isSome_get?_set] using hloc_pr,
                by simpa [loc2, loc1, loc0, Env.isSome_get?_set] using hloc_i,
                by simpa [loc2, loc1, loc0, Env.isSome_get?_set] using hloc_it,
                fun h => by rw [htake1] at h; cases h⟩
      · simp only [hlt, decide_false, Bool.false_eq_true, if_false]
        refine vexr_skip ?_
        have h1_it' : loc1.get? "it" = some (.ptr (rowP ci)) := by simpa [Obj.path] using h1_it
        refine vexr_call_read hE (d := d + 1) (by rw [h1_it']; rfl) (vargs_cons (veval_var h1_it') vargs_nil)
          (fun m hA => Customer_zd_cart_Next_spec hA hcust hci_mem (d + 1)) ?_
        refine vexr_nil ⟨rfl, ?_⟩
        have hle : (getCartItem s ci).qty ≤ (getProduct s pr).stock := Nat.not_lt.mp hlt
        have hci_ok : cartItemOk s ci = true := by simp [cartItemOk, hfind, hle]
        have htake1 : checkCartList s (cs.take (i + 1)) = true := by
          rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, checkCartList_append,
              hok, checkCartList_cons, hci_ok]
          rfl
        have hnext := nextAfter_getElem_of_nodup hnd hi
        have h1_it_isSome : (loc1.get? "it").isSome := by rw [h1_it']; rfl
        refine ⟨by simpa [loc1, loc0, Env.get?_set_ne] using hloc_c,
                by simpa [loc1, loc0, Env.get?_set_ne] using hloc_n,
                by rw [htake1, ← hok]; simpa [loc1, loc0, Env.get?_set_ne] using hloc_ok,
                by simpa [loc1, loc0, Env.isSome_get?_set] using hloc_pr,
                by simpa [loc1, loc0, Env.isSome_get?_set] using hloc_i,
                by simpa [loc1, loc0, Env.isSome_get?_set] using hloc_it,
                fun _ => by
                  have hset := get?_set_of_isSome h1_it_isSome (encR (cs.drop (i + 1)).head?)
                  simpa [cs, ci, hnext] using hset⟩

/-- End-to-end `callAt` specification for `Shop_CheckCart`:
walks `Customer.zd_cart` in C and returns `checkCartList s (ix_Customer_zd_cart s cust)`. -/
theorem Shop_CheckCart_spec {q : Program} (hE : ExtOf program q)
    (hlk : lookupFun q "Shop_CheckCart" = .ok checkCartDef)
    {m : Mem} {s : Db} (hA : view.Abs m s) (hT : DbTyped s)
    {cust : CustomerId} (hcust : cust ∈ s.live p_Customer)
    {n : UInt32} (hn : n.toNat = (ix_Customer_zd_cart s cust).length) (d : Nat) :
    callAt q (d + 2) m "Shop_CheckCart" [.ptr (rowP cust), .u32 n] =
      .ok (m, some (.bool (checkCartList s (ix_Customer_zd_cart s cust)))) := by
  have hn_eq : UInt32.ofNat (ix_Customer_zd_cart s cust).length = n := by
    rw [← hn, UInt32.ofNat_toNat]
  have hnd : (ix_Customer_zd_cart s cust).Nodup :=
    llist_ix_nodup (k := i_Customer_zd_cart) (⟨cust, hcust, rfl⟩ : view.Owner s i_Customer_zd_cart (.row cust))
      (fun _ _ _ _ h => h) hA
  have hlive_ci : ∀ ci ∈ ix_Customer_zd_cart s cust, ci ∈ s.live p_CartItem :=
    fun ci hci => abs_live_of_mem_ix hA (k := i_Customer_zd_cart) (o := .row cust) hci
  have hlive_pr : ∀ pr ∈ ix_Storefront_ind_prod s, pr ∈ s.live p_Product :=
    fun pr hpr => abs_live_of_mem_ix hA (k := i_Storefront_ind_prod) (o := .glob view.g) hpr
  let fr : Env :=
    [ ("cust", .ptr (rowP cust))
    , ("n", .u32 n)
    , ("ok", .bool true)
    , ("it", .null)
    , ("prod", .null)
    , ("i", .u32 0) ]
  refine vcallR hlk (fr := fr) (fun _ => rfl) rfl ?_ hA
  unfold checkCartStmts
  refine vexr_call_read hE (d := d + 1) rfl (vargs_cons (veval_var rfl) vargs_nil)
    (fun m0 hA0 => Customer_zd_cart_First_spec hA0 hcust (d + 1)) ?_
  let fr1 := fr.set "it" (encR (ix_Customer_zd_cart s cust).head?)
  refine vexr_forN (n := (ix_Customer_zd_cart s cust).length)
    (fun m0 _ => by
      show Except.ok n.toNat = Except.ok (ix_Customer_zd_cart s cust).length
      rw [hn])
    (checkCartInv s cust)
    ⟨rfl, by
      show some (Value.u32 n) = some (Value.u32 (UInt32.ofNat (ix_Customer_zd_cart s cust).length))
      rw [hn_eq],
     rfl, rfl, rfl, rfl, fun _ => rfl⟩
    (fun i loc' hi hI => checkCartStep_vexr hE hT hcust hnd hlive_ci hlive_pr hi hI)
    (fun loc' hI => ?_)
  obtain ⟨_, _, hok_n, _⟩ := hI
  rw [List.take_length] at hok_n
  have hok_n' : (loc'.set "i" (.u32 (UInt32.ofNat (ix_Customer_zd_cart s cust).length))).get? "ok" =
      some (.bool (checkCartList s (ix_Customer_zd_cart s cust))) := by
    simpa [Env.get?_set_ne] using hok_n
  exact vexr_ret (veval_var hok_n') rfl

/-- Soundness corollary for `Shop_CheckCart`: whenever the C function returns `true`,
every cart item in `ix_Customer_zd_cart s cust` refers to an existing product in
`Storefront.ind_prod` with `qty ≤ stock`. -/
theorem Shop_CheckCart_sound {q : Program} (hE : ExtOf program q)
    (hlk : lookupFun q "Shop_CheckCart" = .ok checkCartDef)
    {m : Mem} {s : Db} (hA : view.Abs m s) (hT : DbTyped s)
    {cust : CustomerId} (hcust : cust ∈ s.live p_Customer)
    {n : UInt32} (hn : n.toNat = (ix_Customer_zd_cart s cust).length) {d : Nat}
    (hcall : callAt q (d + 2) m "Shop_CheckCart" [.ptr (rowP cust), .u32 n] = .ok (m, some (.bool true))) :
    ∀ ci ∈ ix_Customer_zd_cart s cust, ∃ p,
      find_Storefront_ind_prod s (getCartItem s ci).prod_id = some p ∧
      (getCartItem s ci).qty ≤ (getProduct s p).stock := by
  rw [Shop_CheckCart_spec hE hlk hA hT hcust hn d] at hcall
  have hok : checkCartList s (ix_Customer_zd_cart s cust) = true := by
    injection hcall with h1
    injection h1 with _ h2
    injection h2 with h3
    injection h3
  exact (checkCartList_eq_true_iff s (ix_Customer_zd_cart s cust)).mp hok

/-! ## 4. C Implementation and End-to-End Proof of `Shop_PlaceOrder` -/

/-- Statements of `Shop_PlaceOrder(uint64_t cust_id, uint64_t prod_id, uint64_t ord_id, uint64_t qty)`. -/
def placeOrderStmts : List Stmt :=
  [ .call (some "cust") "Storefront_ind_cust_Find" [.rd (.var "cust_id")]
  , .cond (.bin .eq (.rd (.var "cust")) (.null (.ptr (.strct "Customer"))))
      (.ret (some (.null (.ptr (.strct "ShopOrder")))))
      .skip
  , .call (some "prod") "Storefront_ind_prod_Find" [.rd (.var "prod_id")]
  , .cond (.bin .eq (.rd (.var "prod")) (.null (.ptr (.strct "Product"))))
      (.ret (some (.null (.ptr (.strct "ShopOrder")))))
      .skip
  , .cond (.bin .lt (.rd (.fld (.deref "prod") "stock")) (.rd (.var "qty")))
      (.ret (some (.null (.ptr (.strct "ShopOrder")))))
      .skip
  , .assign (.var "total") (.bin .mul (.rd (.fld (.deref "prod") "price")) (.rd (.var "qty")))
  , .cond (.bin .lt (.rd (.fld (.deref "cust") "balance")) (.rd (.var "total")))
      (.ret (some (.null (.ptr (.strct "ShopOrder")))))
      .skip
  , .assign (.fld (.deref "prod") "stock")
      (.bin .sub (.rd (.fld (.deref "prod") "stock")) (.rd (.var "qty")))
  , .assign (.fld (.deref "cust") "balance")
      (.bin .sub (.rd (.fld (.deref "cust") "balance")) (.rd (.var "total")))
  , .call (some "ord") "Storefront_ord_pool_Alloc" []
  , .assign (.fld (.deref "ord") "id") (.rd (.var "ord_id"))
  , .assign (.fld (.deref "ord") "prod_id") (.rd (.var "prod_id"))
  , .assign (.fld (.deref "ord") "qty") (.rd (.var "qty"))
  , .assign (.fld (.deref "ord") "total") (.rd (.var "total"))
  , .assign (.fld (.deref "ord") "p_cust") (.rd (.var "cust"))
  , .call none "Customer_zd_ord_Insert" [.rd (.var "cust"), .rd (.var "ord")]
  , .ret (some (.rd (.var "ord"))) ]

/-- `FunDef` for `Shop_PlaceOrder`. -/
def placeOrderDef : FunDef where
  name := "Shop_PlaceOrder"
  params :=
    [ ("cust_id", .scalar .u64)
    , ("prod_id", .scalar .u64)
    , ("ord_id", .scalar .u64)
    , ("qty", .scalar .u64) ]
  ret := some (.ptr (.strct "ShopOrder"))
  locals :=
    [ { name := "cust", ty := .ptr (.strct "Customer"), init := .null (.ptr (.strct "Customer")) }
    , { name := "prod", ty := .ptr (.strct "Product"), init := .null (.ptr (.strct "Product")) }
    , { name := "ord", ty := .ptr (.strct "ShopOrder"), init := .null (.ptr (.strct "ShopOrder")) }
    , { name := "total", ty := .scalar .u64, init := .lit (.u64 0) } ]
  body := .block placeOrderStmts

/-- Initial frame of `Shop_PlaceOrder`. -/
def placeOrderFrame (cust_id prod_id ord_id qty : UInt64) : Env :=
  [ ("cust_id", .u64 cust_id)
  , ("prod_id", .u64 prod_id)
  , ("ord_id", .u64 ord_id)
  , ("qty", .u64 qty)
  , ("cust", .null)
  , ("prod", .null)
  , ("ord", .null)
  , ("total", .u64 0) ]

/-- End-to-end `VEx` proof for `Shop_PlaceOrder` when stock and balance are sufficient:
produces `placeOrderDb s cust prod ord ord_id qty` and returns `rowP ord` with no traps (`T := fun _ => False`). -/
theorem placeOrder_ok_vex {q : Program} (hE : ExtOf program q) {d : Nat}
    {s : Db} (hT : DbTyped s)
    {cust_id prod_id ord_id qty : UInt64}
    {cust : CustomerId} (hcust_find : find_Storefront_ind_cust s cust_id = some cust)
    (hcust_live : cust ∈ s.live p_Customer)
    {prod : ProductId} (hprod_find : find_Storefront_ind_prod s prod_id = some prod)
    (hprod_live : prod ∈ s.live p_Product)
    (hstock : qty ≤ (getProduct s prod).stock)
    (hbal : (getProduct s prod).price * qty ≤ (getCustomer s cust).balance)
    {ord : ShopOrderId} {rest : List ShopOrderId} (hfree : s.free p_ShopOrder = ord :: rest)
    (hout_ix : ∀ k o, ord ∉ s.ix k o)
    (hlen : (ix_Customer_zd_ord s cust).length + 3 < 2 ^ 29) :
    view.VEx q (cl q (d + 2)) placeOrderStmts s (placeOrderFrame cust_id prod_id ord_id qty)
      (fun s' _ o => s' = placeOrderDb s cust prod ord ord_id qty ∧ o = .ret (some (.ptr (rowP ord))))
      (fun _ => False) := by
  have hprod_id_eq : (getProduct s prod).id = prod_id := (find_ind_prod_mem hprod_find).2
  unfold placeOrderStmts
  -- 1. cust = Storefront_ind_cust_Find(cust_id)
  refine vex_call_read hE (d := d + 1) rfl (vargs_cons (veval_var rfl) vargs_nil)
    (fun m hA => Storefront_ind_cust_Find_spec hA cust_id d) ?_
  rw [hcust_find]
  -- 2. if (cust == NULL)
  refine vex_cond (β := false)
    (veval_bin (by decide) (by decide) (veval_var rfl) (veval_of (fun _ => rfl)) rfl) ?_
  simp only [Bool.false_eq_true, if_false]
  refine vex_skip ?_
  -- 3. prod = Storefront_ind_prod_Find(prod_id)
  refine vex_call_read hE (d := d + 1) rfl (vargs_cons (veval_var rfl) vargs_nil)
    (fun m hA => Storefront_ind_prod_Find_spec hA prod_id d) ?_
  rw [hprod_find]
  -- 4. if (prod == NULL)
  refine vex_cond (β := false)
    (veval_bin (by decide) (by decide) (veval_var rfl) (veval_of (fun _ => rfl)) rfl) ?_
  simp only [Bool.false_eq_true, if_false]
  refine vex_skip ?_
  -- 5. if (prod->stock < qty)
  refine vex_cond (β := false)
    (veval_bin (by decide) (by decide)
      (veval_fld_eq (y := .row prod) rfl ⟨p_Product, hprod_live, by decide⟩ (hT.prod_stock prod hprod_live))
      (veval_var rfl) (by simp [evalBin, hstock])) ?_
  simp only [Bool.false_eq_true, if_false]
  refine vex_skip ?_
  -- 6. total = prod->price * qty
  refine vex_svar rfl
    (veval_bin (by decide) (by decide)
      (veval_fld_eq (y := .row prod) rfl ⟨p_Product, hprod_live, by decide⟩ (hT.prod_price prod hprod_live))
      (veval_var rfl) rfl) ?_
  -- 7. if (cust->balance < total)
  refine vex_cond (β := false)
    (veval_bin (by decide) (by decide)
      (veval_fld_eq (y := .row cust) rfl ⟨p_Customer, hcust_live, by decide⟩ (hT.cust_bal cust hcust_live))
      (veval_var rfl) (by simp [evalBin, hbal])) ?_
  simp only [Bool.false_eq_true, if_false]
  refine vex_skip ?_
  -- 8. prod->stock = prod->stock - qty
  refine vex_set view_names (y := .row prod) rfl ⟨p_Product, hprod_live, by decide⟩ (view.fieldFree_of (by decide))
    (veval_bin (by decide) (by decide)
      (veval_fld_eq (y := .row prod) rfl ⟨p_Product, hprod_live, by decide⟩ (hT.prod_stock prod hprod_live))
      (veval_var rfl) rfl) ?_
  let s1 := setProduct_stock s prod ((getProduct s prod).stock - qty)
  -- 9. cust->balance = cust->balance - total
  have hbal_s1 : s1.val (.row cust) "balance" = .u64 (getCustomer s cust).balance := by
    simp [s1, setProduct_stock, hT.cust_bal cust hcust_live]
  refine vex_set view_names (y := .row cust) rfl ⟨p_Customer, hcust_live, by decide⟩ (view.fieldFree_of (by decide))
    (veval_bin (by decide) (by decide)
      (veval_fld_eq (y := .row cust) rfl ⟨p_Customer, hcust_live, by decide⟩ hbal_s1)
      (veval_var rfl) rfl) ?_
  let s2 := setCustomer_balance s1 cust ((getCustomer s cust).balance - (getProduct s prod).price * qty)
  -- 10. ord = Storefront_ord_pool_Alloc()
  refine vex_call_some hE (d := d + 1) rfl vargs_nil
    (fun m hA => by
      obtain ⟨m', hc, _, hA'⟩ := Storefront_ord_pool_Alloc_spec hA (b := ord) (rest := rest) hfree d
      exact ⟨m', hc, hA'⟩) ?_
  let s3 := view.alloc s2 p_ShopOrder ord
  have hord_live3 : ord ∈ s3.live p_ShopOrder := by simp [s3, VSch.alloc]
  -- 11. ord->id = ord_id
  have hout3 : ∀ k, "id" ∈ (view.ix k).rn → ∀ o, ord ∉ s3.ix k o :=
    fun k _ o => hout_ix k o
  refine vex_setW view_names (y := .row ord) rfl ⟨p_ShopOrder, hord_live3, by decide⟩
    (view.writeOk_u64 (by decide) (fun _ _ => rfl) hout3 ord_id) (veval_var rfl) ?_
  let s4 := setShopOrder_id s3 ord ord_id
  -- 12. ord->prod_id = prod_id
  refine vex_set view_names (y := .row ord) rfl ⟨p_ShopOrder, hord_live3, by decide⟩
    (view.fieldFree_of (by decide)) (veval_var rfl) ?_
  let s5 := setShopOrder_prod_id s4 ord prod_id
  -- 13. ord->qty = qty
  refine vex_set view_names (y := .row ord) rfl ⟨p_ShopOrder, hord_live3, by decide⟩
    (view.fieldFree_of (by decide)) (veval_var rfl) ?_
  let s6 := setShopOrder_qty s5 ord qty
  -- 14. ord->total = total
  refine vex_set view_names (y := .row ord) rfl ⟨p_ShopOrder, hord_live3, by decide⟩
    (view.fieldFree_of (by decide)) (veval_var rfl) ?_
  let s7 := setShopOrder_total s6 ord ((getProduct s prod).price * qty)
  -- 15. ord->p_cust = cust
  refine vex_set view_names (y := .row ord) rfl ⟨p_ShopOrder, hord_live3, by decide⟩
    (view.fieldFree_of (by decide)) (veval_var rfl) ?_
  let s8 := setShopOrder_p_cust s7 ord (some cust)
  -- 16. Customer_zd_ord_Insert(cust, ord)
  have hcust_live8 : cust ∈ s8.live p_Customer := hcust_live
  have hord_live8 : ord ∈ s8.live p_ShopOrder := hord_live3
  have hout8 : ∀ o', ord ∉ s8.ix i_Customer_zd_ord o' := fun o' => hout_ix i_Customer_zd_ord o'
  refine vex_call_none hE (d := d + 1)
    (vargs_cons (veval_var rfl) (vargs_cons (veval_var rfl) vargs_nil))
    (fun m hA => Customer_zd_ord_Insert_spec hA hcust_live8 hord_live8 hout8 hlen (d + 1)) ?_
  -- 17. return ord
  refine vex_ret (veval_var rfl) ⟨?_, rfl⟩
  unfold placeOrderDb
  rw [hprod_id_eq]
  rfl

/-- End-to-end `callAt` specification for `Shop_PlaceOrder` when stock and balance are sufficient:
executes the C function without trapping, updates the database to `placeOrderDb s cust prod ord ord_id qty`,
and returns a pointer to the newly allocated `ShopOrder` row `ord`. -/
theorem Shop_PlaceOrder_ok_spec {q : Program} (hE : ExtOf program q)
    (hlk : lookupFun q "Shop_PlaceOrder" = .ok placeOrderDef)
    {m : Mem} {s : Db} (hA : view.Abs m s) (hT : DbTyped s)
    {cust_id prod_id ord_id qty : UInt64}
    {cust : CustomerId} (hcust_find : find_Storefront_ind_cust s cust_id = some cust)
    {prod : ProductId} (hprod_find : find_Storefront_ind_prod s prod_id = some prod)
    (hstock : qty ≤ (getProduct s prod).stock)
    (hbal : (getProduct s prod).price * qty ≤ (getCustomer s cust).balance)
    {ord : ShopOrderId} {rest : List ShopOrderId} (hfree : s.free p_ShopOrder = ord :: rest)
    (hlen : (ix_Customer_zd_ord s cust).length + 3 < 2 ^ 29) (d : Nat) :
    ∃ m',
      callAt q (d + 2) m "Shop_PlaceOrder" [.u64 cust_id, .u64 prod_id, .u64 ord_id, .u64 qty] =
        .ok (m', some (.ptr (rowP ord))) ∧
      m'.tr = m.tr ∧ m'.host = m.host ∧
      view.Abs m' (placeOrderDb s cust prod ord ord_id qty) := by
  have hcust_live : cust ∈ s.live p_Customer :=
    abs_live_of_mem_ix hA (k := i_Storefront_ind_cust) (o := .glob view.g) (find_ind_cust_mem hcust_find).1
  have hprod_live : prod ∈ s.live p_Product :=
    abs_live_of_mem_ix hA (k := i_Storefront_ind_prod) (o := .glob view.g) (find_ind_prod_mem hprod_find).1
  obtain ⟨_, _, hbl, _, _⟩ := Storefront_ord_pool_Alloc_spec hA hfree d
  have hout_ix : ∀ k o, ord ∉ s.ix k o :=
    fun k o hmem => hbl (view.elem k) (abs_live_of_mem_ix hA hmem)
  have hvc := vcall (d := d + 2) (args := [.u64 cust_id, .u64 prod_id, .u64 ord_id, .u64 qty])
    hlk (fr := placeOrderFrame cust_id prod_id ord_id qty) (fun _ => rfl) rfl
    (R := fun s' r => s' = placeOrderDb s cust prod ord ord_id qty ∧ r = some (.ptr (rowP ord)))
    (T := fun _ => False)
    (by
      intro m0 hA0
      refine exk_mono (placeOrder_ok_vex hE (d := d) hT hcust_find hcust_live hprod_find hprod_live hstock hbal hfree hout_ix hlen m0 hA0) ?_
      rintro σ o ⟨h1, h2, s', hA', rfl, rfl⟩
      exact ⟨h1, h2, _, hA', rfl, rfl⟩)
    hA
  rcases hvc with ⟨m', r, hcall, htr, hhost, _, hA', rfl, rfl⟩ | ⟨k, hF, _⟩
  · exact ⟨m', hcall, htr, hhost, hA'⟩
  · exact False.elim hF

/-- End-to-end `VExR` proof for `Shop_PlaceOrder` when stock is insufficient (`prod->stock < qty`):
returns `NULL` and leaves memory and database `s` completely unchanged. -/
theorem Shop_PlaceOrder_insufficient_stock_spec {q : Program} (hE : ExtOf program q)
    (hlk : lookupFun q "Shop_PlaceOrder" = .ok placeOrderDef)
    {m : Mem} {s : Db} (hA : view.Abs m s) (hT : DbTyped s)
    {cust_id prod_id ord_id qty : UInt64}
    {cust : CustomerId} (hcust_find : find_Storefront_ind_cust s cust_id = some cust)
    {prod : ProductId} (hprod_find : find_Storefront_ind_prod s prod_id = some prod)
    (hstock : (getProduct s prod).stock < qty) (d : Nat) :
    callAt q (d + 2) m "Shop_PlaceOrder" [.u64 cust_id, .u64 prod_id, .u64 ord_id, .u64 qty] =
      .ok (m, some .null) := by
  have hprod_live : prod ∈ s.live p_Product :=
    abs_live_of_mem_ix hA (k := i_Storefront_ind_prod) (o := .glob view.g) (find_ind_prod_mem hprod_find).1
  refine vcallR (d := d + 2) (args := [.u64 cust_id, .u64 prod_id, .u64 ord_id, .u64 qty])
    hlk (fr := placeOrderFrame cust_id prod_id ord_id qty) (fun _ => rfl) rfl ?_ hA
  unfold placeOrderStmts
  refine vexr_call_read hE (d := d + 1) rfl (vargs_cons (veval_var rfl) vargs_nil)
    (fun m0 hA0 => Storefront_ind_cust_Find_spec hA0 cust_id d) ?_
  rw [hcust_find]
  refine vexr_cond (β := false)
    (veval_bin (by decide) (by decide) (veval_var rfl) (veval_of (fun _ => rfl)) rfl) ?_
  simp only [Bool.false_eq_true, if_false]
  refine vexr_skip ?_
  refine vexr_call_read hE (d := d + 1) rfl (vargs_cons (veval_var rfl) vargs_nil)
    (fun m0 hA0 => Storefront_ind_prod_Find_spec hA0 prod_id d) ?_
  rw [hprod_find]
  refine vexr_cond (β := false)
    (veval_bin (by decide) (by decide) (veval_var rfl) (veval_of (fun _ => rfl)) rfl) ?_
  simp only [Bool.false_eq_true, if_false]
  refine vexr_skip ?_
  refine vexr_cond (β := true)
    (veval_bin (by decide) (by decide)
      (veval_fld_eq (y := .row prod) rfl ⟨p_Product, hprod_live, by decide⟩ (hT.prod_stock prod hprod_live))
      (veval_var rfl) (by simp [evalBin, hstock])) ?_
  simp only [if_true]
  exact vexr_ret (veval_of (fun _ => rfl)) rfl

/-- End-to-end `VExR` proof for `Shop_PlaceOrder` when balance is insufficient (`cust->balance < price * qty`):
returns `NULL` and leaves memory and database `s` completely unchanged. -/
theorem Shop_PlaceOrder_insufficient_balance_spec {q : Program} (hE : ExtOf program q)
    (hlk : lookupFun q "Shop_PlaceOrder" = .ok placeOrderDef)
    {m : Mem} {s : Db} (hA : view.Abs m s) (hT : DbTyped s)
    {cust_id prod_id ord_id qty : UInt64}
    {cust : CustomerId} (hcust_find : find_Storefront_ind_cust s cust_id = some cust)
    {prod : ProductId} (hprod_find : find_Storefront_ind_prod s prod_id = some prod)
    (hstock : qty ≤ (getProduct s prod).stock)
    (hbal : (getCustomer s cust).balance < (getProduct s prod).price * qty) (d : Nat) :
    callAt q (d + 2) m "Shop_PlaceOrder" [.u64 cust_id, .u64 prod_id, .u64 ord_id, .u64 qty] =
      .ok (m, some .null) := by
  have hcust_live : cust ∈ s.live p_Customer :=
    abs_live_of_mem_ix hA (k := i_Storefront_ind_cust) (o := .glob view.g) (find_ind_cust_mem hcust_find).1
  have hprod_live : prod ∈ s.live p_Product :=
    abs_live_of_mem_ix hA (k := i_Storefront_ind_prod) (o := .glob view.g) (find_ind_prod_mem hprod_find).1
  refine vcallR (d := d + 2) (args := [.u64 cust_id, .u64 prod_id, .u64 ord_id, .u64 qty])
    hlk (fr := placeOrderFrame cust_id prod_id ord_id qty) (fun _ => rfl) rfl ?_ hA
  unfold placeOrderStmts
  refine vexr_call_read hE (d := d + 1) rfl (vargs_cons (veval_var rfl) vargs_nil)
    (fun m0 hA0 => Storefront_ind_cust_Find_spec hA0 cust_id d) ?_
  rw [hcust_find]
  refine vexr_cond (β := false)
    (veval_bin (by decide) (by decide) (veval_var rfl) (veval_of (fun _ => rfl)) rfl) ?_
  simp only [Bool.false_eq_true, if_false]
  refine vexr_skip ?_
  refine vexr_call_read hE (d := d + 1) rfl (vargs_cons (veval_var rfl) vargs_nil)
    (fun m0 hA0 => Storefront_ind_prod_Find_spec hA0 prod_id d) ?_
  rw [hprod_find]
  refine vexr_cond (β := false)
    (veval_bin (by decide) (by decide) (veval_var rfl) (veval_of (fun _ => rfl)) rfl) ?_
  simp only [Bool.false_eq_true, if_false]
  refine vexr_skip ?_
  refine vexr_cond (β := false)
    (veval_bin (by decide) (by decide)
      (veval_fld_eq (y := .row prod) rfl ⟨p_Product, hprod_live, by decide⟩ (hT.prod_stock prod hprod_live))
      (veval_var rfl) (by simp [evalBin, hstock])) ?_
  simp only [Bool.false_eq_true, if_false]
  refine vexr_skip ?_
  refine vexr_svar rfl
    (veval_bin (by decide) (by decide)
      (veval_fld_eq (y := .row prod) rfl ⟨p_Product, hprod_live, by decide⟩ (hT.prod_price prod hprod_live))
      (veval_var rfl) rfl) ?_
  refine vexr_cond (β := true)
    (veval_bin (by decide) (by decide)
      (veval_fld_eq (y := .row cust) rfl ⟨p_Customer, hcust_live, by decide⟩ (hT.cust_bal cust hcust_live))
      (veval_var rfl) (by simp [evalBin, hbal])) ?_
  simp only [if_true]
  exact vexr_ret (veval_of (fun _ => rfl)) rfl

end Generated.shop
