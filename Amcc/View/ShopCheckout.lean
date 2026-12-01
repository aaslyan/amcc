import Amcc.Generated.ShopModel
import Amcc.View.Tactic

namespace Generated.shop
open CSubset Amcc.Logic Amcc.Gen Amcc.View Amcc.Exec Amcc.Gen.Tpool

/-! ## 1. Pure Model Operations and Independent Business Properties -/

def cartItemOk (s : Db) (ci : CartItemId) : Bool :=
  match find_Storefront_ind_prod s (getCartItem s ci).prod_id with
  | none => false
  | some p => decide ((getCartItem s ci).qty ≤ (getProduct s p).stock)

def checkCartList (s : Db) (cs : List CartItemId) : Bool :=
  cs.all (cartItemOk s)

def placeOrderDb (s : Db) (cust : CustomerId) (prod : ProductId)
    (ord : ShopOrderId) (ord_id qty : UInt64) : Db :=
  let total := (getProduct s prod).price * qty
  let s1 := setCustomer_balance
    (setProduct_stock s prod ((getProduct s prod).stock - qty))
    cust ((getCustomer s cust).balance - total)
  let s2 := setShopOrder_qty
    (setShopOrder_prod_id (setShopOrder_id (view.alloc s1 p_ShopOrder ord) ord ord_id)
      ord (getProduct s prod).id)
    ord qty
  ins_Customer_zd_ord
    (setShopOrder_p_cust (setShopOrder_total s2 ord total) ord (some cust))
    cust ord

def cancelOrderDb (s : Db) (cust : CustomerId) (prod : ProductId) (ord : ShopOrderId) : Db :=
  view.dealloc
    (rem_Customer_zd_ord
      (setCustomer_balance
        (setProduct_stock s prod ((getProduct s prod).stock + (getShopOrder s ord).qty))
        cust ((getCustomer s cust).balance + (getShopOrder s ord).total))
      cust ord)
    p_ShopOrder ord

/-- `Shop_PlaceOrder`'s overflow guard is false: `price × qty` fits in 64 bits. -/
theorem mul_guard_ok {p q : UInt64} (h : p.toNat * q.toNat < 2 ^ 64) :
    q = 0 ∨ (q ≠ 0 ∧ ¬ ((0xFFFFFFFFFFFFFFFF : UInt64) / q < p)) := by
  by_cases hq : q = 0
  · exact Or.inl hq
  · refine Or.inr ⟨hq, ?_⟩
    have hq' : 0 < q.toNat := Nat.pos_of_ne_zero (fun e => hq (UInt64.toNat_inj.mp e))
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_div, Nat.not_lt, Nat.le_div_iff_mul_le hq']
    show p.toNat * q.toNat ≤ 18446744073709551615
    omega

/-- `Shop_PlaceOrder`'s overflow guard is true: `price × qty` does not fit in 64 bits. -/
theorem mul_guard_ovf {p q : UInt64} (h : 2 ^ 64 ≤ p.toNat * q.toNat) :
    q ≠ 0 ∧ (0xFFFFFFFFFFFFFFFF : UInt64) / q < p := by
  have hq : q ≠ 0 := fun e => by subst e; simp at h
  have hq' : 0 < q.toNat := Nat.pos_of_ne_zero (fun e => hq (UInt64.toNat_inj.mp e))
  refine ⟨hq, ?_⟩
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_div, ← Nat.not_le, Nat.le_div_iff_mul_le hq']
  show ¬ p.toNat * q.toNat ≤ 18446744073709551615
  omega

def tryPlaceOrder (s : Db) (cust_id prod_id ord_id qty : UInt64) :
    Option (Db × ShopOrderId) :=
  match find_Storefront_ind_cust s cust_id, find_Storefront_ind_prod s prod_id,
        s.free p_ShopOrder (.glob view.g) with
  | some cust, some prod, ord :: _ =>
    if qty ≤ (getProduct s prod).stock ∧
       (getProduct s prod).price.toNat * qty.toNat < 2 ^ 64 ∧
       (getProduct s prod).price * qty ≤ (getCustomer s cust).balance then
      some (placeOrderDb s cust prod ord ord_id qty, ord)
    else none
  | _, _, _ => none

def tryCancelOrder (s : Db) (cust : CustomerId) (ord : ShopOrderId) : Option Db :=
  match find_Storefront_ind_prod s (getShopOrder s ord).prod_id with
  | none => none
  | some prod =>
    if (getProduct s prod).stock ≤
         (getProduct s prod).stock + (getShopOrder s ord).qty ∧
       (getCustomer s cust).balance ≤
         (getCustomer s cust).balance + (getShopOrder s ord).total then
      some (cancelOrderDb s cust prod ord)
    else none

theorem tryPlaceOrder_sound {s s' : Db} {cust_id prod_id ord_id qty : UInt64}
    {ord : ShopOrderId} (h : tryPlaceOrder s cust_id prod_id ord_id qty = some (s', ord)) :
    ∃ cust prod, find_Storefront_ind_cust s cust_id = some cust ∧
      find_Storefront_ind_prod s prod_id = some prod ∧
      qty ≤ (getProduct s prod).stock ∧
      (getProduct s prod).price.toNat * qty.toNat < 2 ^ 64 ∧
      (getProduct s prod).price * qty ≤ (getCustomer s cust).balance ∧
      s' = placeOrderDb s cust prod ord ord_id qty ∧
      ord ∈ ix_Customer_zd_ord s' cust := by
  unfold tryPlaceOrder at h
  cases hcust : find_Storefront_ind_cust s cust_id <;>
  cases hprod : find_Storefront_ind_prod s prod_id <;>
  cases hfree : s.free p_ShopOrder (.glob view.g) <;> simp [hcust, hprod, hfree] at h
  obtain ⟨⟨hstock, hmul, hbal⟩, rfl, rfl⟩ := h
  exact ⟨_, _, rfl, rfl, hstock, hmul, hbal, rfl,
    by simp [placeOrderDb, ix_Customer_zd_ord_ins_self]⟩

/-- **Property 1 (Order gone and row freed on cancel):**
After `cancelOrderDb`, `ord` is removed from `cust`'s order list, removed from
`live p_ShopOrder`, and returned to `free p_ShopOrder`. -/
theorem cancelOrderDb_order_gone {s : Db} {cust : CustomerId} {prod : ProductId}
    {ord : ShopOrderId} (hnd_ix : (ix_Customer_zd_ord s cust).Nodup)
    (hnd_live : (s.live p_ShopOrder (.glob view.g)).Nodup) :
    let s' := cancelOrderDb s cust prod ord
    ord ∉ ix_Customer_zd_ord s' cust ∧
    ord ∉ s'.live p_ShopOrder (.glob view.g) ∧
    ord ∈ s'.free p_ShopOrder (.glob view.g) := by
  have hix : ix_Customer_zd_ord (cancelOrderDb s cust prod ord) cust =
      (ix_Customer_zd_ord s cust).erase ord := by
    simp [cancelOrderDb, ix_Customer_zd_ord, rem_Customer_zd_ord]
  dsimp only
  rw [hix]
  simp only [cancelOrderDb, VSch.dealloc_live_self, VSch.dealloc_free_self,
    rem_Customer_zd_ord_live, setCustomer_balance_live, setProduct_stock_live,
    List.mem_cons, true_or, and_true]
  exact ⟨List.Nodup.not_mem_erase hnd_ix, List.Nodup.not_mem_erase hnd_live⟩

/-- **Property 2 (Stock & balance conservation and non-wrapping on `placeOrderDb`):**
In true `Nat` arithmetic, `stock' + ord.qty = stock`, `balance' + ord.total = balance`,
and `balance' ≤ balance`. -/
theorem placeOrderDb_conserves {s : Db} {cust : CustomerId} {prod : ProductId}
    {ord : ShopOrderId} {ord_id qty : UInt64}
    (hstock : qty ≤ (getProduct s prod).stock)
    (hbal : (getProduct s prod).price * qty ≤ (getCustomer s cust).balance)
    (hpo : prod ≠ ord) (hco : cust ≠ ord) :
    let s' := placeOrderDb s cust prod ord ord_id qty
    (getProduct s' prod).stock.toNat + (getShopOrder s' ord).qty.toNat =
      (getProduct s prod).stock.toNat ∧
    (getCustomer s' cust).balance.toNat + (getShopOrder s' ord).total.toNat =
      (getCustomer s cust).balance.toNat ∧
    (getCustomer s' cust).balance.toNat ≤ (getCustomer s cust).balance.toNat := by
  have hs_le := UInt64.le_iff_toNat_le.mp hstock
  have hb_le := UInt64.le_iff_toNat_le.mp hbal
  have hs_sub := UInt64.toNat_sub_of_le (getProduct s prod).stock qty hstock
  have hb_sub := UInt64.toNat_sub_of_le (getCustomer s cust).balance
    ((getProduct s prod).price * qty) hbal
  have h1 : (getProduct (placeOrderDb s cust prod ord ord_id qty) prod).stock =
      (getProduct s prod).stock - qty := by simp [placeOrderDb, hpo]
  have h2 : (getCustomer (placeOrderDb s cust prod ord ord_id qty) cust).balance =
      (getCustomer s cust).balance - (getProduct s prod).price * qty := by
    simp [placeOrderDb, hco]
  have h3 : (getShopOrder (placeOrderDb s cust prod ord ord_id qty) ord).qty = qty := by
    simp [placeOrderDb]
  have h4 : (getShopOrder (placeOrderDb s cust prod ord ord_id qty) ord).total =
      (getProduct s prod).price * qty := by simp [placeOrderDb]
  dsimp only
  rw [h1, h2, h3, h4, hs_sub, hb_sub]
  omega

/-- **Property 5 (The customer pays price × quantity):** stated from the requirement, in
unbounded `Nat`: the order's total is `price × qty`, and the balance drops by exactly that. -/
theorem placeOrderDb_charges {s : Db} {cust : CustomerId} {prod : ProductId}
    {ord : ShopOrderId} {ord_id qty : UInt64}
    (hstock : qty ≤ (getProduct s prod).stock)
    (hmul : (getProduct s prod).price.toNat * qty.toNat < 2 ^ 64)
    (hbal : (getProduct s prod).price * qty ≤ (getCustomer s cust).balance)
    (hpo : prod ≠ ord) (hco : cust ≠ ord) :
    let s' := placeOrderDb s cust prod ord ord_id qty
    (getShopOrder s' ord).total.toNat = (getProduct s prod).price.toNat * qty.toNat ∧
    (getCustomer s' cust).balance.toNat + (getProduct s prod).price.toNat * qty.toNat =
      (getCustomer s cust).balance.toNat := by
  have ht : (getShopOrder (placeOrderDb s cust prod ord ord_id qty) ord).total.toNat =
      (getProduct s prod).price.toNat * qty.toNat := by
    have h4 : (getShopOrder (placeOrderDb s cust prod ord ord_id qty) ord).total =
        (getProduct s prod).price * qty := by simp [placeOrderDb]
    rw [h4, UInt64.toNat_mul, Nat.mod_eq_of_lt hmul]
  have hc := (placeOrderDb_conserves (ord_id := ord_id) hstock hbal hpo hco).2.1
  exact ⟨ht, by rw [← ht]; exact hc⟩

/-- **Property 3 (Stock & balance conservation, non-wrapping, and row free on `tryCancelOrder`):**
When `tryCancelOrder s cust ord = some s'`, `stock` and `balance` increase by `ord.qty` and
`ord.total` in exact `Nat` arithmetic (no 64-bit wrap), and `ord` is removed and freed. -/
theorem tryCancelOrder_conserves {s s' : Db} {cust : CustomerId} {ord : ShopOrderId}
    (h : tryCancelOrder s cust ord = some s')
    (hnd_ix : (ix_Customer_zd_ord s cust).Nodup)
    (hnd_live : (s.live p_ShopOrder (.glob view.g)).Nodup) :
    ∃ prod, find_Storefront_ind_prod s (getShopOrder s ord).prod_id = some prod ∧
      (getProduct s' prod).stock.toNat =
        (getProduct s prod).stock.toNat + (getShopOrder s ord).qty.toNat ∧
      (getCustomer s' cust).balance.toNat =
        (getCustomer s cust).balance.toNat + (getShopOrder s ord).total.toNat ∧
      (getCustomer s cust).balance.toNat ≤ (getCustomer s' cust).balance.toNat ∧
      ord ∉ ix_Customer_zd_ord s' cust ∧
      ord ∉ s'.live p_ShopOrder (.glob view.g) ∧
      ord ∈ s'.free p_ShopOrder (.glob view.g) := by
  unfold tryCancelOrder at h
  cases hprod : find_Storefront_ind_prod s (getShopOrder s ord).prod_id <;>
    simp [hprod] at h
  rename_i prod
  obtain ⟨⟨hstock, hbal⟩, rfl⟩ := h
  have hgone := cancelOrderDb_order_gone (cust := cust) (prod := prod) (ord := ord) hnd_ix hnd_live
  have hs_add := u64_toNat_add_of_le hstock
  have hb_add := u64_toNat_add_of_le hbal
  refine ⟨prod, rfl, ?_, ?_, ?_, hgone.1, hgone.2.1, hgone.2.2⟩
  · simp [cancelOrderDb, hs_add]
  · simp [cancelOrderDb, hb_add]
  · simp [cancelOrderDb, hb_add]

/-- **Property 4 (Round-trip conservation: `placeOrderDb` then `cancelOrderDb`):**
Placing an order and then cancelling it is accepted by `tryCancelOrder` (never overflows)
and restores product stock, customer balance, customer orders, and live orders. -/
theorem place_then_cancel_restores {s : Db} {cust : CustomerId} {prod : ProductId}
    {ord : ShopOrderId} {ord_id qty : UInt64}
    (hprod : find_Storefront_ind_prod s (getProduct s prod).id = some prod)
    (hstock : qty ≤ (getProduct s prod).stock)
    (hbal : (getProduct s prod).price * qty ≤ (getCustomer s cust).balance)
    (hout_ix : ord ∉ ix_Customer_zd_ord s cust)
    (hout_prod : ∀ b ∈ ix_Storefront_ind_prod s, b ≠ ord)
    (hpo : prod ≠ ord) (hco : cust ≠ ord) :
    let s1 := placeOrderDb s cust prod ord ord_id qty
    let s2 := cancelOrderDb s1 cust prod ord
    tryCancelOrder s1 cust ord = some s2 ∧
    (getProduct s2 prod).stock = (getProduct s prod).stock ∧
    (getCustomer s2 cust).balance = (getCustomer s cust).balance ∧
    ix_Customer_zd_ord s2 cust = ix_Customer_zd_ord s cust ∧
    s2.live p_ShopOrder (.glob view.g) = s.live p_ShopOrder (.glob view.g) := by
  dsimp only
  have ⟨hs_eq, hs_le⟩ := u64_sub_add_cancel hstock
  have ⟨hb_eq, hb_le⟩ := u64_sub_add_cancel hbal
  have hfind1 : find_Storefront_ind_prod (placeOrderDb s cust prod ord ord_id qty)
      (getProduct s prod).id = some prod := by
    unfold find_Storefront_ind_prod at hprod ⊢
    change (ix_Storefront_ind_prod s).find? _ = some prod
    rw [← hprod]
    refine find?_congr (fun b hb_in => ?_)
    have hbo : b ≠ ord := hout_prod b hb_in
    by_cases hb : b = prod
    · subst hb; simp [placeOrderDb, hbo]
    · simp [placeOrderDb, hb, hbo]
  have hop_id : (getShopOrder (placeOrderDb s cust prod ord ord_id qty) ord).prod_id =
      (getProduct s prod).id := by simp [placeOrderDb]
  have hop_qty : (getShopOrder (placeOrderDb s cust prod ord ord_id qty) ord).qty = qty := by
    simp [placeOrderDb]
  have hop_tot : (getShopOrder (placeOrderDb s cust prod ord ord_id qty) ord).total =
      (getProduct s prod).price * qty := by simp [placeOrderDb]
  have hpr_st : (getProduct (placeOrderDb s cust prod ord ord_id qty) prod).stock =
      (getProduct s prod).stock - qty := by simp [placeOrderDb, hpo]
  have hcu_bal : (getCustomer (placeOrderDb s cust prod ord ord_id qty) cust).balance =
      (getCustomer s cust).balance - (getProduct s prod).price * qty := by
    simp [placeOrderDb, hco]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold tryCancelOrder
    rw [hop_id, hfind1]
    simp only [hop_qty, hop_tot, hpr_st, hcu_bal, hs_le, hb_le, and_self, ↓reduceIte]
  · simp [cancelOrderDb, hpr_st, hop_qty, hs_eq]
  · simp [cancelOrderDb, hcu_bal, hop_tot, hb_eq]
  · have hix1 : ix_Customer_zd_ord
        (cancelOrderDb (placeOrderDb s cust prod ord ord_id qty) cust prod ord) cust =
        (ix_Customer_zd_ord s cust ++ [ord]).erase ord := by
      simp [cancelOrderDb, placeOrderDb, ix_Customer_zd_ord, rem_Customer_zd_ord,
        ins_Customer_zd_ord]
      rfl
    simp [hix1, List.erase_append_right _ hout_ix]
  · simp [cancelOrderDb, placeOrderDb]

structure DbTyped (s : Db) : Prop where
  cust_id : ∀ b ∈ s.live p_Customer (.glob view.g), s.val (.row b) "id" = .u64 (getCustomer s b).id
  cust_bal : ∀ b ∈ s.live p_Customer (.glob view.g), s.val (.row b) "balance" = .u64 (getCustomer s b).balance
  prod_id : ∀ b ∈ s.live p_Product (.glob view.g), s.val (.row b) "id" = .u64 (getProduct s b).id
  prod_price : ∀ b ∈ s.live p_Product (.glob view.g), s.val (.row b) "price" = .u64 (getProduct s b).price
  prod_stock : ∀ b ∈ s.live p_Product (.glob view.g), s.val (.row b) "stock" = .u64 (getProduct s b).stock
  cart_prod_id : ∀ b ∈ s.live p_CartItem (.glob view.g),
    s.val (.row b) "prod_id" = .u64 (getCartItem s b).prod_id
  cart_qty : ∀ b ∈ s.live p_CartItem (.glob view.g), s.val (.row b) "qty" = .u64 (getCartItem s b).qty
  ord_prod_id : ∀ b ∈ s.live p_ShopOrder (.glob view.g),
    s.val (.row b) "prod_id" = .u64 (getShopOrder s b).prod_id
  ord_qty : ∀ b ∈ s.live p_ShopOrder (.glob view.g), s.val (.row b) "qty" = .u64 (getShopOrder s b).qty
  ord_total : ∀ b ∈ s.live p_ShopOrder (.glob view.g), s.val (.row b) "total" = .u64 (getShopOrder s b).total

/-- `Storefront_ord_pool_Delete`: return an unindexed `ShopOrder` row `b` to `ord_pool`. -/
theorem Storefront_ord_pool_Delete_spec {m : Mem} {s : Db} (hA : view.Abs m s)
    {b : ShopOrderId} (hb : b ∈ s.live p_ShopOrder (.glob view.g))
    (hout : ∀ o, b ∉ s.ix i_Customer_zd_ord o) (d : Nat) :
    ∃ m', callAt program (d + 1) m "Storefront_ord_pool_Delete" [.ptr (rowP b)] =
        .ok (m', none) ∧
      view.Abs m' (view.dealloc s p_ShopOrder b) :=
  pool_delete_single_callAt (t := p_ShopOrder) (k0 := i_Customer_zd_ord)
    (elem := "ShopOrder") (xs := xs_ShopOrder) view_names view_zero hA rfl rfl
    Storefront_ord_pool_nextIn Storefront_ord_pool_zok hb hout
    ShopOrder_lk_Unxref Storefront_ord_pool_lk_Delete (by decide) (by decide) d

/-! ## 2. `Shop_CheckCart`: `First`-to-`NULL` Cursor Loop Proof -/

def checkCartBody : List Stmt :=
  [ .call (some "prod") "Storefront_ind_prod_Find" [.rd (.fld (.deref "it") "prod_id")]
  , .cond (.bin .eq (.rd (.var "prod")) (.null (.strct "Product")))
      (.assign (.var "ok") (.lit (.bool false)))
      (.cond (.bin .lt (.rd (.fld (.deref "prod") "stock")) (.rd (.fld (.deref "it") "qty")))
        (.assign (.var "ok") (.lit (.bool false))) .skip) ]

def checkCartDef : FunDef :=
  { name := "Shop_CheckCart", params := [("cust", .ptr (.strct "Customer"))]
    ret := some (.scalar .bool)
    locals :=
      [ ⟨"ok", .scalar .bool, .lit (.bool true)⟩
      , ⟨"it", .ptr (.strct "CartItem"), .null (.strct "CartItem")⟩
      , ⟨"prod", .ptr (.strct "Product"), .null (.strct "Product")⟩
      , ⟨"i", .scalar .u32, .lit (.u32 0)⟩ ]
    body := .block
      [ .call (some "it") "Customer_zd_cart_First" [.rd (.var "cust")]
      , .forW "i" (.lit (2 ^ 29))
          (.bin .ne (.rd (.var "it")) (.null (.strct "CartItem")))
          (.block [ .cond (.rd (.var "ok")) (.block checkCartBody) .skip
                  , .call (some "it") "Customer_zd_cart_Next" [.rd (.var "it")] ])
      , .ret (some (.rd (.var "ok"))) ] }

theorem Shop_CheckCart_spec {q : Program} (hE : ExtOf program q)
    (hlk : lookupFun q "Shop_CheckCart" = .ok checkCartDef)
    {m : Mem} {s : Db} (hA : view.Abs m s) (hT : DbTyped s)
    {cust : CustomerId} (hcust : cust ∈ s.live p_Customer (.glob view.g))
    (hlen : (ix_Customer_zd_cart s cust).length ≤ 2 ^ 29) (d : Nat) :
    callAt q (d + 2) m "Shop_CheckCart" [.ptr (rowP cust)] =
      .ok (m, some (.bool (checkCartList s (ix_Customer_zd_cart s cust)))) := by
  let env (prV okV itV iV : Value) : Env :=
    [("cust", .ptr (rowP cust)), ("ok", okV), ("it", itV), ("prod", prV), ("i", iV)]
  refine vcallR hlk (fr := env .null (.bool true) .null (.u32 0)) (fun _ => rfl) rfl ?_ hA
  vcall_read hE (fun _ hA0 => Customer_zd_cart_First_spec hA0 hcust (d + 1))
  refine vexr_cursor_while hE (d := d) (B := 2 ^ 29)
    (llist_ix_nodup (k := i_Customer_zd_cart) ⟨cust, hcust, rfl⟩ (fun _ _ _ _ h => h) hA)
    hlen (cartItemOk s) env "ok" "it" "i" "Customer_zd_cart_Next"
    (.strct "CartItem") (.lit (2 ^ 29)) checkCartBody .null (.u32 0)
    (fun _ _ => rfl) (fun ci hci _ hA0 => Customer_zd_cart_Next_spec hA0 hcust hci (d + 1))
    (fun ci hci prV iV => ?_)
  have hci_live : ci ∈ s.live p_CartItem (.glob view.g) :=
    abs_live_of_mem_ix hA (k := i_Customer_zd_cart) hci
  have := hT.cart_prod_id ci hci_live; have := hT.cart_qty ci hci_live
  unfold checkCartBody
  vcall_read hE (fun _ hA0 => Storefront_ind_prod_Find_spec hA0 (getCartItem s ci).prod_id d)
  cases hfind : find_Storefront_ind_prod s (getCartItem s ci).prod_id with
  | none => simp only [cartItemOk, hfind, encR]; vsteps
  | some pr =>
    have hpr_live : pr ∈ s.live p_Product (.glob view.g) :=
      abs_live_of_mem_ix hA (k := i_Storefront_ind_prod) (List.mem_of_find?_eq_some hfind)
    have := hT.prod_stock pr hpr_live
    by_cases hlt : (getProduct s pr).stock < (getCartItem s ci).qty <;>
      simp only [cartItemOk, hfind, encR, u64_le_eq_not_lt, hlt,
        decide_false, decide_true, Bool.not_true, Bool.not_false] <;> vsteps

theorem Shop_CheckCart_sound {q : Program} (hE : ExtOf program q)
    (hlk : lookupFun q "Shop_CheckCart" = .ok checkCartDef)
    {m : Mem} {s : Db} (hA : view.Abs m s) (hT : DbTyped s)
    {cust : CustomerId} (hcust : cust ∈ s.live p_Customer (.glob view.g))
    (hlen : (ix_Customer_zd_cart s cust).length ≤ 2 ^ 29) {d : Nat}
    (hcall : callAt q (d + 2) m "Shop_CheckCart" [.ptr (rowP cust)] =
      .ok (m, some (.bool true))) :
    ∀ ci ∈ ix_Customer_zd_cart s cust, ∃ p,
      find_Storefront_ind_prod s (getCartItem s ci).prod_id = some p ∧
      (getCartItem s ci).qty ≤ (getProduct s p).stock := by
  rw [Shop_CheckCart_spec hE hlk hA hT hcust hlen d] at hcall
  intro ci hci
  have hok : cartItemOk s ci = true := List.all_eq_true.mp
    (by injection hcall with h1; injection h1 with _ h2; injection h2 with h3; injection h3)
    ci hci
  unfold cartItemOk at hok
  cases h : find_Storefront_ind_prod s (getCartItem s ci).prod_id <;> simp_all

/-! ## 3. `Shop_PlaceOrder`: End-to-End Proof via `vsteps` -/

def placeOrderDef : FunDef :=
  { name := "Shop_PlaceOrder", ret := some (.ptr (.strct "ShopOrder"))
    params := [("cust_id", .scalar .u64), ("prod_id", .scalar .u64),
               ("ord_id", .scalar .u64), ("qty", .scalar .u64)]
    locals :=
      [ ⟨"cust", .ptr (.strct "Customer"), .null (.strct "Customer")⟩
      , ⟨"prod", .ptr (.strct "Product"), .null (.strct "Product")⟩
      , ⟨"ord", .ptr (.strct "ShopOrder"), .null (.strct "ShopOrder")⟩
      , ⟨"total", .scalar .u64, .lit (.u64 0)⟩ ]
    body := .block
      [ .call (some "cust") "Storefront_ind_cust_Find" [.rd (.var "cust_id")]
      , .cond (.bin .eq (.rd (.var "cust")) (.null (.strct "Customer")))
          (.ret (some (.null (.strct "ShopOrder")))) .skip
      , .call (some "prod") "Storefront_ind_prod_Find" [.rd (.var "prod_id")]
      , .cond (.bin .eq (.rd (.var "prod")) (.null (.strct "Product")))
          (.ret (some (.null (.strct "ShopOrder")))) .skip
      , .cond (.bin .lt (.rd (.fld (.deref "prod") "stock")) (.rd (.var "qty")))
          (.ret (some (.null (.strct "ShopOrder")))) .skip
      , .cond (.bin .ne (.rd (.var "qty")) (.lit (.u64 0)))
          (.cond (.bin .lt (.bin .div (.lit (.u64 0xFFFFFFFFFFFFFFFF)) (.rd (.var "qty")))
              (.rd (.fld (.deref "prod") "price")))
            (.ret (some (.null (.strct "ShopOrder")))) .skip) .skip
      , .assign (.var "total") (.bin .mul (.rd (.fld (.deref "prod") "price")) (.rd (.var "qty")))
      , .cond (.bin .lt (.rd (.fld (.deref "cust") "balance")) (.rd (.var "total")))
          (.ret (some (.null (.strct "ShopOrder")))) .skip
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
      , .ret (some (.rd (.var "ord"))) ] }

def placeOrderFrame (cust_id prod_id ord_id qty : UInt64) : Env :=
  [ ("cust_id", .u64 cust_id), ("prod_id", .u64 prod_id)
  , ("ord_id", .u64 ord_id), ("qty", .u64 qty)
  , ("cust", .null), ("prod", .null), ("ord", .null), ("total", .u64 0) ]

set_option maxHeartbeats 400000 in
theorem Shop_PlaceOrder_ok_spec {q : Program} (hE : ExtOf program q)
    (hlk : lookupFun q "Shop_PlaceOrder" = .ok placeOrderDef)
    {m : Mem} {s : Db} (hA : view.Abs m s) (hT : DbTyped s)
    {cust_id prod_id ord_id qty : UInt64} {cust : CustomerId} {prod : ProductId}
    {ord : ShopOrderId} {rest : List ShopOrderId}
    (hcust_find : find_Storefront_ind_cust s cust_id = some cust)
    (hprod_find : find_Storefront_ind_prod s prod_id = some prod)
    (hstock : qty ≤ (getProduct s prod).stock)
    (hmul : (getProduct s prod).price.toNat * qty.toNat < 2 ^ 64)
    (hbal : (getProduct s prod).price * qty ≤ (getCustomer s cust).balance)
    (hfree : s.free p_ShopOrder (.glob view.g) = ord :: rest)
    (hlen : (ix_Customer_zd_ord s cust).length + 3 < 2 ^ 29) (d : Nat) :
    ∃ m', callAt q (d + 2) m "Shop_PlaceOrder"
        [.u64 cust_id, .u64 prod_id, .u64 ord_id, .u64 qty] = .ok (m', some (.ptr (rowP ord))) ∧
      m'.tr = m.tr ∧ m'.host = m.host ∧
      view.Abs m' (placeOrderDb s cust prod ord ord_id qty) := by
  have hcust_live : cust ∈ s.live p_Customer (.glob view.g) :=
    abs_live_of_mem_ix hA (k := i_Storefront_ind_cust) (List.mem_of_find?_eq_some hcust_find)
  have hprod_live : prod ∈ s.live p_Product (.glob view.g) :=
    abs_live_of_mem_ix hA (k := i_Storefront_ind_prod) (List.mem_of_find?_eq_some hprod_find)
  have hprod_id : (getProduct s prod).id = prod_id :=
    beq_iff_eq.mp (List.find?_some (p := fun b => (getProduct s b).id == prod_id) hprod_find)
  subst hprod_id
  obtain ⟨_, _, hbl, _⟩ := Storefront_ord_pool_Alloc_spec hA hfree d
  have hout : ∀ k o, ord ∉ s.ix k o :=
    fun k o hm => hbl (view.elem k) (abs_live_of_mem_ix hA hm)
  have := hT.prod_stock prod hprod_live; have := hT.prod_price prod hprod_live
  have := hT.cust_bal cust hcust_live
  rcases mul_guard_ok hmul with hq | ⟨hq0, hg⟩
  · -- only the guard's test, not `qty = 0` itself, goes to the evaluator
    have hq' : (qty != 0) = false := by simp [hq]
    clear hq
    refine vcall_ok hlk (fr := placeOrderFrame cust_id (getProduct s prod).id ord_id qty)
      (fun _ => rfl) rfl ?_ hA
    vcall_read hE (fun _ hA0 => Storefront_ind_cust_Find_spec hA0 cust_id d)
    rw [hcust_find]; vsteps
    vcall_read hE (fun _ hA0 => Storefront_ind_prod_Find_spec hA0 (getProduct s prod).id d)
    rw [hprod_find]; vsteps
    vcall_some hE (fun _ hA0 =>
      let ⟨m', hc, _, hA'⟩ := Storefront_ord_pool_Alloc_spec hA0 hfree d
      ⟨m', hc, hA'⟩); vsteps
    vcall_none hE (fun _ hA0 =>
      Customer_zd_ord_Insert_spec hA0 hcust_live (by simp [VSch.allLive, VSch.allLiveFuel, view]) (fun o' => hout _ o') hlen (d + 1))
    vsteps
  · refine vcall_ok hlk (fr := placeOrderFrame cust_id (getProduct s prod).id ord_id qty)
      (fun _ => rfl) rfl ?_ hA
    vcall_read hE (fun _ hA0 => Storefront_ind_cust_Find_spec hA0 cust_id d)
    rw [hcust_find]; vsteps
    vcall_read hE (fun _ hA0 => Storefront_ind_prod_Find_spec hA0 (getProduct s prod).id d)
    rw [hprod_find]; vsteps
    vcall_some hE (fun _ hA0 =>
      let ⟨m', hc, _, hA'⟩ := Storefront_ord_pool_Alloc_spec hA0 hfree d
      ⟨m', hc, hA'⟩); vsteps
    vcall_none hE (fun _ hA0 =>
      Customer_zd_ord_Insert_spec hA0 hcust_live (by simp [VSch.allLive, VSch.allLiveFuel, view]) (fun o' => hout _ o') hlen (d + 1))
    vsteps

theorem Shop_PlaceOrder_insufficient_stock_spec {q : Program} (hE : ExtOf program q)
    (hlk : lookupFun q "Shop_PlaceOrder" = .ok placeOrderDef)
    {m : Mem} {s : Db} (hA : view.Abs m s) (hT : DbTyped s)
    {cust_id prod_id ord_id qty : UInt64} {cust : CustomerId} {prod : ProductId}
    (hcust_find : find_Storefront_ind_cust s cust_id = some cust)
    (hprod_find : find_Storefront_ind_prod s prod_id = some prod)
    (hstock : (getProduct s prod).stock < qty) (d : Nat) :
    callAt q (d + 2) m "Shop_PlaceOrder"
      [.u64 cust_id, .u64 prod_id, .u64 ord_id, .u64 qty] = .ok (m, some .null) := by
  have hprod_live : prod ∈ s.live p_Product (.glob view.g) :=
    abs_live_of_mem_ix hA (k := i_Storefront_ind_prod) (List.mem_of_find?_eq_some hprod_find)
  have := hT.prod_stock prod hprod_live
  refine vcallR (d := d + 2) (args := [.u64 cust_id, .u64 prod_id, .u64 ord_id, .u64 qty])
    hlk (fr := placeOrderFrame cust_id prod_id ord_id qty) (fun _ => rfl) rfl ?_ hA
  vcall_read hE (fun _ hA0 => Storefront_ind_cust_Find_spec hA0 cust_id d); rw [hcust_find]; vsteps
  vcall_read hE (fun _ hA0 => Storefront_ind_prod_Find_spec hA0 prod_id d); rw [hprod_find]; vsteps

theorem Shop_PlaceOrder_insufficient_balance_spec {q : Program} (hE : ExtOf program q)
    (hlk : lookupFun q "Shop_PlaceOrder" = .ok placeOrderDef)
    {m : Mem} {s : Db} (hA : view.Abs m s) (hT : DbTyped s)
    {cust_id prod_id ord_id qty : UInt64} {cust : CustomerId} {prod : ProductId}
    (hcust_find : find_Storefront_ind_cust s cust_id = some cust)
    (hprod_find : find_Storefront_ind_prod s prod_id = some prod)
    (hstock : qty ≤ (getProduct s prod).stock)
    (hmul : (getProduct s prod).price.toNat * qty.toNat < 2 ^ 64)
    (hbal : (getCustomer s cust).balance < (getProduct s prod).price * qty) (d : Nat) :
    callAt q (d + 2) m "Shop_PlaceOrder"
      [.u64 cust_id, .u64 prod_id, .u64 ord_id, .u64 qty] = .ok (m, some .null) := by
  have hcust_live : cust ∈ s.live p_Customer (.glob view.g) :=
    abs_live_of_mem_ix hA (k := i_Storefront_ind_cust) (List.mem_of_find?_eq_some hcust_find)
  have hprod_live : prod ∈ s.live p_Product (.glob view.g) :=
    abs_live_of_mem_ix hA (k := i_Storefront_ind_prod) (List.mem_of_find?_eq_some hprod_find)
  have := hT.prod_stock prod hprod_live; have := hT.prod_price prod hprod_live
  have := hT.cust_bal cust hcust_live
  rcases mul_guard_ok hmul with hq | ⟨hq0, hg⟩
  · subst hq; simp at hbal
  all_goals
    refine vcallR (d := d + 2) (args := [.u64 cust_id, .u64 prod_id, .u64 ord_id, .u64 qty])
      hlk (fr := placeOrderFrame cust_id prod_id ord_id qty) (fun _ => rfl) rfl ?_ hA
    vcall_read hE (fun _ hA0 => Storefront_ind_cust_Find_spec hA0 cust_id d)
    rw [hcust_find]; vsteps
    vcall_read hE (fun _ hA0 => Storefront_ind_prod_Find_spec hA0 prod_id d)
    rw [hprod_find]; vsteps

/-- `Shop_PlaceOrder` refuses an order whose total `price × qty` does not fit in 64 bits:
`NULL`, memory unchanged. -/
theorem Shop_PlaceOrder_overflow_spec {q : Program} (hE : ExtOf program q)
    (hlk : lookupFun q "Shop_PlaceOrder" = .ok placeOrderDef)
    {m : Mem} {s : Db} (hA : view.Abs m s) (hT : DbTyped s)
    {cust_id prod_id ord_id qty : UInt64} {cust : CustomerId} {prod : ProductId}
    (hcust_find : find_Storefront_ind_cust s cust_id = some cust)
    (hprod_find : find_Storefront_ind_prod s prod_id = some prod)
    (hstock : qty ≤ (getProduct s prod).stock)
    (hovf : 2 ^ 64 ≤ (getProduct s prod).price.toNat * qty.toNat) (d : Nat) :
    callAt q (d + 2) m "Shop_PlaceOrder"
      [.u64 cust_id, .u64 prod_id, .u64 ord_id, .u64 qty] = .ok (m, some .null) := by
  have hprod_live : prod ∈ s.live p_Product (.glob view.g) :=
    abs_live_of_mem_ix hA (k := i_Storefront_ind_prod) (List.mem_of_find?_eq_some hprod_find)
  have := hT.prod_stock prod hprod_live; have := hT.prod_price prod hprod_live
  obtain ⟨hq0, hg⟩ := mul_guard_ovf hovf
  refine vcallR (d := d + 2) (args := [.u64 cust_id, .u64 prod_id, .u64 ord_id, .u64 qty])
    hlk (fr := placeOrderFrame cust_id prod_id ord_id qty) (fun _ => rfl) rfl ?_ hA
  vcall_read hE (fun _ hA0 => Storefront_ind_cust_Find_spec hA0 cust_id d); rw [hcust_find]; vsteps
  vcall_read hE (fun _ hA0 => Storefront_ind_prod_Find_spec hA0 prod_id d); rw [hprod_find]; vsteps

/-! ## 4. `Shop_CancelOrder`: Overflow-Checked Refund & Order Row Deallocation -/

def cancelOrderDef : FunDef :=
  { name := "Shop_CancelOrder", ret := some (.scalar .bool)
    params := [("cust", .ptr (.strct "Customer")), ("ord", .ptr (.strct "ShopOrder"))]
    locals :=
      [ ⟨"prod", .ptr (.strct "Product"), .null (.strct "Product")⟩
      , ⟨"new_stock", .scalar .u64, .lit (.u64 0)⟩
      , ⟨"new_bal", .scalar .u64, .lit (.u64 0)⟩ ]
    body := .block
      [ .call (some "prod") "Storefront_ind_prod_Find" [.rd (.fld (.deref "ord") "prod_id")]
      , .cond (.bin .eq (.rd (.var "prod")) (.null (.strct "Product")))
          (.ret (some (.lit (.bool false)))) .skip
      , .assign (.var "new_stock")
          (.bin .add (.rd (.fld (.deref "prod") "stock")) (.rd (.fld (.deref "ord") "qty")))
      , .cond (.bin .lt (.rd (.var "new_stock")) (.rd (.fld (.deref "prod") "stock")))
          (.ret (some (.lit (.bool false)))) .skip
      , .assign (.var "new_bal")
          (.bin .add (.rd (.fld (.deref "cust") "balance")) (.rd (.fld (.deref "ord") "total")))
      , .cond (.bin .lt (.rd (.var "new_bal")) (.rd (.fld (.deref "cust") "balance")))
          (.ret (some (.lit (.bool false)))) .skip
      , .assign (.fld (.deref "prod") "stock") (.rd (.var "new_stock"))
      , .assign (.fld (.deref "cust") "balance") (.rd (.var "new_bal"))
      , .call none "Customer_zd_ord_Remove" [.rd (.var "cust"), .rd (.var "ord")]
      , .call none "Storefront_ord_pool_Delete" [.rd (.var "ord")]
      , .ret (some (.lit (.bool true))) ] }

def cancelOrderFrame (cust : CustomerId) (ord : ShopOrderId) : Env :=
  [ ("cust", .ptr (rowP cust)), ("ord", .ptr (rowP ord))
  , ("prod", .null), ("new_stock", .u64 0), ("new_bal", .u64 0) ]

theorem Shop_CancelOrder_ok_spec {q : Program} (hE : ExtOf program q)
    (hlk : lookupFun q "Shop_CancelOrder" = .ok cancelOrderDef)
    {m : Mem} {s : Db} (hA : view.Abs m s) (hT : DbTyped s)
    {cust : CustomerId} {prod : ProductId} {ord : ShopOrderId}
    (hcust_live : cust ∈ s.live p_Customer (.glob view.g)) (hord_in : ord ∈ ix_Customer_zd_ord s cust)
    (hprod_find : find_Storefront_ind_prod s (getShopOrder s ord).prod_id = some prod)
    (hstock : (getProduct s prod).stock ≤
      (getProduct s prod).stock + (getShopOrder s ord).qty)
    (hbal : (getCustomer s cust).balance ≤
      (getCustomer s cust).balance + (getShopOrder s ord).total) (d : Nat) :
    ∃ m', callAt q (d + 2) m "Shop_CancelOrder" [.ptr (rowP cust), .ptr (rowP ord)] =
        .ok (m', some (.bool true)) ∧
      m'.tr = m.tr ∧ m'.host = m.host ∧ view.Abs m' (cancelOrderDb s cust prod ord) := by
  have hord_live : ord ∈ s.live p_ShopOrder (.glob view.g) :=
    abs_live_of_mem_ix hA (k := i_Customer_zd_ord) hord_in
  have hprod_live : prod ∈ s.live p_Product (.glob view.g) :=
    abs_live_of_mem_ix hA (k := i_Storefront_ind_prod) (List.mem_of_find?_eq_some hprod_find)
  have hout := llist_not_mem_after_rem (k := i_Customer_zd_ord)
    ⟨cust, hcust_live, rfl⟩ (fun _ _ _ _ h => h) hA hord_in
  have := hT.ord_prod_id ord hord_live; have := hT.ord_qty ord hord_live
  have := hT.ord_total ord hord_live; have := hT.prod_stock prod hprod_live
  have := hT.cust_bal cust hcust_live
  refine vcall_ok hlk (fr := cancelOrderFrame cust ord) (fun _ => rfl) rfl ?_ hA
  vcall_read hE (fun _ hA0 => Storefront_ind_prod_Find_spec hA0 (getShopOrder s ord).prod_id d)
  rw [hprod_find]; vsteps
  vcall_none hE (fun _ hA0 => Customer_zd_ord_Remove_spec hA0 hcust_live hord_in (d + 1))
  vcall_none hE (fun _ hA0 =>
    Storefront_ord_pool_Delete_spec hA0 hord_live hout d); vsteps

theorem Shop_CancelOrder_missing_prod_spec {q : Program} (hE : ExtOf program q)
    (hlk : lookupFun q "Shop_CancelOrder" = .ok cancelOrderDef)
    {m : Mem} {s : Db} (hA : view.Abs m s) (hT : DbTyped s)
    {cust : CustomerId} {ord : ShopOrderId} (hord_in : ord ∈ ix_Customer_zd_ord s cust)
    (hprod_find : find_Storefront_ind_prod s (getShopOrder s ord).prod_id = none) (d : Nat) :
    callAt q (d + 2) m "Shop_CancelOrder" [.ptr (rowP cust), .ptr (rowP ord)] =
      .ok (m, some (.bool false)) := by
  have hord_live : ord ∈ s.live p_ShopOrder (.glob view.g) :=
    abs_live_of_mem_ix hA (k := i_Customer_zd_ord) hord_in
  have := hT.ord_prod_id ord hord_live
  refine vcallR (d := d + 2) (args := [.ptr (rowP cust), .ptr (rowP ord)])
    hlk (fr := cancelOrderFrame cust ord) (fun _ => rfl) rfl ?_ hA
  vcall_read hE (fun _ hA0 => Storefront_ind_prod_Find_spec hA0 (getShopOrder s ord).prod_id d)
  rw [hprod_find]; vsteps

theorem Shop_CancelOrder_stock_overflow_spec {q : Program} (hE : ExtOf program q)
    (hlk : lookupFun q "Shop_CancelOrder" = .ok cancelOrderDef)
    {m : Mem} {s : Db} (hA : view.Abs m s) (hT : DbTyped s)
    {cust : CustomerId} {prod : ProductId} {ord : ShopOrderId}
    (hord_in : ord ∈ ix_Customer_zd_ord s cust)
    (hprod_find : find_Storefront_ind_prod s (getShopOrder s ord).prod_id = some prod)
    (hstock : (getProduct s prod).stock + (getShopOrder s ord).qty < (getProduct s prod).stock)
    (d : Nat) :
    callAt q (d + 2) m "Shop_CancelOrder" [.ptr (rowP cust), .ptr (rowP ord)] =
      .ok (m, some (.bool false)) := by
  have hord_live : ord ∈ s.live p_ShopOrder (.glob view.g) :=
    abs_live_of_mem_ix hA (k := i_Customer_zd_ord) hord_in
  have hprod_live : prod ∈ s.live p_Product (.glob view.g) :=
    abs_live_of_mem_ix hA (k := i_Storefront_ind_prod) (List.mem_of_find?_eq_some hprod_find)
  have := hT.ord_prod_id ord hord_live; have := hT.ord_qty ord hord_live
  have := hT.prod_stock prod hprod_live
  refine vcallR (d := d + 2) (args := [.ptr (rowP cust), .ptr (rowP ord)])
    hlk (fr := cancelOrderFrame cust ord) (fun _ => rfl) rfl ?_ hA
  vcall_read hE (fun _ hA0 => Storefront_ind_prod_Find_spec hA0 (getShopOrder s ord).prod_id d)
  rw [hprod_find]; vsteps

theorem Shop_CancelOrder_balance_overflow_spec {q : Program} (hE : ExtOf program q)
    (hlk : lookupFun q "Shop_CancelOrder" = .ok cancelOrderDef)
    {m : Mem} {s : Db} (hA : view.Abs m s) (hT : DbTyped s)
    {cust : CustomerId} {prod : ProductId} {ord : ShopOrderId}
    (hcust_live : cust ∈ s.live p_Customer (.glob view.g)) (hord_in : ord ∈ ix_Customer_zd_ord s cust)
    (hprod_find : find_Storefront_ind_prod s (getShopOrder s ord).prod_id = some prod)
    (hstock : (getProduct s prod).stock ≤
      (getProduct s prod).stock + (getShopOrder s ord).qty)
    (hbal : (getCustomer s cust).balance + (getShopOrder s ord).total <
      (getCustomer s cust).balance) (d : Nat) :
    callAt q (d + 2) m "Shop_CancelOrder" [.ptr (rowP cust), .ptr (rowP ord)] =
      .ok (m, some (.bool false)) := by
  have hord_live : ord ∈ s.live p_ShopOrder (.glob view.g) :=
    abs_live_of_mem_ix hA (k := i_Customer_zd_ord) hord_in
  have hprod_live : prod ∈ s.live p_Product (.glob view.g) :=
    abs_live_of_mem_ix hA (k := i_Storefront_ind_prod) (List.mem_of_find?_eq_some hprod_find)
  have := hT.ord_prod_id ord hord_live; have := hT.ord_qty ord hord_live
  have := hT.ord_total ord hord_live; have := hT.prod_stock prod hprod_live
  have := hT.cust_bal cust hcust_live
  refine vcallR (d := d + 2) (args := [.ptr (rowP cust), .ptr (rowP ord)])
    hlk (fr := cancelOrderFrame cust ord) (fun _ => rfl) rfl ?_ hA
  vcall_read hE (fun _ hA0 => Storefront_ind_prod_Find_spec hA0 (getShopOrder s ord).prod_id d)
  rw [hprod_find]; vsteps

end Generated.shop
