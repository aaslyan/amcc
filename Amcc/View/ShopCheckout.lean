import Amcc.Generated.ShopModel
import Amcc.View.Tactic

namespace Generated.shop
open CSubset Amcc.Logic Amcc.Gen Amcc.View Amcc.Exec Amcc.Gen.Tpool

/-! ## 1. Pure Model Operations and Safety Laws -/

def cartItemOk (s : Db) (ci : CartItemId) : Bool :=
  match find_Storefront_ind_prod s (getCartItem s ci).prod_id with
  | none => false | some p => decide ((getCartItem s ci).qty ≤ (getProduct s p).stock)
def checkCartList (s : Db) (cs : List CartItemId) : Bool := cs.all (cartItemOk s)

def placeOrderDb (s : Db) (cust : CustomerId) (prod : ProductId) (ord : ShopOrderId) (ord_id qty : UInt64) : Db :=
  let total := (getProduct s prod).price * qty
  let s1 := setCustomer_balance (setProduct_stock s prod ((getProduct s prod).stock - qty)) cust ((getCustomer s cust).balance - total)
  let s2 := setShopOrder_qty (setShopOrder_prod_id (setShopOrder_id (view.alloc s1 p_ShopOrder ord) ord ord_id) ord (getProduct s prod).id) ord qty
  ins_Customer_zd_ord (setShopOrder_p_cust (setShopOrder_total s2 ord total) ord (some cust)) cust ord

def cancelOrderDb (s : Db) (cust : CustomerId) (prod : ProductId) (ord : ShopOrderId) : Db :=
  rem_Customer_zd_ord
    (setCustomer_balance (setProduct_stock s prod ((getProduct s prod).stock + (getShopOrder s ord).qty))
      cust ((getCustomer s cust).balance + (getShopOrder s ord).total))
    cust ord

def tryPlaceOrder (s : Db) (cust_id prod_id ord_id qty : UInt64) : Option (Db × ShopOrderId) :=
  match find_Storefront_ind_cust s cust_id, find_Storefront_ind_prod s prod_id, s.free p_ShopOrder with
  | some cust, some prod, ord :: _ =>
    if qty ≤ (getProduct s prod).stock ∧ (getProduct s prod).price * qty ≤ (getCustomer s cust).balance then
      some (placeOrderDb s cust prod ord ord_id qty, ord) else none
  | _, _, _ => none

theorem tryPlaceOrder_sound {s s' : Db} {cust_id prod_id ord_id qty : UInt64} {ord : ShopOrderId}
    (h : tryPlaceOrder s cust_id prod_id ord_id qty = some (s', ord)) :
    ∃ cust prod, find_Storefront_ind_cust s cust_id = some cust ∧ find_Storefront_ind_prod s prod_id = some prod ∧
      qty ≤ (getProduct s prod).stock ∧ (getProduct s prod).price * qty ≤ (getCustomer s cust).balance ∧
      s' = placeOrderDb s cust prod ord ord_id qty ∧ ord ∈ ix_Customer_zd_ord s' cust := by
  unfold tryPlaceOrder at h
  cases hcust : find_Storefront_ind_cust s cust_id <;> cases hprod : find_Storefront_ind_prod s prod_id <;>
  cases hfree : s.free p_ShopOrder <;> simp [hcust, hprod, hfree] at h
  obtain ⟨⟨hstock, hbal⟩, rfl, rfl⟩ := h
  exact ⟨_, _, rfl, rfl, hstock, hbal, rfl, by simp [placeOrderDb, ix_Customer_zd_ord_ins_self]⟩

structure DbTyped (s : Db) : Prop where
  cust_id : ∀ b ∈ s.live p_Customer, s.val (.row b) "id" = .u64 (getCustomer s b).id
  cust_bal : ∀ b ∈ s.live p_Customer, s.val (.row b) "balance" = .u64 (getCustomer s b).balance
  prod_id : ∀ b ∈ s.live p_Product, s.val (.row b) "id" = .u64 (getProduct s b).id
  prod_price : ∀ b ∈ s.live p_Product, s.val (.row b) "price" = .u64 (getProduct s b).price
  prod_stock : ∀ b ∈ s.live p_Product, s.val (.row b) "stock" = .u64 (getProduct s b).stock
  cart_prod_id : ∀ b ∈ s.live p_CartItem, s.val (.row b) "prod_id" = .u64 (getCartItem s b).prod_id
  cart_qty : ∀ b ∈ s.live p_CartItem, s.val (.row b) "qty" = .u64 (getCartItem s b).qty
  ord_prod_id : ∀ b ∈ s.live p_ShopOrder, s.val (.row b) "prod_id" = .u64 (getShopOrder s b).prod_id
  ord_qty : ∀ b ∈ s.live p_ShopOrder, s.val (.row b) "qty" = .u64 (getShopOrder s b).qty
  ord_total : ∀ b ∈ s.live p_ShopOrder, s.val (.row b) "total" = .u64 (getShopOrder s b).total

/-! ## 2. `Shop_CheckCart`: `First`-to-`NULL` Cursor Loop Proof via `vexr_cursor_while` + `vsteps` -/

def checkCartBody : List Stmt :=
  [ .call (some "prod") "Storefront_ind_prod_Find" [.rd (.fld (.deref "it") "prod_id")]
  , .cond (.bin .eq (.rd (.var "prod")) (.null (.ptr (.strct "Product")))) (.assign (.var "ok") (.lit (.bool false)))
      (.cond (.bin .lt (.rd (.fld (.deref "prod") "stock")) (.rd (.fld (.deref "it") "qty"))) (.assign (.var "ok") (.lit (.bool false))) .skip) ]
def checkCartDef : FunDef :=
  { name := "Shop_CheckCart", params := [("cust", .ptr (.strct "Customer"))], ret := some (.scalar .bool)
    locals := [ ⟨"ok", .scalar .bool, .lit (.bool true)⟩, ⟨"it", .ptr (.strct "CartItem"), .null (.ptr (.strct "CartItem"))⟩
              , ⟨"prod", .ptr (.strct "Product"), .null (.ptr (.strct "Product"))⟩, ⟨"i", .scalar .u32, .lit (.u32 0)⟩ ]
    body := .block [ .call (some "it") "Customer_zd_cart_First" [.rd (.var "cust")]
      , .forW "i" (.lit (2 ^ 29)) (.bin .ne (.rd (.var "it")) (.null (.ptr (.strct "CartItem"))))
          (.block [ .cond (.rd (.var "ok")) (.block checkCartBody) .skip
                  , .call (some "it") "Customer_zd_cart_Next" [.rd (.var "it")] ])
      , .ret (some (.rd (.var "ok"))) ] }

theorem Shop_CheckCart_spec {q : Program} (hE : ExtOf program q) (hlk : lookupFun q "Shop_CheckCart" = .ok checkCartDef)
    {m : Mem} {s : Db} (hA : view.Abs m s) (hT : DbTyped s) {cust : CustomerId} (hcust : cust ∈ s.live p_Customer)
    (hlen : (ix_Customer_zd_cart s cust).length ≤ 2 ^ 29) (d : Nat) :
    callAt q (d + 2) m "Shop_CheckCart" [.ptr (rowP cust)] = .ok (m, some (.bool (checkCartList s (ix_Customer_zd_cart s cust)))) := by
  let env (prV okV itV iV : Value) : Env := [("cust", .ptr (rowP cust)), ("ok", okV), ("it", itV), ("prod", prV), ("i", iV)]
  refine vcallR hlk (fr := env .null (.bool true) .null (.u32 0)) (fun _ => rfl) rfl ?_ hA
  vcall_read hE (fun _ hA0 => Customer_zd_cart_First_spec hA0 hcust (d + 1))
  refine vexr_cursor_while hE (d := d) (B := 2 ^ 29)
    (llist_ix_nodup (k := i_Customer_zd_cart) (⟨cust, hcust, rfl⟩ : view.Owner s i_Customer_zd_cart (.row cust)) (fun _ _ _ _ h => h) hA)
    hlen (cartItemOk s) env "ok" "it" "i" "Customer_zd_cart_Next" (.ptr (.strct "CartItem")) (.lit (2 ^ 29)) checkCartBody .null (.u32 0)
    (fun _ _ => rfl) (fun ci hci _ hA0 => Customer_zd_cart_Next_spec hA0 hcust hci (d + 1)) (fun ci hci prV iV => ?_)
  have hci_live : ci ∈ s.live p_CartItem := abs_live_of_mem_ix hA (k := i_Customer_zd_cart) hci
  have := hT.cart_prod_id ci hci_live; have := hT.cart_qty ci hci_live; unfold checkCartBody
  vcall_read hE (fun _ hA0 => Storefront_ind_prod_Find_spec hA0 (getCartItem s ci).prod_id d)
  cases hfind : find_Storefront_ind_prod s (getCartItem s ci).prod_id with
  | none => simp only [cartItemOk, hfind, encR]; vsteps
  | some pr =>
    have hpr_live : pr ∈ s.live p_Product := abs_live_of_mem_ix hA (k := i_Storefront_ind_prod) (List.mem_of_find?_eq_some hfind)
    have := hT.prod_stock pr hpr_live
    by_cases hlt : (getProduct s pr).stock < (getCartItem s ci).qty <;>
      simp only [cartItemOk, hfind, encR, u64_le_eq_not_lt, hlt, decide_false, decide_true, Bool.not_true, Bool.not_false] <;> vsteps

theorem Shop_CheckCart_sound {q : Program} (hE : ExtOf program q) (hlk : lookupFun q "Shop_CheckCart" = .ok checkCartDef)
    {m : Mem} {s : Db} (hA : view.Abs m s) (hT : DbTyped s) {cust : CustomerId} (hcust : cust ∈ s.live p_Customer)
    (hlen : (ix_Customer_zd_cart s cust).length ≤ 2 ^ 29) {d : Nat}
    (hcall : callAt q (d + 2) m "Shop_CheckCart" [.ptr (rowP cust)] = .ok (m, some (.bool true))) :
    ∀ ci ∈ ix_Customer_zd_cart s cust, ∃ p, find_Storefront_ind_prod s (getCartItem s ci).prod_id = some p ∧ (getCartItem s ci).qty ≤ (getProduct s p).stock := by
  rw [Shop_CheckCart_spec hE hlk hA hT hcust hlen d] at hcall; intro ci hci
  have hok : cartItemOk s ci = true := List.all_eq_true.mp (by injection hcall with h1; injection h1 with _ h2; injection h2 with h3; injection h3) ci hci
  unfold cartItemOk at hok; cases h : find_Storefront_ind_prod s (getCartItem s ci).prod_id <;> simp_all

/-! ## 3. `Shop_PlaceOrder`: End-to-End Proof via `vsteps` -/

def placeOrderDef : FunDef :=
  { name := "Shop_PlaceOrder", ret := some (.ptr (.strct "ShopOrder"))
    params := [("cust_id", .scalar .u64), ("prod_id", .scalar .u64), ("ord_id", .scalar .u64), ("qty", .scalar .u64)]
    locals := [ ⟨"cust", .ptr (.strct "Customer"), .null (.ptr (.strct "Customer"))⟩, ⟨"prod", .ptr (.strct "Product"), .null (.ptr (.strct "Product"))⟩
              , ⟨"ord", .ptr (.strct "ShopOrder"), .null (.ptr (.strct "ShopOrder"))⟩, ⟨"total", .scalar .u64, .lit (.u64 0)⟩ ]
    body := .block
      [ .call (some "cust") "Storefront_ind_cust_Find" [.rd (.var "cust_id")]
      , .cond (.bin .eq (.rd (.var "cust")) (.null (.ptr (.strct "Customer")))) (.ret (some (.null (.ptr (.strct "ShopOrder"))))) .skip
      , .call (some "prod") "Storefront_ind_prod_Find" [.rd (.var "prod_id")]
      , .cond (.bin .eq (.rd (.var "prod")) (.null (.ptr (.strct "Product")))) (.ret (some (.null (.ptr (.strct "ShopOrder"))))) .skip
      , .cond (.bin .lt (.rd (.fld (.deref "prod") "stock")) (.rd (.var "qty"))) (.ret (some (.null (.ptr (.strct "ShopOrder"))))) .skip
      , .assign (.var "total") (.bin .mul (.rd (.fld (.deref "prod") "price")) (.rd (.var "qty")))
      , .cond (.bin .lt (.rd (.fld (.deref "cust") "balance")) (.rd (.var "total"))) (.ret (some (.null (.ptr (.strct "ShopOrder"))))) .skip
      , .assign (.fld (.deref "prod") "stock") (.bin .sub (.rd (.fld (.deref "prod") "stock")) (.rd (.var "qty")))
      , .assign (.fld (.deref "cust") "balance") (.bin .sub (.rd (.fld (.deref "cust") "balance")) (.rd (.var "total")))
      , .call (some "ord") "Storefront_ord_pool_Alloc" [], .assign (.fld (.deref "ord") "id") (.rd (.var "ord_id"))
      , .assign (.fld (.deref "ord") "prod_id") (.rd (.var "prod_id")), .assign (.fld (.deref "ord") "qty") (.rd (.var "qty"))
      , .assign (.fld (.deref "ord") "total") (.rd (.var "total")), .assign (.fld (.deref "ord") "p_cust") (.rd (.var "cust"))
      , .call none "Customer_zd_ord_Insert" [.rd (.var "cust"), .rd (.var "ord")], .ret (some (.rd (.var "ord"))) ] }
def placeOrderFrame (cust_id prod_id ord_id qty : UInt64) : Env :=
  [("cust_id", .u64 cust_id), ("prod_id", .u64 prod_id), ("ord_id", .u64 ord_id), ("qty", .u64 qty), ("cust", .null), ("prod", .null), ("ord", .null), ("total", .u64 0)]

theorem Shop_PlaceOrder_ok_spec {q : Program} (hE : ExtOf program q) (hlk : lookupFun q "Shop_PlaceOrder" = .ok placeOrderDef)
    {m : Mem} {s : Db} (hA : view.Abs m s) (hT : DbTyped s) {cust_id prod_id ord_id qty : UInt64} {cust : CustomerId} {prod : ProductId}
    {ord : ShopOrderId} {rest : List ShopOrderId} (hcust_find : find_Storefront_ind_cust s cust_id = some cust)
    (hprod_find : find_Storefront_ind_prod s prod_id = some prod) (hstock : qty ≤ (getProduct s prod).stock)
    (hbal : (getProduct s prod).price * qty ≤ (getCustomer s cust).balance) (hfree : s.free p_ShopOrder = ord :: rest)
    (hlen : (ix_Customer_zd_ord s cust).length + 3 < 2 ^ 29) (d : Nat) :
    ∃ m', callAt q (d + 2) m "Shop_PlaceOrder" [.u64 cust_id, .u64 prod_id, .u64 ord_id, .u64 qty] = .ok (m', some (.ptr (rowP ord))) ∧
      m'.tr = m.tr ∧ m'.host = m.host ∧ view.Abs m' (placeOrderDb s cust prod ord ord_id qty) := by
  have hcust_live : cust ∈ s.live p_Customer := abs_live_of_mem_ix hA (k := i_Storefront_ind_cust) (List.mem_of_find?_eq_some hcust_find)
  have hprod_live : prod ∈ s.live p_Product := abs_live_of_mem_ix hA (k := i_Storefront_ind_prod) (List.mem_of_find?_eq_some hprod_find)
  have hprod_id : (getProduct s prod).id = prod_id := beq_iff_eq.mp (List.find?_some (p := fun b => (getProduct s b).id == prod_id) hprod_find)
  subst hprod_id; obtain ⟨_, _, hbl, _, _⟩ := Storefront_ord_pool_Alloc_spec hA hfree d
  have hout : ∀ k o, ord ∉ s.ix k o := fun k o hm => hbl (view.elem k) (abs_live_of_mem_ix hA hm)
  have := hT.prod_stock prod hprod_live; have := hT.prod_price prod hprod_live; have := hT.cust_bal cust hcust_live
  refine vcall_ok hlk (fr := placeOrderFrame cust_id (getProduct s prod).id ord_id qty) (fun _ => rfl) rfl ?_ hA
  vcall_read hE (fun _ hA0 => Storefront_ind_cust_Find_spec hA0 cust_id d); rw [hcust_find]; vsteps
  vcall_read hE (fun _ hA0 => Storefront_ind_prod_Find_spec hA0 (getProduct s prod).id d); rw [hprod_find]; vsteps
  vcall_some hE (fun _ hA0 => let ⟨m', hc, _, hA'⟩ := Storefront_ord_pool_Alloc_spec hA0 hfree d; ⟨m', hc, hA'⟩); vsteps
  vcall_none hE (fun _ hA0 => Customer_zd_ord_Insert_spec hA0 hcust_live (by simp) (fun o' => hout _ o') hlen (d + 1)); vsteps

theorem Shop_PlaceOrder_insufficient_stock_spec {q : Program} (hE : ExtOf program q) (hlk : lookupFun q "Shop_PlaceOrder" = .ok placeOrderDef)
    {m : Mem} {s : Db} (hA : view.Abs m s) (hT : DbTyped s) {cust_id prod_id ord_id qty : UInt64} {cust : CustomerId} {prod : ProductId}
    (hcust_find : find_Storefront_ind_cust s cust_id = some cust) (hprod_find : find_Storefront_ind_prod s prod_id = some prod) (hstock : (getProduct s prod).stock < qty) (d : Nat) :
    callAt q (d + 2) m "Shop_PlaceOrder" [.u64 cust_id, .u64 prod_id, .u64 ord_id, .u64 qty] = .ok (m, some .null) := by
  have hprod_live : prod ∈ s.live p_Product := abs_live_of_mem_ix hA (k := i_Storefront_ind_prod) (List.mem_of_find?_eq_some hprod_find)
  have := hT.prod_stock prod hprod_live
  refine vcallR (d := d + 2) (args := [.u64 cust_id, .u64 prod_id, .u64 ord_id, .u64 qty]) hlk (fr := placeOrderFrame cust_id prod_id ord_id qty) (fun _ => rfl) rfl ?_ hA
  vcall_read hE (fun _ hA0 => Storefront_ind_cust_Find_spec hA0 cust_id d); rw [hcust_find]; vsteps
  vcall_read hE (fun _ hA0 => Storefront_ind_prod_Find_spec hA0 prod_id d); rw [hprod_find]; vsteps

theorem Shop_PlaceOrder_insufficient_balance_spec {q : Program} (hE : ExtOf program q) (hlk : lookupFun q "Shop_PlaceOrder" = .ok placeOrderDef)
    {m : Mem} {s : Db} (hA : view.Abs m s) (hT : DbTyped s) {cust_id prod_id ord_id qty : UInt64} {cust : CustomerId} {prod : ProductId}
    (hcust_find : find_Storefront_ind_cust s cust_id = some cust) (hprod_find : find_Storefront_ind_prod s prod_id = some prod)
    (hstock : qty ≤ (getProduct s prod).stock) (hbal : (getCustomer s cust).balance < (getProduct s prod).price * qty) (d : Nat) :
    callAt q (d + 2) m "Shop_PlaceOrder" [.u64 cust_id, .u64 prod_id, .u64 ord_id, .u64 qty] = .ok (m, some .null) := by
  have hcust_live : cust ∈ s.live p_Customer := abs_live_of_mem_ix hA (k := i_Storefront_ind_cust) (List.mem_of_find?_eq_some hcust_find)
  have hprod_live : prod ∈ s.live p_Product := abs_live_of_mem_ix hA (k := i_Storefront_ind_prod) (List.mem_of_find?_eq_some hprod_find)
  have := hT.prod_stock prod hprod_live; have := hT.prod_price prod hprod_live; have := hT.cust_bal cust hcust_live
  refine vcallR (d := d + 2) (args := [.u64 cust_id, .u64 prod_id, .u64 ord_id, .u64 qty]) hlk (fr := placeOrderFrame cust_id prod_id ord_id qty) (fun _ => rfl) rfl ?_ hA
  vcall_read hE (fun _ hA0 => Storefront_ind_cust_Find_spec hA0 cust_id d); rw [hcust_find]; vsteps
  vcall_read hE (fun _ hA0 => Storefront_ind_prod_Find_spec hA0 prod_id d); rw [hprod_find]; vsteps

/-! ## 4. `Shop_CancelOrder`: Fresh Generalization Test (Cancel Order & Refund Customer) -/

def cancelOrderDef : FunDef :=
  { name := "Shop_CancelOrder", ret := some (.scalar .bool)
    params := [("cust", .ptr (.strct "Customer")), ("ord", .ptr (.strct "ShopOrder"))]
    locals := [ ⟨"prod", .ptr (.strct "Product"), .null (.ptr (.strct "Product"))⟩ ]
    body := .block
      [ .call (some "prod") "Storefront_ind_prod_Find" [.rd (.fld (.deref "ord") "prod_id")]
      , .cond (.bin .eq (.rd (.var "prod")) (.null (.ptr (.strct "Product")))) (.ret (some (.lit (.bool false)))) .skip
      , .assign (.fld (.deref "prod") "stock") (.bin .add (.rd (.fld (.deref "prod") "stock")) (.rd (.fld (.deref "ord") "qty")))
      , .assign (.fld (.deref "cust") "balance") (.bin .add (.rd (.fld (.deref "cust") "balance")) (.rd (.fld (.deref "ord") "total")))
      , .call none "Customer_zd_ord_Remove" [.rd (.var "cust"), .rd (.var "ord")]
      , .ret (some (.lit (.bool true))) ] }
def cancelOrderFrame (cust : CustomerId) (ord : ShopOrderId) : Env :=
  [("cust", .ptr (rowP cust)), ("ord", .ptr (rowP ord)), ("prod", .null)]

theorem Shop_CancelOrder_ok_spec {q : Program} (hE : ExtOf program q) (hlk : lookupFun q "Shop_CancelOrder" = .ok cancelOrderDef)
    {m : Mem} {s : Db} (hA : view.Abs m s) (hT : DbTyped s) {cust : CustomerId} {prod : ProductId} {ord : ShopOrderId}
    (hcust_live : cust ∈ s.live p_Customer) (hord_in : ord ∈ ix_Customer_zd_ord s cust)
    (hprod_find : find_Storefront_ind_prod s (getShopOrder s ord).prod_id = some prod) (d : Nat) :
    ∃ m', callAt q (d + 2) m "Shop_CancelOrder" [.ptr (rowP cust), .ptr (rowP ord)] = .ok (m', some (.bool true)) ∧
      m'.tr = m.tr ∧ m'.host = m.host ∧ view.Abs m' (cancelOrderDb s cust prod ord) := by
  have hord_live : ord ∈ s.live p_ShopOrder := abs_live_of_mem_ix hA (k := i_Customer_zd_ord) hord_in
  have hprod_live : prod ∈ s.live p_Product := abs_live_of_mem_ix hA (k := i_Storefront_ind_prod) (List.mem_of_find?_eq_some hprod_find)
  have := hT.ord_prod_id ord hord_live; have := hT.ord_qty ord hord_live; have := hT.ord_total ord hord_live
  have := hT.prod_stock prod hprod_live; have := hT.cust_bal cust hcust_live
  refine vcall_ok hlk (fr := cancelOrderFrame cust ord) (fun _ => rfl) rfl ?_ hA
  vcall_read hE (fun _ hA0 => Storefront_ind_prod_Find_spec hA0 (getShopOrder s ord).prod_id d); rw [hprod_find]; vsteps
  vcall_none hE (fun _ hA0 => Customer_zd_ord_Remove_spec hA0 hcust_live hord_in (d + 1)); vsteps

theorem Shop_CancelOrder_missing_prod_spec {q : Program} (hE : ExtOf program q) (hlk : lookupFun q "Shop_CancelOrder" = .ok cancelOrderDef)
    {m : Mem} {s : Db} (hA : view.Abs m s) (hT : DbTyped s) {cust : CustomerId} {ord : ShopOrderId}
    (hord_in : ord ∈ ix_Customer_zd_ord s cust) (hprod_find : find_Storefront_ind_prod s (getShopOrder s ord).prod_id = none) (d : Nat) :
    callAt q (d + 2) m "Shop_CancelOrder" [.ptr (rowP cust), .ptr (rowP ord)] = .ok (m, some (.bool false)) := by
  have hord_live : ord ∈ s.live p_ShopOrder := abs_live_of_mem_ix hA (k := i_Customer_zd_ord) hord_in
  have := hT.ord_prod_id ord hord_live
  refine vcallR (d := d + 2) (args := [.ptr (rowP cust), .ptr (rowP ord)]) hlk (fr := cancelOrderFrame cust ord) (fun _ => rfl) rfl ?_ hA
  vcall_read hE (fun _ hA0 => Storefront_ind_prod_Find_spec hA0 (getShopOrder s ord).prod_id d); rw [hprod_find]; vsteps

end Generated.shop
