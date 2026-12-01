import Amcc.View.Count
import Amcc.View.ShopCheckout

/-!
# Cursor loops on the shop: two functions as a C programmer writes them

    bool Shop_CheckCart_Cursor(struct Customer *cust) {
        bool ok = true;
        for (struct CartItem *it = Customer_zd_cart_First(cust); it != NULL;
             it = Customer_zd_cart_Next(it)) {
            struct Product *prod = Storefront_ind_prod_Find(it->prod_id);
            if (prod == NULL || it->qty > prod->stock)
                ok = false;
        }
        return ok;
    }

    uint32_t Shop_CountOrders(struct Customer *cust) {
        uint32_t n = 0;
        for (struct ShopOrder *o = Customer_zd_ord_First(cust); o != NULL;
             o = Customer_zd_ord_Next(o))
            n++;
        return n;
    }

    uint32_t Shop_CountProducts(void) {
        uint32_t n = 0;
        for (struct Product *p = Storefront_rb_prod_First(); p != NULL;
             p = Storefront_rb_prod_Next(p))
            n++;
        return n;
    }

The terms below are what a front end reads them into (the exchange's `c2cs`):
each walk bounded by the container's count (`cust->zd_cart_n`, or
`g_Storefront.rb_prod_n` for the price tree the root owns). With the rules of
`Amcc/View/Count.lean`: `Shop_CheckCart_Cursor` computes what `Shop_CheckCart`
does (`checkCartList`), `Shop_CountOrders` the number of the customer's orders,
`Shop_CountProducts` the number of products on the price tree.
-/

namespace Generated.shop

open CSubset Amcc.Logic Amcc.Gen Amcc.View Amcc.Exec Amcc.Containers
open Amcc.Gen.Tpool (rowP encR)

/-! ## `Shop_CountOrders` -/

def countOrdersDef : FunDef :=
  { name := "Shop_CountOrders",
    params := [("cust", (.ptr (.strct "Customer")))],
    ret := (some (.scalar .u32)),
    locals := [{ name := "n", ty := (.scalar .u32), init := (.lit (.u32 0)) },
               { name := "o", ty := (.ptr (.strct "ShopOrder")), init := (.null (.strct "ShopOrder")) },
               { name := "_n", ty := (.scalar .u32), init := (.lit (.u32 0)) },
               { name := "_i", ty := (.scalar .u32), init := (.lit (.u32 0)) }],
    body := (.block [
      (.call (some "o") "Customer_zd_ord_First" [(.rd (.var "cust"))]),
      (.assign (.var "_n") (.rd (.fld (.deref "cust") "zd_ord_n"))),
      (.forW "_i" (.var "_n") (.bin .ne (.rd (.var "o")) (.null (.strct "ShopOrder")))
        (.block [
          (.assign (.var "n") (.bin .add (.rd (.var "n")) (.lit (.u32 1)))),
          (.call (some "o") "Customer_zd_ord_Next" [(.rd (.var "o"))])])),
      (.ret (some (.rd (.var "n"))))]) }

/-- The frame of `Shop_CountOrders`: its parameter and locals. -/
def countOrdersFrame (cust : CustomerId) (nV oV cV iV : Value) : Env :=
  [("cust", .ptr (rowP cust)), ("n", nV), ("o", oV), ("_n", cV), ("_i", iV)]

/-- **`Shop_CountOrders` returns the number of the customer's orders.** -/
theorem Shop_CountOrders_spec {q : Program} (hE : ExtOf program q)
    (hlk : lookupFun q "Shop_CountOrders" = .ok countOrdersDef)
    {m : Mem} {s : Db} (hA : view.Abs m s)
    {cust : CustomerId} (hcust : cust ∈ s.live p_Customer (.glob view.g))
    (hlen : (ix_Customer_zd_ord s cust).length < 2 ^ 32) (d : Nat) :
    callAt q (d + 2) m "Shop_CountOrders" [.ptr (rowP cust)] =
      .ok (m, some (.u32 (UInt32.ofNat (ix_Customer_zd_ord s cust).length))) := by
  have hnd : (ix_Customer_zd_ord s cust).Nodup :=
    llist_ix_nodup (k := i_Customer_zd_ord) ⟨cust, hcust, rfl⟩ (fun _ _ _ _ h => h) hA
  refine vcallR hlk (fr := countOrdersFrame cust (.u32 0) .null (.u32 0) (.u32 0)) (fun _ => rfl) rfl ?_ hA
  vcall_read hE (fun _ hA0 => Customer_zd_ord_First_spec hA0 hcust (d + 1))
  refine vexr_svar rfl (veval_cnt (k := i_Customer_zd_ord) (o := .row cust) rfl ⟨cust, hcust, rfl⟩ rfl) ?_
  refine vexr_walk hE (d := d + 1) (B := (ix_Customer_zd_ord s cust).length) hnd (Nat.le_refl _)
    "o" "_i" "Customer_zd_ord_Next" (.strct "ShopOrder") (.var "_n")
    [.assign (.var "n") (.bin .add (.rd (.var "n")) (.lit (.u32 1)))]
    (fun i loc => ∃ iV, loc = countOrdersFrame cust (.u32 (UInt32.ofNat i))
      (encR ((ix_Customer_zd_ord s cust).drop i).head?)
      (.u32 (UInt32.ofNat (ix_Customer_zd_ord s cust).length)) iV)
    (fun _ _ => by
      have hl' : (s.ix i_Customer_zd_ord (Obj.row cust)).length < 4294967296 := hlen
      simp [evalIndex, Mem.toStore, Store.getLocal, countOrdersFrame, Env.set, Env.get?, hl',
        ix_Customer_zd_ord])
    ⟨.u32 0, rfl⟩
    (by rintro i _ ⟨iV, rfl⟩; rfl)
    (by rintro i _ v ⟨iV, rfl⟩; exact ⟨v, rfl⟩)
    (fun ci hci _ hA0 => Customer_zd_ord_Next_spec hA0 hcust hci (d + 1))
    ?_ ?_
  · rintro i hi _ ⟨iV, rfl⟩
    rw [drop_head?_of_lt hi, encR]
    refine vexr_svar rfl (veval_bin (by decide) (by decide) (veval_var rfl) (veval_of fun _ => rfl) rfl) ?_
    refine vexr_nil ⟨rfl, rfl, iV, ?_⟩
    simp [countOrdersFrame, Env.set, UInt32.ofNat_add]
  · rintro _ ⟨iV, rfl⟩
    exact vexr_ret (veval_var rfl) rfl

/-! ## `Shop_CheckCart_Cursor` -/

def checkCartCursorDef : FunDef :=
  { name := "Shop_CheckCart_Cursor",
    params := [("cust", (.ptr (.strct "Customer")))],
    ret := (some (.scalar .bool)),
    locals := [{ name := "ok", ty := (.scalar .bool), init := (.lit (.bool true)) },
               { name := "it", ty := (.ptr (.strct "CartItem")), init := (.null (.strct "CartItem")) },
               { name := "_n", ty := (.scalar .u32), init := (.lit (.u32 0)) },
               { name := "_i", ty := (.scalar .u32), init := (.lit (.u32 0)) },
               { name := "prod", ty := (.ptr (.strct "Product")), init := (.null (.strct "Product")) }],
    body := (.block [
      (.call (some "it") "Customer_zd_cart_First" [(.rd (.var "cust"))]),
      (.assign (.var "_n") (.rd (.fld (.deref "cust") "zd_cart_n"))),
      (.forW "_i" (.var "_n") (.bin .ne (.rd (.var "it")) (.null (.strct "CartItem")))
        (.block [
          (.call (some "prod") "Storefront_ind_prod_Find" [(.rd (.fld (.deref "it") "prod_id"))]),
          (.cond (.bin .lor (.bin .eq (.rd (.var "prod")) (.null (.strct "Product")))
              (.bin .lt (.rd (.fld (.deref "prod") "stock")) (.rd (.fld (.deref "it") "qty"))))
            (.assign (.var "ok") (.lit (.bool false)))
            .skip),
          (.call (some "it") "Customer_zd_cart_Next" [(.rd (.var "it"))])])),
      (.ret (some (.rd (.var "ok"))))]) }

/-- The frame of `Shop_CheckCart_Cursor`: its parameter and locals. -/
def checkCartCursorFrame (cust : CustomerId) (okV itV cV iV prV : Value) : Env :=
  [("cust", .ptr (rowP cust)), ("ok", okV), ("it", itV), ("_n", cV), ("_i", iV), ("prod", prV)]

/-- **`Shop_CheckCart_Cursor` computes what `Shop_CheckCart` does**: whether every item of
the customer's cart can be served (`checkCartList`), changing nothing. -/
theorem Shop_CheckCart_Cursor_spec {q : Program} (hE : ExtOf program q)
    (hlk : lookupFun q "Shop_CheckCart_Cursor" = .ok checkCartCursorDef)
    {m : Mem} {s : Db} (hA : view.Abs m s) (hT : DbTyped s)
    {cust : CustomerId} (hcust : cust ∈ s.live p_Customer (.glob view.g))
    (hlen : (ix_Customer_zd_cart s cust).length ≤ 2 ^ 29) (d : Nat) :
    callAt q (d + 2) m "Shop_CheckCart_Cursor" [.ptr (rowP cust)] =
      .ok (m, some (.bool (checkCartList s (ix_Customer_zd_cart s cust)))) := by
  have hnd : (ix_Customer_zd_cart s cust).Nodup :=
    llist_ix_nodup (k := i_Customer_zd_cart) ⟨cust, hcust, rfl⟩ (fun _ _ _ _ h => h) hA
  refine vcallR hlk (fr := checkCartCursorFrame cust (.bool true) .null (.u32 0) (.u32 0) .null)
    (fun _ => rfl) rfl ?_ hA
  vcall_read hE (fun _ hA0 => Customer_zd_cart_First_spec hA0 hcust (d + 1))
  refine vexr_svar rfl (veval_cnt (k := i_Customer_zd_cart) (o := .row cust) rfl ⟨cust, hcust, rfl⟩ rfl) ?_
  refine vexr_walk hE (d := d + 1) (B := (ix_Customer_zd_cart s cust).length) hnd (Nat.le_refl _)
    "it" "_i" "Customer_zd_cart_Next" (.strct "CartItem") (.var "_n")
    [(.call (some "prod") "Storefront_ind_prod_Find" [(.rd (.fld (.deref "it") "prod_id"))]),
     (.cond (.bin .lor (.bin .eq (.rd (.var "prod")) (.null (.strct "Product")))
         (.bin .lt (.rd (.fld (.deref "prod") "stock")) (.rd (.fld (.deref "it") "qty"))))
       (.assign (.var "ok") (.lit (.bool false))) .skip)]
    (fun i loc => ∃ iV prV, loc = checkCartCursorFrame cust
      (.bool (((ix_Customer_zd_cart s cust).take i).all (cartItemOk s)))
      (encR ((ix_Customer_zd_cart s cust).drop i).head?)
      (.u32 (UInt32.ofNat (ix_Customer_zd_cart s cust).length)) iV prV)
    (fun _ _ => by
      have hl' : (s.ix i_Customer_zd_cart (Obj.row cust)).length < 4294967296 :=
        Nat.lt_of_le_of_lt hlen (by decide)
      simp [evalIndex, Mem.toStore, Store.getLocal, checkCartCursorFrame, Env.set, Env.get?, hl',
        ix_Customer_zd_cart])
    ⟨.u32 0, .null, rfl⟩
    (by rintro i _ ⟨iV, prV, rfl⟩; rfl)
    (by rintro i _ v ⟨iV, prV, rfl⟩; exact ⟨v, prV, rfl⟩)
    (fun ci hci _ hA0 => Customer_zd_cart_Next_spec hA0 hcust hci (d + 1))
    ?_ ?_
  · rintro i hi _ ⟨iV, prV, rfl⟩
    have hci : (ix_Customer_zd_cart s cust)[i] ∈ ix_Customer_zd_cart s cust := List.getElem_mem hi
    have hci_live := abs_live_of_mem_ix hA (k := i_Customer_zd_cart) hci
    have := hT.cart_prod_id _ hci_live; have := hT.cart_qty _ hci_live
    have htake : ((ix_Customer_zd_cart s cust).take (i + 1)).all (cartItemOk s) =
        (((ix_Customer_zd_cart s cust).take i).all (cartItemOk s) &&
          cartItemOk s (ix_Customer_zd_cart s cust)[i]) := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.all_append]
      simp
    rw [drop_head?_of_lt hi, encR]
    vcall_read hE (fun _ hA0 =>
      Storefront_ind_prod_Find_spec hA0 (getCartItem s (ix_Customer_zd_cart s cust)[i]).prod_id d)
    cases hfind : find_Storefront_ind_prod s (getCartItem s (ix_Customer_zd_cart s cust)[i]).prod_id with
    | none =>
      simp only [encR]
      vstep; vstep
      refine vexr_nil ⟨rfl, rfl, iV, .null, ?_⟩
      simp [checkCartCursorFrame, Env.set, htake, cartItemOk, hfind]
    | some pr =>
      have hpr_live : pr ∈ s.live p_Product (.glob view.g) :=
        abs_live_of_mem_ix hA (k := i_Storefront_ind_prod) (List.mem_of_find?_eq_some hfind)
      have := hT.prod_stock pr hpr_live
      simp only [encR]
      by_cases hlt : (getProduct s pr).stock < (getCartItem s (ix_Customer_zd_cart s cust)[i]).qty
      · vstep; vstep
        refine vexr_nil ⟨rfl, rfl, iV, .ptr (rowP pr), ?_⟩
        simp [checkCartCursorFrame, Env.set, htake, cartItemOk, hfind, u64_le_eq_not_lt, hlt]
      · vstep; vstep
        refine vexr_nil ⟨rfl, rfl, iV, .ptr (rowP pr), ?_⟩
        simp [checkCartCursorFrame, Env.set, htake, cartItemOk, hfind, u64_le_eq_not_lt, hlt]
  · rintro _ ⟨iV, prV, rfl⟩
    rw [List.take_length]
    exact vexr_ret (veval_var rfl) rfl

/-! ## `Shop_CountProducts`: a walk over a tree the root owns -/

def countProductsDef : FunDef :=
  { name := "Shop_CountProducts",
    params := [],
    ret := (some (.scalar .u32)),
    locals := [{ name := "n", ty := (.scalar .u32), init := (.lit (.u32 0)) },
               { name := "p", ty := (.ptr (.strct "Product")), init := (.null (.strct "Product")) },
               { name := "_n", ty := (.scalar .u32), init := (.lit (.u32 0)) },
               { name := "_i", ty := (.scalar .u32), init := (.lit (.u32 0)) }],
    body := (.block [
      (.call (some "p") "Storefront_rb_prod_First" []),
      (.assign (.var "_n") (.rd (.fld (.glob "g_Storefront") "rb_prod_n"))),
      (.forW "_i" (.var "_n") (.bin .ne (.rd (.var "p")) (.null (.strct "Product")))
        (.block [
          (.assign (.var "n") (.bin .add (.rd (.var "n")) (.lit (.u32 1)))),
          (.call (some "p") "Storefront_rb_prod_Next" [(.rd (.var "p"))])])),
      (.ret (some (.rd (.var "n"))))]) }

/-- The frame of `Shop_CountProducts`: its locals. -/
def countProductsFrame (nV pV cV iV : Value) : Env := [("n", nV), ("p", pV), ("_n", cV), ("_i", iV)]

/-- **`Shop_CountProducts` returns the number of products on the price tree.** -/
theorem Shop_CountProducts_spec {q : Program} (hE : ExtOf program q)
    (hlk : lookupFun q "Shop_CountProducts" = .ok countProductsDef)
    {m : Mem} {s : Db} (hA : view.Abs m s)
    (hlen : (ix_Storefront_rb_prod s).length < 2 ^ 32) (d : Nat) :
    callAt q (d + 2) m "Shop_CountProducts" [] =
      .ok (m, some (.u32 (UInt32.ofNat (ix_Storefront_rb_prod s).length))) := by
  have hnd : (ix_Storefront_rb_prod s).Nodup :=
    rbtree_ix_nodup (k := i_Storefront_rb_prod) (o := .glob view.g) rfl (t := tr_Storefront_rb_prod)
      (fun _ _ _ _ h => h.1) hA
  refine vcallR hlk (fr := countProductsFrame (.u32 0) .null (.u32 0) (.u32 0)) (fun _ => rfl) rfl ?_ hA
  vcall_read hE (fun _ hA0 => Storefront_rb_prod_First_spec hA0 (d + 1))
  refine vexr_svar rfl (veval_cnt_root (k := i_Storefront_rb_prod) rfl rfl) ?_
  refine vexr_walk hE (d := d + 1) (B := (ix_Storefront_rb_prod s).length) hnd (Nat.le_refl _)
    "p" "_i" "Storefront_rb_prod_Next" (.strct "Product") (.var "_n")
    [.assign (.var "n") (.bin .add (.rd (.var "n")) (.lit (.u32 1)))]
    (fun i loc => ∃ iV, loc = countProductsFrame (.u32 (UInt32.ofNat i))
      (encR ((ix_Storefront_rb_prod s).drop i).head?)
      (.u32 (UInt32.ofNat (ix_Storefront_rb_prod s).length)) iV)
    (fun _ _ => by
      have hl' : (s.ix i_Storefront_rb_prod (Obj.glob view.g)).length < 4294967296 := hlen
      simp [evalIndex, Mem.toStore, Store.getLocal, countProductsFrame, Env.set, Env.get?, hl',
        ix_Storefront_rb_prod])
    ⟨.u32 0, rfl⟩
    (by rintro i _ ⟨iV, rfl⟩; rfl)
    (by rintro i _ v ⟨iV, rfl⟩; exact ⟨v, rfl⟩)
    (fun ci hci _ hA0 => Storefront_rb_prod_Next_spec hA0 hci (d + 1))
    ?_ ?_
  · rintro i hi _ ⟨iV, rfl⟩
    rw [drop_head?_of_lt hi, encR]
    refine vexr_svar rfl (veval_bin (by decide) (by decide) (veval_var rfl) (veval_of fun _ => rfl) rfl) ?_
    refine vexr_nil ⟨rfl, rfl, iV, ?_⟩
    simp [countProductsFrame, Env.set, UInt32.ofNat_add]
  · rintro _ ⟨iV, rfl⟩
    exact vexr_ret (veval_var rfl) rfl

end Generated.shop
