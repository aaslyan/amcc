struct me_ord *db_order_alloc(struct me_db *db) {
  struct me_ord *o = NULL;
  o = db->o_free;
  if (o != NULL) {
    db->o_free = o->free_next;
    o->free_next = NULL;
    o->id = 0ull;
    o->side = 0u;
    o->order_type = 0u;
    o->tif = 0u;
    o->price = 0ull;
    o->has_price = false;
    o->stop_price = 0ull;
    o->has_stop_price = false;
    o->qty = 0ull;
    o->remaining_qty = 0ull;
    o->min_qty = 0ull;
    o->has_min_qty = false;
    o->display_qty = 0ull;
    o->has_display_qty = false;
    o->visible_qty = 0ull;
    o->post_only = false;
    o->status = 0u;
    o->timestamp = 0ull;
    o->stp_group = 0ull;
    o->has_stp_group = false;
    o->stp_policy = 0u;
    o->has_stp_policy = false;
    o->has_expire_time = false;
    o->expire_time = 0ull;
    o->q_next = NULL;
    o->q_prev = NULL;
    o->q_in = false;
    o->q_lvl = NULL;
    o->ix_hash = 0u;
    o->h_in = false;
    o->s_next = NULL;
    o->s_prev = NULL;
    o->s_in = false;
    o->link = NULL;
    o->live = true;
    db->o_n = (db->o_n + 1u);
  }
  return o;
}
