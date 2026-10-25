struct me_ord *db_order_reclaim(struct me_db *db) {
  struct me_ord *o = NULL;
  o = db->o_free;
  if (o != NULL) {
    db->o_free = o->free_next;
  }
  return o;
}
