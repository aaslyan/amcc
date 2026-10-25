void db_order_donate(struct me_db *db, struct me_ord *o) {
  o->live = false;
  o->free_next = db->o_free;
  db->o_free = o;
}
