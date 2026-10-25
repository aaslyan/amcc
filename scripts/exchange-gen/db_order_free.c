void db_order_free(struct me_db *db, struct me_ord *o) {
  o->live = false;
  o->free_next = db->o_free;
  db->o_free = o;
  db->o_n = (db->o_n - 1u);
}
