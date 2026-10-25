void db_stop_insert_tail(struct me_db *db, struct me_ord *o) {
  struct me_ord *_old = NULL;
  _old = db->stops_tail;
  o->s_next = NULL;
  o->s_prev = _old;
  o->s_in = true;
  if (_old != NULL) {
    _old->s_next = o;
  } else {
    db->stops_head = o;
  }
  db->stops_tail = o;
  db->stops_n = (db->stops_n + 1u);
}
