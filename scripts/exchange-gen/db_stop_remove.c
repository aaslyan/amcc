void db_stop_remove(struct me_db *db, struct me_ord *o) {
  struct me_ord *_prev = NULL;
  struct me_ord *_next = NULL;
  _prev = o->s_prev;
  _next = o->s_next;
  if (_prev != NULL) {
    _prev->s_next = _next;
  } else {
    db->stops_head = _next;
  }
  if (_next != NULL) {
    _next->s_prev = _prev;
  } else {
    db->stops_tail = _prev;
  }
  o->s_next = NULL;
  o->s_prev = NULL;
  o->s_in = false;
  db->stops_n = (db->stops_n - 1u);
}
