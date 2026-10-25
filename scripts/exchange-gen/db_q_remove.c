void db_q_remove(struct me_lvl *l, struct me_ord *o) {
  struct me_ord *_prev = NULL;
  struct me_ord *_next = NULL;
  _prev = o->q_prev;
  _next = o->q_next;
  if (_prev != NULL) {
    _prev->q_next = _next;
  } else {
    l->q_head = _next;
  }
  if (_next != NULL) {
    _next->q_prev = _prev;
  } else {
    l->q_tail = _prev;
  }
  o->q_next = NULL;
  o->q_prev = NULL;
  o->q_in = false;
  l->q_n = (l->q_n - 1u);
  l->total = (l->total - o->visible_qty);
  o->q_lvl = NULL;
}
