void db_q_insert_tail(struct me_lvl *l, struct me_ord *o) {
  struct me_ord *_old = NULL;
  _old = l->q_tail;
  o->q_next = NULL;
  o->q_prev = _old;
  o->q_in = true;
  if (_old != NULL) {
    _old->q_next = o;
  } else {
    l->q_head = o;
  }
  l->q_tail = o;
  l->q_n = (l->q_n + 1u);
  o->q_lvl = l;
  l->total = (l->total + o->visible_qty);
}
