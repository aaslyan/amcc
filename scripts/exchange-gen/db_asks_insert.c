void db_asks_insert(struct me_db *db, struct me_lvl *l) {
  struct me_lvl *pos = NULL;
  struct me_lvl *prev = NULL;
  struct me_lvl *t = NULL;
  struct me_lvl *_r = NULL;
  db->asks_n = (db->asks_n + 1u);
  pos = db_asks_place(db, l);
  db_asks_ins_fix(db, l);
  _r = db->asks_root;
  _r->t_red = false;
  if (pos == NULL) {
    t = db->asks_tail;
    l->side_prev = t;
    l->side_next = NULL;
    if (t != NULL) {
      t->side_next = l;
    } else {
      db->asks_head = l;
    }
    db->asks_tail = l;
  } else {
    prev = pos->side_prev;
    l->side_prev = prev;
    l->side_next = pos;
    pos->side_prev = l;
    if (prev != NULL) {
      prev->side_next = l;
    } else {
      db->asks_head = l;
    }
  }
  l->side_in = true;
}
