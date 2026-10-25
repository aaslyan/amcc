void db_bids_insert(struct me_db *db, struct me_lvl *l) {
  struct me_lvl *pos = NULL;
  struct me_lvl *prev = NULL;
  struct me_lvl *t = NULL;
  struct me_lvl *_r = NULL;
  db->bids_n = (db->bids_n + 1u);
  pos = db_bids_place(db, l);
  db_bids_ins_fix(db, l);
  _r = db->bids_root;
  _r->t_red = false;
  if (pos == NULL) {
    t = db->bids_tail;
    l->side_prev = t;
    l->side_next = NULL;
    if (t != NULL) {
      t->side_next = l;
    } else {
      db->bids_head = l;
    }
    db->bids_tail = l;
  } else {
    prev = pos->side_prev;
    l->side_prev = prev;
    l->side_next = pos;
    pos->side_prev = l;
    if (prev != NULL) {
      prev->side_next = l;
    } else {
      db->bids_head = l;
    }
  }
  l->side_in = true;
}
