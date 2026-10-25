void db_bids_remove(struct me_db *db, struct me_lvl *l) {
  struct me_lvl *_prev = NULL;
  struct me_lvl *_next = NULL;
  db_bids_tree_remove(db, l);
  _prev = l->side_prev;
  _next = l->side_next;
  if (_prev != NULL) {
    _prev->side_next = _next;
  } else {
    db->bids_head = _next;
  }
  if (_next != NULL) {
    _next->side_prev = _prev;
  } else {
    db->bids_tail = _prev;
  }
  l->side_next = NULL;
  l->side_prev = NULL;
  l->side_in = false;
  db->bids_n = (db->bids_n - 1u);
}
