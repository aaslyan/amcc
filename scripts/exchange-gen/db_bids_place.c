struct me_lvl *db_bids_place(struct me_db *db, struct me_lvl *x) {
  struct me_lvl *cur = NULL;
  struct me_lvl *nx = NULL;
  struct me_lvl *pred = NULL;
  uint32_t bound = 0u;
  uint32_t i = 0u;
  x->t_left = NULL;
  x->t_right = NULL;
  x->t_parent = NULL;
  x->t_red = true;
  cur = db->bids_root;
  if (cur == NULL) {
    db->bids_root = x;
    return NULL;
  }
  bound = (db->bids_n + 1u);
  for (i = 0u; i < bound; ++i) {
    if (x->price < cur->price) {
      nx = cur->t_left;
      if (nx == NULL) {
        cur->t_left = x;
        x->t_parent = cur;
        return pred;
      }
    } else {
      pred = cur;
      nx = cur->t_right;
      if (nx == NULL) {
        cur->t_right = x;
        x->t_parent = cur;
        return pred;
      }
    }
    cur = nx;
  }
  return pred;
}
