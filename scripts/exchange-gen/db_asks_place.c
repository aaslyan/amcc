struct me_lvl *db_asks_place(struct me_db *db, struct me_lvl *x) {
  struct me_lvl *cur = NULL;
  struct me_lvl *nx = NULL;
  struct me_lvl *succ = NULL;
  uint32_t bound = 0u;
  uint32_t i = 0u;
  x->t_left = NULL;
  x->t_right = NULL;
  x->t_parent = NULL;
  x->t_red = true;
  cur = db->asks_root;
  if (cur == NULL) {
    db->asks_root = x;
    return NULL;
  }
  bound = (db->asks_n + 1u);
  for (i = 0u; i < bound; ++i) {
    if (x->price < cur->price) {
      succ = cur;
      nx = cur->t_left;
      if (nx == NULL) {
        cur->t_left = x;
        x->t_parent = cur;
        return succ;
      }
    } else {
      nx = cur->t_right;
      if (nx == NULL) {
        cur->t_right = x;
        x->t_parent = cur;
        return succ;
      }
    }
    cur = nx;
  }
  return succ;
}
