void db_asks_rot_right(struct me_db *db, struct me_lvl *x) {
  struct me_lvl *y = NULL;
  struct me_lvl *b = NULL;
  struct me_lvl *p = NULL;
  struct me_lvl *pl = NULL;
  y = x->t_left;
  b = y->t_right;
  x->t_left = b;
  if (b != NULL) {
    b->t_parent = x;
  }
  p = x->t_parent;
  y->t_parent = p;
  if (p == NULL) {
    db->asks_root = y;
  } else {
    pl = p->t_left;
    if (pl == x) {
      p->t_left = y;
    } else {
      p->t_right = y;
    }
  }
  y->t_right = x;
  x->t_parent = y;
}
