void db_bids_transplant(struct me_db *db, struct me_lvl *u, struct me_lvl *v) {
  struct me_lvl *p = NULL;
  struct me_lvl *pl = NULL;
  p = u->t_parent;
  if (p == NULL) {
    db->bids_root = v;
  } else {
    pl = p->t_left;
    if (pl == u) {
      p->t_left = v;
    } else {
      p->t_right = v;
    }
  }
  if (v != NULL) {
    v->t_parent = p;
  }
}
