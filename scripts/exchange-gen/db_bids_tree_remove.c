void db_bids_tree_remove(struct me_db *db, struct me_lvl *z) {
  struct me_lvl *y = NULL;
  struct me_lvl *x = NULL;
  struct me_lvl *xp = NULL;
  struct me_lvl *zl = NULL;
  struct me_lvl *zr = NULL;
  struct me_lvl *yp = NULL;
  bool yred = false;
  y = z;
  yred = y->t_red;
  zl = z->t_left;
  zr = z->t_right;
  if (zl == NULL) {
    x = zr;
    xp = z->t_parent;
    db_bids_transplant(db, z, zr);
  } else {
    if (zr == NULL) {
      x = zl;
      xp = z->t_parent;
      db_bids_transplant(db, z, zl);
    } else {
      y = db_bids_min(db, zr);
      yred = y->t_red;
      x = y->t_right;
      yp = y->t_parent;
      if (yp == z) {
        xp = y;
      } else {
        xp = yp;
        db_bids_transplant(db, y, x);
        y->t_right = zr;
        zr->t_parent = y;
      }
      db_bids_transplant(db, z, y);
      y->t_left = zl;
      zl->t_parent = y;
      y->t_red = z->t_red;
    }
  }
  if (!yred) {
    x = db_bids_del_fix(db, x, xp);
    if (x != NULL) {
      x->t_red = false;
    }
  }
  z->t_left = NULL;
  z->t_right = NULL;
  z->t_parent = NULL;
  z->t_red = false;
}
