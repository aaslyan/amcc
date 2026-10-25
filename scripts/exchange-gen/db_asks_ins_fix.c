void db_asks_ins_fix(struct me_db *db, struct me_lvl *z) {
  struct me_lvl *p = NULL;
  struct me_lvl *gp = NULL;
  struct me_lvl *u = NULL;
  struct me_lvl *pk = NULL;
  struct me_lvl *gl = NULL;
  bool ured = false;
  uint32_t bound = 0u;
  uint32_t i = 0u;
  bound = (db->asks_n + 1u);
  for (i = 0u; i < bound; ++i) {
    p = z->t_parent;
    if (p == NULL) {
      return;
    }
    if (!p->t_red) {
      return;
    }
    gp = p->t_parent;
    if (gp == NULL) {
      return;
    }
    gl = gp->t_left;
    if (p == gl) {
      u = gp->t_right;
      ured = false;
      if (u != NULL) {
        ured = u->t_red;
      }
      if (ured) {
        p->t_red = false;
        u->t_red = false;
        gp->t_red = true;
        z = gp;
      } else {
        pk = p->t_right;
        if (z == pk) {
          z = p;
          db_asks_rot_left(db, z);
          p = z->t_parent;
        }
        p->t_red = false;
        gp->t_red = true;
        db_asks_rot_right(db, gp);
        return;
      }
    } else {
      u = gp->t_left;
      ured = false;
      if (u != NULL) {
        ured = u->t_red;
      }
      if (ured) {
        p->t_red = false;
        u->t_red = false;
        gp->t_red = true;
        z = gp;
      } else {
        pk = p->t_left;
        if (z == pk) {
          z = p;
          db_asks_rot_right(db, z);
          p = z->t_parent;
        }
        p->t_red = false;
        gp->t_red = true;
        db_asks_rot_left(db, gp);
        return;
      }
    }
  }
}
