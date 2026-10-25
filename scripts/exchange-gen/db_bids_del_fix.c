struct me_lvl *db_bids_del_fix(struct me_db *db, struct me_lvl *x, struct me_lvl *xp) {
  struct me_lvl *w = NULL;
  struct me_lvl *wn = NULL;
  struct me_lvl *wf = NULL;
  struct me_lvl *xl = NULL;
  bool xr = false;
  bool wnr = false;
  bool wfr = false;
  uint32_t bound = 0u;
  uint32_t i = 0u;
  bound = (db->bids_n + 1u);
  for (i = 0u; i < bound; ++i) {
    if (xp == NULL) {
      return x;
    }
    xr = false;
    if (x != NULL) {
      xr = x->t_red;
    }
    if (xr) {
      return x;
    }
    xl = xp->t_left;
    if (x == xl) {
      w = xp->t_right;
      if (w == NULL) {
        return x;
      }
      if (w->t_red) {
        w->t_red = false;
        xp->t_red = true;
        db_bids_rot_left(db, xp);
        w = xp->t_right;
      }
      if (w == NULL) {
        return x;
      }
      wn = w->t_left;
      wf = w->t_right;
      wnr = false;
      if (wn != NULL) {
        wnr = wn->t_red;
      }
      wfr = false;
      if (wf != NULL) {
        wfr = wf->t_red;
      }
      if ((!wnr) && (!wfr)) {
        w->t_red = true;
        x = xp;
        xp = x->t_parent;
      } else {
        if (!wfr) {
          wn->t_red = false;
          w->t_red = true;
          db_bids_rot_right(db, w);
          w = xp->t_right;
          wf = w->t_right;
        }
        w->t_red = xp->t_red;
        xp->t_red = false;
        if (wf != NULL) {
          wf->t_red = false;
        }
        db_bids_rot_left(db, xp);
        return db->bids_root;
      }
    } else {
      w = xp->t_left;
      if (w == NULL) {
        return x;
      }
      if (w->t_red) {
        w->t_red = false;
        xp->t_red = true;
        db_bids_rot_right(db, xp);
        w = xp->t_left;
      }
      if (w == NULL) {
        return x;
      }
      wn = w->t_right;
      wf = w->t_left;
      wnr = false;
      if (wn != NULL) {
        wnr = wn->t_red;
      }
      wfr = false;
      if (wf != NULL) {
        wfr = wf->t_red;
      }
      if ((!wnr) && (!wfr)) {
        w->t_red = true;
        x = xp;
        xp = x->t_parent;
      } else {
        if (!wfr) {
          wn->t_red = false;
          w->t_red = true;
          db_bids_rot_left(db, w);
          w = xp->t_left;
          wf = w->t_left;
        }
        w->t_red = xp->t_red;
        xp->t_red = false;
        if (wf != NULL) {
          wf->t_red = false;
        }
        db_bids_rot_right(db, xp);
        return db->bids_root;
      }
    }
  }
  return x;
}
