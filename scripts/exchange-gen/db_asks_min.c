struct me_lvl *db_asks_min(struct me_db *db, struct me_lvl *x) {
  struct me_lvl *cur = NULL;
  struct me_lvl *nx = NULL;
  uint32_t bound = 0u;
  uint32_t i = 0u;
  cur = x;
  bound = (db->asks_n + 1u);
  for (i = 0u; i < bound; ++i) {
    nx = cur->t_left;
    if (nx == NULL) {
      return cur;
    }
    cur = nx;
  }
  return cur;
}
