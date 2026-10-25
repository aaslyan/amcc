struct me_lvl *db_bids_find(struct me_db *db, uint64_t k) {
  struct me_lvl *cur = NULL;
  uint32_t bound = 0u;
  uint32_t i = 0u;
  cur = db->bids_root;
  bound = (db->bids_n + 1u);
  for (i = 0u; i < bound; ++i) {
    if (cur == NULL) {
      return NULL;
    }
    if (cur->price == k) {
      return cur;
    }
    if (k < cur->price) {
      cur = cur->t_left;
    } else {
      cur = cur->t_right;
    }
  }
  return NULL;
}
