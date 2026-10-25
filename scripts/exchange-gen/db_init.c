void db_init(struct me_db *db) {
  struct me_ord *(*t)[2147483648] = NULL;
  uint32_t n = 0u;
  uint32_t it = 0u;
  db->o_free = NULL;
  db->l_free = NULL;
  db->o_n = 0u;
  db->l_n = 0u;
  db->bids_head = NULL;
  db->bids_tail = NULL;
  db->bids_n = 0u;
  db->bids_root = NULL;
  db->asks_head = NULL;
  db->asks_tail = NULL;
  db->asks_n = 0u;
  db->asks_root = NULL;
  db->stops_head = NULL;
  db->stops_tail = NULL;
  db->stops_n = 0u;
  db->index_n = 0u;
  db->ltp = 0ull;
  db->ltp_has = false;
  db->clock = 1ull;
  db->now = 0ull;
  t = db->ix_tab;
  n = (db->ix_mask + 1u);
  for (it = 0u; it < n; ++it) {
    (*t)[it] = NULL;
  }
}
