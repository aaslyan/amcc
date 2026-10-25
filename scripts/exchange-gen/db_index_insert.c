void db_index_insert(struct me_db *db, struct me_ord *o, uint32_t hv) {
  struct me_ord *(*t)[2147483648] = NULL;
  uint32_t mk = 0u;
  uint32_t i = 0u;
  uint32_t bound = 0u;
  uint32_t it = 0u;
  o->ix_hash = hv;
  o->h_in = true;
  t = db->ix_tab;
  mk = db->ix_mask;
  i = (hv & mk);
  bound = (db->index_n + 1u);
  db->index_n = (db->index_n + 1u);
  for (it = 0u; it < bound; ++it) {
    if ((*t)[i] == NULL) {
      (*t)[i] = o;
      return;
    }
    i = ((i + 1u) & mk);
  }
}
