struct me_ord *db_index_find(struct me_db *db, uint64_t k, uint32_t hv) {
  struct me_ord *(*t)[2147483648] = NULL;
  uint32_t mk = 0u;
  uint32_t i = 0u;
  uint32_t bound = 0u;
  uint32_t it = 0u;
  struct me_ord *p = NULL;
  t = db->ix_tab;
  mk = db->ix_mask;
  i = (hv & mk);
  bound = (db->index_n + 1u);
  for (it = 0u; it < bound; ++it) {
    p = (*t)[i];
    if (p == NULL) {
      return NULL;
    }
    if (p->id == k) {
      return p;
    }
    i = ((i + 1u) & mk);
  }
  return NULL;
}
