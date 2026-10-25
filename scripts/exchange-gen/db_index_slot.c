uint32_t db_index_slot(struct me_db *db, struct me_ord *o) {
  struct me_ord *(*t)[2147483648] = NULL;
  uint32_t mk = 0u;
  uint32_t i = 0u;
  uint32_t bound = 0u;
  uint32_t it = 0u;
  t = db->ix_tab;
  mk = db->ix_mask;
  i = (o->ix_hash & mk);
  bound = (db->index_n + 1u);
  for (it = 0u; it < bound; ++it) {
    if ((*t)[i] == o) {
      return i;
    }
    i = ((i + 1u) & mk);
  }
  return i;
}
