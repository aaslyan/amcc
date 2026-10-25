void db_index_remove(struct me_db *db, struct me_ord *o) {
  struct me_ord *(*t)[2147483648] = NULL;
  uint32_t mk = 0u;
  uint32_t hole = 0u;
  uint32_t j = 0u;
  uint32_t h = 0u;
  uint32_t bound = 0u;
  uint32_t it = 0u;
  struct me_ord *q = NULL;
  hole = db_index_slot(db, o);
  o->h_in = false;
  db->index_n = (db->index_n - 1u);
  t = db->ix_tab;
  mk = db->ix_mask;
  j = hole;
  bound = (db->index_n + 1u);
  for (it = 0u; it < bound; ++it) {
    j = ((j + 1u) & mk);
    q = (*t)[j];
    if (q == NULL) {
      (*t)[hole] = NULL;
      return;
    }
    h = (q->ix_hash & mk);
    if (((j - hole) & mk) <= ((j - h) & mk)) {
      (*t)[hole] = q;
      hole = j;
    }
  }
}
