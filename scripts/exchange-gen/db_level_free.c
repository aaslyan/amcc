void db_level_free(struct me_db *db, struct me_lvl *l) {
  l->live = false;
  l->free_next = db->l_free;
  db->l_free = l;
  db->l_n = (db->l_n - 1u);
}
