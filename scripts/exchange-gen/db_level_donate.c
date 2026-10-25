void db_level_donate(struct me_db *db, struct me_lvl *l) {
  l->live = false;
  l->free_next = db->l_free;
  db->l_free = l;
}
