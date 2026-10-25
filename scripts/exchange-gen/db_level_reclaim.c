struct me_lvl *db_level_reclaim(struct me_db *db) {
  struct me_lvl *l = NULL;
  l = db->l_free;
  if (l != NULL) {
    db->l_free = l->free_next;
  }
  return l;
}
