struct me_lvl *db_level_alloc(struct me_db *db, uint64_t price) {
  struct me_lvl *l = NULL;
  l = db->l_free;
  if (l != NULL) {
    db->l_free = l->free_next;
    l->free_next = NULL;
    l->price = price;
    l->q_head = NULL;
    l->q_tail = NULL;
    l->q_n = 0u;
    l->total = 0ull;
    l->side_next = NULL;
    l->side_prev = NULL;
    l->side_in = false;
    l->t_left = NULL;
    l->t_right = NULL;
    l->t_parent = NULL;
    l->t_red = false;
    l->live = true;
    db->l_n = (db->l_n + 1u);
  }
  return l;
}
