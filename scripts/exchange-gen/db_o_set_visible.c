void db_o_set_visible(struct me_ord *o, uint64_t v) {
  struct me_lvl *_l = NULL;
  if (o->q_in) {
    _l = o->q_lvl;
    _l->total = ((_l->total - o->visible_qty) + v);
  }
  o->visible_qty = v;
}
