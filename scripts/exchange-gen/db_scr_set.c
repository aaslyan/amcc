void db_scr_set(struct me_db *db, uint64_t i, uint64_t x) {
  uint64_t (*w)[3221225728] = NULL;
  uint32_t j = 0u;
  if (i < ((uint64_t)db->scr_cap)) {
    w = db->scr;
    j = ((uint32_t)i);
    (*w)[j] = x;
  }
}
