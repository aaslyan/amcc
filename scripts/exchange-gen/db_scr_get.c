uint64_t db_scr_get(struct me_db *db, uint64_t i) {
  uint64_t (*w)[3221225728] = NULL;
  uint32_t j = 0u;
  if (i < ((uint64_t)db->scr_cap)) {
    w = db->scr;
    j = ((uint32_t)i);
    return (*w)[j];
  }
  return 0ull;
}
