uint64_t db_scr_above(struct me_db *db, uint64_t n, uint64_t t) {
  uint64_t (*w)[3221225728] = NULL;
  uint32_t m = 0u;
  uint32_t i = 0u;
  uint64_t c = 0ull;
  w = db->scr;
  m = ((n < ((uint64_t)db->scr_cap)) ? ((uint32_t)n) : db->scr_cap);
  for (i = 0u; i < m; ++i) {
    if ((t + 0x8000000000000000ull) < ((*w)[i] + 0x8000000000000000ull)) {
      c = (c + 1ull);
    }
  }
  return c;
}
