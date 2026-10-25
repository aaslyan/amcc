uint64_t db_scr_select(struct me_db *db, uint64_t n, uint64_t r) {
  uint64_t (*w)[3221225728] = NULL;
  uint32_t m = 0u;
  uint32_t i = 0u;
  uint32_t j = 0u;
  uint32_t b = 0u;
  uint32_t k = 0u;
  uint32_t d = 0u;
  uint32_t cp = 0u;
  uint32_t bs = 0u;
  uint64_t kk = 0ull;
  uint64_t mx = 0ull;
  uint64_t pw = 0ull;
  uint64_t hi = 0ull;
  uint64_t need = 0ull;
  uint64_t x = 0ull;
  uint64_t c = 0ull;
  bool done = false;
  bool found = false;
  w = db->scr;
  cp = db->scr_cap;
  m = ((n < ((uint64_t)db->scr_cap)) ? ((uint32_t)n) : db->scr_cap);
  for (i = 0u; i < m; ++i) {
    x = (*w)[i];
    if (x < 0x8000000000000000ull) {
      kk = (kk + 1ull);
      if (mx < x) {
        mx = x;
      }
    }
  }
  if ((r == 0ull) || (kk < r)) {
    return 18446744073709551615ull;
  }
  pw = 1ull;
  for (d = 0u; d < 8u; ++d) {
    if (256ull <= (mx / pw)) {
      pw = (pw * 256ull);
    }
  }
  need = r;
  for (d = 0u; d < 8u; ++d) {
    if (!done) {
      for (b = 0u; b < 256u; ++b) {
        j = (cp + b);
        (*w)[j] = 0ull;
      }
      for (i = 0u; i < m; ++i) {
        x = (*w)[i];
        if ((x < 0x8000000000000000ull) && (((x / pw) / 256ull) == hi)) {
          j = (cp + ((uint32_t)((x / pw) % 256ull)));
          (*w)[j] = ((*w)[j] + 1ull);
        }
      }
      found = false;
      bs = 0u;
      for (k = 0u; k < 256u; ++k) {
        if (!found) {
          j = (cp + (255u - k));
          c = (*w)[j];
          if (c < need) {
            need = (need - c);
          } else {
            found = true;
            bs = (255u - k);
          }
        }
      }
      hi = ((hi * 256ull) + ((uint64_t)bs));
      if (pw == 1ull) {
        done = true;
      } else {
        pw = (pw / 256ull);
      }
    }
  }
  return hi;
}
