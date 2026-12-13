// Four patterns per vector. Process 64 rows at a time, using each vertical
// non-increment bitmap v to update one LCS column. The carry across the
// block is a horizontal increment. Unused high rows have no matches.
template <size_t S, size_t stride>
void match_block(const char *const *texts, size_t len, const Word *profile,
                 bool first, bool last, Delta *scratch, int counts[][4]) {
  using Vec = __m256i;
  Vec v[S];
  for (auto &lane : v)
    lane = _mm256_set1_epi64x(-1);
  for (size_t i = 0; i < len; ++i) {
    for (size_t t = 0; t < S; ++t) {
      auto *slot = reinterpret_cast<__m256i *>(scratch[i * S + t].pos.data());
      Vec in = first ? _mm256_setzero_si256() : _mm256_load_si256(slot);
      auto key = static_cast<unsigned char>(texts[t][i]);
      auto addr = profile + stride * key + (stride == 8 ? t : 0);
      Vec eq = _mm256_loadu_si256(reinterpret_cast<const Vec *>(addr));
      Vec u = _mm256_and_si256(v[t], eq);
      Vec sum = _mm256_add_epi64(_mm256_add_epi64(u, in), v[t]);
      Vec remain = _mm256_andnot_si256(eq, v[t]);
      if (!last) {
        Vec overflow = _mm256_or_si256(u, _mm256_andnot_si256(sum, v[t]));
        _mm256_store_si256(slot, _mm256_srli_epi64(overflow, 63));
      }
      v[t] = _mm256_or_si256(sum, remain);
    }
  }
  for (size_t t = 0; t < S; ++t) {
    auto bits = bit_cast<array<Word, 4>>(v[t]);
    for (int k = 0; k < 4; ++k)
      counts[t][k] += popcount(~bits[k]);
  }
}
