// One-hot cursor for each possible substitution budget. For length <=31
// the accepting position is still a representable bit in a u32 lane.
template <int S, int K>
bool scan(const Words &w, size_t j, size_t n, const Profile &eq, __m256i target,
          array<unsigned, 8> *extra) {
  using V = __m256i;
  V state[S][K + 1];
  const char *ptr[S];
  for (int t = 0; t < S; t++) {
    ptr[t] = w[j + t].data();
    for (auto &v : state[t])
      v = _mm256_set1_epi32(1);
  }
  for (size_t b = 0; b < n; b++)
    for (int t = 0; t < S; t++) {
      const auto match = bit_cast<V>(eq[(unsigned char)ptr[t][b]]);
      auto *p = state[t];
      for (int k = K; k >= 0; k--) {
        auto next = _mm256_add_epi32(p[k], _mm256_and_si256(p[k], match));
        if (k)
          next = _mm256_max_epu32(next, _mm256_add_epi32(p[k - 1], p[k - 1]));
        p[k] = next;
      }
    }
  for (int t = 0; t < S; t++) {
    if (!_mm256_testc_si256(
            _mm256_cmpeq_epi32(_mm256_and_si256(state[t][K], target), target),
            _mm256_set1_epi32(-1)))
      return false;
    V misses = _mm256_setzero_si256();
    for (int k = 0; k < K; k++)
      misses = _mm256_sub_epi32(
          misses, _mm256_cmpeq_epi32(_mm256_and_si256(state[t][k], target),
                                     _mm256_setzero_si256()));
    extra[t] = bit_cast<array<unsigned, 8>>(misses);
  }
  return true;
}

template <int K, int S>
size_t skip32(const Words &w, size_t i, size_t width, const Profile &eq,
              const array<unsigned, 8> &mask, Results &out) {
  auto n = w.back().size();
  if (w[i + width - 1].size() > 31 || n < 24 * w[i + width - 1].size())
    return w.size();
  auto start = w.size() - 1;
  while (start > i + width && w[start - 1].size() == n)
    --start;
  if (w.size() - start < 4)
    return w.size();
  auto target = _mm256_add_epi32(bit_cast<__m256i>(mask), _mm256_set1_epi32(1));
  // Ignore inactive lanes by assigning target 0.
  target = _mm256_andnot_si256(_mm256_cmpeq_epi32(target, _mm256_set1_epi32(1)),
                               target);
  for (auto j = start; j < w.size();) {
    array<unsigned, 8> extra[S];
    auto streams = w.size() - j >= S ? S : 1;
    bool ok = streams == S ? scan<S, K>(w, j, n, eq, target, extra)
                           : scan<1, K>(w, j, n, eq, target, extra);
    if (!ok) {
      // If budget one fails, check only this group for a two-substitution
      // witness.
      if constexpr (K == 1) {
        ok = streams == S ? scan<S, 2>(w, j, n, eq, target, extra)
                          : scan<1, 2>(w, j, n, eq, target, extra);
      }
      if (!ok)
        return w.size();
    }
    for (int t = 0; t < streams; t++)
      for (size_t k = 0; k < width; k++)
        out[base(j + t) + i + k] = n - w[i + k].size() + extra[t][k];
    j += streams;
  }
  return start;
}
