// Prove a whole short-pattern vector by attaining the alphabet lower bound.
// Only letters absent from the entire target suffix are wildcards. A superset
// of a single target's bytes is always safe, just less likely to certify it.
template <class T>
size_t certify(const Words &w, size_t i, size_t width, const Profile &eq,
               const array<T, 32 / sizeof(T)> &mask, Results &out, size_t stop,
               bool exactAlphabet) {
  using V = __m256i;
  using Packed = array<T, 32 / sizeof(T)>;
  const size_t len = w[stop - 1].size();
  if (len < 24 * w[i + width - 1].size())
    return stop;
  size_t start = stop - 1;
  while (start > i + width && w[start - 1].size() == len)
    --start;
  if (stop - start < 4)
    return stop;
  auto load = [&](unsigned char c) { return bit_cast<V>(eq[c]); };
  V seen = _mm256_setzero_si256();
  if (exactAlphabet) {
    for (size_t j = start; j < stop; j++)
      for (unsigned char c : w[j])
        seen = _mm256_or_si256(seen, load(c));
  } else {
    unsigned char lo = 255, hi = 0;
    for (size_t j = start; j < stop; j++) {
      unsigned char a = 255, b = 0;
      for (unsigned char c : w[j]) {
        a = min(a, c);
        b = max(b, c);
      }
      lo = min(a, lo);
      hi = max(b, hi);
    }
    for (int c = lo; c <= hi; c++)
      seen = _mm256_or_si256(seen, load(c));
  }
  const V wild = _mm256_andnot_si256(seen, bit_cast<V>(mask));
  const auto possible = bit_cast<Packed>(seen);
  const V one = sizeof(T) == 2 ? _mm256_set1_epi16(1) : _mm256_set1_epi32(1);
  // One-hot next position per lane. On a match or wildcard, adding
  // the bit to itself advances it; wrap to zero completes a full lane.
  auto step = [&](V state, unsigned char c) {
    V advance = _mm256_and_si256(state, _mm256_or_si256(load(c), wild));
    return sizeof(T) == 2 ? _mm256_add_epi16(state, advance)
                          : _mm256_add_epi32(state, advance);
  };
  auto done = [&](V state) {
    return _mm256_testz_si256(state, bit_cast<V>(mask));
  };
  // Certify a complete equal-length suffix or use Myers unchanged. In
  // particular a failed probe must not split a later quad into slower tails.
  size_t j = stop;
  for (; j >= start + 4; j -= 4) {
    auto a = one, b = one, c = one, d = one;
    const char *pa = w[j - 1].data(), *pb = w[j - 2].data(),
               *pc = w[j - 3].data(), *pd = w[j - 4].data();
    size_t t = 0;
    do {
      const size_t end = min(t + 64, len);
      for (; t < end; t++) {
        a = step(a, pa[t]);
        b = step(b, pb[t]);
        c = step(c, pc[t]);
        d = step(d, pd[t]);
      }
      if (done(_mm256_or_si256(_mm256_or_si256(a, b), _mm256_or_si256(c, d))))
        break;
    } while (t < len);
    if (!done(_mm256_or_si256(_mm256_or_si256(a, b), _mm256_or_si256(c, d))))
      return stop;
  }
  while (j > start) {
    auto state = one;
    for (unsigned char c : w[j - 1])
      state = step(state, c);
    if (!done(state))
      return stop;
    --j;
  }
  for (size_t k = 0; k < width; k++)
    for (size_t t = j; t < stop; t++)
      out[base(t) + i + k] = int(len) - popcount(possible[k]);
  return j;
}
