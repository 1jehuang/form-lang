// Experimental mirror on the left: measure positive variation 1+H from
// raw top bits. Subsampling only omits nonnegative terms. No extra edits
// inside the live profile or carry arrays.
struct Left {
  size_t start = 0;
  __m256i sum[4]{};
  Corridor trim(Corridor edge, const Band &band, size_t p, size_t streams,
                Delta *carry, size_t stride) {
    if (!stride || band.radius >= band.length / 2 || p <= band.radius)
      return edge;
    const auto one = _mm256_set1_epi64x(1);
    const bool signedCount = stride == 16;
    if (signedCount)
      stride = 1;
    auto least = _mm256_set1_epi64x(-1);
    for (size_t t = 0; t < streams; t++) {
      auto count = sum[t];
      if (signedCount && edge.lo > start)
        count =
            _mm256_add_epi32(count, _mm256_set1_epi32(2 * (edge.lo - start)));
      for (size_t j = start; j < edge.lo; j += stride) {
        const auto &pair = carry[j * streams + t];
        // The raw MSBs encode not-PH and MH, so 1+H = 2-A-B.
        if (signedCount) {
          auto a = _mm256_srai_epi32(bit_cast<__m256i>(pair.pos), 31);
          auto b = _mm256_srai_epi32(bit_cast<__m256i>(pair.neg), 31);
          count = _mm256_add_epi32(count, _mm256_add_epi32(a, b));
          continue;
        }
        auto a = _mm256_srli_epi64(bit_cast<__m256i>(pair.pos), 63);
        auto b = _mm256_srli_epi64(bit_cast<__m256i>(pair.neg), 63);
        count = _mm256_add_epi64(count, _mm256_xor_si256(one, a));
        count = _mm256_add_epi64(count, _mm256_xor_si256(one, b));
      }
      sum[t] = count;
      least = _mm256_min_epu32(least, count);
    }
    if (signedCount)
      least = _mm256_srli_epi64(least, 32);
    auto vals = bit_cast<array<uint64_t, 4>>(least);
    const size_t lower = *min_element(vals.begin(), vals.end());
    size_t budget = 2 * band.radius + 1;
    start = p - (budget - min(budget, lower)) / 2;
    return {start, edge.hi, carry + start * streams};
  }
};
