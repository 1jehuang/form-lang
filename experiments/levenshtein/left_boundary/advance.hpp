// Streaming lower certificate for the next block's left boundary.
struct Advance {
  size_t start = 0;
  __m256i excess[4]{};

  template <int S, bool oneBit, bool interleave>
  size_t scan(size_t end, const Delta *carry) {
    // Sum raw A=!PH, B=MH. The increment of D(p,j)+j-p is 2-A-B.
    // Signed dword shifts subtract each MSB. Only odd dwords are read.
    const auto possible =
        _mm256_set1_epi32(int(end - start) * (oneBit ? 1 : 2));
    auto least = _mm256_set1_epi32(-1);
    __m256i a[S]{}, b[S]{};
    auto add = [&](size_t j, int t) {
      const Delta &slot = carry[S * j + t];
      if constexpr (!oneBit)
        a[t] = _mm256_add_epi32(
            a[t], _mm256_srai_epi32(bit_cast<__m256i>(slot.pos), 31));
      b[t] = _mm256_add_epi32(
          b[t], _mm256_srai_epi32(bit_cast<__m256i>(slot.neg), 31));
    };
    if constexpr (interleave) {
      for (size_t j = start; j < end; ++j)
        for (int t = 0; t < S; t++)
          add(j, t);
    } else {
      for (int t = 0; t < S; t++)
        for (size_t j = start; j < end; ++j)
          add(j, t);
    }
    for (int t = 0; t < S; t++) {
      excess[t] = _mm256_add_epi32(
          excess[t], _mm256_add_epi32(possible, _mm256_add_epi32(a[t], b[t])));
      least = _mm256_min_epu32(least, excess[t]);
    }
    start = end;
    auto values = bit_cast<array<uint32_t, 8>>(least);
    return min({values[1], values[3], values[5], values[7]});
  }

  template <int S, int Policy>
  Corridor update(Corridor edge, const Band &band, size_t p, Delta *carry) {
    if constexpr (!Policy)
      return edge;
    if (band.radius >= band.length / 2 || p <= band.radius)
      return edge;
    size_t end = start + min(size_t(64), p - band.radius);
    const size_t budget = 2 * band.radius + 1;
    for (int step = 0; step < (Policy <= 4 ? 1 : (Policy - 1) / 2); step++) {
      size_t e = scan<S, Policy % 2 == 0, Policy >= 3>(end, carry);
      end = p - (budget - min(budget, e)) / 2;
      if (end == start)
        break;
    }
    start = end;
    return {start, edge.hi, carry + start * S};
  }
};
