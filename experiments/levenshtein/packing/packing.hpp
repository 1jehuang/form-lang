// At rotation r, compare text r+4 with patterns r through r+3 (mod 9).
// Three consecutive rotations share six pattern lanes in each cache line.
void packed9(const Words& w, size_t start, const Kernel& kernel, Results& out, Delta* carry) {
  const size_t len = w.back().size();
  // Bound the table by every possible text byte, not just the current
  // patterns. A narrow range makes two SIMD compares per key cheaper than
  // scattering individual bits. There is no assumption about the alphabet.
  int low = 0, high = 255;
  if (kernel.vectorProfiles && len >= 64) {
    low = 255;
    high = 0;
    for (size_t j=start; j<w.size(); ++j) {
      unsigned char a=255, b=0;
      for (unsigned char c : w[j]) { a=min(a,c); b=max(b,c); }
      low=min(low,int(a));
      high=max(high,int(b));
    }
  }
  alignas(64) Word profile[256*8];
  Band band(len,kernel.clip);
  for (size_t r=0; r<9; r+=3) {
    auto at = [&](size_t k) { return start + (r+k)%9; };
    int score[3][4];
    do {
      Frontier edge;
      Slide<3> left;
      memset(score,0,sizeof score);
      for (size_t p=0; p<len; p+=64) {
        const size_t width = min(size_t(64),len-p);
        if (high-low <= 32) {
          // Right-align a partial final block inside the last 64 valid bytes.
          // Only lanes 0..5 can be read by any of the three windows.
          for (size_t k=0; k<6; ++k) {
            const char* src = w[at(k)].data()+p+width-64;
            auto a = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(src));
            auto b = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(src+32));
            for (int c=low; c<=high; ++c) {
              auto key = _mm256_set1_epi8(static_cast<char>(c));
              uint32_t lo = _mm256_movemask_epi8(_mm256_cmpeq_epi8(a,key));
              uint32_t hi = _mm256_movemask_epi8(_mm256_cmpeq_epi8(b,key));
              profile[8*c+k] = (Word(lo) | (Word(hi)<<32)) >> (64-width);
            }
          }
        } else {
          memset(profile+8*low,0,64*(high-low+1));
          for (size_t k=0; k<6; ++k) {
            const char* src = w[at(k)].data()+p;
            for (size_t b=0; b<width; ++b)
              profile[8*(unsigned char)src[b]+k] |= Word(1)<<b;
          }
        }
        const bool last = p+width == len;
        auto sweep = kernel.windows[p ? (last ? 3 : 2) : (last ? 0 : 1)];
        Delta d[3];
        auto text = w[at(4)].data();
        auto cut = edge.cut(band,p,3,carry,score,kernel.frontier);
        if (kernel.slide) cut = left.trim(cut,band,p,carry);
        const auto [lo,hi,incoming] = cut;
        sweep(text+lo,text+hi,profile,incoming,d,w[at(5)].data()+lo,w[at(6)].data()+lo);
        // Both ends of the block gain len-hi past hi; their difference is unchanged.
        Word mask = ~Word(0) >> (64-width);
        for (size_t t=0; t<3; ++t)
          for (size_t k=0; k<4; ++k)
            score[t][k] += popcount(d[t].pos[k]&mask)-popcount(d[t].neg[k]&mask);
      }
    } while (band.retry(score,3));
    for (size_t t=0; t<3; ++t) {
      size_t j = at(4+t);
      for (size_t k=0; k<4; ++k) {
        size_t i = at(t+k);
        out[base(max(i,j))+min(i,j)] = int(len)+score[t][k];
      }
    }
  }
}
