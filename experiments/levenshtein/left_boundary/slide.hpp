// One state per rotation. Every lane carries a lower bound on D(p,j)+j-p
// at column start. When the block advances 64 rows, the omitted prefix
// is all +1 deletions and that bound survives unchanged (MyersLeftEdge).
template<int S> struct Slide {
  size_t start=0;
  __m256i excess[S]{};

  // On the newly discarded columns, 1+H = 2-A-B. A and B are the MSBs
  // of raw !PH and MH. Only odd dwords of each vector are observed.
  size_t scan(size_t end, const Delta* carry) {
#ifdef LEV_TRACE_SLIDE
    slideSlots += S*(end-start);
#endif
    __m256i pos[S]{}, neg[S]{};
    for (size_t j=start;j<end;++j) {
      for (int t=0;t<S;++t) {
        const auto& slot=carry[S*j+t];
        pos[t]=_mm256_add_epi32(pos[t],_mm256_srai_epi32(bit_cast<__m256i>(slot.pos),31));
        neg[t]=_mm256_add_epi32(neg[t],_mm256_srai_epi32(bit_cast<__m256i>(slot.neg),31));
      }
    }
    const auto possible=_mm256_set1_epi32(int(2*(end-start)));
    auto least=_mm256_set1_epi32(-1);
    for (int t=0;t<S;++t) {
      auto gain=_mm256_add_epi32(possible,_mm256_add_epi32(pos[t],neg[t]));
      excess[t]=_mm256_add_epi32(excess[t],gain);
      least=_mm256_min_epu32(least,excess[t]);
    }
    start=end;
    auto x=bit_cast<array<uint32_t,8>>(least);
    return min({x[1],x[3],x[5],x[7]});
  }

  Corridor trim(Corridor edge,const Band& band,size_t p,Delta* carry) {
    if (band.radius>=band.length/2 || p<=band.radius) return edge;
    // Slide from the *previous certified cut*, not the static left margin.
    // The previous sweep reaches at least p. No scan reads beyond it.
    size_t end=start+min(size_t(64),p-band.radius);
    const size_t budget=2*band.radius+1;
    for (int i=0;i<4;++i) {
      const size_t lower=scan(end,carry);
      end=p-(budget-min(budget,lower))/2;
      if (end==start) break;
    }
    // The last unscanned interval contributes nonnegative slack. Forgo it.
    start=end;
    return {start,edge.hi,carry+start*S};
  }
};
