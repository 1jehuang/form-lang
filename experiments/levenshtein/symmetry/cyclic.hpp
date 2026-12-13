// For n = 8s+1, assign each vertex the next 4s vertices around the ring.
// One profile per rotation: offsets 0,s,2s,3s against 3s+1,...,4s.
// The text-minus-pattern offsets partition [1,4s], so exactly one of the
// two directions of each unordered pair is visited, even across the wrap.
enum class Ring { off, automatic, force };

bool cyclic(const Words& w, size_t start, const Kernel& kernel, Results& out, Delta* carry) {
  const size_t n = w.size()-start, streams = (n-1)/8;
  if (n < 9 || n > 33 || n%8 != 1 || w[start].size() != w.back().size()) return false;
  const size_t len = w.back().size(), blocks = (len+63)/64;
  vector<Profile> profiles(blocks);
  // Advance by s (coprime with 8s+1). Keep three lanes, replacing
  // the outgoing one in place. Pattern order within a profile is immaterial.
  size_t pattern[4];
  Band band(len,kernel.clip);
  for (size_t step=0; step<n; ++step) {
    auto at = [&](size_t offset) { return start + (step*streams+offset)%n; };
    for (size_t k=step ? 3 : 0; k<4; ++k) {
      size_t lane = (step+k)%4;
      if (step) {
        const auto& old = w[pattern[lane]];
        for (size_t p=0; p<len; ++p)
          profiles[p/64][(unsigned char)old[p]][lane] = 0;
      }
      pattern[lane] = at(k*streams);
      const auto& s = w[pattern[lane]];
      for (size_t p=0; p<len; ++p)
        profiles[p/64][(unsigned char)s[p]][lane] |= Word(1) << (p%64);
    }
    const char* text[4];
    for (size_t t=0; t<streams; ++t) text[t] = w[at(3*streams+1+t)].data();
    int score[4][4];
    do {
      Frontier edge;
      Slide<3> left;
      memset(score,0,sizeof score);
      for (size_t b=0; b<blocks; ++b) {
        Delta d[4];
        bool last = b+1 == blocks;
        int index = b == 0 ? (last ? 0 : 1) : (last ? 3 : 2);
        auto p = &profiles[b];
        auto cut = edge.cut(band,b*64,streams,carry,score,kernel.frontier);
        if (kernel.slide && streams==3) cut = left.trim(cut,band,b*64,carry);
        const auto [lo,hi,incoming] = cut;
        auto end = text[0]+hi;
        switch (streams) {
          case 1: kernel.single[index](text[0]+lo,end,p,incoming,d); break;
          case 2: kernel.paired[index](text[0]+lo,end,p,incoming,d,text[1]+lo); break;
          case 3: kernel.triple[index](text[0]+lo,end,p,incoming,d,text[1]+lo,text[2]+lo); break;
          case 4: kernel.quad[index](text[0]+lo,end,p,incoming,d,text[1]+lo,text[2]+lo,text[3]+lo); break;
        }
        Word mask = ~Word(0) >> (last ? blocks*64-len : 0);
        for (size_t t=0; t<streams; ++t)
          for (size_t k=0; k<4; ++k)
            score[t][k] += popcount(d[t].pos[k]&mask)-popcount(d[t].neg[k]&mask);
      }
    } while (band.retry(score,streams));
    for (size_t t=0; t<streams; ++t) {
      size_t j = at(3*streams+1+t);
      for (size_t k=0; k<4; ++k) {
        size_t i = pattern[k];
        out[base(max(i,j))+min(i,j)] = int(len)+score[t][k];
      }
    }
  }
  return true;
}
