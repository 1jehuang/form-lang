using WindowTriple = void(const char*, const char*, const Word*, Delta*, Delta*, const char*, const char*);
extern "C" {
  WindowTriple windows_first_last, windows_first, windows_next, windows_next_last;
}

// At rotation r, compare text r+4 with patterns r through r+3 (mod 9).
// Three consecutive rotations share six pattern lanes in each cache line.
void packed9(const Words& w, size_t start, Results& out, Delta* carry) {
  const size_t len = w.back().size();
  for (size_t r=0; r<9; r+=3) {
    auto at = [&](size_t k) { return start + (r+k)%9; };
    int score[3][4]{};
    for (size_t p=0; p<len; p+=64) {
      alignas(64) Word profile[256*8]{};
      const size_t width = min(size_t(64),len-p);
      for (size_t k=0; k<6; ++k) {
        const char* s = w[at(k)].data()+p;
        for (size_t b=0; b<width; ++b)
          profile[8*(unsigned char)s[b]+k] |= Word(1)<<b;
      }
      const bool last = p+width == len;
      auto sweep = p ? (last ? windows_next_last : windows_next)
                     : (last ? windows_first_last : windows_first);
      Delta d[3];
      auto text = w[at(4)].data();
      sweep(text,text+len,profile,carry,d,w[at(5)].data(),w[at(6)].data());
      Word mask = ~Word(0) >> (64-width);
      for (size_t t=0; t<3; ++t)
        for (size_t k=0; k<4; ++k)
          score[t][k] += popcount(d[t].pos[k]&mask)-popcount(d[t].neg[k]&mask);
    }
    for (size_t t=0; t<3; ++t) {
      size_t j = at(4+t);
      for (size_t k=0; k<4; ++k) {
        size_t i = at(t+k);
        out[base(max(i,j))+min(i,j)] = int(len)+score[t][k];
      }
    }
  }
}
