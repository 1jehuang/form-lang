// One rectangular envelope for a block of rows (p,p+width]. Equal lengths
// give a substitution-only path costing n. Leaving |row-col| <= n/2 and
// returning would cost more. See MyersCorridor.lean for the masked recurrence.
struct Corridor {
  size_t lo, hi;
  Delta* incoming;
};

// The trial is a performance heuristic only. A failed batch restarts at
// n/2 and disables speculation for all remaining batches of this suffix.
struct Band {
  size_t length, radius;
  Band(size_t n, bool clip) : length(n), radius(!clip ? n : n < 512 ? n/2 : n*46/100) {}

  bool retry(const int score[][4], size_t streams) {
    if (radius >= length/2) return false;
    int largest = -int(length);
    for (size_t t=0; t<streams; ++t)
      for (int delta : score[t]) largest = max(largest, delta);
    if (int(length)+largest <= int(2*radius+1)) return false;
    radius = length/2;
    return true;
  }
};

inline Corridor corridor(size_t n, size_t p, size_t streams, Delta* carry, size_t left, size_t right) {
  const size_t lo=p>left ? p-left : 0;
  const size_t hi=min(n,p+64+right);
  const size_t previous=min(n,p+right);
  // Previous rows extend to the right by +1 insertions. In the asymmetric
  // (!PH,MH) carry ABI that is (0,0). The new left edge is all +1 deletions,
  // precisely the normal sweep initialization. No out-of-band carry is read.
  if (p && hi>previous)
    memset(carry+streams*previous,0,streams*(hi-previous)*sizeof(Delta));
  return {lo,hi,carry+streams*lo};
}

inline Corridor corridor(size_t n, size_t p, size_t streams, Delta* carry, size_t radius) {
  return corridor(n,p,streams,carry,radius,radius);
}
