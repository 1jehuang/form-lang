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

// Reset on each rotation and retry. When score is D(p,n)-n, p+score is
// the excess over the length bound. Every future right exit pays at least
// that excess plus twice its drift (MyersFrontier.block_certificate).
struct Frontier {
  size_t previous = 0;

  Corridor cut(const Band& band, size_t p, size_t streams, Delta* carry,
               const int score[][4], bool enabled) {
    const size_t n = band.length, r = band.radius;
    if (!enabled || r >= n/2) return corridor(n,p,streams,carry,r);
    const size_t lo = p > r ? p-r : 0;
    size_t hi = n;
    if (previous < n) {
      // A shared edge must preserve every lane. Zero is a conservative
      // initializer for the signed minimum, not an extra lane to score.
      int least = 0;
      for (size_t t=0; t<streams; ++t)
        for (int delta : score[t]) least = min(least,delta);
      const size_t excess = size_t(max(0,int(p)+least));
      const size_t budget = 2*r+1;
      const size_t right = (budget-min(budget,excess))/2;
      hi = min(n,max(previous,p+64+right));
      // The right margin changes: initialize from the ACTUAL old edge.
      if (p && hi>previous)
        memset(carry+streams*previous,0,streams*(hi-previous)*sizeof(Delta));
    }
    previous = hi;
    return {lo,hi,carry+streams*lo};
  }
};
