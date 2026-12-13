// One rectangular envelope for a block of rows (p,p+width]. Equal lengths
// give a substitution-only path costing n. Leaving |row-col| <= n/2 and
// returning would cost more. See MyersCorridor.lean for the masked recurrence.
struct Corridor {
  size_t lo, hi;
  Delta* incoming;
};

inline Corridor corridor(size_t n, size_t p, size_t streams, Delta* carry, bool clip) {
  if (!clip) return {0,n,carry};
  const size_t radius=n/2;
  const size_t lo=p>radius ? p-radius : 0;
  const size_t hi=min(n,p+64+radius);
  const size_t previous=min(n,p+radius);
  // Previous rows extend to the right by +1 insertions. In the asymmetric
  // (!PH,MH) carry ABI that is (0,0). The new left edge is all +1 deletions,
  // precisely the normal sweep initialization. No out-of-band carry is read.
  if (p && hi>previous)
    memset(carry+streams*previous,0,streams*(hi-previous)*sizeof(Delta));
  return {lo,hi,carry+streams*lo};
}
