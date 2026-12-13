// At the start of a block, score[t][k] = D(p,n)-n. A path that
// exits right must cost at least 2*(hi-end+1) + D(p,n)-n+p.
struct EdgeCut {
  size_t previous = 0;
  size_t right = 0;
  size_t floor = SIZE_MAX;
  template <size_t S>
  void check(size_t n, size_t end, size_t streams, int (&scores)[S][4]) {
    if (previous == n)
      return;
    int minimum = 0;
    for (size_t t = 0; t < streams; ++t)
      for (int d : scores[t])
        minimum = min(minimum, d);
    floor = min(floor, 2 * previous - end + minimum);
  }
  template <size_t S>
  bool retry(Band &band, int (&scores)[S][4], size_t streams) {
    if (band.radius >= band.length / 2)
      return false;
    if (band.retry(scores, streams))
      return true;
    for (size_t t = 0; t < streams; ++t)
      for (int d : scores[t])
        if (band.length + d > floor) {
          band.radius = band.length / 2;
          return true;
        }
    return false;
  }
  template <size_t S>
  Corridor cut(size_t n, size_t p, size_t streams, Delta *carry, size_t radius,
               int (&scores)[S][4], int policy) {
    const size_t lo = p > radius ? p - radius : 0;
    const size_t end = min(n, p + 64);
    if (!p)
      right = radius;
    if (policy && p && previous < n && radius < n / 2 &&
        (policy >= 10 || (p / 64) % policy == 0)) {
      int minimum = 0;
      for (size_t t = 0; t < streams; ++t)
        for (int d : scores[t])
          minimum = min(minimum, d);
      const size_t excess = p + minimum;
      right = (2 * radius + 1 - min(2 * radius + 1, excess)) / 2;
    }
    size_t proposed = right;
    if (policy >= 10 && radius < n / 2)
      proposed -= min(proposed, size_t(policy - 10));
    const size_t hi = min(n, max(previous, end + proposed));
    if (p && hi > previous)
      memset(carry + streams * previous, 0,
             streams * (hi - previous) * sizeof(Delta));
    previous = hi;
    return {lo, hi, carry + streams * lo};
  }
};
