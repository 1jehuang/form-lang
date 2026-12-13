// Equal-length inputs only. Each matching byte saves one substitution.
inline size_t matches(const char* a, const char* b, size_t n) {
  size_t count=0, i=0;
  for (; i+32<=n; i+=32) {
    auto x=_mm256_loadu_si256(reinterpret_cast<const __m256i*>(a+i));
    auto y=_mm256_loadu_si256(reinterpret_cast<const __m256i*>(b+i));
    count+=popcount(unsigned(_mm256_movemask_epi8(_mm256_cmpeq_epi8(x,y))));
  }
  for (; i<n; ++i) count+=a[i]==b[i];
  return count;
}
