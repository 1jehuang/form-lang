// Independent C++ AVX2 baseline for the same four-lane block interface.
#include <immintrin.h>

template<bool first, bool last>
void cpp_sweep(const char* p, const char* end, const Profile* masks, Delta* carry, Delta* out) {
  auto load = [](const Lanes& a) { return _mm256_loadu_si256((const __m256i*)a.data()); };
  auto store = [](Lanes& a, __m256i x) { _mm256_storeu_si256((__m256i*)a.data(), x); };
  auto pv = _mm256_set1_epi64x(-1);
  auto mv = _mm256_setzero_si256();
  for (; p != end; ++p) {
    auto eq = load((*masks)[(unsigned char)*p]);
    auto xv = eq | mv;
    auto hp = first ? _mm256_set1_epi64x(1) : load(carry->pos);
    auto hn = first ? _mm256_setzero_si256() : load(carry->neg);
    eq |= hn;
    auto xh = (_mm256_add_epi64(eq & pv, pv) ^ pv) | eq;
    auto ph = mv | ~(xh | pv);
    auto mh = pv & xh;
    if (!last) {
      store(carry->pos, _mm256_srli_epi64(ph,63));
      store(carry->neg, _mm256_srli_epi64(mh,63));
    }
    ph = _mm256_slli_epi64(ph,1) | hp;
    mh = _mm256_slli_epi64(mh,1) | hn;
    pv = mh | ~(xv | ph);
    mv = ph & xv;
    if (!first || !last) ++carry;
  }
  store(out->pos,pv);
  store(out->neg,mv);
}
