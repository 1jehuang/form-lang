// Estimate cycles of a sweep and a logical carry boundary together. Include
// producer + consumer + scratch activity. Not a hardware lower bound.
#include "driver.hpp"
#include "tuning/events.hpp"

int main() {
  mt19937 rng(734);
  string text(4 * 1024, ' ');
  for (auto &c : text)
    c = char(rng() % 26);
  vector<Profile> profiles(12);
  for (auto &p : profiles)
    for (auto &row : p)
      for (auto &w : row)
        w = rng();
  vector<Delta> carry(text.size());
  Delta d[4];
  auto call = [&](int s, int n, int blocks) {
    for (int b = 0; b < blocks; b++) {
      int index = b == 0 ? (blocks == 1 ? 0 : 1) : (b + 1 == blocks ? 3 : 2);
      const char *a = text.data();
      auto p = &profiles[b];
      if (s == 1)
        nativeCode.single[index](a, a + n, p, carry.data(), d);
      if (s == 2)
        nativeCode.paired[index](a, a + n, p, carry.data(), d, a + n);
      if (s == 3)
        nativeCode.triple[index](a, a + n, p, carry.data(), d, a + n,
                                 a + 2 * n);
      if (s == 4)
        nativeCode.quad[index](a, a + n, p, carry.data(), d, a + n, a + 2 * n,
                               a + 3 * n);
    }
  };
  pmu::Counters counter(0);
  vector<array<int, 3>> cases;
  for (int n : {256, 750})
    for (int b : {1, 2, 5, 12})
      for (int s = 1; s <= 4; s++)
        cases.push_back({n, b, s});
  for (int r = 0; r < 9; r++) {
    shuffle(cases.begin(), cases.end(), rng);
    for (auto [n, b, s] : cases) {
      int repeats = max(10, 500000 / (n * b * s));
      call(s, n, b);
      cout << n << ' ' << b << ' ' << s << ' ';
      counter.start();
      for (int i = 0; i < repeats; i++)
        call(s, n, b);
      counter.report(repeats);
    }
  }
}
