// Negative control only: compile this fixture against the real driver, then
// against a copy whose frontier is one column too narrow in the marker block.
#include "driver.hpp"
int main() {
  for (size_t n : {694, 833, 972}) {
    const size_t r = n * 46 / 100;
    if (r % 64 != 63)
      throw runtime_error("marker not at the block boundary");
    const string tail(n - (2 * r + 1), 'z');
    const string a = string(r, 'c') + "b" + string(r, 'a') + tail;
    const string b = string(r, 'd') + string(r, 'c') + "b" + tail;
    Words w(9, a);
    w[4] = b;
    const auto expected = scalar<nullptr>(w);
    const auto pairIndex = base(4);
    vector<Delta> carry(3 * n);
    for (auto code : {&nativeCode, &sysCode, &asmCode}) {
      Results got(36, -1);
      packed9(w, 0, *code, got, carry.data());
      if (expected[pairIndex] != int(2 * r))
        throw runtime_error("unexpected oracle");
#ifdef SHORT_EDGE
      if (got[pairIndex] != int(2 * r + 1))
        throw runtime_error("missing negative control");
#else
      check(got, expected, "marker");
#endif
      if (code == &nativeCode)
        cout << n << " bytes: exact " << expected[pairIndex] << ", observed "
             << got[pairIndex] << '\n';
    }
  }
}
