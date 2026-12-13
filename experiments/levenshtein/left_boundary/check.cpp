// Exercise compiled kernels and the scan against independent scalar DP.
#include "driver.hpp"
int main() {
  tests();
  mt19937 rng(407);
  size_t pairs = 0;
  for (int n : {512, 513, 555, 575, 576, 641, 694, 750, 833, 972, 1025}) {
    for (int count : {9, 25}) {
      Words w(count, string(n, 0));
      for (auto &s : w)
        for (auto &c : s)
          c = char(rng() % 26);
      // A hard lane, a duplicate, and an offset around the threshold.
      int r = n * 46 / 100;
      w[1] = w[0];
      w[2] = w[3].substr(r) + w[3].substr(0, r);
      if (n % 2 == 0) {
        string tail(n - 2 * r - 1, 'z');
        w[4] = string(r, 'c') + "b" + string(r, 'a') + tail;
        w[0] = string(r, 'd') + string(r, 'c') + "b" + tail;
      }
      auto ref = scalar<nullptr>(w);
      for (auto k : {nativeCode, sysCode, asmCode}) {
        for (bool enabled : {true, false}) {
          k.slide = enabled;
          vector<Delta> scratch(3 * n);
          memset(scratch.data(), 0xa5, scratch.size() * sizeof(Delta));
          Results out(ref.size(), -1);
          if (count == 9)
            packed9(w, 0, k, out, scratch.data());
          else if (!cyclic(w, 0, k, out, scratch.data()))
            throw runtime_error("missing ring");
          check(out, ref, "left-edge regression");
        }
      }
      pairs += ref.size();
    }
  }
  cout << pairs << " pairs passed on each surface with and without the slide\n";
}
