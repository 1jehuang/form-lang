#include "driver.hpp"
#include "tuning/events.hpp"
int main(int argc, char **argv) {
  pmu::Counters timer(0);
  for (int f = 1; f < argc; f++) {
    ifstream input(argv[f]);
    Words words;
    for (string x; input >> x;)
      words.push_back(x);
    by_length(words);
    auto ref = scalar<nullptr>(words);
    for (int rep = 0; rep < 5; rep++)
      for (bool active : {false, true, true, false}) {
        Kernel k = nativeCode;
        if (!active)
          fill(begin(k.stagger), end(k.stagger), nullptr);
        check(hybrid(words, k), ref, "warmup");
        cout << words.size() << ' ' << active << ' ';
        timer.start();
        for (int i = 0; i < 31; i++)
          check(hybrid(words, k), ref, "cycle check");
        timer.report(31);
      }
  }
}
