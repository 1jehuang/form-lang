#include "trial.hpp"
#include "tuning/events.hpp"
int main(int argc, char **argv) {
  if (argc != 2)
    return 2;
  ifstream input(argv[1]);
  Words w;
  for (string x; input >> x;)
    w.push_back(x);
  by_length(w);
  auto ref = scalar<nullptr>(w);
  cout << ref.size() << " pairs, sum "
       << accumulate(ref.begin(), ref.end(), 0LL) << endl;
  pmu::Counters pm(0);
  for (int rep = 0; rep < 5; ++rep)
    for (int pol : {0, 1, 2, 3, 4, 5, 6, 6, 5, 4, 3, 2, 1, 0}) {
      Kernel k = nativeCode;
      k.policy = pol;
      check(hybrid(w, k), ref, "warmup");
      vector<double> times;
      for (int j = 0; j < 51; j++) {
        auto start = chrono::steady_clock::now();
        auto result = hybrid(w, k);
        auto stop = chrono::steady_clock::now();
        check(result, ref, "trial");
        times.push_back(chrono::duration<double, micro>(stop - start).count());
      }
      sort(times.begin(), times.end());
      cout << pol << ' ' << times[25] << ' ';
      pm.start();
      for (int j = 0; j < 17; j++)
        check(hybrid(w, k), ref, "PMU");
      pm.report(17);
    }
}
