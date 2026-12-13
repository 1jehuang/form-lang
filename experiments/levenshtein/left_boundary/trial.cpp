int main(int argc, char **argv) {
  if (argc != 2)
    return 2;
  tests();
  Words w;
  ifstream in(argv[1]);
  for (string s; in >> s;)
    w.push_back(s);
  if (w.size() < 2)
    return 2;
  by_length(w);
  auto ref = scalar<nullptr>(w);
  using Fn = Results (*)(const Words &, const Kernel &);
  Fn variants[] = {hybrid<false, true, 4, Ring::automatic, 0>,
                   hybrid<false, true, 4, Ring::automatic, 1>,
                   hybrid<false, true, 4, Ring::automatic, 2>,
                   hybrid<false, true, 4, Ring::automatic, 3>,
                   hybrid<false, true, 4, Ring::automatic, 4>,
                   hybrid<false, true, 4, Ring::automatic, 5>,
                   hybrid<false, true, 4, Ring::automatic, 6>,
                   hybrid<false, true, 4, Ring::automatic, 7>,
                   hybrid<false, true, 4, Ring::automatic, 8>,
                   hybrid<false, true, 4, Ring::automatic, 9>,
                   hybrid<false, true, 4, Ring::automatic, 11>,
                   hybrid<false, true, 4, Ring::automatic, 13>,
                   hybrid<false, true, 4, Ring::automatic, 17>,
                   hybrid<false, true, 4, Ring::automatic, 25>};
  pmu::Counters counters(0);
  for (int pass = 0; pass < 5; pass++)
    for (int m : {0,  1,  2,  3,  4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
                  13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3,  2,  1,  0}) {
      auto fn = variants[m];
      check(fn(w, nativeCode), ref, "warmup");
      vector<double> times;
      for (int i = 0; i < 31; i++) {
        auto start = chrono::steady_clock::now();
        auto got = fn(w, nativeCode);
        auto stop = chrono::steady_clock::now();
        check(got, ref, "timing");
        times.push_back(chrono::duration<double, milli>(stop - start).count());
      }
      sort(times.begin(), times.end());
      cout << m << ' ' << times[15] << ' ';
      counters.start();
      for (int i = 0; i < 17; i++)
        check(fn(w, nativeCode), ref, "cycles");
      counters.report(17);
    }
}
