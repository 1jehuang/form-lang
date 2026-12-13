int main(int argc, char** argv) {
  using Run = Results(*)(const Words&,const Kernel&);
  const Run engines[] = {hybrid<>, hybrid35<>, hybrid50<>};
  for (int arg=1; arg<argc; ++arg) {
    ifstream input(argv[arg]);
    Words w;
    for (string s; input>>s;) w.push_back(s);
    if (w.size()<2) return 2;
    by_length(w);
    auto ref = scalar<nullptr>(w);
    pmu::Counters pm(0);
    for (int round=0;round<5;round++) for (int i : {0,1,2,2,1,0}) {
      auto f=engines[i];
      check(f(w,nativeCode), ref, "holdout");
      pm.start();
      for(int j=0;j<31;j++) check(f(w,nativeCode),ref,"timed");
      cout<<i<<' ';
      pm.report(31);
    }
  }
}
