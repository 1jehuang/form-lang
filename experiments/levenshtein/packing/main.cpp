int main(int argc, char** argv) {
  mt19937 rng(137);
  for (int len : {1,63,64,65,128,129,512,513}) {
    Words w(9,string(len,' '));
    for (auto& s : w) for (auto& c : s) c = rng();
    auto ref = scalar<nullptr>(w);
    vector<Delta> carry(3*len);
    Results out(base(w.size()),-1);
    packed9(w,0,out,carry.data());
    check(out,ref,"direct packed");
  }
  for (int arg=1; arg<argc; ++arg) {
    ifstream in(argv[arg]);
    Words words;
    for (string s; in >> s;) words.push_back(s);
    if (words.size()<2) throw runtime_error("missing input");
    by_length(words);
    auto ref = scalar<nullptr>(words);
    cout << argv[arg] << ": " << ref.size() << " pairs" << endl;
    vector<double> times[2];
    for (int round=0; round<=100; ++round) {
      for (int k=0; k<2; ++k) {
        int packed = (round+k)%2;
        auto start = chrono::steady_clock::now();
        auto got = packed ? hybrid<false,true,4,Ring::packed>(words,nativeCode)
                          : hybrid(words,nativeCode);
        auto stop = chrono::steady_clock::now();
        check(got,ref,packed ? "packed" : "baseline");
        if (round) times[packed].push_back(chrono::duration<double,milli>(stop-start).count());
      }
    }
    for (int i=0; i<2; ++i) {
      auto& t=times[i];
      sort(t.begin(),t.end());
      cout << (i ? "packed" : "baseline") << " median ms " << (t[49]+t[50])/2 << endl;
    }
  }
}
