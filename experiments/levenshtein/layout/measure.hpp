using baseline::Words;
using baseline::Results;

void measure(Words words, const string& name, int runs) {
  baseline::by_length(words);
  auto ref = baseline::scalar<nullptr>(words);
  Results (*variants[])(const Words&) = {
    baseline::optimized<>, offset::optimized<>, compact::optimized<>, ascii::optimized<>, lanes::optimized<>
  };
  const char* labels[] = {"baseline", "offset", "compact", "ascii", "lanes"};
  array<int,size(variants)> order;
  iota(order.begin(),order.end(),0);
  vector<double> times[size(variants)];
  mt19937 rng(220);
  for (int round=-10; round<runs; ++round) {
    shuffle(order.begin(), order.end(), rng);
    for (int i : order) {
      auto start = chrono::steady_clock::now();
      auto got = variants[i](words);
      double us = chrono::duration<double,micro>(chrono::steady_clock::now()-start).count();
      baseline::check(got,ref,labels[i]);
      if (round>=0) times[i].push_back(us);
    }
  }
  cout << name << " pairs=" << ref.size() << " runs=" << runs << " us p10/50/90\n";
  for (int i=0; i<int(size(variants)); ++i) {
    auto& t = times[i];
    sort(t.begin(),t.end());
    cout << labels[i] << ' ' << t[runs/10] << ' ' << t[runs/2] << ' ' << t[runs*9/10] << endl;
  }
}

int main(int argc, char** argv) {
  for (int i=1; i<argc; ++i) {
    ifstream in(argv[i]);
    Words words;
    for (string s; in>>s;) words.push_back(s);
    if (words.empty()) throw runtime_error(argv[i]);
    measure(words,argv[i],301);
  }
  Words edge{"", "a", "aaa"}, tiny;
  mt19937 rng(123);
  for (int n=0; n<128; ++n) {
    string s(8,'x');
    for (auto& c : s) c = rng()%16;
    tiny.push_back(s);
    string t(2+n%8,'x');
    for (auto& c : t) c = rng();
    edge.push_back(t);
  }
  for (int n : {31,32,33,63,64,65,127,128,129}) edge.push_back(string(n,'x')+'y');
  measure(edge,"binary",21);
  measure(tiny,"tiny",301);
}
