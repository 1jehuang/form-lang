#include "driver.hpp"
#include "variants.hpp"

// Check full deltas after every block, not only final scores under masks.
void verify(const Kernel& kernel) {
  mt19937_64 random(1819);
  for (size_t n : {3,4}) for (size_t len : {0,1,63,64,65,128,511,750}) {
    Words w(n,string(len,0));
    for (auto& s : w) for (char& c : s) c = random();
    vector<Delta> ref(n*len), actual(n*len);
    for (int b=0; b<12; ++b) {
      Profile masks;
      for (auto& lanes : masks) for (auto& x : lanes) x = random();
      int index = b == 0 ? 1 : b == 11 ? 3 : 2;
      auto run = [&](const Kernel& code, Delta* carry, Delta* out) {
        auto x = w[0].data();
        if (n == 3) code.triple[index](x,x+len,&masks,carry,out,w[1].data(),w[2].data());
        else code.quad[index](x,x+len,&masks,carry,out,w[1].data(),w[2].data(),w[3].data());
      };
      Delta expected[4], got[4];
      run(nativeCode,ref.data(),expected);
      run(kernel,actual.data(),got);
      if (memcmp(expected,got,n*sizeof(Delta))) throw runtime_error("delta mismatch");
    }
  }
}

int main(int argc, char** argv) {
  auto runs = variants();
  // The historical 16/32-byte layouts do not support the clipped driver's
  // 64-byte pointer offset and boundary clear. Compare full sweeps throughout.
  for (auto& [name, kernel] : runs) {
    kernel.clip = false;
    verify(kernel);
  }
  mt19937 rng(145);
  for (int i=1; i<argc; ++i) {
    ifstream input(argv[i]);
    Words w;
    for (string s; input >> s;) w.push_back(s);
    if (w.size()<2) throw runtime_error("need at least two words");
    by_length(w);
    auto ref = scalar<nullptr>(w);
    vector<size_t> order(runs.size());
    iota(order.begin(),order.end(),0);
    vector<vector<double>> samples(runs.size());
    for (int r=-10; r<201; ++r) {
      shuffle(order.begin(),order.end(),rng);
      for (auto j : order) {
        auto& [name, kernel] = runs[j];
        auto start = chrono::steady_clock::now();
        auto got = hybrid(w,kernel);
        double us = chrono::duration<double,micro>(chrono::steady_clock::now()-start).count();
        check(got,ref,name);
        if (r>=0) samples[j].push_back(us);
      }
    }
    cout << w.size() << " words, " << ref.size() << " pairs, us p10/50/90\n";
    for (size_t j=0; j<runs.size(); ++j) {
      auto& t = samples[j];
      sort(t.begin(),t.end());
      cout << runs[j].first << ' ' << t[20] << ' ' << t[100] << ' ' << t[180] << endl;
    }
  }
}
