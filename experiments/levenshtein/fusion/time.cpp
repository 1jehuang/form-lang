#include "bench.cpp"
#include "control.hpp"
#include "bounded.hpp"

// Check every emitted boundary combination, including exact carry outputs.
void verify_sweeps() {
  static_assert(sizeof(Profile)==8192 && sizeof(Delta)==64);
  mt19937_64 rng(123);
  Profile masks[5];
  for (auto& profile:masks) for (auto& lanes:profile) for (auto& x:lanes) x=rng();
  for (int len:{0,1,63,64,65,255,256,750}) {
    string s(len,0);
    for (char& c:s) c=rng();
    auto text=s.data(), end=text+len;
    for (int n=1;n<=5;++n) for (int flags=0;flags<4;++flags) {
      bool first=flags&2, last=flags&1;
      vector<Delta> carry(len);
      for (auto& d:carry) for (int k=0;k<4;++k) {
        d.pos[k]=rng()%2;
        d.neg[k]=d.pos[k] && rng()%2;
      }
      auto expected=carry;
      Delta got[5], ref[5];
      for (int b=0;b<n;++b) {
        bool f=first && b==0, l=last && b+1==n;
        nativeCode.single[f ? (l ? 0 : 1) : (l ? 3 : 2)](
          text,end,masks+b,expected.data(),ref+b);
      }
      vertical[n-1][flags](text,end,masks,flags==3 ? nullptr : carry.data(),got);
      if (memcmp(got,ref,n*sizeof(Delta)) ||
          (!last && len && memcmp(carry.data(),expected.data(),len*sizeof(Delta))))
        throw runtime_error("vertical delta mismatch");
    }
  }
}

int main(int argc, char** argv) {
  verify_sweeps();
  mt19937 rng(319);
  Words edge{"", "a", "aa", "aa"};
  for (int n:{64,65,127,128,129,191,192,193,255,256,257,319,320,321}) {
    string s(n,0);
    for (char& c:s) c=rng();
    edge.push_back(s);
    edge.push_back(s);
    edge.push_back(s+char(255));
  }
  by_length(edge);
  auto distances=scalar<nullptr>(edge);
  for (; !edge.empty(); edge.pop_back()) {
    distances.resize(base(edge.size()));
    check(bounded::optimized<>(edge), distances, "bounded");
  }
  for (int d=2; d<=5; ++d) {
    fusion_depth=d;
    tests();
  }
  for (int arg=1; arg<argc; ++arg) {
    Words w;
    ifstream in(argv[arg]);
    for (string s; in>>s;) w.push_back(s);
    if (w.empty()) throw runtime_error("missing corpus");
    by_length(w);
    auto ref=scalar<nullptr>(w);
    cout << argv[arg] << " inputs " << w.size() << " pairs " << ref.size() << endl;
    vector<double> times[12];

    array<int,11> order{0,1,2,3,4,5,-2,-3,-4,-5,6};
    for (int r=-10; r<201; ++r) {
      shuffle(order.begin(),order.end(),rng);
      for (int d:order) {
        fusion_depth=d;
        auto run = d == 0 ? control::optimized<> : d == 6 ? bounded::optimized<> : optimized<>;
        if (d == 1) fusion_depth=0;
        auto start=chrono::steady_clock::now();
        auto got=run(w);
        double us=chrono::duration<double,micro>(chrono::steady_clock::now()-start).count();
        check(got,ref,"fusion");
        if (r>=0) times[d+5].push_back(us);
      }
    }
    for (int d:{0,1,2,3,4,5,-2,-3,-4,-5,6}) {
      auto& t=times[d+5];
      sort(t.begin(),t.end());
      cout << d << " us p10/50/90 " << t[20] << ' ' << t[100] << ' ' << t[180] << endl;
    }
  }
}
