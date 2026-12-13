// Standalone, untimed build. Use the real driver with instrumented entry
// points, not a second implementation of the batch planner.
#include "driver.hpp"

template<auto fn> struct Trace;
template<class... Args, void (*fn)(const char*, const char*, Args...)>
struct Trace<fn> {
  static inline size_t calls=0, iterations=0;
  static void call(const char* text, const char* end, Args... args) {
    ++calls;
    iterations += end-text;
    fn(text,end,args...);
  }
};

template<const Kernel& K, size_t i>
void instrument(Kernel& k) {
  k.single[i]=Trace<K.single[i]>::call;
  k.paired[i]=Trace<K.paired[i]>::call;
  k.triple[i]=Trace<K.triple[i]>::call;
  k.quad[i]=Trace<K.quad[i]>::call;
  if constexpr (i<4) {
    k.windows[i]=Trace<K.windows[i]>::call;
    k.fused[i]=Trace<K.fused[i]>::call;
  }
  if constexpr (i>0) instrument<K,i-1>(k);
}

template<auto fn>
void dump(const string& name) {
  cout << name << ' ' << Trace<fn>::calls << ' ' << Trace<fn>::iterations << '\n';
}

template<const Kernel& K, size_t i>
void emit() {
  const string stage[]={"first_last","first","next","next_last","short32","short16"};
  dump<K.single[i]>("lev_"+stage[i]);
  dump<K.paired[i]>("pair_"+stage[i]);
  dump<K.triple[i]>("triple_"+stage[i]);
  dump<K.quad[i]>("quad_"+stage[i]);
  if constexpr (i<4) {
    dump<K.windows[i]>("windows_"+stage[i]);
    dump<K.fused[i]>("fused"+to_string(i+2));
  }
  if constexpr (i>0) emit<K,i-1>();
}

template<const Kernel& K>
void trace(const Words& w,const Results& ref,const string& name, bool full, bool alphabet, bool frontier) {
  Kernel k=K;
  if (full) k.clip=false;
  k.alphabet=alphabet;
  k.frontier=frontier;
  instrument<K,5>(k);
  check(hybrid(w,k),ref,name);
  cout << "surface " << name << '\n';
  emit<K,5>();
}

int main(int argc,char** argv) {
  const bool full = argc==3 && string(argv[2])=="--full";
  const bool frontier = argc==2;
  const bool alphabet = frontier || (argc==3 && string(argv[2])=="--fixed-right");
  if (!alphabet && !full && !(argc==3 && string(argv[2])=="--corridor")) return 2;
  ifstream in(argv[1]);
  Words w;
  for (string s; in >> s;) w.push_back(s);
  if (w.size()<2) return 2;
  by_length(w);
  auto ref=scalar<nullptr>(w);
  cout << w.size() << ' ' << ref.size() << ' ' << accumulate(ref.begin(),ref.end(),0LL) << '\n';
  trace<sysCode>(w,ref,"Sys",full,alphabet,frontier);
  trace<asmCode>(w,ref,"asm!",full,alphabet,frontier);
  trace<nativeCode>(w,ref,"x86!",full,alphabet,frontier);
}
