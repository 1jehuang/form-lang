// Standalone, untimed build. Use the real driver with instrumented entry
// points, not a second implementation of the batch planner.
#include <cstddef>
#define LEV_TRACE_SLIDE
static std::size_t slideSlots;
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

// Record one call plus four loop lengths. Phase boundaries refer to the
// longest text's start; ties execute the guards but not the loop body.
template<Stagger* fn> struct Phases {
  static inline size_t calls=0, steps[4]{};
  static void call(const char* text, const char* end, const Profile* eq,
                   const char* const* stops, Delta* out, const char* b,
                   const char* c, const char* d) {
    ++calls;
    auto previous=text;
    for (int i=0;i<4;i++) {
      steps[i]+=stops[i]-previous;
      previous=stops[i];
    }
    fn(text,end,eq,stops,out,b,c,d);
  }
};

template<const Kernel& K, size_t i>
void instrument(Kernel& k) {
  if constexpr (i<3) k.stagger[i]=Phases<K.stagger[i]>::call;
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
  if constexpr (i<3) {
    using P=Phases<K.stagger[i]>;
    for(int t=0;t<4;t++)
      cout<<"stagger_"<<(64>>i)<<"_p"<<4-t<<' '<<P::calls<<' '<<P::steps[t]<<'\n';
  }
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
void trace(const Words& w,const Results& ref,const string& name, bool full, bool alphabet, bool frontier, bool stagger, bool slide) {
  Kernel k=K;
  if (full) k.clip=false;
  k.alphabet=alphabet;
  k.frontier=frontier;
  k.slide=slide;
  slideSlots=0;
  instrument<K,5>(k);
  if(!stagger) fill(begin(k.stagger),end(k.stagger),nullptr);
  check(hybrid(w,k),ref,name);
  cout << "surface " << name << '\n';
  emit<K,5>();
  if (slide) cerr << slideSlots << '\n';
}

int main(int argc,char** argv) {
  const bool full = argc==3 && string(argv[2])=="--full";
  const bool slide = argc==2;
  const bool stagger = slide || (argc==3 && string(argv[2])=="--right-only");
  const bool frontier = stagger || (argc==3 && string(argv[2])=="--equal-only");
  const bool alphabet = frontier || (argc==3 && string(argv[2])=="--fixed-right");
  if (!alphabet && !full && !(argc==3 && string(argv[2])=="--corridor")) return 2;
  ifstream in(argv[1]);
  Words w;
  for (string s; in >> s;) w.push_back(s);
  if (w.size()<2) return 2;
  by_length(w);
  auto ref=scalar<nullptr>(w);
  cout << w.size() << ' ' << ref.size() << ' ' << accumulate(ref.begin(),ref.end(),0LL) << '\n';
  trace<sysCode>(w,ref,"Sys",full,alphabet,frontier,stagger,slide);
  trace<asmCode>(w,ref,"asm!",full,alphabet,frontier,stagger,slide);
  trace<nativeCode>(w,ref,"x86!",full,alphabet,frontier,stagger,slide);
}
