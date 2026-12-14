#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstring>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <memory>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
using Word = uint64_t;
using Words = vector<string>;
using Results = vector<int>;
using Row = void(Word, Word, Word, Word, Word, Word);
using Lanes = array<Word, 4>;
struct alignas(32) Delta { Lanes pos, neg; };
struct alignas(32) Profile : array<Lanes, 256> {};
using Sweep = void(const char*, const char*, const Profile*, Delta*, Delta*);
using Pair = void(const char*, const char*, const Profile*, Delta*, Delta*, const char*);
using Triple = void(const char*, const char*, const Profile*, Delta*, Delta*, const char*, const char*);
using Quad = void(const char*, const char*, const Profile*, Delta*, Delta*, const char*, const char*, const char*);
using WindowTriple = void(const char*, const char*, const Word*, Delta*, Delta*, const char*, const char*);
using Stagger = void(const char*, const char*, const Profile*, const char* const*, Delta*,
                     const char*, const char*, const char*);
extern "C" {
  Stagger stagger_64, stagger_32, stagger_16;
  Stagger sys_stagger_64, sys_stagger_32, sys_stagger_16;
  Stagger asm_stagger_64, asm_stagger_32, asm_stagger_16;
  WindowTriple windows_first_last, windows_first, windows_next, windows_next_last;
  WindowTriple sys_windows_first_last, sys_windows_first, sys_windows_next, sys_windows_next_last;
  WindowTriple asm_windows_first_last, asm_windows_first, asm_windows_next, asm_windows_next_last;
  Sweep asm_fused2, asm_fused3, asm_fused4, asm_fused5;
  Sweep sys_fused2, sys_fused3, sys_fused4, sys_fused5;
  Sweep fused2, fused3, fused4, fused5;
  Pair pair_first_last, pair_first, pair_next, pair_next_last, pair_short32, pair_short16;
  Triple triple_first_last, triple_first, triple_next, triple_next_last, triple_short32, triple_short16;
  Quad quad_first_last, quad_first, quad_next, quad_next_last, quad_short32, quad_short16;
  Pair sys_pair_first_last, sys_pair_first, sys_pair_next, sys_pair_next_last, sys_pair_short32, sys_pair_short16;
  Triple sys_triple_first_last, sys_triple_first, sys_triple_next, sys_triple_next_last, sys_triple_short32, sys_triple_short16;
  Quad sys_quad_first_last, sys_quad_first, sys_quad_next, sys_quad_next_last, sys_quad_short32, sys_quad_short16;
  Pair asm_pair_first_last, asm_pair_first, asm_pair_next, asm_pair_next_last, asm_pair_short32, asm_pair_short16;
  Triple asm_triple_first_last, asm_triple_first, asm_triple_next, asm_triple_next_last, asm_triple_short32, asm_triple_short16;
  Quad asm_quad_first_last, asm_quad_first, asm_quad_next, asm_quad_next_last, asm_quad_short32, asm_quad_short16;
  Sweep sys_lev_first_last, sys_lev_first, sys_lev_next, sys_lev_next_last, sys_lev_short32, sys_lev_short16;
  Sweep asm_lev_first_last, asm_lev_first, asm_lev_next, asm_lev_next_last, asm_lev_short32, asm_lev_short16;
  Row sys_row, asm_row, scalar_row;
  Sweep lev_first_last, lev_first, lev_next, lev_next_last, lev_short32, lev_short16;
}

// Table index: single block, first, middle, last, single 32-bit, single 16-bit.
struct Kernel {
  Sweep *single[6];
  Pair *paired[6];
  Triple *triple[6];
  Quad *quad[6];
  WindowTriple *windows[4]{};
  Sweep *fused[4]{};  // Null in historical single-block search controls.
  bool vectorProfiles = true;
  // Historical mask controls use a different encoding for the +1 carry.
  bool clip = false;
  bool alphabet = false;
  bool frontier = false;
  Stagger* stagger[3]{}; // single-block, 64/32/16 bits per lane
  bool slide = false;
};
constexpr Kernel nativeCode{{lev_first_last, lev_first, lev_next, lev_next_last, lev_short32, lev_short16},
                        {pair_first_last, pair_first, pair_next, pair_next_last, pair_short32, pair_short16},
                        {triple_first_last, triple_first, triple_next, triple_next_last, triple_short32, triple_short16},
                        {quad_first_last, quad_first, quad_next, quad_next_last, quad_short32, quad_short16},
                        {windows_first_last, windows_first, windows_next, windows_next_last},
                        {fused2, fused3, fused4, fused5},true,true,true,true,{stagger_64, stagger_32, stagger_16},true};
constexpr Kernel sysCode{{sys_lev_first_last, sys_lev_first, sys_lev_next, sys_lev_next_last, sys_lev_short32, sys_lev_short16},
                     {sys_pair_first_last, sys_pair_first, sys_pair_next, sys_pair_next_last, sys_pair_short32, sys_pair_short16},
                     {sys_triple_first_last, sys_triple_first, sys_triple_next, sys_triple_next_last, sys_triple_short32, sys_triple_short16},
                     {sys_quad_first_last, sys_quad_first, sys_quad_next, sys_quad_next_last, sys_quad_short32, sys_quad_short16},
                        {sys_windows_first_last, sys_windows_first, sys_windows_next, sys_windows_next_last},
                        {sys_fused2, sys_fused3, sys_fused4, sys_fused5},true,true,true,true,{sys_stagger_64, sys_stagger_32, sys_stagger_16},true};
constexpr Kernel asmCode{{asm_lev_first_last, asm_lev_first, asm_lev_next, asm_lev_next_last, asm_lev_short32, asm_lev_short16},
                     {asm_pair_first_last, asm_pair_first, asm_pair_next, asm_pair_next_last, asm_pair_short32, asm_pair_short16},
                     {asm_triple_first_last, asm_triple_first, asm_triple_next, asm_triple_next_last, asm_triple_short32, asm_triple_short16},
                     {asm_quad_first_last, asm_quad_first, asm_quad_next, asm_quad_next_last, asm_quad_short32, asm_quad_short16},
                        {asm_windows_first_last, asm_windows_first, asm_windows_next, asm_windows_next_last},
                        {asm_fused2, asm_fused3, asm_fused4, asm_fused5},true,true,true,true,{asm_stagger_64, asm_stagger_32, asm_stagger_16},true};

// Matching text bytes must not hide accidental calls to another surface.
constexpr bool independent_surfaces() {
  for (size_t i=0; i<size(nativeCode.single); ++i) {
    auto distinct = [](auto a, auto b, auto c) { return a != b && a != c && b != c; };
    if (i < 3 && !distinct(nativeCode.stagger[i],sysCode.stagger[i],asmCode.stagger[i])) return false;
    if (i < size(nativeCode.windows) && !distinct(nativeCode.windows[i],sysCode.windows[i],asmCode.windows[i])) return false;
    if (i < size(nativeCode.fused) && !distinct(nativeCode.fused[i],sysCode.fused[i],asmCode.fused[i])) return false;
    if (!distinct(nativeCode.single[i],sysCode.single[i],asmCode.single[i]) ||
        !distinct(nativeCode.paired[i],sysCode.paired[i],asmCode.paired[i]) ||
        !distinct(nativeCode.triple[i],sysCode.triple[i],asmCode.triple[i]) ||
        !distinct(nativeCode.quad[i],sysCode.quad[i],asmCode.quad[i])) return false;
  }
  return true;
}
static_assert(independent_surfaces());

// Triangular output: distance(i,j) at j*(j-1)/2+i for i < j.
size_t base(size_t j) { return j * (j - 1) / 2; }

template<Row *row>
Results scalar(const Words& w) {
  Results out(base(w.size()));
  for (size_t i = 0; i < w.size(); ++i) {
    vector<Word> pat;
    for (unsigned char c : w[i]) pat.push_back(c);
    vector<Word> dp(pat.size()+1);
    for (size_t j = i+1; j < w.size(); ++j) {
      iota(dp.begin(), dp.end(), Word(0));
      for (size_t k = 0; k < w[j].size(); ++k) {
        unsigned char c = w[j][k];
        if constexpr (row != nullptr) {
          row(uintptr_t(dp.data())/8, uintptr_t(pat.data())/8, pat.size(), c, k+1, k);
        } else {
          Word left = k+1, diag = k;
          for (size_t p = 1; p <= pat.size(); ++p) {
            left = min(min(dp[p], left)+1, diag+(pat[p-1]!=c));
            diag = dp[p];
            dp[p] = left;
          }
        }
      }
      out[base(j)+i] = pat.empty() ? w[j].size() : dp.back();
    }
  }
  return out;
}

#include "intrinsics.hpp"

// For sorted inputs, each batch sweeps every later text once per block of
// its longest pattern. Minimize byte-steps over all contiguous partitions.
vector<unsigned char> batch_widths(const Words& w, bool narrow) {
  vector<unsigned char> widths(w.size());
  vector<size_t> cost(w.size());
  size_t bytes = 0;
  for (size_t end = w.size(); end > 1; --end) {
    size_t i = end - 2;
    bytes += w[i+1].size();
    for (size_t n = 1; n <= min(size_t(narrow ? 16 : 4), w.size()-1-i); ++n) {
      if (n > 4 && w[i+n-1].size() > (n > 8 ? 16 : 32)) break;
      size_t steps = bytes * ((w[i+n-1].size()+63)/64) + cost[i+n];
      if (n == 1 || steps <= cost[i]) {
        cost[i] = steps;
        widths[i] = n;
      }
    }
  }
  return widths;
}

// Skip only a whole vector: partial hits do not remove any SIMD steps.
bool subsequences(const Words& w, size_t i, size_t width, size_t j, Results& out) {
  auto end = w[j].data()+w[j].size();
  for (size_t k = min(width,j-i); k > 0; --k) {
    auto p = w[j].data();
    for (unsigned char c : w[i+k-1]) {
      auto next = static_cast<const char*>(memchr(p,c,end-p));
      if (!next) return false;
      p = next + 1;
    }
  }
  for (size_t k=0; k<min(width,j-i); ++k)
    out[base(j)+i+k] = w[j].size()-w[i+k].size();
  return true;
}

#include "weighted/certificate.hpp"

// Do not fragment an existing run of equal lengths at the far end.
bool can_stagger(const Words& w, size_t j, size_t stop) {
  return j+3 < stop && w[j+3].size() <= 2*w[j].size() &&
         (j+4 == stop || w[j+4].size() != w[j+3].size());
}

// Each phase ends at a pointer inside the longest text or one past it.
void run_stagger(Stagger* fn, const Words& w, size_t j, const Profile* profile, Delta* out) {
  const char* longest = w[j+3].data();
  const char* ends[4];
  for (int t=0; t<4; ++t) ends[t] = longest + w[j+t].size();
  fn(longest,ends[3],profile,ends,out,w[j+2].data(),w[j+1].data(),w[j].data());
  reverse(out,out+4);
}

// Pack independent one-block patterns into a 256-bit profile. The ABI
// still transfers 32 bytes per mask. Bit-cast rather than alias lane types.
template<class T, int limit, bool subseq>
void short_batch(const Words& w, size_t i, size_t width, const Kernel& kernel, Results& out) {
  constexpr int index = sizeof(T) == 4 ? 4 : 5;
  using Packed = array<T,32/sizeof(T)>;
  constexpr size_t perWord = sizeof(Word)/sizeof(T);
  Profile profile{};
  Packed mask{};
  for (size_t lane = 0; lane < width; ++lane) {
    const auto& s = w[i+lane];
    for (size_t k = 0; k < s.size(); ++k) {
      T bit = T(1) << k;
      profile[(unsigned char)s[k]][lane/perWord] |= Word(bit) << ((lane % perWord)*8*sizeof(T));
      mask[lane] |= bit;
    }
  }
  size_t stop = w.size();
  if constexpr (sizeof(T)==2 && limit==4) {
    if (kernel.alphabet)
      stop = certify<T>(w,i,width,profile,mask,out,stop,false);
  }
  for (size_t j = i+1; j < stop;) {
    if (subseq && w[j].size() >= 24*w[i+width-1].size() && subsequences(w,i,width,j,out)) {
      ++j;
      continue;
    }
    auto text = w[j].data();
    auto end = text + w[j].size();
    bool pair = j+1 < stop && w[j].size() == w[j+1].size();
    bool triple = limit >= 3 && pair && j+2 < stop && w[j].size() == w[j+2].size();
    bool quad = limit >= 4 && triple && j+3 < stop && w[j].size() == w[j+3].size();
    Delta d[4];
    if (limit==4 && kernel.stagger[index-3] && !quad && can_stagger(w,j,stop)) {
      run_stagger(kernel.stagger[index-3],w,j,&profile,d);
      pair=triple=quad=true;
    } else if (quad) kernel.quad[index](text,end,&profile,nullptr,d,w[j+1].data(),w[j+2].data(),w[j+3].data());
    else if (triple) kernel.triple[index](text,end,&profile,nullptr,d,w[j+1].data(),w[j+2].data());
    else if (pair) kernel.paired[index](text,end,&profile,nullptr,d,w[j+1].data());
    else kernel.single[index](text,end,&profile,nullptr,d);
    for (int t = 0; t <= int(pair)+int(triple)+int(quad); ++t) {
      auto pos = bit_cast<Packed>(d[t].pos), neg = bit_cast<Packed>(d[t].neg);
      for (size_t k = 0; k < min(width,j+t-i); ++k)
        out[base(j+t)+i+k] = int(w[j+t].size()) + popcount(T(pos[k]&mask[k])) - popcount(T(neg[k]&mask[k]));
    }
    j += 1 + pair + triple + quad;
  }
}

#include "band/interval.hpp"
#include "left_boundary/slide.hpp"
#include "symmetry/cyclic.hpp"
#include "packing/packing.hpp"

template<bool cpp, bool plan = true, bool narrow = !cpp, int limit = cpp ? 1 : 4,
         bool subseq = false, Ring ring = Ring::off>
[[gnu::noinline]] Results drive(const Words& w, const Kernel& kernel) {
  Results out(base(w.size()));
  if (w.empty()) return out;
  // First blocks overwrite every active carry before a later block reads it.
  // Single-block and fused sweeps do not read this workspace.
  auto carry = make_unique_for_overwrite<Delta[]>(limit*w.back().size());
  auto widths = plan ? batch_widths(w,narrow) : vector<unsigned char>{};
  for (size_t i = 0; i+1 < w.size();) {
    if constexpr (ring != Ring::off && limit == 4 && !cpp && plan) {
      // Sorted lengths imply the entire suffix matches if its endpoints do.
      const size_t left = w.size()-i;
      if (ring == Ring::automatic && left == 9 && w[i].size() >= 512 &&
          w[i].size() == w.back().size() && kernel.windows[0]) {
        packed9(w,i,kernel,out,carry.get());
        break;
      }
      if ((ring == Ring::force || ((left == 25 || left == 33) && w[i].size() >= 512)) &&
          cyclic(w,i,kernel,out,carry.get())) break;
    }
    size_t width = plan ? widths[i] : min(size_t(4), w.size()-i-1);
    if (width > 4) {
      if (width > 8) short_batch<uint16_t,limit,subseq>(w,i,width,kernel,out);
      else short_batch<uint32_t,limit,subseq>(w,i,width,kernel,out);
      i += width;
      continue;
    }
    size_t blocks = (w[i+width-1].size()+63)/64;
    vector<Profile> profiles(blocks);
    vector<Lanes> mask(blocks);
    for (size_t lane = 0; lane < width; ++lane) {
      auto& s = w[i+lane];
      for (size_t k = 0; k < s.size(); ++k) {
        Word bit = Word(1) << (k%64);
        profiles[k/64][(unsigned char)s[k]][lane] |= bit;
        mask[k/64][lane] |= bit;
      }
    }
    for (size_t j = i+1; j < w.size(); ++j) {
      auto text = w[j].data();
      auto end = text + w[j].size();
      bool paired = !cpp && j+1 < w.size() && w[j].size() == w[j+1].size();
      bool triple = limit >= 3 && paired && j+2 < w.size() && w[j].size() == w[j+2].size();
      bool quad = limit >= 4 && triple && j+3 < w.size() && w[j].size() == w[j+3].size();
      bool mixed = !cpp && limit==4 && blocks==1 && kernel.stagger[0] && !quad &&
                   can_stagger(w,j,w.size());
      if (mixed) paired=triple=quad=true;
      size_t streams = 1 + int(paired) + int(triple) + int(quad);
      array<int,4> score[4];
      for (size_t t=0; t<streams; ++t) score[t].fill(w[j+t].size());
      // For a single text there is no independent stream to hide latency.
      // Keep up to five blocks live instead, with the carries in registers.
      if (!cpp && streams == 1 && blocks >= 2 && blocks <= 5 && kernel.fused[blocks-2]) {
        Delta d[5];
        kernel.fused[blocks-2](text,end,profiles.data(),nullptr,d);
        for (size_t b=0; b<blocks; ++b)
          for (size_t k=0; k<4; ++k)
            score[0][k] += popcount(d[b].pos[k]&mask[b][k]) - popcount(d[b].neg[k]&mask[b][k]);
      } else for (size_t b = 0; b < blocks; ++b) {
        Delta d[4];
        bool last = b+1 == blocks;
        const int index = b == 0 ? (last ? 0 : 1) : (last ? 3 : 2);
        // Only clip complete mixed groups. Each shorter pattern of size m
        // needs left >= m/2 and right >= len-ceil(m/2) (MyersSkew).
        const size_t len = w[j].size();
        Corridor cut{0,len,carry.get()};
        if (!cpp && kernel.clip && blocks >= 3 && j >= i+width && len >= 2*w[i+width-1].size())
          cut = corridor(len,b*64,streams,carry.get(),w[i+width-1].size()/2,len-(w[i].size()+1)/2);
        const auto [lo,hi,incoming] = cut;
        if (mixed) run_stagger(kernel.stagger[0],w,j,profiles.data(),d);
        else if (quad) {
          kernel.quad[index](text+lo,text+hi,&profiles[b],incoming,d,w[j+1].data()+lo,w[j+2].data()+lo,w[j+3].data()+lo);
        } else if (triple) {
          kernel.triple[index](text+lo,text+hi,&profiles[b],incoming,d,w[j+1].data()+lo,w[j+2].data()+lo);
        } else if (paired) {
          kernel.paired[index](text+lo, text+hi, &profiles[b], incoming, d, w[j+1].data()+lo);
        } else {
          auto sweep = kernel.single[index];
          if constexpr (cpp)
            sweep = b == 0 ? (last ? cpp_sweep<true,true> : cpp_sweep<true,false>)
                           : (last ? cpp_sweep<false,true> : cpp_sweep<false,false>);
          sweep(text+lo, text+hi, &profiles[b], incoming, d);
        }
        for (size_t t = 0; t < streams; ++t)
          for (size_t k = 0; k < 4; ++k)
            score[t][k] += popcount(d[t].pos[k] & mask[b][k]) - popcount(d[t].neg[k] & mask[b][k]);
      }
      for (size_t t = 0; t < streams; ++t)
        for (size_t k = 0; k < min(width, j+t-i); ++k) out[base(j+t)+k+i] = score[t][k];
      j += streams-1;
    }
    i += width;
  }
  return out;
}

// For a^n versus s, align as many occurrences of a as possible. The rest
// are mismatches plus the unavoidable length difference (MyersUnary.lean).
template<bool subseq=false, bool plan=true, int limit=4, Ring ring=Ring::automatic>
Results hybrid(const Words& w, const Kernel& kernel) {
  vector<size_t> unary, other;
  for (size_t i=0; i<w.size(); ++i) {
    const auto& s = w[i];
    (s.empty() || s.find_first_not_of(s.front()) == string::npos ? unary : other).push_back(i);
  }
  if (unary.empty()) return drive<false,plan,true,limit,subseq,ring>(w,kernel);
  Results out(base(w.size()));
  Words rest;
  rest.reserve(other.size());
  for (size_t j : other) {
    rest.push_back(w[j]);
    array<unsigned,256> counts{};
    for (unsigned char c : w[j]) ++counts[c];
    for (size_t i : unary) {
      size_t n = w[i].size();
      size_t matches = n ? min<size_t>(n,counts[(unsigned char)w[i].front()]) : 0;
      out[base(max(i,j))+min(i,j)] = max(n,w[j].size()) - matches;
    }
  }
  for (size_t j : unary) {
    for (size_t i : unary) {
      if (i == j) break;
      bool same = !w[i].empty() && w[i].front() == w[j].front();
      out[base(j)+i] = w[j].size() - (same ? w[i].size() : 0);
    }
  }
  auto sub = drive<false,plan,true,limit,subseq,ring>(rest,kernel);
  for (size_t j=1; j<other.size(); ++j)
    for (size_t i=0; i<j; ++i) out[base(other[j])+other[i]] = sub[base(j)+i];
  return out;
}

template<bool cpp, bool plan = true, const Kernel& code = nativeCode>
Results batched(const Words& w) { return drive<cpp,plan>(w,code); }

template<const Kernel& code = nativeCode>
Results optimized(const Words& w) { return hybrid(w,code); }

void by_length(Words& w) {
  stable_sort(w.begin(), w.end(), [](auto& a, auto& b){ return a.size()<b.size(); });
}
void check(const Results& got, const Results& ref, const string& name) {
  if (got != ref) {
    size_t i = mismatch(got.begin(), got.end(), ref.begin(), ref.end()).first - got.begin();
    throw runtime_error(name+" mismatch at pair "+to_string(i)+": "+to_string(got.at(i))+" vs "+to_string(ref.at(i)));
  }
}
#ifdef COUNTER_SEARCH
#include "tuning/events.hpp"
#endif
#ifdef MASK_SEARCH
#include "variants.hpp"
#endif

void tests() {
  mt19937 rng(135);
  // Every combination of tied endpoints, including zero-length phases.
  for (int ties=0; ties<8; ++ties) {
    Words texts(4);
    Profile eq{};
    for (auto& row : eq) for (auto& x : row) x = (Word(rng())<<32) | rng();
    for (int t=0; t<4; ++t) {
      texts[t].resize(t ? texts[t-1].size()+((ties>>(t-1))&1) : 63);
      for (auto& c : texts[t]) c = char(rng());
    }
    for (auto code : {&nativeCode,&sysCode,&asmCode}) for (int k=0;k<3;k++) {
      Delta got[4];
      run_stagger(code->stagger[k],texts,0,&eq,got);
      for (int t=0;t<4;t++) {
        Delta expected;
        auto p=texts[t].data();
        code->single[k==0 ? 0 : k+3](p,p+texts[t].size(),&eq,nullptr,&expected);
        if(got[t].pos!=expected.pos || got[t].neg!=expected.neg)
          throw runtime_error("staggered state mismatch");
      }
    }
  }
  Words w{"", "", "a", "kitten", "sitting", "kitten"};
  for (int n : {1, 5, 31, 63, 64, 65, 90, 127, 128, 129, 191, 192, 193, 255, 256, 750}) {
    string s(n,'a');
    w.push_back(s);
    for (auto& c : s) c = rng()%3;
    w.push_back(s);
    for (auto& c : s) c = rng();
    w.push_back(s);
  }
  // Exercise all four window stages and unaligned lane loads, including
  // partial last blocks and the automatic dispatch threshold.
  for (int range : {256,33,34}) for (int len : {1,63,64,65,128,129,511,512,513}) {
    Words equal(9,string(len,' '));
    for (auto& word : equal) for (char& c : word) c = char(255-rng()%range);
    equal[7]=equal[2];
    const auto ref = scalar<nullptr>(equal);
    auto carry = make_unique_for_overwrite<Delta[]>(3*len);
    for (auto code : {&nativeCode,&asmCode,&sysCode}) {
      Results got(ref.size(),-1);
      packed9(equal,0,*code,got,carry.get());
      check(got,ref,"window cover");
      check(hybrid(equal,*code),ref,"window dispatch");
    }
  }
  // Mixed clipped tiles: partial last lanes, all byte values, several streams.
  for (int streams=1; streams<=4; ++streams) {
    Words mixed;
    for (int n : {193,207,254,255}) mixed.emplace_back(n,0);
    for (int j=0; j<streams; ++j) mixed.emplace_back(511,0);
    for (auto& word : mixed) for (char& c : word) c = char(rng());
    auto ref = scalar<nullptr>(mixed);
    for (auto code : {&nativeCode,&asmCode,&sysCode})
      check(hybrid(mixed,*code),ref,"mixed clipped tiles");
  }
  // A single failing lane must replay the whole rotation, then stay safe.
  Band trial(750,true);
  int scores[3][4];
  for (auto& stream : scores) fill(begin(stream),end(stream),int(2*trial.radius+1)-750);
  if (trial.retry(scores,3)) throw runtime_error("inclusive trial threshold");
  ++scores[2][3];
  if (!trial.retry(scores,3) || trial.radius != 375 || trial.retry(scores,3))
    throw runtime_error("one retry per suffix");
  // A shared bound must follow the least advanced lane. Test an odd
  // excess, exact rounding, partial prefix initialization and replay reset.
  {
    Frontier edge;
    Band b(750,true);
    vector<Delta> slots(750*3);
    memset(slots.data(),0xa5,slots.size()*sizeof(Delta));
    int deltas[3][4]{};
    auto first=edge.cut(b,0,3,slots.data(),deltas,true);
    deltas[2][3]=-61; // E=3, floor((691-3)/2)=344
    auto second=edge.cut(b,64,3,slots.data(),deltas,true);
    if(first.hi!=409 || second.hi!=472 || slots[409*3-1].pos[0]==0 ||
       slots[409*3].pos[0]!=0 || slots[472*3-1].neg[3]!=0 || slots[472*3].pos[0]==0)
      throw runtime_error("frontier boundary initialization");
  }
  // At p=384 the fixed margin discards 39 columns. One weak lane
  // (H=-1 throughout) must veto the entire batch's additional cut.
  {
    vector<Delta> slots(750*3);
    for (auto& x : slots) x.pos.fill(Word(1)<<63); // H=0
    for (int j=0; j<750; ++j) slots[3*j+2].neg[3]=Word(1)<<63;
    Slide<3> left;
    auto cut=left.trim({39,720,slots.data()+3*39},Band(750,true),384,slots.data());
    if (cut.lo!=39 || cut.incoming!=slots.data()+3*39) throw runtime_error("weak lane");
    for (auto& x : slots) x.neg.fill(0);
    Slide<3> fresh;
    cut=fresh.trim(cut,Band(750,true),384,slots.data());
    // 39 -> 58 -> 68 -> 73 -> 75; bits at columns 73 and 74 are forgone.
    if (cut.lo!=75 || cut.incoming!=slots.data()+3*75) throw runtime_error("left slide");
  }
  // Alternating equal runs, rotations and disjoint alphabets exercise
  // paths near both cut edges. Include nonzero suffix offsets and tails.
  for (int count : {9,25,33}) {
    int n = count == 9 ? 515 : count == 25 ? 513 : 131;
    Words shifted{"prefix"};
    string source(n,0);
    for (char& c : source) c = char(rng()%5);
    for (int i=0; i<count; ++i) {
      int shift = (n/2+i-2)%n;
      shifted.push_back(source.substr(shift)+source.substr(0,shift));
    }
    shifted[1] = source;
    shifted[2] = string(n/2,'a')+string(n-n/2,'b');
    shifted[3] = string(n/2,'b')+string(n-n/2,'a');
    const auto expected = scalar<nullptr>(shifted);
    for (auto code : {&nativeCode,&asmCode,&sysCode}) {
      auto scratch = make_unique_for_overwrite<Delta[]>(4*n);
      memset(scratch.get(),0xa5,4*n*sizeof(Delta));
      Results got(expected.size(),-1);
      if (count==9) packed9(shifted,1,*code,got,scratch.get());
      else if (!cyclic(shifted,1,*code,got,scratch.get())) throw runtime_error("ring missed");
      for (int j=1;j<=count;++j) got[base(j)]=expected[base(j)];
      check(got,expected,"clipped suffix");
    }
  }
  // Short, full-width patterns against a longer common byte interval.
  // The letter outside that interval consumes a substitution; an absent
  // interior letter forces a complete fallback without partial output.
  for (bool fail : {false,true}) {
    Words probes(16, string("abababababababa!"));
    if (fail) probes[7][5]='c';
    string text;
    for (int t=0;t<128;t++) text+="abd";
    for(int t=0;t<9;t++) probes.push_back(text);
    auto ref = scalar<nullptr>(probes);
    for (auto code : {&nativeCode,&asmCode,&sysCode})
      check(hybrid(probes,*code),ref,"alphabet certificate or fallback");
  }
  Words shortWords;
  for (int n=0; n<=33; ++n) {
    for (int i=0; i<3; ++i) {
      string s(n, 'x');
      for (auto& c : s) c = rng()%4;
      shortWords.push_back(s);
    }
  }
  // Four patterns of each block depth followed by distinct text lengths.
  Words boundaries;
  for (int depth=2; depth<=6; ++depth) {
    for (int k=0; k<4; ++k) {
      string pattern(64*depth-k, 'x');
      for (auto& c : pattern) c = rng()%8;
      boundaries.push_back(pattern);
    }
  }
  by_length(boundaries);
  auto exact = scalar<nullptr>(boundaries);
  for (auto code : {&nativeCode,&asmCode,&sysCode})
    check(hybrid(boundaries,*code),exact,"fused block boundaries");
  Words runs{"", "", "z", "zz", "zz", string(64, char(255)), string(65, char(0))};
  Words embed{"ab","ac","ad","ae","af","ag","ah","ai","aj","ak",string(100,'a')+"bcdefghijk"};
  by_length(w);
  for (auto* cases : {&w, &shortWords, &runs, &embed}) {
    auto& inputs = *cases;
    auto ref = scalar<nullptr>(inputs);
    check(scalar<sys_row>(inputs),ref,"Sys");
    check(scalar<asm_row>(inputs),ref,"asm!");
    check(scalar<scalar_row>(inputs),ref,"scalar x86-64");
    for (; !inputs.empty(); inputs.pop_back()) {
      ref.resize(base(inputs.size()));
#ifdef MASK_SEARCH
      for (const auto& kernel : variants) check(drive<false>(inputs,kernel),ref,"mask variant");
#endif
      check(hybrid<true>(inputs,nativeCode),ref,"subsequence");
      check(optimized<>(inputs),ref,"hybrid");
      check(optimized<sysCode>(inputs),ref,"hybrid Sys");
      check(optimized<asmCode>(inputs),ref,"hybrid asm!");
      check(batched<false>(inputs),ref,"x86!");
      check(batched<false,true,sysCode>(inputs),ref,"Sys AVX2");
      check(batched<false,true,asmCode>(inputs),ref,"asm! AVX2");
      check(batched<true>(inputs),ref,"intrinsics");
    }
  }
}
int main(int argc, char** argv) {
  bool exhibition = argc == 3 && string(argv[2]) == "--exhibition";
  bool search = argc == 3 && string(argv[2]) == "--native-only";
  bool compare = argc == 3 && string(argv[2]) == "--batches";
  bool lanes = argc == 3 && string(argv[2]) == "--lanes";
  bool streams = argc == 3 && string(argv[2]) == "--streams";
  bool shortcut = argc == 3 && string(argv[2]) == "--hybrid";
  bool slide = argc == 3 && string(argv[2]) == "--slide";
  bool stagger = argc == 3 && string(argv[2]) == "--stagger";
  bool frontier = argc == 3 && string(argv[2]) == "--frontier";
  bool alphabet = argc == 3 && string(argv[2]) == "--alphabet";
  bool band = argc == 3 && string(argv[2]) == "--corridor";
  bool profiles = argc == 3 && string(argv[2]) == "--profiles";
  bool windows = argc == 3 && string(argv[2]) == "--windows";
  bool fusion = argc == 3 && string(argv[2]) == "--fusion";
  bool quads = argc == 3 && string(argv[2]) == "--quads";
  if (argc != 2 && !exhibition && !slide && !stagger && !frontier && !alphabet && !band && !profiles && !windows && !fusion && !quads && !shortcut && !search && !compare && !lanes && !streams) return 2;
  tests();
  ifstream in(argv[1]);
  Words words;
  for (string s; in >> s;) words.push_back(s);
  if (words.size() < 2) throw runtime_error("need two or more words");
  by_length(words);
  auto ref = scalar<nullptr>(words);
  cout << words.size() << " words, " << ref.size() << " pairs, sum "
       << accumulate(ref.begin(),ref.end(),0LL) << endl;
  using Runner = Results (*)(const Words&);
  auto measure = [&](const string& name, auto run) {
    auto start = chrono::steady_clock::now();
    auto got = run(words);
    auto stop = chrono::steady_clock::now();
    check(got, ref, name);
    return chrono::duration<double,milli>(stop-start).count();
  };
  auto report = [](const string& name, vector<double>& times) {
    sort(times.begin(),times.end());
    cout << name << " median " << times[times.size()/2] << " ms, min " << times.front()
         << " ms (n=" << times.size() << ")" << endl;
  };
  auto bench = [&](const string& name, auto run, int count) {
    check(run(words), ref, name);
    vector<double> times;
    for (int i = 0; i < count; ++i) times.push_back(measure(name, run));
    report(name, times);
  };
#ifdef MASK_SEARCH
  // One process owns the input and reference for the entire tuning session.
  size_t index;
  while (cin >> index) {
    if (index >= size(variants)) return 2;
#ifdef COUNTER_SEARCH
    unsigned group;
    if (!(cin >> group)) return 2;
    if (group < size(pmu::groups)) {
      pmu::Counters pmc(group);
      check(hybrid(words,variants[index]),ref,"counter warmup");
      pmc.start();
      for (int i=0; i<17; ++i) check(hybrid(words,variants[index]),ref,"counter");
      pmc.report(17);
      continue;
    }
#endif
    bench("x86! AVX2 Myers", [&](const Words& input) {
      return hybrid(input,variants[index]);
    },51);
  }
  return cin.eof() ? 0 : 2;
#endif
  if (shortcut) {
    auto fast = optimized<>;
    auto both = [](const Words& input) { return hybrid<true>(input,nativeCode); };
    for (int i=0; i<3; ++i) {
      bench("Myers",batched<false>,51);
      bench("unary",fast,51);
      bench("subsequence+unary",both,51);
      bench("subsequence+unary",both,51);
      bench("unary",fast,51);
      bench("Myers",batched<false>,51);
    }
    return 0;
  }
  if (slide || stagger || frontier || alphabet || band || profiles || windows || fusion) {
    Kernel control = nativeCode;
    if (slide) control.slide = false;
    else if (stagger) fill(begin(control.stagger),end(control.stagger),nullptr);
    else if (frontier) control.frontier = false;
    else if (alphabet) control.alphabet = false;
    else if (band) control.clip = false;
    else if (profiles) control.vectorProfiles = false;
    else if (windows) fill(begin(control.windows),end(control.windows),nullptr);
    else fill(begin(control.fused),end(control.fused),nullptr);
    auto original = [&](const Words& input) { return hybrid(input,control); };
    string before = slide ? "right-only" : stagger ? "equal-only" : frontier ? "fixed-right" : alphabet ? "myers" : band ? "full" : profiles ? "scatter" : windows ? "triangular" : "unfused";
    string after = slide ? "slide" : stagger ? "stagger" : frontier ? "frontier" : alphabet ? "alphabet" : band ? "corridor" : profiles ? "movemask" : windows ? "windows" : "fused";
    for (int i=0; i<4; ++i) {
      bench(before,original,51);
      bench(after,optimized<>,51);
      bench(after,optimized<>,51);
      bench(before,original,51);
    }
    return 0;
  }
  if (quads) {
    auto three = [](const Words& input) { return hybrid<false,true,3>(input,nativeCode); };
    for (int i=0; i<3; ++i) {
      bench("hybrid triple",three,51);
      bench("hybrid quad",optimized<>,51);
      bench("hybrid quad",optimized<>,51);
      bench("hybrid triple",three,51);
    }
    return 0;
  }
  if (streams) {
    auto paired = [](const Words& input) { return drive<false,true,true,2>(input,nativeCode); };
    for (int i=0; i<3; ++i) {
      bench("paired",paired,51);
      bench("triple",[](const Words& input) { return drive<false,true,true,3>(input,nativeCode); },51);
      bench("triple",[](const Words& input) { return drive<false,true,true,3>(input,nativeCode); },51);
      bench("paired",paired,51);
    }
    return 0;
  }
  if (lanes) {
    auto wide = [](const Words& input) { return drive<false,true,false>(input,nativeCode); };
    for (int i=0; i<3; ++i) {
      bench("64-bit",wide,51);
      bench("adaptive",batched<false>,51);
      bench("adaptive",batched<false>,51);
      bench("64-bit",wide,51);
    }
    return 0;
  }
  if (compare) {
    for (int i = 0; i < 3; ++i) {
      bench("fixed",[](const Words& w) { return hybrid<false,false>(w,nativeCode); },51);
      bench("planned",optimized<>,51);
      bench("planned",optimized<>,51);
      bench("fixed",[](const Words& w) { return hybrid<false,false>(w,nativeCode); },51);
    }
    return 0;
  }
  if (search) {
    bench("x86! AVX2 Myers",optimized<>,51);
    return 0;
  }
  // The public matrix measures three samples per entry. Keep longer research presets separate.
  const int scalarCount = exhibition ? 3 : 5;
  bench("C++ scalar",scalar<nullptr>,scalarCount);
  bench("scalar x86-64",scalar<scalar_row>,scalarCount);
  bench("Sys",scalar<sys_row>,scalarCount);
  bench("asm!",scalar<asm_row>,scalarCount);
  bench("C++ AVX2 Myers",batched<true>,exhibition ? 3 : 31);
  // Each variant starts once per rotation.
  const int rounds = exhibition ? 3 : 33;
  const array<string,3> names{"Sys AVX2 Myers", "asm! AVX2 Myers", "x86! AVX2 Myers"};
  const array<Runner,3> runners{optimized<sysCode>, optimized<asmCode>, optimized<>};
  array<vector<double>,3> samples;
  for (int i=0; i<3; ++i) check(runners[i](words),ref,names[i]);
  for (int round=0; round<rounds; ++round) {
    for (int j=0; j<3; ++j) {
      int i = (round+j)%3;
      samples[i].push_back(measure(names[i], runners[i]));
    }
  }
  for (int i=0; i<3; ++i) report(names[i], samples[i]);
}
