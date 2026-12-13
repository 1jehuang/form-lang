#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

using namespace std;
using Sweep = void(const char*, size_t, const void*, void*, void*);
extern "C" {
  Sweep llvm_sweep, wide, narrow, zig_sweep;
  int levenshtein_distance(const char*, const char*);
}

// Each batch shares a text, with one pattern per lane. Each block passes its
// outgoing horizontal differences to the next 64 columns through carry.
template<size_t N>
vector<int> distances(const vector<string>& words, Sweep* sweep) {
  using Lanes = array<uint64_t,N>;
  struct Delta { Lanes pos, neg; };
  using Profile = array<Lanes,256>;
  const size_t n = words.size();
  vector<int> result(n*(n-1)/2);
  vector<Delta> carry(words.back().size());
  Delta initial{};
  initial.pos.fill(1);
  for (size_t i=0; i+1<n; i+=N) {
    const auto width = min(N,n-i-1);
    const auto blocks = (words[i+width-1].size()+63)/64;
    vector<Profile> eq(blocks);
    vector<Lanes> mask(blocks);
    for (size_t lane=0; lane<width; ++lane) {
      const auto& pattern = words[i+lane];
      for (size_t k=0; k<pattern.size(); ++k) {
        const auto bit = uint64_t(1) << (k%64);
        eq[k/64][static_cast<unsigned char>(pattern[k])][lane] |= bit;
        mask[k/64][lane] |= bit;
      }
    }
    for (size_t j=i+1; j<n; ++j) {
      const auto& text = words[j];
      fill_n(carry.begin(),text.size(),initial);
      array<int,N> score;
      score.fill(text.size());
      for (size_t b=0; b<blocks; ++b) {
        Delta d;
        sweep(text.data(),text.size(),&eq[b],carry.data(),&d);
        for (size_t k=0; k<N; ++k)
          score[k] += popcount(d.pos[k]&mask[b][k])-popcount(d.neg[k]&mask[b][k]);
      }
      copy_n(score.begin(),min(width,j-i),result.begin()+j*(j-1)/2+i);
    }
  }
  return result;
}

int main(int argc,char** argv) {
  if (argc<4) return 2;
  const string mode = argv[1];
  if (mode=="wide" && !__builtin_cpu_supports("avx512f")) return 77;
  if (mode!="wide" && mode!="llvm" && mode!="zig") return 2;
  vector<string> words(argv+2,argv+argc);
  stable_sort(words.begin(),words.end(),[](auto& a,auto& b){return a.size()<b.size();});
  vector<int> reference;
  for (size_t j=1; j<words.size(); ++j)
    for (size_t i=0; i<j; ++i)
      reference.push_back(levenshtein_distance(words[i].c_str(),words[j].c_str()));
  if (distances<4>(words,narrow)!=reference) return 3;
  Sweep* four = mode=="zig" ? zig_sweep : llvm_sweep;
  for (int trial=0; trial<4; ++trial) {
    const auto start = chrono::steady_clock::now();
    auto out = mode=="wide" ? distances<8>(words,wide) : distances<4>(words,four);
    const auto elapsed = chrono::steady_clock::now()-start;
    if (out!=reference) return 4;
    cout << chrono::duration<double,milli>(elapsed).count() << ' '
         << accumulate(out.begin(),out.end(),0LL) << '\n';
  }
}
