#!/usr/bin/env bash
# Usage: run.sh DIRECTORY_WITH_EMIT_OUTPUT INPUT...
set -euo pipefail
a=$(realpath "$1")
shift
src=$(dirname "$(realpath "$0")")
d=$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/cyclic.XXXXXXXX")
trap 'rm -rf -- "$d"' EXIT
# Keep hybrid's unary filtering, DP boundaries and all prefix sweeps intact.
# Use an independent instantiation for the baseline, not a runtime switch.
sed -e '/^template<bool cpp, bool plan = true, bool narrow/i #include "cyclic.hpp"' \
    -e '/^template<bool cpp, bool plan = true, bool narrow/s/bool subseq = false>/bool subseq = false, bool ring = false>/' \
    -e '/size_t width = plan ? widths/i\    if constexpr (ring) if (cyclic(w,i,kernel,out,carry.data())) break;' \
    -e '/^template<bool subseq=false, bool plan=true, int limit=4>/s/limit=4>/limit=4, bool ring=false>/' \
    -e 's/drive<false,plan,true,limit,subseq>/drive<false,plan,true,limit,subseq,ring>/g' \
    -e '/^int main(/,$d' "$src/../bench.cpp" > "$d/bench.cpp"
cat >> "$d/bench.cpp" <<'CPP'
int main(int argc, char** argv) {
  // Test all four stream widths and block tails independently of input files.
  mt19937 rng(137);
  for (int n : {9,17,25,33}) {
    for (int len : {63,64,65,128,129}) {
      Words w(n,string(len,' '));
      for (auto& s : w) for (auto& c : s) c = rng();
      suffix = 0;
      check(hybrid<false,true,4,true>(w,nativeCode),scalar<nullptr>(w),"ring test");
      if (suffix != w.size()) throw runtime_error("missed cyclic dispatch");
    }
  }
  for (int arg=1; arg<argc; ++arg) {
    ifstream in(argv[arg]);
    Words words;
    for (string s; in >> s;) words.push_back(s);
    if (words.size()<2) throw runtime_error("missing input");
    by_length(words);
    auto ref = scalar<nullptr>(words);
    cout << argv[arg] << ": " << ref.size() << " pairs" << endl;
    suffix = 0;
    vector<double> times[2];
    for (int round=0; round<=80; ++round) {
      for (int k=0; k<2; ++k) {
        int ring = (round+k)%2;
        auto start = chrono::steady_clock::now();
        auto got = ring ? hybrid<false,true,4,true>(words,nativeCode) : hybrid(words,nativeCode);
        auto stop = chrono::steady_clock::now();
        check(got,ref,ring ? "cyclic" : "baseline");
        if (round) times[ring].push_back(chrono::duration<double,milli>(stop-start).count());
      }
    }
    cout << "cyclic suffix: " << suffix << endl;
    for (int i=0; i<2; ++i) {
      auto& t=times[i];
      sort(t.begin(),t.end());
      cout << (i ? "cyclic" : "baseline") << " median ms " << (t[39]+t[40])/2 << endl;
    }
  }
}
CPP
"${CXX:-g++}" -std=c++20 -O3 -mavx2 -mpopcnt -Wall -Wextra -Wl,-z,noexecstack \
  -I"$src" -I"$src/.." "$d/bench.cpp" "$src/../matrix/scalar.s" \
  "$a"/{asm_row.o,sys_row.o,native.s,sys_simd.s,asm_simd.s} -o "$d/bench"
"$d/bench" "$@"
