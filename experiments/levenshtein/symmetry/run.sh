#!/usr/bin/env bash
# Usage: run.sh DIRECTORY_WITH_EMIT_OUTPUT INPUT...
set -euo pipefail
a=$(realpath "$1")
shift
src=$(dirname "$(realpath "$0")")
d=$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/cyclic.XXXXXXXX")
trap 'rm -rf -- "$d"' EXIT
# Exercise the same driver and ring implementation as the standard runner.
sed '/^int main(/,$d' "$src/../bench.cpp" > "$d/bench.cpp"
cat >> "$d/bench.cpp" <<'CPP'
int main(int argc, char** argv) {
  // Test all four stream widths and block tails independently of input files.
  mt19937 rng(137);
  for (int n : {9,17,25,33}) {
    for (int len : {63,64,65,128,129}) {
      Words w(n,string(len,' '));
      for (auto& s : w) for (auto& c : s) c = rng();
      auto ref = scalar<nullptr>(w);
      check(hybrid<false,true,4,Ring::force>(w,nativeCode),ref,"ring test");
      vector<Delta> carry(4*len);
      Results out(base(w.size()));
      if (!cyclic(w,0,nativeCode,out,carry.data())) throw runtime_error("missed cyclic dispatch");
      check(out,ref,"direct cyclic");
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
    vector<double> times[3];
    for (int round=0; round<=80; ++round) {
      for (int k=0; k<3; ++k) {
        int ring = (round+k)%3;
        auto start = chrono::steady_clock::now();
        auto got = ring == 1 ? hybrid<false,true,4,Ring::force>(words,nativeCode)
                 : ring == 2 ? hybrid(words,nativeCode)
                 : hybrid<false,true,4,Ring::off>(words,nativeCode);
        auto stop = chrono::steady_clock::now();
        check(got,ref,ring ? "cyclic" : "baseline");
        if (round) times[ring].push_back(chrono::duration<double,milli>(stop-start).count());
      }
    }
    for (int i=0; i<3; ++i) {
      auto& t=times[i];
      sort(t.begin(),t.end());
      cout << (i == 2 ? "automatic" : i ? "cyclic" : "baseline") << " median ms " << (t[39]+t[40])/2 << endl;
    }
  }
}
CPP
"${CXX:-g++}" -std=c++20 -O3 -mavx2 -mpopcnt -Wall -Wextra -Wl,-z,noexecstack \
  -I"$src" -I"$src/.." "$d/bench.cpp" "$src/../matrix/scalar.s" \
  "$a"/{asm_row.o,sys_row.o,native.s,sys_simd.s,asm_simd.s} -o "$d/bench"
"$d/bench" "$@"
