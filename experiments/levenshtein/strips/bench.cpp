// Use the real incumbent including its equal-length covers, not an estimate.
#include "driver.inc"
#include "strip.inc"

// State digits encode top horizontal differences, biased by one. A single
// lookup advances across an entire text strip at one pattern position.
template<int W>
void advance_strip(const string& pattern, const char* text, vector<uint8_t>& edge) {
  constexpr const unsigned short* tables[] = {strip1, strip2, strip3, strip4, strip5};
  constexpr int initial[] = {2, 8, 26, 80, 242};
  unsigned state = initial[W-1];
  for (size_t i = 0; i < pattern.size(); ++i) {
    unsigned mask = 0;
    for (int j = 0; j < W; ++j) mask |= (pattern[i] == text[j]) << j;
    unsigned entry = tables[W-1][((state * 3 + edge[i]) << W) | mask];
    edge[i] = entry >> 8;
    state = entry & 255;
  }
}

template<int W>
Results strips(const Words& words) {
  Results result(base(words.size()));
  for (size_t i = 0; i < words.size(); ++i) {
    vector<uint8_t> edge(words[i].size());
    for (size_t j = i+1; j < words.size(); ++j) {
      fill(edge.begin(), edge.end(), 2);
      auto& text = words[j];
      size_t k = 0;
      for (; k + W <= text.size(); k += W)
        advance_strip<W>(words[i], text.data()+k, edge);
      for (; k < text.size(); ++k)
        advance_strip<1>(words[i], text.data()+k, edge);
      result[base(j)+i] = accumulate(edge.begin(), edge.end(), int(text.size()),
        [](int sum, int x){ return sum + x - 1; });
    }
  }
  return result;
}

using Engine = Results (*)(const Words&);
constexpr Engine engines[] = {optimized<>, strips<1>, strips<2>, strips<3>, strips<4>, strips<5>};

void validate() {
  Words small = {"", "aaa", "xy", "aaaaaa", "xy"};
  for (int n=1; n<=6; ++n) for (int mask=0; mask<(1<<n); ++mask) {
    string s(n, '\0');
    for (int j=0; j<n; ++j) if (mask & (1<<j)) s[j] = char(255);
    small.push_back(s);
  }
  mt19937 rng(17);
  for (int n : {31,32,33,63,64,65,749,750,751}) {
    string s(n, '\0');
    for (char& c : s) c = char(rng());
    small.push_back(s);
  }
  by_length(small);
  auto ref = scalar<nullptr>(small);
  for (auto f : engines) check(f(small), ref, "binary/tails");
}

int main(int argc, char** argv) {
  validate();
  for (int a=1; a<argc; ++a) {
    ifstream file(argv[a]);
    Words w;
    for (string s; file >> s;) if (s.size()==750) w.push_back(s);
    if (w.size()<2) throw runtime_error("need at least two 750-byte words");
    auto ref = scalar<nullptr>(w);
    cout << w.size() << " words, " << ref.size() << " pairs, sum "
         << accumulate(ref.begin(),ref.end(),0LL) << endl;
    vector<double> samples[size(engines)];
    for (int r=0; r<6; ++r) for (int i=0; i<int(size(engines)); ++i) {
      int k = r%2 ? int(size(engines))-1-i : i;
      auto begin = chrono::steady_clock::now();
      auto result = engines[k](w);
      auto end = chrono::steady_clock::now();
      check(result, ref, "long");
      if (r) samples[k].push_back(chrono::duration<double,milli>(end-begin).count());
    }
    for (size_t k=0; k<size(engines); ++k) {
      sort(samples[k].begin(),samples[k].end());
      cout << (k ? "strip"+to_string(k) : "Form") << " median " << samples[k][2] << " ms" << endl;
    }
  }
}
