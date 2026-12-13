int referenceLcs(const string &a, const string &b) {
  vector<int> row(a.size() + 1);
  for (char c : b) {
    int prev = 0;
    for (size_t i = 1; i <= a.size(); i++) {
      int old = row[i];
      row[i] = max({old, row[i - 1], prev + (c == a[i - 1])});
      prev = old;
    }
  }
  return row.back();
}
void checkLcs() {
  mt19937 rng(72);
  for (int n : {1, 2, 63, 64, 65, 127, 128, 129, 256, 512, 750})
    for (int alphabet : {1, 2, 26, 256}) {
      Words w(9, string(n, 0));
      for (auto &s : w)
        for (auto &c : s)
          c = char(rng() % alphabet);
      vector<Delta> scratch(3 * n);
      int counts[3][4]{};
      const char *texts[] = {w[6].data(), w[7].data(), w[8].data()};
      for (int p = 0; p < n; p += 64) {
        alignas(64) Word profile[8 * 256]{};
        for (int k = 0; k < 6; k++)
          for (int b = 0; b < min(n - p, 64); b++)
            profile[8 * (unsigned char)w[k][p + b] + k] |= Word(1) << b;
        match_block<3, 8>(texts, n, profile, p == 0, p + 64 >= n,
                          scratch.data(), counts);
      }
      for (int t = 0; t < 3; t++)
        for (int k = 0; k < 4; k++)
          if (counts[t][k] != referenceLcs(w[t + k], w[t + 6]))
            throw runtime_error("LCS disagreement");
    }
}
// The Lean witness counts down on suffixes; the forward implementation
// consumes its reverse. Only the unique marker needs the far diagonal.
void witness() {
  const string x = string(374, 'a') + "b" + string(374, 'c') + "a";
  const string y = "b" + string(374, 'c') + string(375, 'd');
  Words words(9, string(750, 'e'));
  words[0] = string(x.rbegin(), x.rend());
  words[4] = string(y.rbegin(), y.rend());
  auto ref = scalar<nullptr>(words);
  vector<Delta> scratch(3 * 750);
  Results got(36, -1);
  unchecked9(words, 0, nativeCode, got, scratch.data());
  auto index = base(4);
  if (got[index] != 750 || ref[index] >= 750)
    throw runtime_error("missing marker witness");
  cerr << "750-byte witness: unchecked " << got[index] << ", exact "
       << ref[index] << '\n';
  for (auto code : {nativeCode, sysCode, asmCode}) {
    packed9(words, 0, code, got, scratch.data());
    check(got, ref, "adaptive fallback");
    code.mode = 22;
    certified9(words, 0, code, got, scratch.data());
    check(got, ref, "match fallback");
  }
}
int main(int argc, char **argv) {
  if (argc != 2)
    return 2;
  tests();
  checkLcs();
  witness();
  ifstream input(argv[1]);
  Words w;
  for (string s; input >> s;)
    w.push_back(s);
  if (w.size() < 9)
    return 2;
  by_length(w);
  if (w.size() != 72 || w[w.size() - 9].size() != 750 || w.back().size() != 750)
    throw runtime_error("expected the pinned nine-word suffix");
  auto ref = scalar<nullptr>(w);
  if (accumulate(ref.begin(), ref.end(), 0LL) != 554324)
    throw runtime_error("wrong fixture");
  for (int r = 0; r < 4; r++)
    for (int mode : {46, 15, 18, 20, 22, 25, 25, 22, 20, 18, 15, 46}) {
      Kernel k = nativeCode;
      k.mode = mode;
      check(hybrid(w, k), ref, "warmup");
      vector<double> samples;
      for (int j = 0; j < 51; j++) {
        auto a = chrono::steady_clock::now();
        auto got = hybrid(w, k);
        auto b = chrono::steady_clock::now();
        check(got, ref, "trial");
        samples.push_back(chrono::duration<double, milli>(b - a).count());
      }
      sort(samples.begin(), samples.end());
      cout << mode << ' ' << samples[25] << '\n';
    }
}
