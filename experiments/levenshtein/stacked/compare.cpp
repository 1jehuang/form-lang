// Reuse the exact Form driver, triangular reference and checks, not its main.
#include "form_driver.hpp"
#include <cstdlib>
#include <ctime>

static double cpu_ms() {
  timespec t{};
  if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t))
    throw runtime_error("thread clock");
  return t.tv_sec * 1000.0 + t.tv_nsec / 1e6;
}

struct DistancesResult {
  long *distances;
  int count;
};
extern "C" DistancesResult *distances(char **, int);
static_assert(sizeof(long) == 8);

void compare(Words words, int rounds) {
  by_length(words);
  auto ref = scalar<nullptr>(words);
  vector<char *> input;
  for (auto &s : words) {
    if (s.find('\0') != string::npos)
      throw runtime_error("embedded NUL");
    input.push_back(s.data());
  }
  using Clock = chrono::steady_clock;
  array<vector<double>, 3> times, cpu;
  // 0: supplied Rust ABI, 1: Form with unary shortcut, 2: Form Myers only.
  for (int r = -1; r < rounds; ++r) {
    for (int k = 0; k < 3; ++k) {
      int who = (k + r + 3) % 3;
      double before = cpu_ms();
      auto start = Clock::now();
      if (who == 0) {
        auto *got = distances(input.data(), static_cast<int>(input.size()));
        auto stop = Clock::now();
        if (r >= 0)
          cpu[who].push_back(cpu_ms() - before);
        if (!got || !got->distances || got->count != int(ref.size()))
          throw runtime_error("wrong Rust output shape");
        if (r >= 0)
          times[who].push_back(
              chrono::duration<double, milli>(stop - start).count());
        // Rust emits i-major pairs, Form emits j-major pairs.
        size_t p = 0;
        for (size_t i = 0; i < words.size(); ++i)
          for (size_t j = i + 1; j < words.size(); ++j) {
            long val = got->distances[p++];
            if (val != ref[base(j) + i])
              throw runtime_error("Rust mismatch " + to_string(i) + "," +
                                  to_string(j) + ": " + to_string(val) +
                                  " vs " + to_string(ref[base(j) + i]));
          }
        free(got->distances);
        free(got);
      } else {
        auto got = who == 1 ? optimized<>(words) : batched<false>(words);
        auto stop = Clock::now();
        if (r >= 0)
          cpu[who].push_back(cpu_ms() - before);
        if (r >= 0)
          times[who].push_back(
              chrono::duration<double, milli>(stop - start).count());
        check(got, ref, "Form");
      }
    }
  }
  if (!rounds)
    return;
  cout << words.size() << " words, " << ref.size() << " pairs, sum "
       << accumulate(ref.begin(), ref.end(), 0LL) << endl;
  int k = 0;
  for (auto name : {RUST_LABEL, "Form optimized", "Form Myers only"}) {
    auto &v = times[k];
    sort(v.begin(), v.end());
    auto &c = cpu[k++];
    sort(c.begin(), c.end());
    cout << name << " median " << v[v.size() / 2] << " ms wall, "
         << c[c.size() / 2] << " ms thread CPU, min wall " << v.front()
         << " ms (n=" << v.size() << ")" << endl;
  }
}

int main(int argc, char **argv) {
  if (argc < 2)
    return 2;
  mt19937 rng(137);
  Words edge{"", "", "abc", "abc", "kitten", "sitting"};
  for (int n : {1,   2,   3,   4,   5,   63,   64,   65,   127,  128,  129, 447,
                448, 449, 511, 512, 513, 1023, 1024, 1025, 2047, 2048, 2049}) {
    string s(n, 'a');
    for (char &c : s)
      c = char(1 + rng() % 255);
    edge.push_back(s);
  }
  compare(edge, 0);
  for (int f = 1; f < argc; ++f) {
    ifstream in(argv[f]);
    Words words;
    for (string word; in >> word;)
      words.push_back(word);
    if (words.size() < 2 || words.size() > 1024)
      throw runtime_error("expected 2 to 1024 words");
    compare(words, 51);
  }
}
