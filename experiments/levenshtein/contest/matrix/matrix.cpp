#include <cstdio>
#define main old_benchmark_main
#include "../../bench.cpp"
#undef main

int main(int argc, char** argv) {
  const bool warm = argc == 2 && string_view(argv[1]) == "--warm";
  if (argc != 1 && !warm) return 1;
  static_assert(endian::native == endian::little);
  constexpr size_t n = 72;
  puts("READY");
  fflush(stdout);
  uint32_t count;
  if (!fread(&count, 4, 1, stdin) || count != n) return 1;
  Words words(n);
  for (auto& word : words) {
    uint32_t len;
    if (!fread(&len, 4, 1, stdin) || !len || len > 750) return 1;
    word.resize(len);
    if (fread(word.data(), 1, len, stdin) != len) return 1;
  }
  auto start = chrono::steady_clock::now();
  array<size_t,n> order;
  iota(order.begin(), order.end(), 0);
  stable_sort(order.begin(), order.end(), [&](size_t a, size_t b) {
    return words[a].size() < words[b].size();
  });
  Words sorted;
  sorted.reserve(n);
  for (auto i : order) sorted.push_back(std::move(words[i]));
  auto distances = optimized<>(sorted);
  if (warm) {
    // Replicate the old inner timer, outside the competition path.
    array<long long,33> samples;
    for (auto& sample : samples) {
      auto before = chrono::steady_clock::now();
      auto next = optimized<>(sorted);
      auto after = chrono::steady_clock::now();
      if (next != distances) return 1;
      sample = chrono::duration_cast<chrono::nanoseconds>(after-before).count();
    }
    sort(samples.begin(), samples.end());
    fprintf(stderr, "%lld\n", samples[samples.size()/2]);
  }
  array<uint32_t,n*(n-1)/2> out;
  for (size_t j = 1; j < n; ++j)
    for (size_t i = 0; i < j; ++i) {
      auto [a,b] = minmax(order[i], order[j]);
      out[base(b)+a] = distances[base(j)+i];
    }
  auto ns = chrono::duration_cast<chrono::nanoseconds>(chrono::steady_clock::now()-start);
  if (fwrite(out.data(), 4, out.size(), stdout) != out.size() || fflush(stdout)) return 1;
  if (!warm) fprintf(stderr, "%lld\n", (long long)ns.count());
}
