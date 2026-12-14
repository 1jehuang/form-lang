#include <cstring>
#include <unistd.h>
#include <cstdio>
#define main old_benchmark_main
#include "../../bench.cpp"
#undef main

int main(int argc, char** argv) {
  const bool warm = argc == 2 && string_view(argv[1]) == "--warm";
  if (argc != 1 && !warm) return 1;
  static_assert(endian::native == endian::little);
  constexpr size_t n = 72;
  array<char, 9979> input;
  if (write(STDOUT_FILENO, "READY\n", 6) != 6) return 1;
  if (read(STDIN_FILENO, input.data(), input.size()) != ssize_t(input.size())) return 1;
  auto start = chrono::steady_clock::now();
  size_t pos = 0;
  auto take32 = [&](uint32_t& value) {
    if (input.size() - pos < sizeof(value)) return false;
    memcpy(&value, input.data() + pos, sizeof(value));
    pos += sizeof(value);
    return true;
  };
  uint32_t count;
  if (!take32(count) || count != n) return 1;
  Words words(n);
  for (auto& word : words) {
    uint32_t len;
    if (!take32(len) || !len || len > 750 || len > input.size() - pos) return 1;
    word.assign(input.data() + pos, len);
    pos += len;
  }
  if (pos != input.size()) return 1;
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
  static_assert(sizeof(out) == 10224);
  if (write(STDOUT_FILENO, out.data(), sizeof(out)) != ssize_t(sizeof(out))) return 1;
  if (!warm) fprintf(stderr, "%lld\n", (long long)ns.count());
}
