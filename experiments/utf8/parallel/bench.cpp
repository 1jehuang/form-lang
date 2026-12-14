#include "simdutf.h"
#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <omp.h>
#include <random>
#include <string>

extern "C" bool form_utf8(const char *, size_t);
using Fn = bool (*)(const char *, size_t);
static bool baseline(const char *p, size_t n) { return simdutf::validate_utf8(p, n); }

// Mirrors Split.shards. A malformed continuation run may swallow multiple
// nominal cuts. Never go backwards or rescan it, even for all-0x80 input.
static bool validate(Fn fn, const std::string &s, int workers) {
    if (workers == 1) return fn(s.data(), s.size());
    size_t cut[9] = {};
    for (int i = 1; i < workers; ++i) {
        size_t pos = std::max(cut[i-1], (s.size() / workers) * i);
        while (pos < s.size() && (s[pos] & 0xc0) == 0x80) ++pos;
        cut[i] = pos;
    }
    cut[workers] = s.size();
    int ok = 1;
    #pragma omp parallel for schedule(static,1) num_threads(workers) reduction(&:ok)
    for (int i = 0; i < workers; ++i)
        ok &= fn(s.data() + cut[i], cut[i+1] - cut[i]);
    return ok;
}

static std::string corpus(const std::string &unit, size_t n) {
    std::string s;
    s.reserve(n);
    while (s.size() + unit.size() <= n) s += unit;
    s.resize(n, ' ');
    return s;
}

static void test(int workers) {
    int cases = 0;
    auto check = [&](const std::string &s) {
        ++cases;
        bool expected = baseline(s.data(), s.size());
        if (validate(form_utf8, s, workers) != expected || validate(baseline, s, workers) != expected) {
            fprintf(stderr, "mismatch workers=%d case=%d n=%zu\n", workers, cases, s.size());
            exit(1);
        }
    };
    for (size_t n = 0; n <= 256; ++n) {
        check(std::string(n, '\x80'));
        check(corpus("é🙂漢x", n));
    }
    for (int i = 1; i < workers; ++i) {
        for (std::string scalar : {"é", "漢", "🙂", "\xf4\x8f\xbf\xbf"}) {
            for (size_t j = 0; j <= scalar.size(); ++j) {
                std::string s(257 * workers, 'a');
                size_t start = 257 * i - j;
                s.replace(start, scalar.size(), scalar);
                check(s);
                for (char bad : {'x', '\x80', '\xc0', '\xed', '\xf5', '\xff'}) {
                    auto t = s;
                    t[257 * i] = bad;
                    check(t);
                }
            }
        }
    }
    std::mt19937 rng(1234);
    for (int i = 0; i < 2000; ++i) {
        auto s = corpus("aé漢🙂", 1 + rng()%4096);
        s[rng()%s.size()] = char(rng());
        check(s);
    }
    printf("%d workers: %d differential cases passed\n", workers, cases);
}

static void measure(const char *label, const std::string &s, int workers) {
    using Clock = std::chrono::steady_clock;
    Fn fn[] = {form_utf8, baseline};
    double rate[2][10];
    int reps = (64 << 20) / s.size();
    for (auto f : fn) if (!validate(f, s, workers)) abort();
    for (int i = 0; i < 10; ++i) for (int j : {0, 1}) {
        int k = (i + j) % 2;
        auto start = Clock::now();
        for (int r = 0; r < reps; ++r) if (!validate(fn[k], s, workers)) abort();
        double ns = std::chrono::duration<double, std::nano>(Clock::now() - start).count();
        rate[k][i] = reps * s.size() / ns;
    }
    for (auto &v : rate) std::sort(v, v+10);
    auto median = [&](int k) { return (rate[k][4] + rate[k][5]) / 2; };
    printf("%6zu %7d %-8s %7.2f %7.2f %5.2fx\n", s.size() >> 20, workers, label,
           median(0), median(1), median(0)/median(1));
}

int main(int argc, char **argv) {
    omp_set_dynamic(0);
    printf("simdutf: %s\n", std::string(simdutf::get_active_implementation()->name()).c_str());
    for (int w : {1, 2, 4, 8}) {
        #pragma omp parallel num_threads(w)
        if (omp_get_num_threads() != w) abort();
        test(w);
    }
    if (argc == 1) return 0;
    if (argc != 2 || std::string(argv[1]) != "--bench") return 2;
    puts("   MiB workers workload    Form simdutf ratio (median GB/s)");
    for (size_t n : {1 << 20, 32 << 20}) for (int w : {1, 2, 4, 8}) {
        measure("ASCII", corpus("The quick brown fox. ", n), w);
        measure("CJK", corpus("你好世界こんにちは", n), w);
        measure("Mixed", corpus("Hello κόσμε 世界 🙂 नमस्ते! ", n), w);
        measure("Sparse", corpus("é" + std::string(4094, 'x'), n), w);
    }
}
