#include "simdutf.h"
#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <string>
#include <vector>
#include <sys/mman.h>
#include <unistd.h>

extern "C" bool form_utf8(const char *, size_t);
extern "C" bool standard_utf8(const char *, size_t);
using Byte = unsigned char;

// Independent decoder for differential checks, never timed.
bool reference(const std::string &s) {
    unsigned left = 0, cp = 0, minimum = 0;
    for (Byte b : s) {
        if (left) {
            if ((b >> 6) != 2) return false;
            cp = (cp << 6) | (b & 63);
            if (!--left && (cp < minimum || cp > 0x10ffff || (cp >> 11) == 27)) return false;
        } else if (b < 128) continue;
        else if (b < 192 || b >= 248) return false;
        else if (b < 224) { left = 1; minimum = 128; cp = b & 31; }
        else if (b < 240) { left = 2; minimum = 2048; cp = b & 15; }
        else { left = 3; minimum = 65536; cp = b & 7; }
    }
    return left == 0;
}

bool baseline(const char *p, size_t n) { return simdutf::validate_utf8(p, n); }
size_t cases = 0;
bool check(const std::string &s) {
    ++cases;
    bool ok = reference(s);
    if (form_utf8(s.data(), s.size()) != ok || standard_utf8(s.data(), s.size()) != ok || baseline(s.data(), s.size()) != ok) {
        fprintf(stderr, "Mismatch case %zu, length %zu\n", cases, s.size());
        exit(1);
    }
    return ok;
}

std::string corpus(const std::string &unit, size_t n) {
    std::string s;
    while (s.size() + unit.size() <= n) s += unit;
    s.resize(n, ' ');
    return s;
}

// Put either end directly against an inaccessible page. Exercise ASCII
// prefix transitions, all vector offsets, and unfinished final sequences.
void boundaries() {
    const size_t page = sysconf(_SC_PAGESIZE);
    auto *base = static_cast<char *>(mmap(nullptr, 3*page, PROT_NONE,
                                         MAP_PRIVATE | MAP_ANONYMOUS, -1, 0));
    if (base == MAP_FAILED || mprotect(base+page, page, PROT_READ|PROT_WRITE)) std::abort();
    for (size_t n = 0; n <= 2112; ++n) {
        std::string s(n, 'A');
        auto probe = [&]() {
            bool expected = reference(s);
            for (char *start : {base+page, base+2*page-n}) {
                std::copy(s.begin(), s.end(), start);
                ++cases;
                if (form_utf8(start, n) != expected || standard_utf8(start, n) != expected || baseline(start, n) != expected)
                    std::abort();
            }
        };
        probe();
        if (n <= 64) {
            for (size_t i=0; i<n; ++i) {
                s[i] = char(0xff); probe(); s[i] = 'A';
                for (const std::string &unit : {std::string("é"), std::string("界"), std::string("🙂")}) {
                    if (i + unit.size() > n) continue;
                    s.replace(i, unit.size(), unit); probe();
                    s.replace(i, unit.size(), unit.size(), 'A');
                }
            }
        }
        if (n >= 4) {
            s.replace(n-4, 4, "🙂"); probe();
            s.back() = char(0xff); probe();
            s.replace(n-4, 4, "a\xf0\x90\x80"); probe();
        }
    }
    munmap(base, 3*page);
}

void test() {
    boundaries();
    for (unsigned pos : {0, 29, 30, 31, 32, 63, 127, 128}) {
        std::string s(pos + 64, 'x');
        s[pos+2] = s[pos+3] = char(128);
        for (unsigned i = 0; i < 65536; ++i) {
            s[pos] = char(i >> 8); s[pos+1] = char(i);
            check(s);
        }
    }
    // Sparse-to-dense transitions, especially leads across 192-byte seams.
    for (unsigned prefix = 0; prefix < 32; ++prefix) {
        for (unsigned seam = 0; seam < 384; ++seam) {
            std::string s(1152, 'x');
            s.replace(prefix, 2, "é");
            s.replace(256+seam, 4, "🙂");
            check(s);
            for (unsigned j = 0; j < 4; ++j) {
                char &b = s[256+seam+j];
                char saved = b;
                b = 'x'; check(s); b = saved;
            }
            s.replace(256+seam, 512, corpus("α漢🙂", 512));
            check(s);
        }
    }
    std::mt19937 rng(42);
    for (int i = 0; i < 50000; ++i) {
        auto s = corpus("α漢🙂a\xed\x9f\xbf\xf4\x8f\xbf\xbf", 320);
        s.resize(rng() % 321);
        check(s);
        if (!s.empty()) { s[rng() % s.size()] = char(rng()); check(s); }
    }
}

using Fn = bool (*)(const char *, size_t);
__attribute__((noinline)) double time_batch(Fn fn, const std::string &s, bool ok) {
    using Clock = std::chrono::steady_clock;
    auto start = Clock::now();
    unsigned valid = 0;
    for (int i = 0; i < 64; ++i) valid += fn(s.data(), s.size());
    double ns = std::chrono::duration<double, std::nano>(Clock::now() - start).count();
    if (valid != 64 * ok) std::abort();
    return 64 * s.size() / ns;
}

void bench(const char *name, const std::string &s) {
    bool ok = check(s);
    std::vector<double> speeds[3];
    Fn fn[] = {form_utf8, baseline, standard_utf8};
    // Each competitor occupies each position equally, in both directions.
    for (int i = 0; i < 18; ++i) for (int j : {0,1,2}) {
        int k = (i + ((i & 1) ? 2-j : j)) % 3;
        speeds[k].push_back(time_batch(fn[k], s, ok));
    }
    for (auto &v : speeds) std::sort(v.begin(), v.end());
    auto median = [&](int k) { return (speeds[k][8]+speeds[k][9])/2; };
    printf("%-14s %8.2f %8.2f %8.2f %7.2fx\n", name, median(0), median(1), median(2),
           median(0)/median(1));
}

int main() {
    test();
    printf("%zu checks passed. simdutf backend: %s\n", cases,
           std::string(simdutf::get_active_implementation()->name()).c_str());
    constexpr size_t n = 1 << 20;
    puts("GB/s               Tuned  simdutf Standard  T/simd");
    bench("ASCII", corpus("The quick brown fox. ", n));
    bench("Latin", corpus("Café déjà vu. ", n));
    bench("CJK", corpus("你好世界こんにちは", n));
    bench("Emoji", corpus("🦊🌍🚲🙂", n));
    auto mixed = corpus("Hello κόσμε 世界 🙂 नमस्ते! ", n);
    bench("Mixed", mixed);
    bench("Sparse", corpus("é" + std::string(4094, 'x'), n));
    mixed.back() = char(255);
    bench("Invalid-last", mixed);
    return 0;
}
