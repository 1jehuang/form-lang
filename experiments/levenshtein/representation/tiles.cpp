// Standalone experiment: multiple byte transitions via ternary DP boundaries.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;

int reference(const string& a, const string& b) {
    vector<int> d(a.size()+1);
    iota(d.begin(), d.end(), 0);
    for (char y : b) {
        int diag = d[0]++;
        for (size_t i = 1; i <= a.size(); ++i) {
            int old = d[i];
            d[i] = min(diag + (a[i-1] != y), 1 + min(old, d[i-1]));
            diag = old;
        }
    }
    return d.back();
}

// One trit per unit step along an edge: 0 for -1, 1 for 0, 2 for +1.
constexpr int radix(int n) { return n ? 3*radix(n-1) : 1; }

template<int B> struct Tiles {
    static_assert(B >= 2 && B <= 8);
    static constexpr int R = radix(B);
    struct Entry { uint64_t mask = 0; int edges = -1, result = 0; };
    static constexpr unsigned bits = 18;
    static_assert(sizeof(Entry) == 16);
    vector<Entry> cache = vector<Entry>(1u << bits);
    uint64_t tiles = 0, misses = 0;

    // The corner distance is an additive constant, so take it to be zero.
    static int transition(int top, int left, uint64_t equal) {
        int d[B+1][B+1] = {};
        for (int i = 1; i <= B; ++i) {
            d[0][i] = d[0][i-1] + top%3 - 1;
            d[i][0] = d[i-1][0] + left%3 - 1;
            top /= 3;
            left /= 3;
        }
        for (int j = 1; j <= B; ++j)
            for (int i = 1; i <= B; ++i) {
                d[j][i] = min(1 + min(d[j-1][i], d[j][i-1]),
                              d[j-1][i-1] + int(!(equal & 1)));
                equal >>= 1;
            }
        int bottom = 0, right = 0;
        for (int i = B; i >= 1; --i) {
            bottom = 3*bottom + 1 + d[B][i] - d[B][i-1];
            right = 3*right + 1 + d[i][B] - d[i-1][B];
        }
        return bottom + R*right;
    }

    int distance(const string& a, const string& b) {
        // Process b's first partial strip with ordinary DP.
        const size_t fringe = b.size()%B;
        vector<int> top((a.size()+B-1)/B, R-1);
        if (fringe) {
            int d[B] = {};
            iota(d, d+fringe+1, 0);
            for (size_t i = 0; i < a.size(); ++i) {
                int old = d[fringe], diag = d[0]++;
                for (size_t j = 1; j <= fringe; ++j) {
                    int next = d[j];
                    d[j] = min(1 + min(next,d[j-1]), diag + (a[i] != b[j-1]));
                    diag = next;
                }
                top[i/B] += (d[fringe]-old-1)*radix(i%B);
            }
        }
        for (size_t j = fringe; j < b.size(); j += B) {
            int left = R-1;
            for (size_t i = 0; i < a.size(); i += B) {
                // Missing columns use mismatches. Discard their final deltas.
                uint64_t equal = 0;
                for (int y = 0; y < B; ++y)
                    for (int x = 0; x < B; ++x)
                        if (i+x < a.size() && a[i+x] == b[j+y])
                            equal |= uint64_t(1) << (y*B+x);
                int edges = top[i/B] + R*left;
                // Wider tiles need more than 64 key bits. Always check both fields.
                uint64_t key = equal ^ (uint64_t(edges) * 0xd6e8feb86659fd93ULL);
                auto& slot = cache[(key*0x9e3779b97f4a7c15ULL) >> (64-bits)];
                ++tiles;
                if (slot.mask != equal || slot.edges != edges) {
                    ++misses;
                    slot = {equal, edges, transition(top[i/B], left, equal)};
                }
                top[i/B] = slot.result%R;
                left = slot.result/R;
            }
        }
        int result = b.size();
        for (size_t i = 0; i < a.size(); ++i) {
            result += top[i/B]%3 - 1;
            top[i/B] /= 3;
        }
        return result;
    }
};

using Words = vector<string>;
template<int B> void measure(const Words& w, const vector<int>& expected) {
    Tiles<B> t;
    size_t k = 0;
    for (size_t j = 1; j < w.size(); ++j)
        for (size_t i = 0; i < j; ++i)
            if (t.distance(w[i],w[j]) != expected[k++])
                throw runtime_error("distance mismatch");
    cout << B << " tiles=" << t.tiles << " misses=" << t.misses << '\n';
}

void run(Words w) {
    stable_sort(w.begin(),w.end(),[](auto& x, auto& y){ return x.size()<y.size(); });
    vector<int> ref;
    uint64_t steps = 0, cells = 0;
    for (size_t j = 1; j < w.size(); ++j)
        for (size_t i = 0; i < j; ++i) {
            cells += w[i].size()*w[j].size();
            steps += ((w[i].size()+63)/64)*w[j].size();
            ref.push_back(reference(w[i],w[j]));
        }
    cout << "pairs=" << ref.size() << " cells=" << cells << " scalar64=" << steps << '\n';
    measure<2>(w,ref);
    measure<3>(w,ref);
    measure<4>(w,ref);
    measure<5>(w,ref);
    measure<6>(w,ref);
    measure<7>(w,ref);
    measure<8>(w,ref);
}

int main(int argc, char** argv) {
    mt19937 rng(17);
    Words check;
    for (int n = 0; n <= 70; ++n) {
        string s(n,0);
        for (char& c : s) c = char(rng()%(n%2 ? 2 : 256));
        check.push_back(s);
    }
    run(check);
    for (int k = 1; k < argc; ++k) {
        ifstream in(argv[k]);
        if (!in) throw runtime_error(argv[k]);
        Words w;
        for (string s; in >> s; )
            if (s.find_first_not_of(s[0]) != string::npos) w.push_back(s);
        cout << argv[k] << '\n';
        run(w);
    }
}
