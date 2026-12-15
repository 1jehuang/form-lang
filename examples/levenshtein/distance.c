#include "vertical.h"
#include <stdint.h>
#include <stdio.h>
#include <string.h>

/* One Myers stream uses the low lane. The other lanes get (a, b, x) = (0, 0, 0). */
static __m256i low_lane(uint64_t bits) {
    return _mm256_set_epi64x(0, 0, 0, bits);
}

static size_t distance(const char *pattern, size_t m, const char *text, size_t n) {
    if (!m) return n;
    uint64_t masks[256] = {0};
    for (size_t i = 0; i < m; ++i)
        masks[(unsigned char)pattern[i]] |= UINT64_C(1) << i;

    const uint64_t last = UINT64_C(1) << (m - 1);
    uint64_t pv = UINT64_MAX, mv = 0;
    size_t score = m;
    for (size_t j = 0; j < n; ++j) {
        uint64_t eq = masks[(unsigned char)text[j]];
        uint64_t x = eq | mv;
        uint64_t xh = (((eq & pv) + pv) ^ pv) | eq;
        uint64_t ph = mv | ~(xh | pv);
        uint64_t mh = pv & xh;
        score += (ph & last) != 0;
        score -= (mh & last) != 0;

        /* Shift in the top-row insertion. PH and MH stay disjoint. */
        ph = (ph << 1) | 1;
        mh <<= 1;
        __m256i negative;
        __m256i positive = form_vertical(low_lane(~ph), low_lane(mh),
                                         low_lane(x), &negative);
        pv = _mm256_extract_epi64(positive, 0);
        mv = _mm256_extract_epi64(negative, 0);
    }
    return score;
}

int main(int argc, char **argv) {
    if (argc != 3) {
        fprintf(stderr, "usage: %s STRING STRING\n", argv[0]);
        return 2;
    }
    size_t m = strlen(argv[1]), n = strlen(argv[2]);
    if (m > 64 && n > 64) {
        fputs("the shorter string must be at most 64 bytes\n", stderr);
        return 2;
    }
    size_t result = m <= n ? distance(argv[1], m, argv[2], n)
                           : distance(argv[2], n, argv[1], m);
    printf("%zu\n", result);
    return 0;
}
