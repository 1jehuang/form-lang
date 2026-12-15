#include "vertical.h"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static unsigned calls;

static __m256i load(const uint64_t lanes[4]) {
    __m256i value;
    memcpy(&value, lanes, sizeof value);
    return value;
}

static void check(const uint64_t a[4], const uint64_t b[4], const uint64_t x[4]) {
    uint64_t p[4], m[4];
    for (unsigned i = 0; i < 4; ++i) {
        p[i] = ~(x[i] | ~a[i]) | b[i];
        m[i] = x[i] & ~a[i];
    }

    /* At least 32 guard bytes on each side, even for split-line stores. */
    _Alignas(64) unsigned char out[128];
    unsigned char expected[sizeof out];
    for (unsigned offset = 32; offset < 64; ++offset) {
        memset(out, 0xa5, sizeof out);
        memcpy(expected, out, sizeof out);
        memcpy(expected + offset, m, sizeof m);
        __m256i result = form_vertical(load(a), load(b), load(x), out + offset);
        ++calls;
        if (memcmp(&result, p, sizeof p) || memcmp(out, expected, sizeof out)) {
            fprintf(stderr, "vertical mismatch at call %u, offset %u\n", calls, offset);
            exit(1);
        }
    }
}

static uint64_t random64(void) {
    static uint64_t state = UINT64_C(0x31e57b298cd46af0);
    state ^= state << 13;
    state ^= state >> 7;
    state ^= state << 17;
    return state;
}

int main(void) {
    uint64_t a[4], b[4], x[4];
    /* All six legal (a, b, x) triples repeated across every bit. */
    for (int av = 0; av <= 1; ++av) {
        memset(a, -av, sizeof a);
        for (int bv = 0; bv <= av; ++bv) {
            memset(b, -bv, sizeof b);
            for (int xv = 0; xv <= 1; ++xv) {
                memset(x, -xv, sizeof x);
                check(a, b, x);
            }
        }
    }
    for (unsigned i = 0; i < 64; ++i) {
        uint64_t bit = UINT64_C(1) << i;
        check((uint64_t[]){bit, ~bit, bit, ~bit},
              (uint64_t[]){bit, 0, 0, ~bit},
              (uint64_t[]){~bit, bit, bit, ~bit});
    }
    for (unsigned trial = 0; trial < 4096; ++trial) {
        for (unsigned i = 0; i < 4; ++i) {
            a[i] = random64();
            b[i] = random64() & a[i];
            x[i] = random64();
        }
        check(a, b, x);
    }
    printf("%u vertical calls checked across all 32 alignments\n", calls);
    return 0;
}
