#define _GNU_SOURCE
#include "vertical.h"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

static unsigned calls;

static __m256i load(const void *lanes) {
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

/* Filled by vertical-probe.S immediately around CALL/RET. */
struct snapshot {
    uint64_t rsp, gpr[15];
    uint32_t mxcsr;
    uint16_t x87cw, reserved;
    uint64_t slot, flags;
} before, after;

extern __m256i vertical_probe(__m256i, __m256i, __m256i, void *, uint64_t);

static void check_pages(void) {
    const size_t page = getpagesize();
    unsigned char *map = mmap(NULL, 4 * page, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (map == MAP_FAILED) { perror("mmap"); exit(1); }
    unsigned char *out = map + page;
    if (mprotect(out, 2 * page, PROT_READ | PROT_WRITE)) { perror("mprotect"); exit(1); }

    /* Distinct bytes in each result, with no stored byte equal to the guard. */
    unsigned char a[32], b[32], x[32], p[32], m[32], expected[2 * page];
    for (unsigned i = 0; i < 32; ++i) {
        a[i] = ~i;
        b[i] = 0x80;
        x[i] = 0xc0 | i;
        p[i] = (a[i] & ~x[i]) | b[i];
        m[i] = x[i] & ~a[i];
    }

    /* Both outer edges, both inner edges and all 31 interior splits. */
    size_t offsets[35] = {0, 2 * page - 32};
    for (size_t i = 0; i <= 32; ++i) offsets[i + 2] = page - i;
    enum { DF = 1 << 10, AC = 1 << 18 };
    unsigned count = 0;
    for (unsigned ac = 0; ac <= 1; ++ac) {
        for (size_t i = 0; i < sizeof offsets / sizeof *offsets; ++i) {
            size_t off = offsets[i];
            memset(out, 0xa5, 2 * page);
            memset(expected, 0xa5, sizeof expected);
            memcpy(expected + off, m, sizeof m);
            __m256i result = vertical_probe(load(a), load(b), load(x), out + off, ac * AC);
            before.flags &= DF | AC;
            after.flags &= DF | AC;
            if (memcmp(&result, p, sizeof p) || memcmp(out, expected, sizeof expected) ||
                (before.rsp & 15) || before.flags != ac * AC ||
                memcmp(&before, &after, sizeof before)) {
                fprintf(stderr, "vertical page/ABI mismatch: offset %zu, AC=%u\n", off, ac);
                exit(1);
            }
            ++count;
        }
    }
    if (munmap(map, 4 * page)) { perror("munmap"); exit(1); }
    printf("%u guarded vertical calls checked: 31 page splits, 4 edges, AC=0/1, "
           "GPRs, return slot, DF, MXCSR, x87 CW\n", count);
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
    check_pages();
    return 0;
}
