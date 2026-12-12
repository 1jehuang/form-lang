#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <unistd.h>

extern void form_reset(uint64_t first_word, uint64_t count);

enum { WORDS = 1024, BYTES = WORDS * sizeof(uint64_t) };

static uint64_t seed(size_t i, unsigned round) {
    return round == 0 ? UINT64_MAX : (i + 1) * UINT64_C(0x9e3779b97f4a7c15) ^ round;
}

static int check(uint64_t *buf, size_t start, size_t count,
                 size_t actual_start, size_t actual_count, unsigned round) {
    for (size_t i = 0; i < WORDS; ++i) buf[i] = seed(i, round);
    form_reset((uintptr_t)(buf + actual_start) / sizeof *buf, actual_count);
    for (size_t i = 0; i < WORDS; ++i) {
        uint64_t want = start <= i && i < start + count ? 0 : seed(i, round);
        if (buf[i] != want) return 0;
    }
    return 1;
}

int main(void) {
    const long page = sysconf(_SC_PAGESIZE);
    if (page != 4096) return EXIT_FAILURE;
    char *map = mmap(NULL, BYTES + 2 * page, PROT_NONE,
                     MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (map == MAP_FAILED) { perror("mmap"); return EXIT_FAILURE; }
    uint64_t *buf = (uint64_t *)(map + page);
    if (mprotect(buf, BYTES, PROT_READ | PROT_WRITE)) {
        perror("mprotect"); return EXIT_FAILURE;
    }
    form_reset(0, 0);
    for (size_t n = 0; n <= WORDS; ++n) {
        size_t offsets[] = {0, (WORDS - n) / 2, WORDS - n};
        for (unsigned j = 0; j < 3; ++j) {
            if (!check(buf, offsets[j], n, offsets[j], n, j)) {
                fprintf(stderr, "reset mismatch: offset=%zu count=%zu\n", offsets[j], n);
                return EXIT_FAILURE;
            }
        }
    }
    if (check(buf, 0, WORDS, 0, WORDS-1, 0) ||
        check(buf, 1, WORDS-2, 1, WORDS-1, 0) ||
        check(buf, 1, WORDS-2, 2, WORDS-2, 0)) {
        fputs("oracle missed a bad range\n", stderr);
        return EXIT_FAILURE;
    }
    if (munmap(map, BYTES + 2 * page)) return EXIT_FAILURE;
    puts("form_reset: 3076 calls passed, lengths 0..1024 between guard pages, 3 bad ranges rejected");
    return 0;
}
