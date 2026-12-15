#define _GNU_SOURCE
#include <inttypes.h>
#include <sched.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <reference.h>

typedef uint64_t word;
typedef struct { word ok, value; } result;
extern result form_invoke(word, word, word, word);
extern void form_reset(word, word);

enum { PROGRAM = 256, ARENA = 1024, CALLS = 4096, SAMPLES = 51 };
static const word guard = UINT64_C(0xdeadbeefcafef00d);

static void require(int ok, const char *message) {
    if (!ok) {
        fprintf(stderr, "%s\n", message);
        exit(EXIT_FAILURE);
    }
}

static word now(void) {
    struct timespec t;
    require(clock_gettime(CLOCK_MONOTONIC_RAW, &t) == 0, "clock unavailable");
    return (word)t.tv_sec * 1000000000 + t.tv_nsec;
}

static word elapsed(word start) {
    word end = now();
    require(end > start, "nonpositive duration");
    return end - start;
}

static word invoke_batch(void) {
    // 64 repetitions of increment, nop, decrement, increment: 224 + 64 mod 256.
    static const word ops[] = {1, 0, 2, 1};
    word buf[PROGRAM + 2];
    buf[0] = buf[PROGRAM + 1] = guard;
    for (int i = 0; i < PROGRAM; ++i) buf[i + 1] = ops[i % 4];
    word base = (uintptr_t)&buf[1] / sizeof(word);
    word bad = 0;
    word start = now();
    for (int i = 0; i < CALLS; ++i) {
        result r = form_invoke(224, base, PROGRAM, PROGRAM);
        bad |= (r.ok ^ 1) | (r.value ^ 32);
    }
    word ns = elapsed(start);
    require(!bad, "wrong invocation result");
    require(buf[0] == guard && buf[PROGRAM + 1] == guard, "invoke guard changed");
    for (int i = 0; i < PROGRAM; ++i) require(buf[i + 1] == ops[i % 4], "program changed");
    return ns;
}

static word reset_batch(void) {
    // Dirty once per batch. Subsequent calls scrub the same hot, zeroed arena.
    word buf[ARENA + 2];
    for (int i = 0; i < ARENA + 2; ++i) buf[i] = guard;
    word base = (uintptr_t)&buf[1] / sizeof(word);
    word start = now();
    for (int i = 0; i < CALLS; ++i) form_reset(base, ARENA);
    word ns = elapsed(start);
    require(buf[0] == guard && buf[ARENA + 1] == guard, "reset guard changed");
    for (int i = 1; i <= ARENA; ++i) require(buf[i] == 0, "incomplete wipe");
    return ns;
}

static void print_batches(const word *samples) {
    for (int i = 0; i < SAMPLES; ++i) printf("%s%" PRIu64, i ? "," : "", samples[i]);
}

int main(void) {
    require(!memcmp((const void *)form_invoke, expected_form_invoke, sizeof expected_form_invoke)
         && !memcmp((const void *)form_reset, expected_form_reset, sizeof expected_form_reset),
            "linked code differs from SERVICE");
    cpu_set_t set;
    CPU_ZERO(&set);
    CPU_SET(0, &set);
    require(sched_setaffinity(0, sizeof set, &set) == 0, "cannot pin CPU 0");
    word invoke[SAMPLES], reset[SAMPLES];
    invoke_batch();
    reset_batch();
    for (int i = 0; i < SAMPLES; ++i) {
        invoke[i] = invoke_batch();
        reset[i] = reset_batch();
    }
    printf("{\"cpu\":0,\"iterations\":%d,\"invoke256\":[", CALLS);
    print_batches(invoke);
    printf("],\"reset1024\":[");
    print_batches(reset);
    puts("]}");
    return 0;
}
