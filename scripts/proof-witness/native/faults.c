/* Standalone negative tests. Link with mailbox.c, never the real guest. */
#include "mailbox.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define CHECK(test) do { if (!(test)) { \
    fprintf(stderr, "%s:%d: %s failed\n", __FILE__, __LINE__, #test); \
    exit(EXIT_FAILURE); \
} } while (0)

static struct device d;
static const uint8_t packet[] = { [9] = 7, [10] = 1, [12] = 42 };
static unsigned calls, resets;
static int short_reset;

/* Match the guest declarations in formboot/dispatch.inc. */
struct result { uint64_t ok, value; };
static struct result reply;

struct result form_invoke(uint64_t op, uint64_t base, uint64_t len, uint64_t fuel) {
    CHECK(base == (uintptr_t)d.arena / 8);
    CHECK(op == 7 && len == 1 && fuel == 1 && d.arena[0] == 42);
    ++calls;
    d.arena[255] = 1; /* Detect a reset that misses even the last word. */
    return reply;
}

void form_reset(uint64_t base, uint64_t words) {
    CHECK(base == (uintptr_t)d.arena / 8 && words == 256);
    CHECK(++resets == calls);
    memset(d.arena, 0, sizeof d.arena - (short_reset ? sizeof d.arena[0] : 0));
}

static void start(struct result result, int fail_reset) {
    d = (struct device){ .global = 2, .credit = {2, 0}, .owner = {{.fuel = 2}} };
    calls = resets = 0;
    reply = result;
    short_reset = fail_reset;
    CHECK(offer(&d, 0, packet, sizeof packet) == 1);
}

static void fatal(struct result result, int fail_reset) {
    start(result, fail_reset);
    CHECK(service(&d) == -1);
    CHECK(calls == 1 && resets == 1);
    CHECK(d.arena[255] == (uint64_t)fail_reset);
    CHECK(d.slot[0].tag != READY && d.slot[1].tag != READY);
    /* Fatal is a caller stop obligation, not a latched device state. */
}

static void replay(struct result result, uint8_t tag) {
    start(result, 0);
    CHECK(service(&d) == 1);
    CHECK(d.slot[0].tag == READY && d.slot[0].data[0] == tag);
    CHECK(d.slot[0].data[1] == result.value);
    CHECK(calls == 1 && resets == 1);
    CHECK(d.owner[0].epoch == 1 && d.owner[0].fuel == 1);
    CHECK(release(&d, 0, 1) == 1);
    /* Enough credit and fuel for another invocation, but epoch zero is stale. */
    CHECK(offer(&d, 0, packet, sizeof packet) == 1);
    CHECK(service(&d) == 1);
    CHECK(d.slot[0].tag == READY && d.slot[0].data[0] == REJECTED);
    CHECK(calls == 1 && resets == 1);
    CHECK(d.owner[0].epoch == 1 && d.owner[0].fuel == 1);
}

int main(void) {
    fatal((struct result){0, 1}, 0);
    fatal((struct result){2, 0}, 0);
    fatal((struct result){1, 256}, 0);
    fatal((struct result){1, 42}, 1);
    fatal((struct result){0, 0}, 1);
    replay((struct result){1, 255}, RESULT);
    replay((struct result){0, 0}, INVALID);
    puts("mailbox faults: ok");
    return 0;
}
