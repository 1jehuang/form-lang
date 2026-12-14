#include "mailbox.h"

/* One run per boot, with private zero-initialized storage. */
static struct device d;

#define CHECK(test) do { if (!(test)) return 0; } while (0)

static int finish(unsigned i, uint8_t tag, uint8_t value,
                  uint64_t epoch, uint64_t fuel) {
    const struct slot *s = &d.slot[i];
    uint64_t old = d.credit[i];
    uint64_t global = d.global;
    CHECK(service(&d) == 1);
    CHECK(d.turn == (i ^ 1) && d.global == global - 1 && d.credit[i] == old - 1);
    CHECK(d.owner[i].epoch == epoch && d.owner[i].fuel == fuel);
    for (size_t k = 0; k < 256; ++k) CHECK(!d.arena[k]);

    /* Neither a stale acknowledgement nor a busy offer may displace a reply. */
    CHECK(release(&d, i, old) == 0);
    CHECK(offer(&d, i, NULL, 269) == 0);
    CHECK(s->tag == READY && s->lo == 2 && !s->hi);
    CHECK(s->data[0] == tag && s->data[1] == value);
    for (size_t k = 2; k < sizeof s->data; ++k) CHECK(!s->data[k]);
    CHECK(release(&d, i, old - 1) == 1);
    CHECK(s->tag == EMPTY && !s->lo && !s->hi);
    for (size_t k = 0; k < sizeof s->data; ++k) CHECK(!s->data[k]);
    return 1;
}

int boot_cases(void) {
    static const uint8_t inc[] = { [9] = 41, [10] = 1, [12] = 1 };
    static const uint8_t dec[] = { [10] = 1, [12] = 2 };
    static const uint8_t invalid[268] = { [0] = 1, [11] = 1, [267] = 255 };
    static const uint8_t reuse[] = { [0] = 2, [9] = 41, [10] = 1, [12] = 1 };
    static const uint8_t cancel[] = { [0] = 1, [8] = 1, [10] = 1, [12] = 1 };
    d.global = 9;
    d.credit[0] = 5;
    d.credit[1] = 4;
    d.owner[0].fuel = 258;
    d.owner[1].fuel = 2;

    CHECK(offer(&d, 0, inc, sizeof inc) == 1);
    CHECK(offer(&d, 1, dec, sizeof dec) == 1);
    CHECK(offer(&d, 0, dec, sizeof dec) == 0);
    CHECK(finish(0, RESULT, 42, 1, 257));
    CHECK(finish(1, RESULT, 255, 1, 1));

    /* Replay on channel zero and a truncated, current-epoch packet on one. */
    CHECK(offer(&d, 0, inc, sizeof inc) == 1);
    CHECK(offer(&d, 1, cancel, sizeof cancel - 1) == 1);
    CHECK(finish(0, REJECTED, 0, 1, 257));
    CHECK(finish(1, REJECTED, 0, 1, 1));

    /* Invalid final opcode consumes the full program budget before reuse. */
    CHECK(offer(&d, 0, invalid, sizeof invalid) == 1);
    CHECK(finish(0, INVALID, 0, 2, 1));
    CHECK(offer(&d, 0, reuse, sizeof reuse) == 1);
    CHECK(finish(0, RESULT, 42, 3, 0));
    CHECK(offer(&d, 1, cancel, sizeof cancel) == 1);
    CHECK(finish(1, CANCELLED, 0, 2, 1));

    CHECK(offer(&d, 0, NULL, 269) == 1);
    CHECK(offer(&d, 1, NULL, SIZE_MAX) == 1);
    CHECK(d.slot[0].tag == OVERFLOW && d.slot[1].tag == OVERFLOW);
    CHECK(finish(0, REJECTED, 0, 3, 0));
    CHECK(finish(1, REJECTED, 0, 2, 1));
    return !d.global && !d.credit[0] && !d.credit[1] && service(&d) == 0;
}
