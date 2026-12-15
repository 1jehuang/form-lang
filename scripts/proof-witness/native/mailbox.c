#include "mailbox.h"

static void clear(struct slot *s) {
    volatile uint8_t *p = (volatile uint8_t *)s;
    for (size_t k = 0; k < sizeof *s; ++k) p[k] = 0;
}

int offer(struct device *d, unsigned i, const uint8_t *src, size_t n) {
    if (i >= 2 || d->slot[i].tag != EMPTY) return 0;
    struct slot *s = &d->slot[i];
    if (n > sizeof s->data) {
        s->tag = OVERFLOW;
        return 1;
    }
    for (size_t k = 0; k < n; ++k) s->data[k] = src[k];
    s->lo = (uint8_t)n;
    s->hi = (uint8_t)(n >> 8);
    s->tag = PACKET;
    return 1;
}

int release(struct device *d, unsigned i, uint64_t ticket) {
    if (i >= 2 || d->slot[i].tag != READY || d->credit[i] != ticket) return 0;
    clear(&d->slot[i]);
    return 1;
}

static int eligible(const struct device *d, unsigned i) {
    uint8_t tag = d->slot[i].tag;
    return d->credit[i] && (tag == PACKET || tag == OVERFLOW);
}

#include "../../formboot/dispatch.inc"

int service(struct device *d) {
    if (d->turn > 1) return -1;
    if (!d->global) return 0;
    unsigned i = (unsigned)d->turn;
    if (!eligible(d,i)) i ^= 1;
    if (!eligible(d,i)) return 0;
    --d->global;
    --d->credit[i];
    uint8_t value = 0;
    int tag = dispatch(d,i,&value);
    if (tag < 0) return -1; /* caller must halt without publishing */
    struct slot *s = &d->slot[i];
    clear(s);
    s->lo = 2;
    s->data[0] = (uint8_t)tag;
    s->data[1] = value;
    d->turn = i ^ 1;
    s->tag = READY;
    return 1;
}
