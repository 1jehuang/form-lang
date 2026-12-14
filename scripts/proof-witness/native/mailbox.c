#include "mailbox.h"

/* Same SysV object interface as scripts/serverless/emit.lean. */
struct result { uint64_t ok, value; };
extern struct result form_invoke(uint64_t, uint64_t, uint64_t, uint64_t);
extern void form_reset(uint64_t, uint64_t);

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

static int dispatch(struct device *d, unsigned i, uint8_t *value) {
    const struct slot *s = &d->slot[i];
    const uint8_t *p = s->data;
    size_t n = s->lo + 256u * s->hi;
    if (s->tag != PACKET || n < 12 || n > sizeof s->data) return REJECTED;
    size_t len = p[10] + 256u * p[11];
    if (len != n - 12 || p[8] > 1) return REJECTED;
    uint64_t epoch = 0;
    for (unsigned k = 0; k < 8; ++k) epoch |= (uint64_t)p[k] << (8*k);
    struct account *a = &d->owner[i];
    if (epoch == UINT64_MAX || epoch != a->epoch) return REJECTED;
    if (p[8]) {
        ++a->epoch;
        return CANCELLED;
    }
    if (len > a->fuel) return REJECTED;
    ++a->epoch;
    a->fuel -= len;
    for (size_t k = 0; k < len; ++k) d->arena[k] = p[12+k];
    uint64_t base = (uintptr_t)d->arena / 8;
    struct result r = form_invoke(p[9], base, len, len);
    form_reset(base, 256);
    for (size_t k = 0; k < 256; ++k) if (d->arena[k]) return -1;
    if (!r.ok && !r.value) return INVALID;
    if (r.ok != 1 || r.value > 255) return -1;
    *value = (uint8_t)r.value;
    return RESULT;
}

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
