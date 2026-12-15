/* KService.Wire and KServiceABI.encode. Include after defining struct
 * device with equal-sized owner and slot arrays and a 256-word arena.
 * Call only on an in-range, trusted channel with *value = 0. A negative
 * return is fatal: never publish or reuse a suspect arena. */
struct result { uint64_t ok, value; };
extern struct result form_invoke(uint64_t, uint64_t, uint64_t, uint64_t);
extern void form_reset(uint64_t, uint64_t);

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
