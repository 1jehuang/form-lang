/* Single-vCPU controller. Only the trusted owner multiplexer talks to COM1.
 * Intake and publication are serialized. There is no request-provided UID,
 * slot address, register image, code pointer or physical address. */
#include "../formboot/request.h"

enum { OWNERS = 16, CUR = 60, TABLE = 64, FLAGS = 4 * OWNERS };
static volatile uint64_t *const ring = (volatile uint64_t *)0x600000;
/* Keep the staging arena in the checked caller range, separate from the
 * controller stack. The link check verifies the actual placement. */
static _Alignas(1024) struct device {
    struct account owner[OWNERS];
    uint64_t arena[256];
    struct slot slot[OWNERS];
} device;
_Static_assert(offsetof(struct device, arena) == 256, "staging layout");
#include "../formboot/dispatch.inc"
static uint64_t nonce, sequence;
extern uint64_t form_ready(uint64_t n, uint64_t displacement);
extern void resident_idle(void);

static unsigned record(unsigned i) { return TABLE + 4*i; }

static inline uint8_t in(uint16_t port) {
    uint8_t b;
    __asm__ volatile("inb %1, %0" : "=a"(b) : "d"(port) : "memory");
    return b;
}

/* The first byte of a new batch can wait for a wakeup. All other reads,
 * including the second byte of a mask and all ACK bytes, are bounded.
 * These limits count polls, not wall time. The host also enforces deadlines. */
static int read_bytes(void *dst, size_t n, int idle) {
    uint8_t *p = dst;
    while (n--) {
        for (unsigned left = 1000000;;) {
            uint8_t lsr = in(0x3fd);
            if (lsr & 0x1e) return 0;
            if (lsr & 1) break;
            if (idle) resident_idle();
            else if (!--left) return 0;
        }
        *p++ = in(0x3f8);
        idle = 0;
    }
    return 1;
}

static int write_bytes(const void *src, size_t n) {
    const uint8_t *p = src;
    while (n--) {
        for (unsigned left = 1000000;;) {
            uint8_t lsr = in(0x3fd);
            if (lsr & 0x1e) return 0;
            if (lsr & 0x20) break;
            if (!--left) return 0;
        }
        __asm__ volatile("outb %0, %1" : : "a"(*p++), "d"((uint16_t)0x3f8) : "memory");
    }
    return 1;
}

#define READ(x) read_bytes(&(x), sizeof(x), 0)
#define WRITE(x) write_bytes(&(x), sizeof(x))

/* Serialize fields rather than a padded structure. The ticket correlates
 * the reply to this boot and this exact dispatch, even on rejection. */
static int deliver(uint8_t owner) {
    struct slot *p = &device.slot[owner];
    struct account *a = &device.owner[owner];
    uint8_t value = 0;
    if (sequence == UINT64_MAX) return 0;
    int result = dispatch(&device, owner, &value);
    if (result < 0) return 0;
    volatile uint8_t *slot = (volatile uint8_t *)p;
    for (size_t k = 0; k < sizeof *p; ++k) slot[k] = 0;
    uint8_t tag = (uint8_t)result;
    ++sequence;
    if (!WRITE(nonce) || !WRITE(sequence) || !WRITE(owner) || !WRITE(tag) ||
        !WRITE(value) || !WRITE(a->epoch) || !WRITE(a->fuel)) return 0;
    uint64_t session, serial;
    uint8_t lane;
    return READ(session) && session == nonce && READ(serial) && serial == sequence &&
           READ(lane) && lane == owner;
}

static int batch(uint16_t mask) {
    for (unsigned i = 0; i < OWNERS; ++i) {
        if (!(mask & (1u << i))) continue;
        struct slot *p = &device.slot[i];
        if (p->tag != EMPTY || !READ(p->lo) || !READ(p->hi)) return 0;
        size_t n = p->lo + 256u * p->hi;
        if (n > sizeof p->data || !read_bytes(p->data, n, 0)) return 0;
        p->tag = PACKET;
        ring[record(i) + FLAGS] = 1;
    }
    /* The generated KReady body owns selection. Cross-check its memory
     * result against the outstanding set before indexing any tenant data. */
    while (mask) {
        if (form_ready(OWNERS, FLAGS) != 1) return 0;
        uint64_t r = ring[CUR];
        if (r < TABLE || r >= TABLE + 4*OWNERS || r % 4) return 0;
        unsigned i = (r - TABLE) / 4;
        if (!(mask & (1u << i)) || ring[r + FLAGS] != 1) return 0;
        ring[r + FLAGS] = 0;
        mask &= ~(1u << i);
        if (!deliver(i)) return 0;
    }
    return form_ready(OWNERS, FLAGS) == 0 && write_bytes("NEXT", 4) && WRITE(sequence);
}

int resident_main(void) {
    for (unsigned i = 0; i < 512; ++i) ring[i] = 0;
    ring[CUR] = record(OWNERS-1);
    for (unsigned i = 0; i < OWNERS; ++i) ring[record(i)+3] = record((i+1) % OWNERS);
    uint16_t enabled;
    if (!write_bytes("FORM16\n", 7) || !READ(nonce) || !nonce || !READ(enabled) || !enabled) return 0;
    for (unsigned i = 0; i < OWNERS; ++i) {
        if (!(enabled & (1u << i))) continue;
        if (!READ(device.owner[i].epoch) || !READ(device.owner[i].fuel)) return 0;
    }
    if (!write_bytes("READY", 5) || !WRITE(nonce)) return 0;
    for (;;) {
        uint16_t mask;
        if (!read_bytes(&mask, sizeof mask, 1) || (mask & ~enabled)) return 0;
        if (!mask) return write_bytes("DONE", 4) && WRITE(sequence);
        if (!batch(mask)) return 0;
    }
}
