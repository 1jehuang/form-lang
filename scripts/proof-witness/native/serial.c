#include "mailbox.h"

/* Single trusted COM1 source, not a multiplexed or authenticated transport.
 * A line error, incomplete transfer or stale acknowledgement is terminal.
 * The poll limit is an instruction-work bound, NOT a wall-clock deadline. */
static struct device d;
static uint8_t packet[268];

static int transfer(uint8_t *b, int send) {
    const uint16_t line = 0x3fd, data = 0x3f8;
    for (unsigned left = 1000000; left; --left) {
        uint8_t status;
        __asm__ volatile("inb %1,%0" : "=a"(status) : "d"(line));
        if (status & 0x1e) return 0;
        if (!(status & (send ? 0x20 : 1))) continue;
        if (send) {
            __asm__ volatile("outb %0,%1" : : "a"(*b), "d"(data));
        } else {
            __asm__ volatile("inb %1,%0" : "=a"(*b) : "d"(data));
        }
        return 1;
    }
    return 0;
}

static int send_byte(uint8_t b) { return transfer(&b,1); }

static int run_window(void) {
    d.global = d.credit[0] = 6;
    d.owner[0].fuel = 512;
    for (const char *p = "MAIL\n"; *p; ++p) if (!send_byte((uint8_t)*p)) return 0;
    while (d.global) {
        uint8_t lo, hi, ack;
        if (!transfer(&lo,0) || !transfer(&hi,0)) return 0;
        size_t n = lo + 256u*hi;
        if (n > sizeof packet) return 0;
        for (size_t j = 0; j < n; ++j) if (!transfer(&packet[j],0)) return 0;
        if (offer(&d,0,packet,n) != 1) return 0;
        for (size_t j = 0; j < n; ++j) ((volatile uint8_t *)packet)[j] = 0;
        if (service(&d) != 1 || d.slot[0].tag != READY) return 0;
        if (!send_byte(d.slot[0].data[0]) || !send_byte(d.slot[0].data[1]) ||
            !send_byte((uint8_t)d.credit[0])) return 0;
        if (!transfer(&ack,0) || !release(&d,0,ack)) return 0;
    }
    return 1;
}

/* No resumption or refund on protocol failure. Erase the partial receive
 * buffer and volatile account/slot storage on both normal and error returns.
 * This does not erase the supervisor stack or cover asynchronous failures. */
int serial_cases(void) {
    int completed = run_window();
    volatile unsigned char *storage = (volatile unsigned char *)&d;
    for (size_t i = 0; i < sizeof packet; ++i) ((volatile uint8_t *)packet)[i] = 0;
    for (size_t i = 0; i < sizeof d; ++i) storage[i] = 0;
    return completed;
}
