#ifndef XPS_PAD_PORT_H
#define XPS_PAD_PORT_H
/* Guest test fixture ONLY. The entire page is ordinary private RAM. A fake
 * controller consumes one actual DATA_CMD store between consecutive calls.
 * The last two words of the page are the oracle's cursors, not registers. */
extern uint64_t ppStep(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)
    __asm__("fk_6_ppStep");

static void ppInit(uint64_t *d, uint32_t *bar, uint64_t epoch) {
    memset(d,0,128);
    memset(bar,0,4096);
    d[1] = epoch;
    d[2] = (uintptr_t)bar;
    d[3] = 4096;
    d[4] = 0x2c;
    d[5] = 2;
    d[6] = 96;
    d[7] = 160;
    d[8] = 0x10012;
    d[9] = 1000000;
    bar[0xfc/4] = 0x44570140;
    bar[0xf8/4] = 0x3131312a;
    bar[0xf4/4] = 0x0f0fca;
    bar[0x70/4] = 6;
}

/* Call just before each ppStep for one serialized transaction. The oracle
 * computes the next command from the expected wire bytes, not the generated
 * batch or PadBus cursors. Use single-byte arrivals to make data order
 * visible even with an ordinary RAM word standing in for the FIFO port. */
static int ppFeed(uint64_t *d, uint64_t bus, uint32_t *bar,
                  const uint8_t *wr, unsigned nw, const uint8_t *rd, unsigned nr) {
    uint64_t *s = (uint64_t *)(uintptr_t)bus;
    unsigned posted = bar[1022], received = bar[1023];
    uint64_t phase = d[0];
    if (nw > 64 || nr > 4096 || (!nw && !nr) || (nw && !wr) || (nr && !rd) ||
        s[5] != nw || s[6] != nr) return __LINE__;
    if (!phase) posted = received = 0;
    if (phase == 3 || phase == 5) {
        if (d[14]) {
            if (posted >= nw+nr) return __LINE__;
            uint32_t cmd = posted < nw ? wr[posted] : 0x100;
            if (nw && posted == nw) cmd |= 0x400;
            if (++posted == nw+nr) cmd |= 0x200;
            if (bar[0x10/4] != cmd) return __LINE__;
        }
        if (phase == 3 && s[2]+s[3] != posted) return __LINE__;
    }
    if (phase <= 5 && (received > nr || s[4] != received ||
        (received && ((uint8_t *)s)[207+received] != rd[received-1]))) return __LINE__;
    if (phase == 4 && (posted != nw+nr || received != nr)) return __LINE__;
    bar[0x10/4] = 0xdeadbeef;
    bar[0x74/4] = bar[0x78/4] = 0;
    bar[0x70/4] = 6;
    bar[0x34/4] = 0x10;
    bar[0x9c/4] = bar[0x6c/4] & 1;
    if (phase == 3 || phase == 5) {
        if (phase == 3 && posted > nw+received) {
            if (received >= nr) return __LINE__;
            bar[0x10/4] = 0x800 | rd[received++];
            bar[0x78/4] = 1;
            bar[0x34/4] |= 4;
            bar[0x70/4] |= 8;
        }
        /* Unlike hardware, RAM cannot decrement RXFLR on a pop. Delay
         * STOP until the next poll so ppStop can observe the empty FIFO. */
        if (posted == nw+nr && received == nr && !bar[0x78/4]) bar[0x34/4] |= 0x200;
        else if (posted) bar[0x70/4] |= 0x21;
    }
    if (phase == 6) {
        bar[0x6c/4] = 1;
        bar[0x34/4] = 0x40;
        bar[0x80/4] = 0x10000;
    }
    bar[1022] = posted;
    bar[1023] = received;
    return 0;
}
#endif
