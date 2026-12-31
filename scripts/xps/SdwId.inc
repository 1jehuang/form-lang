/* RAM-only caller. The first route set uses public Linux SoundWire metadata,
 * not a trace. IRQ, FIFO and reply words below are all synthetic. */
extern uint64_t sdwStart(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t)
    __asm__("fk_5_sdwStart");
extern uint64_t sdwTake(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t)
    __asm__("fk_6_sdwTake");
extern uint64_t sdwScan(uint64_t, uint64_t) __asm__("fk_2_sdwScan");

struct sdwState {
    uint64_t tag, epoch, roster, book;
    uint32_t tx[6], rx[6], ping[4];
};
_Static_assert(sizeof(struct sdwState) == 96, "SoundWire state");

/* Model a single failed completion from an otherwise good prefix. Poison
 * must erase a partial binding and reject retry without issuing a new burst. */
static int sdwReject(struct sdwState st, uint64_t epoch, uint64_t tag,
                     uint64_t irq, uint64_t fifo, uint64_t ping) {
    uint64_t p = (uintptr_t)&st;
    struct sdwState before = st;
    if (sdwTake(p, epoch, tag, irq, fifo, ping) || st.tag != 255 || st.book) return 0;
    if (memcmp(st.tx, before.tx, sizeof(st.tx))) return 0;
    if (sdwTake(p, before.epoch, before.tag, 0x80000004, 6, ping)) return 0;
    return !sdwStart(p, 9, 0x1000, 0x14, 0x14) && st.tag == 255 && !st.book;
}

static int sdwRound(int alternate, unsigned uid) {
    /* Identity bytes in ascending SCP address order, not chip register IDs.
     * The lone 4245's UID is not in the alias, so exercise all 16 values. */
    const uint8_t ids[5][6] = {
        {0x30 | uid, 1, 0xfa, 0x42, 0x45, 1},
        {0x32, 1, 0xfa, 0x35, 0x57, 1}, {0x33, 1, 0xfa, 0x35, 0x57, 1},
        {0x30, 1, 0xfa, 0x35, 0x57, 1}, {0x31, 1, 0xfa, 0x35, 0x57, 1},
    };
    static const uint8_t tags[2][5] = {{6, 0x22, 0x21, 0x32, 0x31},
                                      {11, 0x2b, 0x27, 0x39, 0x33}};
    static const uint8_t order[2][5] = {{0,1,2,3,4}, {0,2,1,4,3}};
    static const uint32_t status[2][4] = {{0x1000, 0, 0x14, 0x14},
                                         {0x400000, 0, 0x404000, 0x40040}};
    const uint32_t *ping = status[alternate];
    const uint64_t epoch = UINT64_C(0x100000009), irq = 0x80000004;
    struct { uint64_t low; struct sdwState st; uint64_t high; } area;
    memset(&area, 0xa5, sizeof(area));
    struct sdwState *s = &area.st;
    s->tag = 0;
    uint64_t p = (uintptr_t)s;
    uint64_t tag = sdwStart(p, epoch, ping[0], ping[2], ping[3]);
    if (!tag || s->book || s->epoch != epoch || sdwStart(p, 1, 4, 20, 20)) return __LINE__;
    for (unsigned i = 0; i < 5; ++i) {
        if (tag != tags[alternate][i] || s->tag != tag) return __LINE__;
        const uint64_t current = ping[tag >> 4];
        if (s->ping[tag >> 4] != current) return __LINE__;
        for (unsigned j = 0; j < 6; ++j) {
            uint32_t cmd = (2u << 28) | ((tag & 15) << 24) | ((0x50 + j) << 8);
            if (s->tx[j] != cmd || s->rx[j]) return __LINE__;
            s->rx[j] = 1u | ((uint32_t)ids[order[alternate][i]][j] << 8);
        }
        if (!alternate && uid == 0) {
            if (!sdwReject(*s, epoch - 1, tag, irq, 6, current) ||
                !sdwReject(*s, epoch, tag ^ 0x10, irq, 6, current) ||
                !sdwReject(*s, epoch, tag, irq, 6, current ^ 4)) return __LINE__;
            /* Timeout, missing watermark, TX full, parity, clash, CMD_ERR,
             * attachment change, alert, reserved and non-32-bit samples. */
            static const uint64_t errors[] = {0,4,0x80000000,0x80000005,0x80000104,
                0x80000204,0x80000404,0x80000084,0x80002004,0x80004004,
                0x80000014,UINT64_C(0x180000004)};
            for (unsigned j = 0; j < sizeof(errors)/sizeof(errors[0]); ++j)
                if (!sdwReject(*s, epoch, tag, errors[j], 6, current)) return __LINE__;
            for (unsigned n = 0; n < 64; ++n)
                if (n != 6 && !sdwReject(*s, epoch, tag, irq, n, current)) return __LINE__;
            if (!sdwReject(*s, epoch, tag, irq, UINT64_C(0x100000006), current)) return __LINE__;
            for (unsigned j = 0; j < 6; ++j) {
                /* Flip every bit of each response. Only singleton UID bits
                 * and an amp UID swap on its own link may pass locally. */
                for (unsigned bit = 0; bit < 32; ++bit) {
                    if (!j && bit >= 8 && bit < (i ? 9u : 12u)) continue;
                    struct sdwState bad = *s;
                    bad.rx[j] ^= 1u << bit;
                    if (!sdwReject(bad, epoch, tag, irq, 6, current)) return __LINE__;
                }
                struct sdwState nack = *s;
                nack.rx[j] ^= 3;  /* NACK without ACK */
                if (!sdwReject(nack, epoch, tag, irq, 6, current)) return __LINE__;
            }
            if (i == 2 || i == 4) {
                struct sdwState repeated = *s;
                repeated.rx[0] ^= 0x100;  /* same UID as previous amplifier */
                if (!sdwReject(repeated, epoch, tag, irq, 6, current)) return __LINE__;
            }
            if (i == 4) {
                struct sdwState partial = *s;
                partial.book &= ~UINT64_C(15);
                if (!sdwReject(partial, epoch, tag, irq, 6, current)) return __LINE__;
                partial.book = s->book ^ 0x30; /* alias both addresses on link 2 */
                if (!sdwReject(partial, epoch, tag, irq, 6, current)) return __LINE__;
            }
        }
        tag = sdwTake(p, epoch, tag, irq | (alternate ? 10 : 0), alternate ? 0x46 : 6, current);
    }
    if (tag != 256 || s->tag != 256 || s->roster || s->book != (alternate ? 0x93b7b : 0x12126))
        return __LINE__;
    struct sdwState done = *s;
    if (sdwTake(p, epoch, tag, irq, 6, ping[3]) || sdwStart(p, 9, 4, 20, 20) ||
        memcmp(&done, s, sizeof(done))) return __LINE__;
    if (area.low != UINT64_C(0xa5a5a5a5a5a5a5a5) || area.high != area.low ||
        s->ping[1] != 0xa5a5a5a5) return __LINE__;
    return 0;
}

static int testSdwId(void) {
    /* Exhaust all 2^11 legal attached-device subsets, including sparse 11. */
    for (unsigned mask = 0; mask < 2048; ++mask) {
        uint64_t ping = 0, digits = 0, n = 0;
        for (unsigned d = 1; d <= 11; ++d) if (mask & (1u << (d-1))) {
            ping |= 1u << (2*d);
            digits = digits * 16 + d;
            ++n;
        }
        if (sdwScan(ping, 1) != (n == 1 ? digits : 0) ||
            sdwScan(ping, 2) != (n == 2 ? digits : 0)) return __LINE__;
    }
    struct sdwState s;
    uint64_t p = (uintptr_t)&s;
    if (sdwStart(0, 1, 4, 20, 20) || sdwStart(p+1, 1, 4, 20, 20) ||
        sdwTake(UINT64_C(0x7fffffffffa8), 1, 1, 0, 0, 0)) return __LINE__;
    static const uint64_t bad[][4] = {
        {0,4,20,20}, {1,5,20,20}, {1,4,8,20}, {1,4,20,28}, {1,20,20,20},
        {1,4,20,4}, {1,4,84,20}, {1,0x1000004,20,20}, {1,4,20,UINT64_C(0x100000014)},
    };
    for (unsigned i = 0; i < sizeof(bad)/sizeof(bad[0]); ++i) {
        memset(&s, 0, sizeof(s));
        if (sdwStart(p, bad[i][0], bad[i][1], bad[i][2], bad[i][3]) || s.tag != 255 ||
            s.book || s.tx[0] || sdwStart(p, 1, 4, 20, 20)) return __LINE__;
    }
    for (unsigned uid = 0; uid < 16; ++uid) {
        int failure = sdwRound(0, uid);
        if (failure) return failure;
    }
    return sdwRound(1, 0);
}
