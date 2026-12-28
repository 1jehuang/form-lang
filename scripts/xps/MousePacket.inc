/* Same linked post-exit decoder, but only memory procedures: never issue I/O. */
extern uint64_t mmAxis(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t) __asm__("fk_5_mmAxis");
extern uint64_t nxDispatch(uint64_t, uint64_t) __asm__("fk_2_nxDispatch");

static int testMousePacket(void) {
    /* All 9-bit values, including -256 and positive bytes above 127. */
    for (int vertical = 0; vertical <= 1; ++vertical) {
        int edge = vertical ? 399 : 639;
        for (int i = 0; i <= 2; ++i) {
            int prior = i * edge / 2;
            for (int d = -256; d <= 255; ++d) {
                int pos = prior + (vertical ? -d : d);
                uint64_t want = pos < 0 ? 0 : pos > edge ? edge : pos;
                if (mmAxis(prior, (uint8_t)d, d < 0, vertical, edge) != want) return __LINE__;
            }
        }
    }
    uint64_t box[130] = {0}, *m = box + 1;
    uint64_t p = (uint64_t)(uintptr_t)m;
    box[0] = box[129] = UINT64_MAX;
    m[192/8] = 320;
    m[200/8] = 80;
    /* A disabled port or leftover firmware capability cannot accept AUX. */
    for (unsigned kind = 0; kind < 2; ++kind) {
        m[136/8] = kind;
        if (nxDispatch(p, 0x2109) || nxDispatch(p, 0x2110) || nxDispatch(p, 0x2100) ||
            m[352/8] || m[216/8] || m[208/8]) return __LINE__;
    }
    m[136/8] = 2;
    /* An entire packet between E0 and Right, including the Q scan byte. */
    if (nxDispatch(p, 0x1e0) || nxDispatch(p, 0x2109) || nxDispatch(p, 0x2110) ||
        m[216/8] || m[208/8] || m[192/8] != 320) return __LINE__;
    if (nxDispatch(p, 0x2100) != 1 || m[192/8] != 336 || m[200/8] != 80 ||
        m[216/8] != 1 || m[208/8] != 1 || m[264/8] != 1) return __LINE__;
    if (nxDispatch(p, 0x14d) != 1 || m[224/8] != 1 || m[264/8]) return __LINE__;
    /* Overflow drops both payload bytes, not just the header. */
    if (nxDispatch(p, 0x21c8) || nxDispatch(p, 0x2110) || nxDispatch(p, 0x21e0) ||
        m[192/8] != 336 || m[200/8] != 80 || m[208/8] != 1 || m[264/8]) return __LINE__;
    /* A drag into Notes and a right-button-only report do not activate it. */
    if (nxDispatch(p, 0x2109) || nxDispatch(p, 0x2164) || nxDispatch(p, 0x2100) != 1 ||
        m[192/8] != 436 || m[216/8] != 1) return __LINE__;
    if (nxDispatch(p, 0x210a) || nxDispatch(p, 0x2100) || nxDispatch(p, 0x2100) != 1 ||
        m[216/8] != 1 || m[208/8]) return __LINE__;
    /* Conversely a real key can interrupt a packet, without altering its phase. */
    if (nxDispatch(p, 0x104) != 1 || nxDispatch(p, 0x2128) || nxDispatch(p, 0x2110) ||
        nxDispatch(p, 0x11e) != 1 || nxDispatch(p, 0x21ff) != 1 ||
        m[192/8] != 452 || m[200/8] != 81 || m[512/8] != 1 || m[528/8] != 'A') return __LINE__;
    /* Framing, timeout, parity, OBF and width errors fail closed. */
    static const uint64_t errors[] = {0x2100, 0x6108, 0xa108, 0x2008, 0x12108};
    for (size_t i = 0; i < sizeof errors / sizeof errors[0]; ++i) {
        m[136/8] = 2;
        if (nxDispatch(p, errors[i]) != 1 || m[136/8] || nxDispatch(p, 0x2110) ||
            m[512/8] != 1 || m[528/8] != 'A') return __LINE__;
    }
    if (nxDispatch(p, 0x110) != 1 || m[512/8] != 2 || m[528/8] != 0x5141) return __LINE__;
    if (box[0] != UINT64_MAX || box[129] != UINT64_MAX) return __LINE__;
    return 0;
}
