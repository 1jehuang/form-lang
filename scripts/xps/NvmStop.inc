static int testNvmStop(void) {
    extern uint64_t nzFinish(uint64_t, uint64_t) __asm__("fk_2_nzFinish");
    extern uint64_t nzStopped(uint64_t) __asm__("fk_1_nzStopped");
    const uint64_t cc = 0x00460001;
    const uint64_t normal = cc | (1u << 14);
    if (nzFinish(cc, 1) != normal || nzFinish(normal, 1)) return __LINE__;
    /* Direct completion and delayed processing with RDY retained. */
    if (nzStopped(9) != 1) return __LINE__;
    if (nzStopped(1) != 2 || nzStopped(5) != 2 || nzStopped(9) != 1) return __LINE__;
    for (uint64_t s = 0; s < 256; ++s) {
        uint64_t expected = s == 9 ? 1 : (s == 1 || s == 5 ? 2 : 0);
        if (nzStopped(s) != expected) return __LINE__;
        if (nzFinish(cc, s) != (s == 1 ? normal : 0)) return __LINE__;
    }
    for (unsigned i = 0; i < 64; ++i) {
        uint64_t bit = (uint64_t)1 << i;
        if (nzFinish(cc ^ bit, 1)) return __LINE__;
        if (i >= 6 && (nzFinish(cc, 1 | bit) || nzStopped(9 | bit))) return __LINE__;
    }
    if (nzFinish(0xffffffffu, 1) || nzFinish(cc, 0xffffffffu)) return __LINE__;
    if (nzStopped(0xffffffffu) || nzStopped(UINT64_MAX)) return __LINE__;
    return 0;
}
