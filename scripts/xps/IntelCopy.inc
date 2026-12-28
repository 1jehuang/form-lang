extern uint64_t xbcCopy(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t) __asm__("fk_6_xbcCopy");

static int xbcVector(uint64_t *pair, uint64_t cap, uint64_t len,
                     uint64_t y, uint64_t rows, const uint32_t *packet)
{
    uint64_t buf[8], want[8], saved[10];
    memset(buf, 0xa5, sizeof buf);
    memcpy(want, buf, sizeof buf);
    memcpy(saved, pair, sizeof saved);
    if (packet) memcpy(want + 1, packet, 48);
    uint64_t n = xbcCopy((uint64_t)(uintptr_t)(buf + 1), cap,
                         (uint64_t)(uintptr_t)pair, len, y, rows);
    return n == (packet ? 48u : 0u) && !memcmp(buf, want, sizeof buf) &&
           !memcmp(saved, pair, sizeof saved);
}

static int testIntelCopy(void)
{
    uint64_t p[10] = {0x1fffff000ULL,16384,512,8,2048,
                      0x300004000ULL,12288,512,6,2048};
    static const uint32_t band[12] = {
        0x50800008,0xc3300800,0,0x40200,0x5000,3,0,0x300800,0,2,0x5000000,0
    };
    if (!xbcVector(p,48,80,2,4,band)) return __LINE__;
    if (!xbcVector(p,47,80,2,4,0)) return __LINE__;
    if (!xbcVector(p,48,79,2,4,0)) return __LINE__;
    if (!xbcVector(p,48,80,2,5,0)) return __LINE__;
    if (!xbcVector(p,48,80,1,1,0)) return __LINE__;
    if (!xbcVector(p,48,80,0,0,0)) return __LINE__;
    if (!xbcVector(p,48,80,UINT64_MAX,1,0)) return __LINE__;
    if (!xbcVector(p,48,80,0,UINT64_MAX,0)) return __LINE__;
    static const uint64_t bad[][2] = {
        {0,0},{0,4097},{0,0x7ffffffff000ULL},{0,UINT64_MAX},
        {1,16383},{1,UINT64_MAX},{2,4097},{3,1},{4,2047},
        {5,0x1fffff000ULL},{5,0x200002000ULL},{5,0x1ffffd000ULL},
        {5,0x800000000000ULL},{5,8193},{6,12287},{6,UINT64_MAX},
        {7,511},{8,4097},{9,2049}
    };
    for (size_t i=0; i<sizeof bad/sizeof bad[0]; ++i) {
        uint64_t k=bad[i][0], old=p[k];
        p[k]=bad[i][1];
        if (!xbcVector(p,48,80,2,4,0)) return __LINE__;
        p[k]=old;
    }
    p[0]=0x4000;
    p[5]=0x1000;
    static const uint32_t adjacent[12] = {
        0x50800008,0xc3300800,0,0x60200,0x1000,0,0,0x300800,0x4000,0,0x5000000,0
    };
    if (!xbcVector(p,56,80,0,6,adjacent)) return __LINE__;
    return 0;
}
