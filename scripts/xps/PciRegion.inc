extern uint64_t xcRegion(uint64_t) __asm__("fk_1_xcRegion");

static void xcFix(uint8_t *p) {
    unsigned s = 0;
    p[9] = 0;
    for (unsigned i = 0; i < p[4]; ++i) s += p[i];
    p[9] = (uint8_t)(0u - s);
}

static uint64_t xcPair(uint8_t *a, uint8_t *b) {
    uint8_t x[52] = {'X','S','D','T',52,0,0,0,1};
    uint64_t slots[] = {(uint64_t)(uintptr_t)a, (uint64_t)(uintptr_t)b};
    memcpy(x + 36, slots, sizeof slots);
    xcFix(x);
    return xcRegion((uint64_t)(uintptr_t)x);
}

static int testPciRegion(void) {
    uint8_t m[76] = {'M','C','F','G',60,0,0,0,1};
    uint8_t other[76] = {'A','P','I','C',44,0,0,0,1};
    uint8_t second[76];
    uint64_t base = 0xe0000000ULL;
    memcpy(m + 44, &base, 8);
    xcFix(m);
    xcFix(other);
    if (xcPair(other,m) != base) return __LINE__;
    m[55] = 255;
    if (xcPair(m,other)) return __LINE__;
    xcFix(m);
    if (xcPair(m,other) != base) return __LINE__;
    memcpy(second,m,sizeof m);
    if (xcPair(m,m) || xcPair(m,second)) return __LINE__;
    if (xcPair(other,other) || xcPair(m,NULL)) return __LINE__;
    const unsigned fields[] = {8,36,43,44,47,50,52,53,54,56,59};
    for (size_t i = 0; i < sizeof fields / sizeof *fields; ++i) {
        m[fields[i]] ^= 1;
        xcFix(m);
        if (xcPair(m,other)) return __LINE__;
        memcpy(m,second,sizeof m);
    }
    m[4] = 59;
    xcFix(m);
    if (xcPair(m,other)) return __LINE__;
    m[4] = 76;
    xcFix(m);
    if (xcPair(m,other)) return __LINE__;
    memcpy(m,second,sizeof m);
    uint64_t limit = 1ULL << 47;
    memcpy(m + 44,&limit,8);
    xcFix(m);
    if (xcPair(m,other)) return __LINE__;
    limit -= 1ULL << 28;
    memcpy(m + 44,&limit,8);
    xcFix(m);
    if (xcPair(m,other) != limit) return __LINE__;
    const char tags[][5] = {"DMAR","IVRS","IORT"};
    for (unsigned i = 0; i < 3; ++i) {
        memcpy(other,tags[i],4);
        xcFix(other);
        if (xcPair(m,other) || xcPair(other,m)) return __LINE__;
    }
    return 0;
}
