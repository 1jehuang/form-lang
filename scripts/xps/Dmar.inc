/* Guest RAM only. Table contents are synthetic, not copied from ACPI. */
extern uint64_t dmSelect(uint64_t,uint64_t,uint64_t) __asm__("fk_3_dmSelect");

static void dmSeal(uint8_t *t, unsigned size) {
    memcpy(t+4, &size, 4);
    t[9] = 0;
    unsigned sum = 0;
    for (unsigned i = 0; i < size; ++i) sum += t[i];
    t[9] = (uint8_t)-sum;
}

static void dmUnit(uint8_t *p, unsigned size, uint64_t base) {
    memset(p, 0, size);
    p[2] = size;
    p[4] = size == 16;
    memcpy(p+8, &base, 8);
}

static void dmScope(uint8_t *p, unsigned rid) {
    const uint8_t endpoint[] = {1,8,0,0,0,rid >> 8,(rid >> 3) & 31,rid & 7};
    memcpy(p, endpoint, 8);
}

/* Two scoped units and a final catch-all. */
static void dmTable(uint8_t *t) {
    memset(t, 0, 48);
    memcpy(t, "DMAR", 4);
    t[8] = 1;
    t[36] = 38;
    t[37] = 1;
    dmUnit(t+48, 32, 0xfed90000);
    dmScope(t+64, 0);
    dmScope(t+72, 0x021b);
    dmUnit(t+80, 24, 0xfed91000);
    dmScope(t+96, 0x7ffa);
    dmUnit(t+104, 16, 0xfed92000);
    dmSeal(t, 120);
}

static int testDmar(void) {
    uint8_t bytes[161];
    uint8_t *t = bytes+1; /* unaligned x64 byte snapshot */
    uint64_t p = (uintptr_t)t;
    dmTable(t);
    if (dmSelect(p,120,0) != 0xfed90000 || dmSelect(p,120,0x021b) != 0xfed90000 ||
        dmSelect(p,120,0x7ffa) != 0xfed91000 || dmSelect(p,120,0x021a) != 0xfed92000 ||
        dmSelect(p,120,0xffff) != 0xfed92000) return __LINE__;
    if (dmSelect(0,120,0) || dmSelect(p,120,65536) || dmSelect(p,120,UINT64_MAX) ||
        dmSelect(p,119,0) || dmSelect(p,121,0) || dmSelect(p,0,0)) return __LINE__;
    t[22] ^= 1;
    if (dmSelect(p,120,0)) return __LINE__; /* checksum only */
    dmScope(t+96,0xffff);
    t[36] = 51;
    t[37] = 0;
    dmSeal(t,104);
    if (dmSelect(p,104,0xffff) != 0xfed91000 || dmSelect(p,104,0x7ffa)) return __LINE__;
    dmUnit(t+48,16,0xf0000000);
    dmSeal(t,64);
    if (dmSelect(p,64,0x021b) != 0xf0000000) return __LINE__;
    /* All malformed records below have a valid checksum. Include failures
       after an explicit match, and unsupported records before fallback. */
    static const uint8_t bad[][2] = {
        {0,'I'},{8,2},{36,37},{36,52},{37,2},{38,1},{47,1},
        {48,1},{48,2},{49,1},{50,0},{50,16},{50,23},{50,25},{50,80},{51,1},
        {52,1},{52,2},{53,1},{54,1},{55,1},{56,1},{59,0xef},{60,1},
        {64,2},{65,0},{65,6},{65,10},{66,1},{67,1},{68,1},{70,32},{71,8},
        {80,1},{82,16},{82,25},{84,1},{89,0},{90,0xe0},{96,0},{97,9},
        {104,3},{106,17},{108,0},{108,3},{109,1},{110,1},{112,1}
    };
    for (unsigned i = 0; i < sizeof bad/sizeof bad[0]; ++i) {
        dmTable(t);
        t[bad[i][0]] = bad[i][1];
        dmSeal(t,120);
        if (dmSelect(p,120,0) || dmSelect(p,120,0x1234)) return __LINE__;
    }
    dmTable(t);
    dmScope(t+72,0);
    dmSeal(t,120);
    if (dmSelect(p,120,0) || dmSelect(p,120,0x7ffa)) return __LINE__;
    dmTable(t);
    dmScope(t+96,0x021b);
    dmSeal(t,120);
    if (dmSelect(p,120,0x021b) || dmSelect(p,120,0x1234)) return __LINE__;
    dmScope(t+96,0x021a);
    dmSeal(t,120);
    if (dmSelect(p,120,0x021b)) return __LINE__;
    dmTable(t);
    dmUnit(t+120,16,0xfed93000);
    dmSeal(t,136);
    if (dmSelect(p,136,0) || dmSelect(p,136,1)) return __LINE__;
    dmTable(t);
    /* The only complete prefixes end at 80, 104 and 120. Never consume
       the backed bytes beyond the declared table to repair a record. */
    for (unsigned i = 48; i <= 120; ++i) {
        dmSeal(t,i);
        uint64_t expected = i == 80 || i == 104 || i == 120 ? 0xfed90000 : 0;
        if (dmSelect(p,i,0) != expected) return __LINE__;
    }
    /* Valid-looking RMRR for the requested endpoint after both DRHDs.
       Refuse even if neither requester nor grant would overlap it. */
    const uint64_t range[2] = {0x400000,0x400fff};
    memset(t+104,0,32);
    t[104] = 1;
    t[106] = 32;
    memcpy(t+112,range,sizeof range);
    dmScope(t+128,0x021b);
    dmSeal(t,136);
    if (dmSelect(p,136,0x021b) || dmSelect(p,136,0x7ffa)) return __LINE__;
    return 0;
}
