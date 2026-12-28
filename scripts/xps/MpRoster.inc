static int testMpRoster(void) {
    extern uint64_t mrIndex(uint64_t, uint64_t, uint64_t, uint64_t) __asm__("fk_4_mrIndex");
    extern uint64_t mrAdmit(uint64_t, uint64_t, uint64_t) __asm__("fk_3_mrAdmit");
    static uint64_t rows[64][8], map[65];
    const uint64_t r = (uint64_t)(uintptr_t)rows, m = (uint64_t)(uintptr_t)map;
    memset(rows, 0, sizeof rows);
    for (uint64_t n = 1; n <= 64; ++n) {
        map[0] = n;
        for (uint64_t i = 0; i < n; ++i) {
            map[i+1] = ((i+1) << 32) | (0xffffffffULL - i);
            rows[i][0] = 0xffffffffULL - (n-1-i);
            rows[i][1] = 0x1234567800000000ULL | (i ? 6 : 7);
        }
        if (mrAdmit(r,n,m) != 1 || mrIndex(r,n,m,n)) return __LINE__;
        for (uint64_t i = 0; i < n; ++i)
            if (mrIndex(r,n,m,i) != n-i) return __LINE__;
    }
    if (mrAdmit(r,0,m) || mrAdmit(r,65,m) || mrIndex(r,65,m,0) ||
        mrIndex(r,0,m,0) || mrIndex(r,64,m,UINT64_MAX)) return __LINE__;
    map[0] = 1;
    if (mrAdmit(r,64,m) || mrIndex(r,64,m,0)) return __LINE__;
    rows[0][1] = 6;
    rows[63][1] = 7;
    if (mrAdmit(r,64,m) != 64) return __LINE__;
    for (uint64_t f = 0; f <= 15; ++f) {
        rows[1][1] = f;
        if (mrAdmit(r,64,m) != (f == 6 ? 64u : 0u)) return __LINE__;
    }
    rows[1][1] = 6;
    rows[1][0] |= 1ULL << 32;
    if (mrAdmit(r,64,m) || mrIndex(r,64,m,1)) return __LINE__;
    rows[1][0] = 123;
    if (mrAdmit(r,64,m)) return __LINE__;
    rows[1][0] = rows[0][0];
    if (mrAdmit(r,64,m) || mrIndex(r,64,m,0) || mrIndex(r,64,m,1)) return __LINE__;
    map[0] = 65;
    if (mrIndex(r,64,m,2)) return __LINE__;
    map[0] = 0;
    if (mrIndex(r,64,m,2)) return __LINE__;
    return 0;
}
