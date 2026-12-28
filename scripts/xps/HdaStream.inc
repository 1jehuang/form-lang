static int testHdaStream(void) {
    extern uint64_t hsInit(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t) __asm__("fk_5_hsInit");
    extern uint64_t hsStep(uint64_t,uint64_t) __asm__("fk_2_hsStep");
    extern uint64_t hsStop(uint64_t) __asm__("fk_1_hsStop");
    uint64_t s[10] = {0}, saved[10];
    const uint64_t p = (uint64_t)(uintptr_t)s;
    if (hsInit(p,0x400,128,1,1)!=92 || hsInit(p,0x10000,128,1,1)!=92) return __LINE__;
    if (hsInit(p,0xff08,128,1,1)!=92 || hsInit(p,0x1000,0,1,1)!=92) return __LINE__;
    if (hsInit(p,0x1000,129,1,1)!=92 || hsInit(p,0x1000,0x100000000ULL,1,1)!=92) return __LINE__;
    if (hsInit(p,0x1000,128,0,1)!=92 || hsInit(p,0x1000,128,16,1)!=92) return __LINE__;
    if (hsInit(p,0x1000,128,1,0)!=92 || hsStep(p,0)!=92) return __LINE__;
    if (hsInit(p,0x1000,0xffffff80,15,1)!=1 || s[1]!=128 || hsStep(p,2)!=93) return __LINE__;
    if (hsInit(p,0x1000,128,1,1)!=1 || hsStep(p,1)!=93) return __LINE__;
    /* ISS=4, OSS=2. Each row describes one requested register transfer. */
    static const uint64_t trace[][5] = {
        {0x100,1,0,0,0}, {0x100,1,1,1,0}, {0x100,1,0,0,1},
        {0x100,1,1,0,0}, {0x100,1,0,0,0}, {0x102,1,1,0x70,0},
        {0x103,1,1,28,0}, {0x108,4,1,16384,0}, {0x10c,2,1,3,0},
        {0x112,2,1,17,0}, {0x118,4,1,0x4000,0}, {0x11c,4,1,0,0},
        {0x100,1,1,2,0}, {0x100,1,0,0,2}, {0x103,1,0,0,36},
        {0x100,1,1,0,0}, {0x100,1,0,0,0}, {0x103,1,0,0,4}, {0x103,1,1,28,0}
    };
    if (hsInit(p,0x2401,0x4000,7,2)!=1) return __LINE__;
    for (uint64_t i=1; i<=19; ++i) {
        const uint64_t *row = trace[i-1];
        if (s[0]!=i || memcmp(s+1,row,4*sizeof(uint64_t))) return __LINE__;
        memcpy(saved,s,sizeof s);
        if (hsStop(p)!=i || memcmp(saved,s,sizeof s)) return __LINE__;
        if (i==3 || i==5 || i==14 || i==17) {
            uint64_t stale = row[4] ^ (i<6 ? 1 : 2);
            if (hsStep(p,stale)!=i || memcmp(s,saved,9*sizeof(uint64_t))) return __LINE__;
            if (hsStep(p,stale)!=94 || hsStep(p,row[4])!=94) return __LINE__;
            memcpy(s,saved,sizeof s);
            if (hsStep(p,stale)!=i) return __LINE__;
        }
        if (i==15 || i==18) {
            if (hsStep(p,i==15 ? 8 : 16)!=95) return __LINE__;
            memcpy(s,saved,sizeof s);
        }
        uint64_t next = hsStep(p,row[4]);
        if (i==15) {
            if (next!=90 || hsStep(p,0)!=90 || hsStop(p)!=16) return __LINE__;
        } else if (next!=(i==19 ? 91 : i+1)) return __LINE__;
    }
    if (hsStep(p,0)!=91 || hsStop(p)!=91) return __LINE__;
    return 0;
}
