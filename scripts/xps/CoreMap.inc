extern uint64_t cmMap(uint64_t, uint64_t, uint64_t, uint64_t) __asm__("fk_4_cmMap");

static uint64_t cmVector(uint8_t *p, uint32_t len, uint64_t bsp, uint64_t *buf) {
    memcpy(p + 4, &len, 4);
    p[9] = 0;
    unsigned sum = 0;
    for (uint32_t i = 0; i < len; ++i) sum += p[i];
    p[9] = (uint8_t)(0u - sum);
    return cmMap((uint64_t)(uintptr_t)p, len, bsp, (uint64_t)(uintptr_t)buf);
}

static int testCoreMap(void) {
    uint8_t p[44 + 65 * 8] = {'A','P','I','C',0,0,0,0,5};
    uint64_t words[131] = {0};
    uint64_t *out = words + 1;
    words[0] = words[130] = 12345;
    const uint8_t rows[] = {
        0,8,7,3,1,0,0,0,
        0,8,8,4,2,0,0,0,
        128,3,0,
        9,16,0,0,0x34,0x12,0,0xf0,1,0,0,0,9,0,0,0x80,
        9,16,0,0,0,2,0,0,0,0,0,0,10,0,0,0
    };
    const uint32_t len = 44 + sizeof rows;
    memcpy(p + 44, rows, sizeof rows);
    if (cmVector(p,len,0xf0001234u,out) != 2 || out[0] != 2 ||
        out[1] != UINT64_C(0x700000003) || out[2] != UINT64_C(0x80000009f0001234)) return __LINE__;
    if (cmVector(p,len,4,out) || cmVector(p,len,512,out) || cmVector(p,len,99,out)) return __LINE__;
    if (cmVector(p,len,3,out) != 2 || out[0] != 1) return __LINE__;
    if (cmVector(p,len-1,3,out) || cmVector(p,len+1,3,out)) return __LINE__;
    const uint8_t changes[][2] = {
        {0,0},{8,0},{40,2},{45,7},{47,255},{48,4},{54,7},{55,3},
        {61,0},{61,1},{61,255},{64,15},{65,1},{71,4},{91,7}
    };
    for (size_t i=0; i<sizeof changes/sizeof changes[0]; ++i) {
        unsigned off = changes[i][0];
        uint8_t old = p[off];
        p[off] = changes[i][1];
        if (cmVector(p,len,3,out)) return __LINE__;
        p[off] = old;
    }
    memset(p+44,0,sizeof p-44);
    for (unsigned i=0; i<65; ++i) {
        uint8_t *r = p+44+8*i;
        r[1]=8; r[2]=(uint8_t)i; r[3]=(uint8_t)i; r[4]=1;
    }
    if (cmVector(p,44+64*8,63,out) != 64 || out[0]!=64 || out[64]!=UINT64_C(0x3f0000003f)) return __LINE__;
    if (cmVector(p,sizeof p,63,out) || words[0]!=12345 || words[130]!=12345) return __LINE__;
    return 0;
}
