extern uint64_t xbClear(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t) __asm__("fk_6_xbClear");

static int testIntelBlt(void) {
    uint64_t cert[5] = {0x1fffff000ULL, 7680*1080, 1920, 1080, 7680};
    uint64_t storage[11], before[11];
    const uint64_t out = (uint64_t)(uintptr_t)(storage+1);
    const uint64_t src = (uint64_t)(uintptr_t)cert;
    const uint32_t expected[18] = {
        0x5110000e, 0x03001dff, 0, 0x00100780, 0xe000, 2, 0x80000000,
        0,0,0,0,0,0,0,0,0, 0x05000000, 0
    };
    memset(storage, 0xa5, sizeof storage);
    memcpy(before, storage, sizeof storage);
    if (xbClear(out,72,src,40,8,16)!=72) return __LINE__;
    if (memcmp(storage+1,expected,sizeof expected)) return __LINE__;
    if (storage[0]!=before[0] || storage[10]!=before[10]) return __LINE__;
    const uint64_t bad[][6] = {
        {out,71,src,40,8,16}, {out,72,src,39,8,16},
        {out+1,72,src,40,8,16}, {out,72,src+1,40,8,16},
        {out,72,src,40,1,16}, {out,72,src,40,8,0},
        {out,72,src,40,1072,9}, {out,72,src,40,8,UINT64_MAX},
        {out,72,src,40,UINT64_MAX,1}
    };
    for (size_t i=0;i<sizeof bad/sizeof bad[0];++i) {
        const uint64_t *a=bad[i];
        memcpy(storage,before,sizeof storage);
        if (xbClear(a[0],a[1],a[2],a[3],a[4],a[5])) return __LINE__;
        if (memcmp(storage,before,sizeof storage)) return __LINE__;
    }
    const uint64_t invalid[][2] = {
        {0,0x1fffff001ULL}, {0,0x7ffffffff000ULL}, {0,0},
        {1,7680*1080-1}, {1,UINT64_MAX}, {2,4097}, {3,4097}, {4,7679}
    };
    for (size_t i=0;i<sizeof invalid/sizeof invalid[0];++i) {
        size_t k=invalid[i][0];
        uint64_t old=cert[k];
        cert[k]=invalid[i][1];
        if (xbClear(out,72,src,40,8,1072)) return __LINE__;
        if (memcmp(storage,before,sizeof storage)) return __LINE__;
        cert[k]=old;
    }
    if (xbClear(out,72,src,40,8,1072)!=72) return __LINE__;
    return 0;
}
