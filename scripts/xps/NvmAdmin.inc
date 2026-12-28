extern uint64_t naBuild(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t) __asm__("fk_6_naBuild");
extern uint64_t naQueues(uint64_t) __asm__("fk_1_naQueues");

static int testNvmAdmin(void) {
    _Alignas(4096) static uint32_t page[1024];
    static uint32_t expected[1024];
    const uint64_t sq = (uint64_t)(uintptr_t)page;
    /* kind, nsid, dma, opcode, cdw10, cdw11 */
    static const uint64_t good[][6] = {
        {1,0,0xfffff000,6,1,0},
        {2,0xfffffffe,0x123456789abcd000ULL,6,0,0},
        {2,1,4096,6,0,0},
        {3,0,0,9,7,0},
        {4,0,0x100000000ULL,5,0x003f0001,1},
        {5,0,0xfffffffffffff000ULL,1,0x003f0001,0x10007},
        {6,0,0,0,1,0}, {7,0,0,4,1,0}
    };
    for (size_t i=0; i<sizeof good/sizeof good[0]; ++i) {
        const uint64_t *v=good[i];
        for (unsigned s=0; s<64; ++s) {
            unsigned cid=s==63 ? 65535 : s*991;
            memset(page,0xa5,sizeof page);
            memset(expected,0xa5,sizeof expected);
            uint32_t *d=expected+16*s;
            memset(d,0,64);
            d[0]=(cid<<16)|(uint32_t)v[3]; d[1]=(uint32_t)v[1];
            d[6]=(uint32_t)v[2]; d[7]=(uint32_t)(v[2]>>32);
            d[10]=(uint32_t)v[4]; d[11]=(uint32_t)v[5];
            if (naBuild(sq,s,v[0],v[1],v[2],cid)!=1) return __LINE__;
            if (memcmp(page,expected,sizeof page)) return __LINE__;
        }
    }
    /* slot, kind, nsid, dma, cid */
    static const uint64_t bad[][5] = {
        {64,3,0,0,0},{0,3,0,0,65536},{0,0,0,0,0},{0,8,0,4096,0},
        {0,1,0,0,0},{0,1,1,4096,0},{0,1,0,4097,0},
        {0,2,0,4096,0},{0,2,0xffffffff,4096,0},{0,2,1,0,0},
        {0,2,0x100000001ULL,4096,0},{0,3,0,4096,0},{0,3,1,0,0},
        {0,4,1,4096,0},{0,4,0,0,0},{0,5,0,0,0},{0,5,0,4095,0},
        {0,6,0,4096,0},{0,6,1,0,0},{0,7,0,4096,0},{0,7,1,0,0}
    };
    memset(page,0x5a,sizeof page);
    memset(expected,0x5a,sizeof expected);
    for (size_t i=0; i<sizeof bad/sizeof bad[0]; ++i) {
        const uint64_t *v=bad[i];
        if (naBuild(sq,v[0],v[1],v[2],v[3],v[4])) return __LINE__;
        if (memcmp(page,expected,sizeof page)) return __LINE__;
    }
    if (naBuild(0,0,3,0,0,0) || naBuild(sq+8,0,3,0,0,0)) return __LINE__;
    if (memcmp(page,expected,sizeof page)) return __LINE__;
    if (naQueues(0)!=1 || naQueues(0xfffefffe)!=1) return __LINE__;
    if (naQueues(65535) || naQueues(0xffff0000) || naQueues(0x100000000ULL)) return __LINE__;
    return 0;
}
