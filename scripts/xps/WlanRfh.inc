/* Synthetic SC queue 0 only. No hardware, DMA mapping or doorbell writes. */
static int testWlanRfh(void) {
    extern uint64_t wrInit(uint64_t,uint64_t) __asm__("fk_2_wrInit");
    extern uint64_t wrTake(uint64_t) __asm__("fk_1_wrTake");
    extern uint64_t wrRecycle(uint64_t,uint64_t) __asm__("fk_2_wrRecycle");
    extern uint64_t wrPacket(uint64_t,uint64_t) __asm__("fk_2_wrPacket");
    static _Alignas(4096) uint8_t space[0x2c000];
    static uint32_t words[4097];
    uint8_t *ring = space + 4096, *cd = ring + 8192*16, *head = cd + 8192*4;
    uint64_t q = (uintptr_t)ring, dma = UINT64_C(0x1234500000), p = (uintptr_t)words;
    uint64_t bell = UINT64_C(512) << 16;
    uint64_t wrap = UINT64_MAX - 4095;
    memset(space,0x5a,sizeof space);
    if (wrInit(0,dma) || wrInit(q,0) || wrInit(q+1,dma) || wrInit(q,dma+1) ||
        wrInit(wrap,dma) || wrInit(q,wrap)) return __LINE__;
    for (size_t i=0; i<sizeof space; ++i) if (space[i]!=0x5a) return __LINE__;
    if (wrInit(q,dma)!=bell+64 || wrTake(q)) return __LINE__;
    for (size_t i=0; i<64; ++i) {
        uint64_t want[2] = {i+1, dma+4096*i};
        if (memcmp(ring+16*i,want,sizeof want)) return __LINE__;
    }
    for (size_t i=64*16; i<0x29000; ++i) if (ring[i]) return __LINE__;
    if (wrRecycle(q,0) || wrRecycle(q,65) || wrRecycle(q,1)) return __LINE__;

    /* Reverse RBIDs, cross both wrap boundaries and exercise bit 63. */
    for (unsigned i=0; i<8192+16; ++i) {
        unsigned id = 64 - (i % 64);
        unsigned next = (i+1) % 8192, post = (i+64) % 8192;
        uint64_t want[2] = {id, dma+4096*(id-1)};
        cd[4*(i%8192)] = id;
        head[0] = next;
        head[1] = next >> 8;
        if (wrTake(q)!=id || wrTake(q)) return __LINE__;
        uint64_t expected = (i%8==7) ? bell+((post+1)%8192) : 0;
        if (wrRecycle(q,id)!=expected || wrRecycle(q,id) ||
            memcmp(ring+16*post,want,sizeof want)) return __LINE__;
    }
    /* Exhaust all credits before returning loans in a different order. */
    if (wrInit(q,dma)!=bell+64) return __LINE__;
    for (unsigned i=0; i<64; ++i) cd[4*i]=i+1;
    head[0]=64;
    for (unsigned i=0; i<64; ++i) if (wrTake(q)!=i+1) return __LINE__;
    if (wrTake(q)) return __LINE__;
    for (unsigned i=0; i<64; ++i)
        if (wrRecycle(q,64-i)!=(i%8==7 ? bell+65+i : 0)) return __LINE__;
    cd[4*64]=64;
    head[0]=65;
    if (wrTake(q)!=64 || wrRecycle(q,64)) return __LINE__;
    /* ID zero/out of range, flags (including fragmentation), reserved,
     * impossible head, duplicate live loan and duplicate staged release. */
    const uint32_t bad[] = {0,65,257,0x10001,0x20001,0x1000001};
    for (size_t i=0; i<sizeof bad/sizeof *bad; ++i) {
        if (wrInit(q,dma)!=bell+64) return __LINE__;
        memcpy(cd,&bad[i],4);
        head[0]=1;
        if (wrTake(q)!=65) return __LINE__;
        memset(cd,0,4);
        cd[0]=1;
        if (wrTake(q)!=65 || wrRecycle(q,1)) return __LINE__;
    }
    for (unsigned i=0; i<4; ++i) {
        if (wrInit(q,dma)!=bell+64) return __LINE__;
        cd[0]=cd[4]=7;
        head[0]=(i==0 ? 65 : 2);
        if (i==1) head[1]=32;
        if (i>=2 && wrTake(q)!=7) return __LINE__;
        if (i==3 && wrRecycle(q,7)) return __LINE__;
        if (wrTake(q)!=65) return __LINE__;
    }
    for (size_t i=0; i<4096; ++i)
        if (space[i]!=0x5a || ring[0x2a000+i]!=0x5a) return __LINE__;

    /* All 14-bit wire lengths with legal flags. A larger CPU mapping must
     * never expand the 4 KiB RX budget. No command data needed to measure. */
    if (wrPacket(0,4096)) return __LINE__;
    for (uint32_t n=0; n<16384; ++n) {
        words[0]=0xe7c00000U | n;
        uint64_t expected=(n>=4 && n<=4092) ? n+4 : 0;
        if (wrPacket(p,4096)!=expected || wrPacket(p,n+3) ||
            wrPacket(p,sizeof words)!=expected) return __LINE__;
    }
    for (uint32_t i=14; i<22; ++i) {
        words[0]=4U | (1U << i);
        if (wrPacket(p,8)) return __LINE__;
    }
    words[0]=0x18000004;
    if (wrPacket(p,8)) return __LINE__;
    words[0]=0x55550000;
    if (wrPacket(p,sizeof words)) return __LINE__;
    return 0;
}
