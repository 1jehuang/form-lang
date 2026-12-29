/* Synthetic little-endian PNVM records for disposable guest tests only. */
extern uint64_t scPnvm(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t) __asm__("fk_5_scPnvm");

static size_t scPnSampleRow(uint32_t *r, uint32_t i, uint32_t small, uint32_t large) {
    const uint32_t head[] = {
        64,12,0x51000000+i,0x235789ab,0,
        58,12,0x01130048,0xdead,0xbeef,
        62,4,0x12345678,
        19,small+4,0xcafedead
    };
    memcpy(r,head,sizeof head);
    for (unsigned j=0; j<small/4; ++j) r[16+j]=0x60000000+(i<<16)+j;
    uint32_t *s=r+16+small/4;
    s[0]=19;
    s[1]=large+4;
    s[2]=0xdeadcafe;
    for (unsigned j=0; j<large/4; ++j) s[3+j]=0x70000000+(i<<16)+j;
    return 76+small+large;
}

/* Shared fixture: uint32_t image[176]. Row i starts at image+22*i,
 * SKU at word 2, payloads at words 16 and 20 (4 and 8 bytes). */
static size_t scPnSample(uint32_t *image) {
    for (unsigned i=0; i<8; ++i) scPnSampleRow(image+22*i,i,4,8);
    return 704;
}

static int testWlanPnvm(void) {
    static uint32_t image[295520/4+1];
    static _Alignas(4096) uint8_t arena[0xb008];
    static uint8_t expected[0xa000];
    uint32_t sku[3], original[176];
    uint8_t *out=arena+0x1000;
    uint64_t p=(uintptr_t)image, id=(uintptr_t)sku, dst=(uintptr_t)out;
    const uint64_t dma=0x02000000;
    const uint64_t addresses[]={dma+0x1000,dma+0x2000};
    size_t n=scPnSample(image);
    memcpy(original,image,sizeof original);
    memset(arena,0xa5,sizeof arena);
    memset(expected,0,sizeof expected);
    for (unsigned i=0; i<8; ++i) {
        const uint32_t *r=original+22*i;
        memcpy(sku,r+2,sizeof sku);
        memset(out,0,0xa000);
        memcpy(expected,addresses,sizeof addresses);
        memcpy(expected+0x1000,r+16,4);
        memcpy(expected+0x2000,r+20,8);
        if (scPnvm(p,n,id,dst,dma)!=12 || memcmp(out,expected,0xa000) ||
            memcmp(image,original,sizeof original) || memcmp(sku,r+2,sizeof sku)) return __LINE__;
    }
    /* Two entries agree on the first 64 bits, but only one on all 96. */
    image[22+2]=image[2];
    image[22+4]=0x100;
    memset(out,0,0xa000);
    if (scPnvm(p,n,p+4*(22+2),dst,dma)!=12 || memcmp(out+0x1000,image+22+16,4) ||
        memcmp(out+0x2000,image+22+20,8)) return __LINE__;
    scPnSample(image);
    memset(out,0,0xa000);
    memset(expected,0,sizeof expected);
    memcpy(sku,image+2,sizeof sku);
    for (unsigned i=0; i<3; ++i) {
        sku[i]^=0x80000000;
        if (scPnvm(p,n,id,dst,dma)) return __LINE__;
        sku[i]^=0x80000000;
    }
    if (scPnvm(0,n,id,dst,dma) || scPnvm(p,n,0,dst,dma) || scPnvm(p,n,id,0,dma) ||
        scPnvm(p,n,id,dst,0) || scPnvm(p,n,id,dst,dma+1) || scPnvm(p,n,id,dst,0xffff7000) ||
        scPnvm(p,n,id,dst,UINT64_C(0x100000000)) || scPnvm(p,n,id,dst+1,dma) ||
        scPnvm(p+1,n,id,dst,dma) || scPnvm(p,n,id,p+n-4,dma) || scPnvm(p,n,dst+4,dst,dma) ||
        scPnvm(UINT64_MAX-3,n,id,dst,dma) || scPnvm(p,n,UINT64_MAX-7,dst,dma) ||
        scPnvm(p,n,id,UINT64_MAX-4095,dma) || scPnvm(p,295524,id,dst,dma)) return __LINE__;
    for (size_t bytes=0; bytes<n; ++bytes)
        if (scPnvm(p,bytes,id,dst,dma)) return __LINE__;
    scPnSampleRow(image+176,8,4,8);
    if (scPnvm(p,n+4,id,dst,dma) || scPnvm(p,n+88,id,dst,dma)) return __LINE__;

    /* Corrupt the last, non-target record after the first row matched. */
    uint32_t *last=image+7*22;
    static const uint32_t bad[][2] = {
        {0,58},{1,8},{5,64},{6,4},{7,0x01130049},{7,0x01120048},{10,63},{11,8},
        {13,24},{14,4},{14,7},{14,9},{14,0xffffffff},{15,0xdeadcafe},{15,0xddddeeee},
        {17,7},{18,4},{18,11},{18,16},{18,0xfffffffc},{19,0xcafedead},{19,0xddddeeee}
    };
    for (size_t i=0; i<sizeof bad/sizeof bad[0]; ++i) {
        last[bad[i][0]]=bad[i][1];
        if (scPnvm(p,n,id,dst,dma)) return __LINE__;
        last[bad[i][0]]=original[7*22+bad[i][0]];
    }
    memset(last+2,0,12);
    if (scPnvm(p,n,id,dst,dma)) return __LINE__;
    for (unsigned i=0; i<7; ++i) {
        memcpy(last+2,image+22*i+2,12);
        if (scPnvm(p,n,id,dst,dma)) return __LINE__;
    }
    /* Invalid payload lengths with otherwise correct framing. */
    static const uint32_t invalid[][2]={{0,8},{4,0},{4100,4},{4,32772}};
    for (size_t i=0; i<sizeof invalid/sizeof invalid[0]; ++i) {
        size_t bytes=7*88+scPnSampleRow(last,7,invalid[i][0],invalid[i][1]);
        if (scPnvm(p,bytes,id,dst,dma)) return __LINE__;
    }
    if (memcmp(out,expected,0xa000)) return __LINE__;

    /* Minimum, variable stride and maximum shapes, selecting the last
       row. Verify every cleared byte outside the two exact copy spans. */
    for (unsigned mode=0; mode<3; ++mode) {
        size_t bytes=0;
        uint32_t a=0,b=0;
        for (unsigned i=0; i<8; ++i) {
            a=mode==0 ? 4 : mode==1 ? 4+i*4 : 4096;
            b=mode==0 ? 4 : mode==1 ? 8+i*8 : 32768;
            last=image+bytes/4;
            bytes+=scPnSampleRow(last,i,a,b);
        }
        memcpy(sku,last+2,12);
        const uint64_t high[]={0xffff7000,0xffff8000};
        memset(out,0,0xa000);
        memset(expected,0,sizeof expected);
        memcpy(expected,high,sizeof high);
        memcpy(expected+0x1000,last+16,a);
        memcpy(expected+0x2000,last+19+a/4,b);
        if (scPnvm(p,bytes,id,dst,0xffff6000)!=a+b || memcmp(out,expected,0xa000))
            return __LINE__;
    }
    if (out[-1]!=0xa5 || out[0xa000]!=0xa5) return __LINE__;
    return 0;
}
