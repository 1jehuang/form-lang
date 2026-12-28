extern uint64_t xqBand(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)
    __asm__("fk_6_xqBand");

static int xqBandVector(uint64_t kind, uint64_t y, uint64_t rows, uint64_t gpu,
                        uint64_t signal, uint64_t bytes, const uint32_t *words,
                        size_t used)
{
    static uint64_t page[512] __attribute__((aligned(4096)));
    uint64_t out[19];
    const uint64_t p = (uint64_t)(uintptr_t)out;
    const uint64_t initial[7] = {(uint64_t)(uintptr_t)page,gpu,4096,99,
                                 0xaabbccdd,0x80000001,signal};
    const uint64_t surfaces[10] = {0x1fffff000ULL,bytes,512,8,2048,
                                   0x300004000ULL,12288,512,6,2048};
    uint64_t cert[7], desc[10];
    memcpy(cert,initial,sizeof cert);
    memcpy(desc,surfaces,sizeof desc);
    memset(out,0xa5,sizeof out);
    memset(page,0xa5,sizeof page);
    uint64_t n = xqBand(p,(uint64_t)(uintptr_t)cert,(uint64_t)(uintptr_t)desc,
                        kind,y,rows);
    if (n != (used ? 152u : 0u) || cert[3] != used ||
        memcmp(desc,surfaces,sizeof desc)) return 0;
    for (size_t i=0;i<7;++i)
        if (i != 3 && cert[i] != initial[i]) return 0;
    if (!used) return 1; /* Neither buffer is defined on refusal. */
    /* Little-endian xe_exec followed by wait and signal xe_sync records. */
    const uint64_t packet[19] = {
        0,0x00000002aabbccddULL,p+56,gpu,1,0,0,
        0,0,0x80000001,0,0,0,
        0,0x100000000ULL,0xfeedbeef,0,0,0
    };
    return !memcmp(out,packet,sizeof packet) && !memcmp(page,words,used);
}

static int testIntelBand(void)
{
    /* y=2 adds 4096 bytes, carrying into the high source address word.
       Batch starts exactly at the end of the first allocation. */
    const uint64_t gpu=0x200003000ULL, sig=0xfeedbeef, len=16384;
    static const uint32_t clear[18] = {
        0x5110000e,0x030007ff,0,0x00040200,0,2,0x80000000,
        0,0,0,0,0,0,0,0,0,0x05000000,0
    };
    static const uint32_t copy[12] = {
        0x50800008,0xc3300800,0,0x00040200,0x5000,3,
        0,0x00300800,0,2,0x05000000,0
    };
    if (!xqBandVector(1,2,4,gpu,sig,len,clear,sizeof clear)) return __LINE__;
    if (!xqBandVector(2,2,4,gpu,sig,len,copy,sizeof copy)) return __LINE__;
    if (!xqBandVector(1,2,4,0x1fffff000ULL,sig,len,0,0)) return __LINE__;
    if (!xqBandVector(2,2,4,gpu-4096,sig,len,0,0)) return __LINE__;
    if (!xqBandVector(2,2,4,0x300005000ULL,sig,len,0,0)) return __LINE__;
    if (!xqBandVector(1,2,7,gpu,sig,len,0,0)) return __LINE__;
    if (!xqBandVector(2,2,5,gpu,sig,len,0,0)) return __LINE__;
    if (!xqBandVector(3,2,4,gpu,sig,len,0,0)) return __LINE__;
    if (!xqBandVector(2,2,4,gpu,0x80000001,len,0,0)) return __LINE__;
    if (!xqBandVector(1,2,4,~4095ULL,sig,len,0,0)) return __LINE__;
    if (!xqBandVector(2,2,4,gpu,sig,UINT64_MAX,0,0)) return __LINE__;
    if (!xqBandVector(1,2,UINT64_MAX,gpu,sig,len,0,0)) return __LINE__;
    return 0;
}
