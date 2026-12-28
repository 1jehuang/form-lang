extern uint64_t nwBase(uint64_t,uint64_t,uint64_t) __asm__("fk_3_nwBase");

static void nwSpan(uint8_t *h, uint8_t *r, uint64_t base, uint64_t size, int wide) {
    uint64_t packed = base | (wide ? 4 : 0), last = base + size - 1;
    memcpy(h+16, &packed, 8);
    r[6] = wide ? 64 : 32;
    memcpy(r+14, &base, 8);
    memcpy(r+22, &last, 8);
    memcpy(r+38, &size, 8);
}

static int testPciWindow(void) {
    uint8_t h[64] = {0x86,0x80,0x34,0x12,2,0,0,0,7,2,8,1,0,0,128};
    uint8_t r[48] = {0x8a,0x2b};
    uint64_t a = (uintptr_t)h, b = (uintptr_t)r, mask = 0x1fff;
    r[46] = 0x79;
    nwSpan(h,r,0xf1200000,0x2000,0);
    h[20] = 123; /* independent BAR1 */
    if (nwBase(a,b,1) != 0xf1200000) return __LINE__;
    if (nwBase(a,b,0) || nwBase(a,b,2) || nwBase(a,b,3)) return __LINE__;
    for (unsigned i=0; i<384; ++i) {
        r[i/8] ^= 1u << (i%8);
        if (nwBase(a,b,1)) return __LINE__;
        r[i/8] ^= 1u << (i%8);
    }
    for (unsigned i=0; i<32; ++i) {
        h[16+i/8] ^= 1u << (i%8);
        if (nwBase(a,b,1)) return __LINE__;
        h[16+i/8] ^= 1u << (i%8);
    }
    h[4]=1;
    if (nwBase(a,b,1)) return __LINE__;
    h[4]=2; h[14]=1;
    if (nwBase(a,b,1)) return __LINE__;
    h[14]=0; h[0]=h[1]=255;
    if (nwBase(a,b,1)) return __LINE__;
    h[0]=1; h[2]=h[3]=0;
    if (nwBase(a,b,1)) return __LINE__;
    h[2]=1;
    memcpy(r+22,&mask,8);
    if (nwBase(a,b,1) != 0xf1200000) return __LINE__;
    h[9]=0; h[10]=3; h[11]=4;
    if (nwBase(a,b,2)) return __LINE__;
    nwSpan(h,r,0x1234000000ULL,0x4000,1);
    if (nwBase(a,b,2) != 0x1234000000ULL || nwBase(a,b,1)) return __LINE__;
    h[20] ^= 1;
    if (nwBase(a,b,2)) return __LINE__;
    nwSpan(h,r,0x80000,0x4000,1);
    if (nwBase(a,b,2)) return __LINE__;
    nwSpan(h,r,0x101000,0x4000,1);
    if (nwBase(a,b,2)) return __LINE__;
    nwSpan(h,r,0x100000,0x6000,1);
    if (nwBase(a,b,2)) return __LINE__;
    nwSpan(h,r,0x80000000,0x80000000,1);
    if (nwBase(a,b,2)) return __LINE__;
    nwSpan(h,r,0x800000000000ULL,0x4000,1);
    if (nwBase(a,b,2)) return __LINE__;
    nwSpan(h,r,0xffffffffffffc000ULL,0x8000,1);
    if (nwBase(a,b,2)) return __LINE__;
    nwSpan(h,r,0x7fffffffc000ULL,0x4000,1);
    if (nwBase(a,b,2) != 0x7fffffffc000ULL) return __LINE__;
    return 0;
}
