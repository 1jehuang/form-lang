extern uint64_t grHeader(uint64_t,uint64_t,uint64_t) __asm__("fk_3_grHeader");
extern uint64_t grArray(uint64_t,uint64_t,uint64_t) __asm__("fk_3_grArray");

static uint32_t grReference(const uint8_t *p, size_t n) {
    uint32_t c = UINT32_MAX;
    for (size_t i = 0; i < n; ++i) {
        c ^= p[i];
        for (unsigned j = 0; j < 8; ++j)
            c = (c >> 1) ^ ((c & 1) ? 0xedb88320u : 0u);
    }
    return ~c;
}
static void grPut(uint8_t *p, uint64_t v, unsigned n) {
    for (unsigned j = 0; j < n; ++j) p[j] = (uint8_t)(v >> (8*j));
}
static void grSeal(uint8_t *h) {
    memset(h+16, 0, 4);
    grPut(h+16, grReference(h,92), 4);
}
static int testGptRead(void) {
    static uint8_t h[4096], a[16384];
    uint64_t hp = (uint64_t)(uintptr_t)h, ap = (uint64_t)(uintptr_t)a;
    memset(a,0,sizeof a);
    a[16] = 7;
    a[16383] = 3;
    for (unsigned bytes = 512; bytes <= 4096; bytes *= 8) {
        uint64_t first = 2 + sizeof a / bytes, count = 2 * first;
        memset(h,0,sizeof h);
        memcpy(h,"EFI PART",8);
        h[10] = 1;
        h[12] = 92;
        h[24] = 1;
        grPut(h+32,count-1,8);
        grPut(h+40,first,8);
        grPut(h+48,first,8);
        h[71] = 1;
        h[72] = 2;
        h[80] = h[84] = 128;
        grPut(h+88,grReference(a,sizeof a),4);
        grSeal(h);
        if (grHeader(hp,bytes,count) != 1) return __LINE__;
        if (grHeader(hp,bytes-1,count) || grHeader(hp,bytes,0)) return __LINE__;
        if (grArray(ap,sizeof a,hp) != 1) return __LINE__;
        if (grArray(ap,16383,hp) || grArray(ap,16385,hp)) return __LINE__;
        a[16383] ^= 1;
        if (grArray(ap,sizeof a,hp)) return __LINE__;
        a[16383] ^= 1;
        h[16] ^= 1;
        if (grHeader(hp,bytes,count)) return __LINE__;
        const unsigned offsets[] = {0,8,12,20,24,32,40,48,71,72,80,84};
        for (size_t i=0; i<sizeof offsets/sizeof offsets[0]; ++i) {
            h[offsets[i]] ^= 1;
            grSeal(h);
            if (grHeader(hp,bytes,count)) return __LINE__;
            h[offsets[i]] ^= 1;
        }
        grPut(h+40,first-1,8);
        grSeal(h);
        if (grHeader(hp,bytes,count)) return __LINE__;
        grPut(h+40,first,8);
        grPut(h+32,UINT64_MAX-1,8);
        grPut(h+48,UINT64_MAX-first,8);
        grSeal(h);
        if (grHeader(hp,bytes,UINT64_MAX) != 1) return __LINE__;
        grPut(h+48,UINT64_MAX,8);
        grSeal(h);
        if (grHeader(hp,bytes,UINT64_MAX)) return __LINE__;
    }
    return 0;
}
