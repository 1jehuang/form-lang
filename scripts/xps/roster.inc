/* Synthetic, stable little-endian MADTs. No firmware calls or MMIO. */
extern uint64_t smRoster(uint64_t, uint64_t, uint64_t, uint64_t) __asm__("fk_4_smRoster");

static uint64_t rosterVector(uint8_t *p, uint32_t len, uint64_t bsp, uint32_t *dst) {
    memcpy(p + 4, &len, 4);
    p[9] = 0;
    unsigned sum = 0;
    for (uint32_t i = 0; i < len; ++i) sum += p[i];
    p[9] = (uint8_t)(0u - sum);
    return smRoster((uintptr_t)p, len, bsp, (uintptr_t)dst);
}

static int testRoster(void) {
    static const uint8_t ids[] = {0,8,16,24,32,34,36,38,40,42,44,46,64,66,68,70};
    static const uint8_t header[44] = {'A','P','I','C',[8]=5,[38]=0xe0,[39]=0xfe,[40]=1};
    static uint8_t table[65537];
    static uint32_t words[1026];
    uint8_t *p = table;
    uint32_t *out = words + 1;
    memcpy(p, header, sizeof header);
    memset(words, 0xa5, sizeof words);

    /* Every possible BSP slot and enabled count, in both encodings and
       a permutation mixing them. Exercise APIC zero as an AP as well. */
    for (unsigned mode = 0; mode < 3; ++mode) {
        unsigned len = 44;
        uint32_t expected[16];
        for (unsigned i = 0; i < 16; ++i) {
            uint8_t id = ids[mode == 2 ? ((i*5+7) & 15) : i];
            expected[i] = id;
            uint8_t cpu[] = {0,8,(uint8_t)(80+i),id,1,0,0,0};
            uint8_t x2[] = {9,16,0,0,id,0,0,0,1,0,0,0,(uint8_t)(80+i),0,0,128};
            int ext = mode == 1 || (mode == 2 && i % 2);
            unsigned width = ext ? sizeof x2 : sizeof cpu;
            memcpy(p+len, ext ? x2 : cpu, width);
            len += width;
            for (unsigned j = 0; j <= i; ++j) {
                if (rosterVector(p,len,expected[j],out) != i+1 || out[0] != expected[j]) return __LINE__;
                unsigned k = 1;
                for (unsigned a = 0; a <= i; ++a)
                    if (a != j && out[k++] != expected[a]) return __LINE__;
            }
        }
        if (rosterVector(p,len,71,out)) return __LINE__;
        const uint8_t extra[] = {0,8,113,71,1,0,0,0};
        memcpy(p+len,extra,sizeof extra);
        if (rosterVector(p,len+8,0,out) || rosterVector(p,len+8,71,out)) return __LINE__;
    }

    const uint8_t rows[] = {
        0,8,5,0,1,0,0,0,                              /* 44: LAPIC 0 */
        9,16,0,0,70,0,0,0,1,0,0,0,5,0,0,128,         /* 52: high UID, same low byte */
        0,8,9,8,0,0,0,0,                              /* 68: disabled */
        1,12,3,0,0,0,0xc0,0xfe,0,0,0,0,              /* 76: I/O APIC */
        2,10,0,9,9,0,0,0,15,0,                       /* 88: ISA override */
        3,8,0,0,4,0,0,0,                              /* 98: NMI source */
        4,6,255,5,0,1,                                /* 106: local NMI */
        10,12,0,0,255,255,255,255,1,0,0,0             /* 112: x2APIC NMI */
    };
    memcpy(p+44,rows,sizeof rows);
    const unsigned len = 44 + sizeof rows;
    if (rosterVector(p,len,70,out) != 2 || out[0] != 70 || out[1] != 0 ||
        rosterVector(p,len,8,out) || rosterVector(p,len,255,out) ||
        rosterVector(p,len,UINT64_MAX,out)) return __LINE__;
    const uint8_t bad[][2] = {
        {0,0},{8,0},{36,1},{40,0},{40,3},{43,1},{45,0},{45,1},{45,7},{45,9},{45,255},
        {47,255},{48,0},{48,2},{48,3},{49,1},{53,15},{53,17},{54,1},{55,1},{56,0},
        {56,255},{57,1},{59,128},{60,2},{60,3},{63,1},{67,0},{70,5},{71,0},{71,70},
        {71,255},{72,2},{76,5},{76,6},{76,128},{77,11},{79,1},{90,1},{96,2},{96,8},
        {96,16},{99,9},{100,8},{111,2},{113,11},{120,2},{123,1}
    };
    for (size_t i = 0; i < sizeof bad / sizeof bad[0]; ++i) {
        unsigned off = bad[i][0];
        uint8_t save = p[off];
        p[off] = bad[i][1];
        if (rosterVector(p,len,0,out)) return __LINE__;
        p[off] = save;
    }
    memset(p+56,255,4);
    if (rosterVector(p,len,0,out)) return __LINE__;
    memcpy(p+44,rows,sizeof rows);
    for (unsigned n = 43; n < 68; ++n)
        if (n != 52 && rosterVector(p,n,0,out)) return __LINE__;
    const uint8_t wake[16] = {16,16};
    memcpy(p+len,wake,sizeof wake);
    if (rosterVector(p,len+16,0,out) || rosterVector(p,len-1,0,out)) return __LINE__;

    /* Maximal identity set: disabled entries still consume scratch rows. */
    for (unsigned i = 0; i < 255; ++i) {
        uint8_t cpu[] = {0,8,(uint8_t)i,(uint8_t)i,i==254,0,0,0};
        memcpy(p+44+8*i,cpu,8);
    }
    if (rosterVector(p,44+255*8,254,out) != 1 || out[0] != 254 ||
        rosterVector(p,44+255*8,0,out)) return __LINE__;
    memcpy(p+44+255*8,p+44,8);
    if (rosterVector(p,44+256*8,254,out)) return __LINE__;
    const uint8_t lint[] = {4,6,255,0,0,1};
    memcpy(p+44,rows,8);
    for (unsigned i = 52; i < 65536; i += 6) memcpy(p+i,lint,6);
    if (rosterVector(p,65536,0,out) != 1 || out[0] != 0 ||
        rosterVector(p,65537,0,out)) return __LINE__;
    if (words[0] != 0xa5a5a5a5) return __LINE__;
    for (unsigned i = 2104/4; i <= 1024; ++i) if (out[i] != 0xa5a5a5a5) return __LINE__;

    /* An invalid destination must not modify a single byte, including
       partial overlaps in either direction. Exact adjacency is legal. */
    static uint32_t arena[3072], saved[3072];
    memset(arena,0xcc,sizeof arena);
    uint8_t *src = (uint8_t *)(arena + 1024);
    memcpy(src,p,52);
    if (rosterVector(src,52,0,arena) != 1 || rosterVector(src,52,0,arena+1037) != 1) return __LINE__;
    uintptr_t a = (uintptr_t)src;
    uint64_t invalid[] = {0,4092,0x7ffffffff004ULL,UINT64_MAX-3,a-4095,a-4092,a,a+48,a+53};
    memcpy(saved,arena,sizeof arena);
    for (size_t i = 0; i < sizeof invalid / sizeof invalid[0]; ++i)
        if (smRoster(a,52,0,invalid[i]) || memcmp(saved,arena,sizeof arena)) return __LINE__;
    if (smRoster(a,51,0,(uintptr_t)arena) || smRoster(a,53,0,(uintptr_t)arena) ||
        smRoster(a,UINT64_MAX,0,(uintptr_t)arena) || memcmp(saved,arena,sizeof arena)) return __LINE__;
    return 0;
}
