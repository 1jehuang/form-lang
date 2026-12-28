/* Guest-only caller and independent decoder. No physical or device
   address below is ever used as a pointer. */
extern uint64_t vtPrepare(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)
    __asm__("fk_6_vtPrepare");

/* Each side of the borrowed five pages has a full canary page. */
static _Alignas(4096) uint64_t vtRam[7][512];
static uint64_t vtExpect[7][512];

enum { VT_UNIT, VT_VERSION, VT_CAP, VT_ECAP, VT_GSTS, VT_FSTS, VT_RID,
       VT_EPOCH, VT_OUT, VT_TABLES, VT_SIZE, VT_DMA, VT_BYTES, VT_WORDS };

static int vtImage(const uint64_t *cfg) {
    uint64_t base = cfg[VT_TABLES], dma = cfg[VT_DMA];
    unsigned rid = cfg[VT_RID];
    memset(vtExpect,0,sizeof vtExpect);
    memset(vtExpect[0],0xa5,sizeof vtExpect[0]);
    memset(vtExpect[6],0xa5,sizeof vtExpect[6]);
    vtExpect[1][2*(rid/256)] = base + 4097;
    vtExpect[2][2*(rid%256)] = base + 8193;
    vtExpect[2][2*(rid%256)+1] = 257;
    vtExpect[3][0] = base + 12291;
    vtExpect[4][0] = base + 16387;
    for (unsigned page = 1; page <= 7; ++page)
        vtExpect[5][page] = dma + (page-1)*4096 + (page == 1 || page == 3 ? 1 : 2);
    return memcmp(vtRam,vtExpect,sizeof vtRam);
}

/* Follow actual root, context and three second-level pointers. An
   out-of-aperture pointer, missing permission or large page is a miss. */
static uint64_t vtEntry(uint64_t base, uint64_t pa, unsigned slot) {
    if (pa < base || pa-base >= 5*4096 || pa%4096 || slot >= 512) return 0;
    return vtRam[1+(pa-base)/4096][slot];
}

static uint64_t vtWalk(uint64_t base, unsigned rid, uint64_t va, unsigned access) {
    if (rid > 0xffff || va >> 39) return 0;
    uint64_t root = vtEntry(base,base,2*(rid/256));
    if ((root & 4095) != 1) return 0;
    uint64_t ctx = vtEntry(base,root-1,2*(rid%256));
    if ((ctx & 4095) != 1 || vtEntry(base,root-1,2*(rid%256)+1) != 257) return 0;
    uint64_t pa = ctx-1;
    for (unsigned shift = 30; shift >= 12; shift -= 9) {
        uint64_t e = vtEntry(base,pa,(va >> shift) & 511);
        if ((e & access) != access || (e & 0xffc)) return 0;
        pa = e & ~UINT64_C(4095);
    }
    return pa + (va & 4095);
}

static int vtCheck(uint8_t *t, uint64_t *cfg) {
    uint64_t base = cfg[VT_TABLES], dma = cfg[VT_DMA];
    unsigned rid = cfg[VT_RID];
    memset(vtRam,0xa5,sizeof vtRam);
    if (vtPrepare((uintptr_t)t,120,rid,(uintptr_t)cfg,8*VT_WORDS,cfg[VT_EPOCH]) != base)
        return __LINE__;
    if (vtImage(cfg)) return __LINE__;
    for (unsigned page = 0; page < 512; ++page) {
        uint64_t va = page*4096+4095;
        int read = page == 1 || page == 3;
        uint64_t expected = page && page <= 7 ? dma + va-4096 : 0;
        if (vtWalk(base,rid,va,1) != (read ? expected : 0) ||
            vtWalk(base,rid,va,2) != (read ? 0 : expected) ||
            vtWalk(base,rid,va,3)) return __LINE__;
    }
    if (vtWalk(base,rid^1,0x1000,1) || vtWalk(base,rid^256,0x1000,1) ||
        vtWalk(base,rid,0x201000,1) || vtWalk(base,rid,0x40001000,1) ||
        vtWalk(base,rid,UINT64_C(0x8000001000),1) || vtWalk(base,rid,dma,1) ||
        vtWalk(base,rid,base,2)) return __LINE__;
    return 0;
}

static int testVtd(void) {
    uint8_t t[120];
    dmTable(t);
    /* Disabled, coherent, SAGAW=39, MGAW=39, ZLR. Tables just before DMA. */
    uint64_t cfg[VT_WORDS] = {
        0xfed90000,0x10,(1 << 22) | (38 << 16) | (1 << 9) | 2,1,0,0,0x021b,91,(uintptr_t)vtRam[1],
        0x100000,0x5000,0x105000,0x7000
    };
    int error;
    uint64_t p = (uintptr_t)t, record = (uintptr_t)cfg;
    error = vtCheck(t,cfg);
    if (error) return error;
    /* Build actual admin/IO SQEs against the translated addresses. */
    static _Alignas(4096) uint64_t pool[7][512];
    uint64_t asq = (uintptr_t)pool[0], sq = (uintptr_t)pool[2];
    uint64_t req[] = {2,9,1,2048,1,2,4096,0x6000,8192};
    if (!naBuild(asq,0,1,0,0x5000,1) || !naBuild(asq,1,4,0,0x4000,2) ||
        !naBuild(asq,2,5,0,0x3000,3) || !nioBuild(sq,64,0,(uintptr_t)req)) return __LINE__;
    unsigned rid = cfg[VT_RID];
    uint64_t base = cfg[VT_TABLES], dma = cfg[VT_DMA];
    if (vtWalk(base,rid,0x1000,1) != dma || vtWalk(base,rid,0x2000,2) != dma+4096 ||
        vtWalk(base,rid,pool[0][3],2) != dma+4*4096 ||
        vtWalk(base,rid,pool[0][11],2) != dma+3*4096 ||
        vtWalk(base,rid,pool[0][19],1) != dma+2*4096 ||
        vtWalk(base,rid,pool[2][3],2) != dma+5*4096 ||
        vtWalk(base,rid,pool[2][4],2) != dma+6*4096 ||
        vtWalk(base,rid,pool[2][3],1)) return __LINE__;
    /* Opposite adjacency, maximal RID, last available table page. */
    cfg[VT_TABLES] = 0x7fffb000;
    cfg[VT_DMA] = 0x7fff4000;
    cfg[VT_RID] = 0xffff;
    cfg[VT_UNIT] = 0xfed92000;
    error = vtCheck(t,cfg);
    if (error) return error;
    cfg[VT_TABLES] = base;
    cfg[VT_DMA] = 0x7fff9000;
    cfg[VT_RID] = 0;
    cfg[VT_UNIT] = 0xfed90000;
    error = vtCheck(t,cfg);
    if (error) return error;
    cfg[VT_RID] = rid;
    cfg[VT_DMA] = dma;
    /* Mutate one live field per trial. An incorrect RID still routes to
       the same DRHD. None of these errors may touch the previous image. */
    static const uint64_t bad[][2] = {
        {VT_UNIT,0xfed92000}, {VT_VERSION,0x20}, {VT_CAP,0x260202},
        {VT_CAP,0x660402}, {VT_CAP,0x650202}, {VT_CAP,0x740202}, {VT_CAP,0x660207},
        {VT_ECAP,0}, {VT_ECAP,0x80000000001}, {VT_GSTS,0x80000000}, {VT_FSTS,2},
        {VT_RID,0}, {VT_EPOCH,90}, {VT_EPOCH,0}, {VT_OUT,0},
        {VT_TABLES,0xff000}, {VT_TABLES,0x7fffc000}, {VT_TABLES,0x100001},
        {VT_TABLES,0x101000}, {VT_TABLES,0x105000}, {VT_TABLES,0x10b000},
        {VT_SIZE,0x4fff}, {VT_SIZE,0x5001}, {VT_DMA,0xff000}, {VT_DMA,0x7fffa000},
        {VT_DMA,0x104000}, {VT_DMA,0x105001}, {VT_DMA,UINT64_MAX-4095},
        {VT_BYTES,0x6fff}, {VT_BYTES,0x7001}
    };
    for (unsigned i = 0; i < sizeof bad/sizeof bad[0]; ++i) {
        unsigned key = bad[i][0];
        uint64_t saved = cfg[key];
        cfg[key] = bad[i][1];
        if (vtPrepare(p,120,rid,record,sizeof cfg,91) ||
            memcmp(vtRam,vtExpect,sizeof vtRam)) return __LINE__;
        cfg[key] = saved;
    }
    if (vtPrepare(p,120,rid,record,sizeof cfg-1,91) || vtPrepare(p,120,rid,0,sizeof cfg,91) ||
        vtPrepare(p,120,rid,record,sizeof cfg,0) || vtPrepare(p,120,0,record,sizeof cfg,91))
        return __LINE__;
    cfg[VT_EPOCH] = 0;
    if (vtPrepare(p,120,rid,record,sizeof cfg,0)) return __LINE__;
    cfg[VT_EPOCH] = 91;
    cfg[VT_OUT]++;
    if (vtPrepare(p,120,rid,record,sizeof cfg,91)) return __LINE__;
    cfg[VT_OUT]--;
    t[9] ^= 1;
    if (vtPrepare(p,120,rid,record,sizeof cfg,91) || memcmp(vtRam,vtExpect,sizeof vtRam))
        return __LINE__;
    t[9] ^= 1;
    /* Even the last page must not contain the immutable descriptor or DMAR. */
    memcpy(vtRam[5],cfg,sizeof cfg);
    memcpy(vtRam[1],t,sizeof t);
    memcpy(vtExpect,vtRam,sizeof vtRam);
    if (vtPrepare(p,120,rid,(uintptr_t)vtRam[5],sizeof cfg,91) ||
        vtPrepare((uintptr_t)vtRam[1],120,rid,record,sizeof cfg,91) ||
        memcmp(vtRam,vtExpect,sizeof vtRam)) return __LINE__;
    return 0;
}
