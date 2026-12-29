/* Guest only. Synthetic PAs and IOVAs are numbers, never pointers. */
extern uint64_t scDma(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)
    __asm__("fk_5_scDma");
enum { SD_RID, SD_EPOCH, SD_VER, SD_CAP, SD_ECAP, SD_TABLES, SD_PA,
       SD_ARENA, SD_SIZE, SD_IOVA, SD_COUNT };
static _Alignas(4096) uint64_t sdPages[7][512];
static _Alignas(4096) uint8_t sdPayload[0x300000];
static uint64_t sdExpected[7][512];

/* Independent positive list: first page, page count, device permissions.
   All unnamed pages, including the last 256 slots, must be exactly zero. */
static unsigned sdRights(unsigned page) {
    static const unsigned spans[][3] = {
        {0,2,1}, {2,1,3}, {3,10,1},           /* context, info, commands */
        {16,32,1}, {48,8,2}, {56,1,2},        /* free, completion, status */
        {64,64,2}, {128,8,1}, {136,10,1},     /* RX, IML, PNVM */
        {160,76*8,1}                          /* LMAC, UMAC, paging */
    };
    for (unsigned i=0;i<sizeof spans/sizeof spans[0];++i)
        if (page-spans[i][0]<spans[i][1]) return spans[i][2];
    return 0;
}

/* Follow all four pointers. Reject non-4K entries or a walk leaving the
   five-page grant. Permissions must hold at every level of translation. */
static uint64_t sdWalk(uint64_t base, uint64_t va, unsigned access) {
    if (va>>48) return 0;
    uint64_t table=base;
    for (unsigned shift=39;shift>=12;shift-=9) {
        if (table<base || table-base>=0x5000 || table%4096) return 0;
        uint64_t e=sdPages[1+(table-base)/4096][(va>>shift)&511];
        if ((e & 0xffc) || (e & access)!=access) return 0;
        table=e & ~UINT64_C(4095);
    }
    return table+(va & 4095);
}

static int sdBuild(const uint64_t *grant) {
    uint64_t base=grant[SD_TABLES], pa=grant[SD_PA], va=grant[SD_IOVA];
    uint64_t saved[SD_COUNT];
    memcpy(saved,grant,sizeof saved);
    memset(sdPages,0xe7,sizeof sdPages);
    memset(sdExpected,0,sizeof sdExpected);
    memset(sdExpected[0],0xe7,4096);
    memset(sdExpected[6],0xe7,4096);
    if (scDma((uintptr_t)sdPages[1],0x5000,(uintptr_t)grant,sizeof saved,9)!=base ||
        memcmp(saved,grant,sizeof saved)) return __LINE__;
    sdExpected[1][0]=base+4096+3;
    sdExpected[2][0]=base+8192+3;
    for (unsigned i=0;i<2;++i)
        sdExpected[3][va/0x200000+i]=base+(3+i)*4096+3;
    for (unsigned page=0;page<1024;++page) {
        unsigned rights=sdRights(page);
        uint64_t off=page*4096;
        if (rights) sdExpected[4+page/512][page%512]=pa+off+rights;
        for (unsigned access=1;access<=4;++access) {
            int allowed=(rights & access)==access;
            if (sdWalk(base,va+off,access)!=(allowed ? pa+off : 0) ||
                sdWalk(base,va+off+4095,access)!=(allowed ? pa+off+4095 : 0))
                return __LINE__;
        }
    }
    if (memcmp(sdPages,sdExpected,sizeof sdPages) || sdWalk(base,va-1,1) ||
        sdWalk(base,va+0x400000,1) || sdWalk(base,va+(UINT64_C(1)<<30),1) ||
        sdWalk(base,va+(UINT64_C(1)<<39),1)) return __LINE__;
    return 0;
}

static int testWlanDma(void) {
    const uint64_t out=(uintptr_t)sdPages[1], a=(uintptr_t)sdPayload;
    uint64_t grant[SD_COUNT]={0xa3,9,0x71,UINT64_C(0xe9de008cee690402),
        UINT64_C(0x12c89804f0efda),0x100000,0x105000,a,sizeof sdPayload,0x200000};
    const uint64_t g=(uintptr_t)grant, n=sizeof grant;
    memset(sdPayload,0x6d,sizeof sdPayload);
    /* Adjacency in both orders, PA limits and first/last possible PDEs. */
    int error=sdBuild(grant);
    if (error) return error;
    grant[SD_IOVA]=0x3fc00000;
    grant[SD_TABLES]=0x7fffb000;
    grant[SD_PA]=0x7fcfb000;
    error=sdBuild(grant);
    if (error) return error;
    grant[SD_IOVA]=0x2000000;
    grant[SD_TABLES]=0x100000;
    grant[SD_PA]=0x7fd00000;
    error=sdBuild(grant);
    if (error) return error;
    grant[SD_PA]=0x105000;
    /* Rejection must not touch even the stale image from a prior call. */
    const uint64_t bad[][2]={
        {SD_RID,0xa2}, {SD_RID,0x1a3}, {SD_EPOCH,0}, {SD_EPOCH,10}, {SD_VER,0x70},
        {SD_CAP,grant[SD_CAP]^(1<<22)}, {SD_CAP,grant[SD_CAP]^(1<<10)},
        {SD_ECAP,grant[SD_ECAP]^(UINT64_C(1)<<46)},
        {SD_TABLES,0xff000}, {SD_TABLES,0x7fffc000}, {SD_TABLES,0x100001},
        {SD_TABLES,0x101000}, {SD_TABLES,0x105000}, {SD_TABLES,0x404000},
        {SD_TABLES,UINT64_MAX-4095}, {SD_PA,0xff000}, {SD_PA,0x7fd01000},
        {SD_PA,0x104000}, {SD_PA,0x105001}, {SD_PA,UINT64_MAX-4095},
        {SD_ARENA,0}, {SD_ARENA,a+1}, {SD_ARENA,0x7fffffd01000},
        {SD_ARENA,out}, {SD_ARENA,out+0x4000}, {SD_ARENA,out-0x2ff000},
        {SD_SIZE,0x2fffff}, {SD_SIZE,0x300001}, {SD_IOVA,0}, {SD_IOVA,0x100000},
        {SD_IOVA,0x201000}, {SD_IOVA,0x3fe00000}, {SD_IOVA,UINT64_MAX-0x1fffff}
    };
    for (unsigned i=0;i<sizeof bad/sizeof bad[0];++i) {
        unsigned index=bad[i][0];
        uint64_t old=grant[index];
        grant[index]=bad[i][1];
        if (scDma(out,0x5000,g,n,9) || memcmp(sdPages,sdExpected,sizeof sdPages))
            return __LINE__;
        grant[index]=old;
    }
    if (scDma(0,0x5000,g,n,9) || scDma(out+8,0x5000,g,n,9) ||
        scDma(0x7fffffffc000,0x5000,g,n,9) || scDma(out,0x4fff,g,n,9) ||
        scDma(out,0x5001,g,n,9) || scDma(out,0x5000,0,n,9) ||
        scDma(out,0x5000,g+1,n,9) || scDma(out,0x5000,0x7fffffffffb8,n,9) ||
        scDma(out,0x5000,g,n-1,9) || scDma(out,0x5000,g,n+1,9) ||
        scDma(out,0x5000,g,n,10)) return __LINE__;
    grant[SD_EPOCH]=0;
    if (scDma(out,0x5000,g,n,0) || memcmp(sdPages,sdExpected,sizeof sdPages))
        return __LINE__;
    grant[SD_EPOCH]=9;
    for (unsigned i=0;i<sizeof sdPayload;++i)
        if (sdPayload[i]!=0x6d) return __LINE__;
    /* Neither the payload nor the last table page can house the grant. */
    uint8_t *inside=sdPayload+sizeof sdPayload-n;
    memcpy(inside,grant,n);
    if (scDma(out,0x5000,(uintptr_t)inside,n,9) || memcmp(inside,grant,n) ||
        memcmp(sdPages,sdExpected,sizeof sdPages)) return __LINE__;
    memcpy(sdPages[5],grant,n);
    memcpy(sdExpected[5],grant,n);
    if (scDma(out,0x5000,(uintptr_t)sdPages[5],n,9) ||
        memcmp(sdPages,sdExpected,sizeof sdPages)) return __LINE__;
    return 0;
}
