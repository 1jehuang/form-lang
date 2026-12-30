/* Disposable guests only. WlanDma.inc supplies sdPayload and the independent
 * positive-list sdRights oracle. All PAs and IOVAs below are just numbers. */
extern uint64_t scDomain(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)
    __asm__("fk_6_scDomain");
extern uint64_t scDomainCheck(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)
    __asm__("fk_6_scDomainCheck");

/* Isolated vector preconditions for a completed scWake. No firmware run. */
static void domainSeed(uint64_t a, uint64_t epoch, uint64_t bar, uint64_t *g,
                       uint64_t out, uint64_t root, uint64_t pa, uint64_t iova) {
    static const uint8_t firmware[88];
    uint8_t *s=(uint8_t *)(uintptr_t)a+0xd000;
    const uint64_t state[]={8,epoch,iova,(uintptr_t)firmware,sizeof firmware};
    const uint64_t power[]={0x24,0,4,9,0,epoch,0x2000,UINT64_C(0x21113125a57e0480)};
    const uint64_t grant[]={0xa3,epoch,0x71,UINT64_C(0xe9de008cee690402),
        UINT64_C(0x12c89804f0efda),root+0x4000,pa,a,0x300000,iova,
        out,root,0x9000,pa,epoch,31,0,0,epoch-1,0};
    memset(s,0,4096);
    memcpy(s,state,sizeof state);
    memcpy(s+0xd40,power,sizeof power);
    memcpy(s+0xf08,&bar,sizeof bar);
    memcpy(g,grant,sizeof grant);
}

static _Alignas(4096) uint64_t domainPages[11][512];
static uint64_t domainExpected[11][512];
static _Alignas(4096) uint8_t domainWindow[0x4000];

static int domainImage(uint64_t root, uint64_t pa, uint64_t iova, uint64_t epoch) {
    const uint64_t a=(uintptr_t)sdPayload, bar=(uintptr_t)domainWindow;
    const uint64_t out=(uintptr_t)domainPages[1], rt=root | (UINT64_C(1)<<10);
    uint64_t g[20], expected[20], phase=1;
    const uint64_t grant=(uintptr_t)g;
    uint8_t ctl[4096];
    domainSeed(a,epoch,bar,g,out,root,pa,iova);
    memcpy(expected,g,sizeof g);
    expected[18]=epoch;
    expected[19]=rt;
    memcpy(ctl,sdPayload+0xd000,sizeof ctl);
    memcpy(ctl,&phase,8);
    memcpy(ctl+128,g+5,8);
    memset(domainPages,0x5a,sizeof domainPages);
    memset(domainExpected,0,sizeof domainExpected);
    memset(domainExpected[0],0x5a,4096);
    memset(domainExpected[10],0x5a,4096);
    /* Bus, DevFn[7], DevFn[6:0], implied PASID zero, DID one. */
    domainExpected[1][g[0]>>7]=(root+4096) | 1;
    domainExpected[2][(g[0]&127)*4]=(root+2*4096) | 1;
    domainExpected[3][0]=(root+3*4096) | 1;
    domainExpected[4][0]=g[5] | (2<<6) | (2<<2) | 1;
    domainExpected[4][1]=1;
    domainExpected[5][0]=(g[5]+4096) | 3;
    domainExpected[6][0]=(g[5]+8192) | 3;
    for (unsigned i=0;i<2;++i)
        domainExpected[7][(iova>>21)+i]=(g[5]+(3+i)*4096) | 3;
    for (unsigned p=0;p<1024;++p) {
        unsigned rights=sdRights(p);
        if (rights) domainExpected[8+p/512][p%512]=(pa+4096*p) | rights;
    }
    if (scDomainCheck(a,epoch,bar,grant,out,0x9000) ||
        scDomain(a,epoch,bar,grant,out,0x9000)!=rt ||
        scDomain(a,epoch,bar,grant,out,0x9000) ||
        scDomainCheck(a,epoch,bar,grant,out,0x9000)!=rt ||
        memcmp(g,expected,sizeof g) || memcmp(ctl,sdPayload+0xd000,sizeof ctl) ||
        memcmp(domainPages,domainExpected,sizeof domainPages)) return __LINE__;
    /* Exhaust the source-ID namespace independently of the image builder.
       In particular 01:00.0 (the XPS NVMe on this unit) must be absent. */
    for (unsigned rid=0;rid<65536;++rid) {
        uint64_t entry=domainPages[1][(rid>>8)*2+((rid>>7)&1)];
        unsigned present=0;
        if (entry&1) {
            if (entry!=root+0x1001) return __LINE__;
            present=domainPages[2][(rid&127)*4]&1;
        }
        if (present!=(rid==0xa3)) return __LINE__;
    }
    /* Competing root/context, alias, extra PASID, TT/AW/DID, stale parent,
       general permission changes, CPU holes, padding and last table byte. */
    const unsigned mutations[][2]={
        {0,1},{8,1},{16,1},{4088,1},{0x1000,1},{0x1440,1},{0x1460,8},
        {0x1460,4},{0x1468,1},{0x1478,1},{0x1480,1},{0x2000,1},{0x2008,1},
        {0x3000,4},{0x3000,0x180},{0x3008,1},{0x3040,1},{0x4000,1},
        {0x5000,2},{0x6000,1},{0x6000+(unsigned)(iova>>18),0x80},
        {0x6008+(unsigned)(iova>>18),4096},{0x7000,2},{0x7010,1},
        {0x7068,1},{0x7180,1},{0x71c8,2},{0x7200,1},{0x8000,1},
        {0x87f8,2},{0x8800,1},{0x8ff8,1}
    };
    for (unsigned i=0;i<sizeof mutations/sizeof *mutations;++i) {
        unsigned off=mutations[i][0];
        uint64_t *entry=&domainPages[1+off/4096][off%4096/8];
        *entry^=mutations[i][1];
        if (scDomainCheck(a,epoch,bar,grant,out,0x9000)) return __LINE__;
        *entry^=mutations[i][1];
    }
    for (unsigned i=0;i<20;++i) {
        g[i]^=1;
        if (scDomainCheck(a,epoch,bar,grant,out,0x9000)) return __LINE__;
        g[i]^=1;
    }
    const unsigned state[]={0,8,16,128,0xf00,0xf08};
    for (unsigned i=0;i<sizeof state/sizeof *state;++i) {
        sdPayload[0xd000+state[i]]^=1;
        if (scDomainCheck(a,epoch,bar,grant,out,0x9000)) return __LINE__;
        sdPayload[0xd000+state[i]]^=1;
    }
    if (scDomainCheck(a,epoch,bar,grant,out,0x9000)!=rt ||
        memcmp(g,expected,sizeof g) || memcmp(ctl,sdPayload+0xd000,sizeof ctl) ||
        memcmp(domainPages,domainExpected,sizeof domainPages)) return __LINE__;
    return 0;
}

static int testWlanDomain(void) {
    const uint64_t a=(uintptr_t)sdPayload, bar=(uintptr_t)domainWindow;
    const uint64_t out=(uintptr_t)domainPages[1];
    uint64_t g[20], saved[20];
    const uint64_t grant=(uintptr_t)g;
    uint8_t ctl[4096];
    memset(domainWindow,0x9b,sizeof domainWindow);
    int error=domainImage(0x100000,0x109000,0x200000,1);
    if (error) return error;
    error=domainImage(0x7fff7000,0x7fcf7000,0x3fc00000,UINT64_MAX);
    if (error) return error;
    domainSeed(a,9,bar,g,out,0x400000,0x100000,0x2000000);
    memcpy(ctl,sdPayload+0xd000,sizeof ctl);
    for (unsigned i=0;i<20;++i) {
        g[i]^=1;
        memcpy(saved,g,sizeof g);
        if (scDomain(a,9,bar,grant,out,0x9000) || memcmp(saved,g,sizeof g)) return __LINE__;
        g[i]^=1;
    }
    const uint64_t deny[][2]={
        {0,0x1a3},{1,10},{2,0x10},{3,g[3]^(UINT64_C(1)<<22)},
        {4,g[4]^(UINT64_C(1)<<43)},{4,g[4]^(UINT64_C(1)<<46)},
        {4,g[4]|1},{5,g[5]+4096},{6,0x500000},{10,out+4096},
        {11,0x401000},{12,0x5000},{13,0x500000},{14,10},{15,15},{15,63},
        {16,0x400400},{17,0x80000000},{17,UINT64_C(1)<<32},
        {18,9},{18,10},{18,UINT64_MAX},{19,0x400400},{19,0x500400}
    };
    for (unsigned i=0;i<sizeof deny/sizeof *deny;++i) {
        unsigned field=deny[i][0];
        uint64_t old=g[field];
        g[field]=deny[i][1];
        memcpy(saved,g,sizeof g);
        if (scDomain(a,9,bar,grant,out,0x9000) || memcmp(saved,g,sizeof g)) return __LINE__;
        g[field]=old;
    }
    /* A stale controller or partial service cannot enter this cold path. */
    const unsigned stale[]={0,8,16,128,0xd70,0xf00,0xf08};
    for (unsigned i=0;i<sizeof stale/sizeof *stale;++i) {
        sdPayload[0xd000+stale[i]]^=1;
        if (scDomain(a,9,bar,grant,out,0x9000)) return __LINE__;
        sdPayload[0xd000+stale[i]]^=1;
    }
    /* All five second-stage pages still clear: collision is in prefix only. */
    for (unsigned i=1;i<=4;++i) {
        g[6]=g[13]=0x100000+i*4096;
        if (scDomain(a,9,bar,grant,out,0x9000)) return __LINE__;
    }
    g[6]=g[13]=0x500000;
    g[11]=0xff000; /* suffix PA now admissible, only the root is too low */
    g[5]=g[11]+0x4000;
    if (scDomain(a,9,bar,grant,out,0x9000)) return __LINE__;
    g[6]=g[13]=0x100000;
    g[11]=0x400000;
    g[5]=g[11]+0x4000;
    if (scDomain(a,9,bar,grant,out,0x8fff) || scDomain(a,9,bar,grant,out,0x9001) ||
        scDomain(a,9,bar,grant,out+8,0x9000) || scDomain(a,9,bar,grant,0,0x9000) ||
        scDomain(a,9,bar,grant,0x7fffffff8000,0x9000) ||
        scDomain(a,9,bar,0x7fffffffff68,out,0x9000) ||
        scDomain(a,9,bar,grant+1,out,0x9000) || scDomain(a,0,bar,grant,out,0x9000) ||
        scDomain(a,8,bar,grant,out,0x9000) || scDomain(a,9,bar,grant,bar,0x9000) ||
        scDomain(a,9,bar,grant,a,0x9000) || scDomain(a,9,bar,a,out,0x9000)) return __LINE__;
    /* Only the held-RTADDR word of the owner record overlaps the root. */
    uint8_t *edge=(uint8_t *)&domainPages+4096-sizeof g+8;
    memcpy(edge,g,sizeof g);
    if (scDomain(a,9,bar,(uintptr_t)edge,out,0x9000) || memcmp(edge,g,sizeof g))
        return __LINE__;
    memcpy(edge,(uint8_t *)&domainExpected+4096-sizeof g+8,sizeof g);
    const uint64_t fw[]={out,grant+152,bar};
    for (unsigned i=0;i<sizeof fw/sizeof *fw;++i) {
        memcpy(sdPayload+0xd018,fw+i,8);
        if (scDomain(a,9,bar,grant,out,0x9000)) return __LINE__;
    }
    memcpy(sdPayload+0xd018,ctl+24,8);
    if (memcmp(ctl,sdPayload+0xd000,sizeof ctl) ||
        memcmp(domainPages,domainExpected,sizeof domainPages)) return __LINE__;
    for (unsigned i=0;i<sizeof domainWindow;++i)
        if (domainWindow[i]!=0x9b) return __LINE__;
    return domainImage(0x400000,0x100000,0x2000000,9);
}
