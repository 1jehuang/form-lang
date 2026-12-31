/* Guest-only isolated stages. The paired lifecycle is in WlanRuntime.inc. */
extern uint64_t scAntPhy(uint64_t,uint64_t) __asm__("fk_2_scAntPhy");
extern uint64_t scAntPost(uint64_t,uint64_t,uint64_t) __asm__("fk_3_scAntPost");

enum { SC_ANT_WORDS=sizeof scTestImage/4+185 };

/* Six command versions and the existing synthetic PNVM rows. Include
 * non-chain PHY bits and distinct trigger fields to detect clobbering. */
static const uint32_t scAntParams[]={0x80330142,0x12345678,0x9abcdef0};
static const uint32_t *scAntImage(uint32_t *fw) {
    const uint32_t extra[]={22,12,0,scAntParams[1],scAntParams[2],23,4,scAntParams[0],74,704};
    memcpy(fw,scTestImage,35*4);
    fw[31]=24;
    fw[35]=0x0003016a;
    fw[36]=0x05010c02;
    fw[37]=0x00010198;
    memcpy(fw+38,scTestImage+35,sizeof scTestImage-39*4);
    uint32_t *end=fw+sizeof scTestImage/4-1;
    memcpy(end,extra,sizeof extra);
    uint32_t *rows=end+10;
    if (rows+176!=fw+SC_ANT_WORDS || scPnSample(rows)!=704) return 0;
    return rows+22*6;
}

static int testWlanAntenna(void) {
    uint32_t fw[SC_ANT_WORDS];
    const uint64_t a=(uintptr_t)scArena, s=a+0xd000;
    const uint64_t first=0x200010001, second=0x200020002, prior=1, count=3;
    uint8_t *ctl=scArena+0xd000;
    if (!scAntImage(fw) || scPrepare((uintptr_t)scBoard,128,(uintptr_t)fw,sizeof fw,
                                    a,0x300000)!=s) return __LINE__;
    memcpy(ctl+144,&count,8);
    memcpy(ctl+152,&prior,8);
    /* Seven accepted intersections, including asymmetric masks. */
    for (unsigned tx=0;tx<=4;++tx) for (unsigned rx=0;rx<=4;++rx) {
        const uint32_t nvm[]={3,0x1f,tx,rx};
        const uint32_t want[]={0x1016a,28,0x80000142|(tx<<16)|(rx<<20),
                               0x12345678,0x9abcdef0,0,0,0,0};
        const int ok=tx<=3 && rx<=3 && (tx&rx);
        memcpy(ctl+0x400,nvm,sizeof nvm);
        memcpy(ctl+56,&first,8);
        uint8_t before[sizeof want];
        memcpy(before,scArena+0xb040,sizeof before);
        if (scAntPhy(a,s)!=(unsigned)ok || memcmp(scArena+0xb040,ok ? (const void *)want :
            (const void *)before,sizeof want)) return __LINE__;
    }
    /* Repin the synthetic input before each prepare. A legacy-group ID,
     * changed request or response version cannot touch even a dirty TFD. */
    const uint32_t versions[]={0x00010098,0x00020198,0x01010198,0x00010198};
    for (unsigned i=0;i<4;++i) {
        fw[37]=versions[i];
        if (scPrepare((uintptr_t)scBoard,128,(uintptr_t)fw,sizeof fw,a,0x300000)!=s) return __LINE__;
        const uint32_t nvm[]={3,0x1f,2,3}, cmd[]={0x20198,4,2};
        uint32_t tfd[64]={0xc0001,0x0200b080};
        memcpy(ctl+0x400,nvm,sizeof nvm);
        memcpy(ctl+144,&count,8);
        memcpy(ctl+152,&prior,8);
        memcpy(ctl+56,&first,8);
        if (scAntPhy(a,s)!=1) return __LINE__;
        memcpy(ctl+56,&second,8); /* synthetic reclaimed PHY */
        memset(scArena+0x3200,0xa5,sizeof tfd);
        uint8_t before[256], clean[sizeof cmd]={0};
        memcpy(before,scArena+0x3200,sizeof before);
        if (scAntPost(a,s,s+256)!=(i==3)) return __LINE__;
        if (i<3) {
            if (memcmp(scArena+0x3200,before,sizeof before) || memcmp(scArena+0xb080,clean,sizeof clean) ||
                memcmp(ctl+56,&second,8) || ctl[256]) return __LINE__;
        } else if (memcmp(scArena+0x3200,tfd,sizeof tfd) || memcmp(scArena+0xb080,cmd,sizeof cmd) ||
                   scAntPost(a,s,s+256)) return __LINE__;
    }
    return 0;
}
