/* Nothing here is executable radio firmware. Distinct patterns identify the
 * IML and each partition, including the non-file-order scratch tables. */
extern uint64_t scPrepare(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)
    __asm__("fk_6_scPrepare");
static const uint64_t scBoard[16] = {
    [0]=0xe4408086, [1]=0x0000800002800001, [2]=0xc81536c004,
    [5]=0x4110808600000000, [8]=0xa3, 0xc81536c000, 16384,
    0x0011310000000480, 0x2000000, 0x2305040201, 0x110, 9
};
static const uint32_t scTestImage[] = {
    [1]=0x0a4c5749, [18]=107,0x1b444747,
    [22]=36,12,107,0x1b444747,0, 27,4,2,
    48,12,0x08630001,0x096300c1,0x01630cfe,
    52,8,0xc0de0001,0xc0de0002, 30,8,1,0x02000001,
    19,8,0x200000,0xab00, 19,8,0x100000,0xab01,
    19,8,0xffffcccc,0, 19,8,0x80200000,0xab02,
    19,8,0xaaaabbbb,0, 19,8,0x1000000,0xab03,
    74,8,0,0
};
static int testWlanBoot(void) {
    uint32_t fw[512];
    uint64_t cfg[16];
    scArena[0x300000]=0xa5;
    memcpy(cfg,scBoard,sizeof cfg);
    memcpy(fw,scTestImage,sizeof scTestImage);
    uint64_t b=(uintptr_t)cfg, a=(uintptr_t)scArena, f=(uintptr_t)fw;
    size_t n=sizeof scTestImage, cap=0x300000;
    const uint64_t ctl[] = {8,9,0x2000000,f,n,0x02000040,8};
    const uint64_t tables[] = {0x20b0000,0x20a0000,0x20b8000};
    if (scPrepare(b,128,f,n,a,cap)!=a+0xd000 ||
        memcmp(scArena+0xd000,ctl,sizeof ctl) ||
        memcmp(scArena+0x80000,fw+37,8) || memcmp(cfg,scBoard,sizeof cfg) ||
        memcmp(fw,scTestImage,n)) return __LINE__;
    for (unsigned i=0;i<3;++i)
        if (memcmp(scArena+0x107c+512*i,tables+i,8)) return __LINE__;
    uint64_t second=0x20a8000;
    if (memcmp(scArena+0x1284,&second,8)) return __LINE__;
    for (unsigned i=0;i<4;++i) {
        uint64_t data=0xab00+i;
        if (memcmp(scArena+0xa0000+i*0x8000,&data,8)) return __LINE__;
    }
    if (scPrepare(b,127,f,n,a,cap) || scPrepare(b,128,f,n,a,cap-1) ||
        scPrepare(b,128,a+cap-8,n,a,cap)) return __LINE__;
    memcpy(scArena+cap-128,cfg,sizeof cfg);
    if (scPrepare(a+cap-128,128,f,n,a,cap) || memcmp(scArena+cap-128,cfg,sizeof cfg))
        return __LINE__;
    cfg[15]=0;
    if (scPrepare(b,128,f,n,a,cap)) return __LINE__;
    cfg[15]=9;
    cfg[11]^=0x10000000000;
    if (scPrepare(b,128,f,n,a,cap)) return __LINE__;
    cfg[11]=scBoard[11];
    /* Inconsistent FW build, unknown command ABI or malformed last TLV. */
    for (unsigned i=32;i<=34;++i) {
        fw[i]^=0x1000000;
        if (scPrepare(b,128,f,n,a,cap) || scArena[0xd000]) return __LINE__;
        fw[i]^=0x1000000;
    }
    /* No firmware lease when the start or close capability is missing. */
    const uint32_t masks[]={1,0x02000000};
    for (unsigned i=0;i<2;++i) {
        fw[42]=scTestImage[42]^masks[i];
        if (scPrepare(b,128,f,n,a,cap) || scArena[0xd000]) return __LINE__;
    }
    fw[42]=scTestImage[42];
    fw[19]=fw[25]=0x12345678;
    if (scPrepare(b,128,f,n,a,cap) || scArena[0xd000]) return __LINE__;
    fw[19]=fw[25]=0x1b444747;
    if (scPrepare(b,128,f,n-1,a,cap) || scArena[0xd000]) return __LINE__;
    /* 38 + 1 + 37 slots fit exactly. A 38th paging slot is individually
     * legal but would overrun the combined three MiB arena. */
    n=51*4;
    for (unsigned i=0;i<36;++i) {
        memcpy((uint8_t *)fw+n,scTestImage+43,16);
        n+=16;
    }
    memcpy((uint8_t *)fw+n,scTestImage+51,sizeof scTestImage-51*4);
    n+=sizeof scTestImage-51*4;
    for (unsigned i=0;i<36;++i) {
        memcpy((uint8_t *)fw+n,scTestImage+63,16);
        n+=16;
    }
    if (scPrepare(b,128,f,n,a,cap)!=a+0xd000 || scArena[cap]!=0xa5) return __LINE__;
    memcpy((uint8_t *)fw+n,scTestImage+63,16);
    if (scPrepare(b,128,f,n+16,a,cap) || scArena[0xd000] || scArena[cap]!=0xa5)
        return __LINE__;
    return 0;
}
