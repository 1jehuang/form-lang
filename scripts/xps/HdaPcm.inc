static int testHdaPcm(void) {
    extern uint64_t hdFormat(uint64_t,uint64_t) __asm__("fk_2_hdFormat");
    extern uint64_t hdBuild(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t) __asm__("fk_5_hdBuild");
    extern uint64_t hdRefill(uint64_t,uint64_t) __asm__("fk_2_hdRefill");
    static _Alignas(128) uint64_t bdl[16];
    uint64_t dst = (uint64_t)(uintptr_t)bdl;
    if (hdFormat(2,16) != 0x11 || hdFormat(1,16) || hdFormat(2,24)) return __LINE__;
    for (unsigned i=0;i<16;i++) bdl[i]=UINT64_MAX;
    if (hdBuild(dst,128,127,256,16384)) return __LINE__;
    if (hdBuild(dst,128,128,256,16383)) return __LINE__;
    if (hdBuild(dst,129,128,512,16384)) return __LINE__;
    if (hdBuild(dst,128,128,257,16384)) return __LINE__;
    if (hdBuild(dst,256,128,128,16384)) return __LINE__;
    if (hdBuild(dst,128,128,128,16384)) return __LINE__;
    if (hdBuild(dst,128,128,0xffffc080ULL,16384)) return __LINE__;
    if (hdBuild(dst,0x100000000ULL,128,128,16384)) return __LINE__;
    if (hdBuild(dst,128,128,UINT64_MAX-127,16384)) return __LINE__;
    for (unsigned i=0;i<16;i++) if (bdl[i]!=UINT64_MAX) return __LINE__;
    if (hdBuild(dst,16512,128,128,16384)!=4) return __LINE__;
    if (hdBuild(dst,128,128,0xffffc000ULL,16384)!=4) return __LINE__;
    for (unsigned i=0;i<4;i++) {
        if (bdl[2*i]!=0xffffc000ULL+4096*i) return __LINE__;
        if (bdl[2*i+1]!=0x100001000ULL) return __LINE__;
        if (hdRefill(i*4096,(i*4096+4096)%16384)!=i+1) return __LINE__;
    }
    for (unsigned i=8;i<16;i++) if (bdl[i]!=UINT64_MAX) return __LINE__;
    if (hdRefill(0,4095) || hdRefill(8192,8192)) return __LINE__;
    if (hdRefill(16380,4)!=4 || hdRefill(4092,4096)!=1) return __LINE__;
    if (hdRefill(0,4097)!=5 || hdRefill(12,8)!=5) return __LINE__;
    if (hdRefill(16384,0)!=5 || hdRefill(0,UINT64_MAX)!=5) return __LINE__;
    return 0;
}
