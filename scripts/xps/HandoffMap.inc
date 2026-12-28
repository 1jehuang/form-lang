extern uint64_t nxMap(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t) __asm__("fk_5_nxMap");
static int testHandoffMap(void) {
    static uint64_t m[4097][6];
    const uint64_t a = 0x301000, p = (uint64_t)(uintptr_t)m;
    const uint64_t top = UINT64_C(1)<<52;
    memset(m,0,sizeof m);
    m[0][0]=7; m[0][1]=a+0x200000; m[0][3]=5;
    m[1][0]=2; m[1][1]=a; m[1][3]=512;
    m[2][0]=7; m[2][1]=a-4096; m[2][3]=1;
    m[3][0]=0xffffffff; m[3][1]=top-4096; m[3][3]=1;
    if (nxMap(p,192,48,1,a)!=24) return __LINE__;
    if (nxMap(0,192,48,1,a) || nxMap(p,192,48,1,0)) return __LINE__;
    if (nxMap(p,192,48,2,a) || nxMap(p,192,48,1,a+1)) return __LINE__;
    if (nxMap(p,191,48,1,a) || nxMap(p,0,48,1,a)) return __LINE__;
    if (nxMap(p,192,0,1,a) || nxMap(p,192,47,1,a)) return __LINE__;
    m[3][3]=2;
    if (nxMap(p,192,48,1,a)) return __LINE__;
    m[3][3]=1; m[3][1]=a+4096;
    if (nxMap(p,192,48,1,a)) return __LINE__;
    m[3][0]=2; m[3][1]=a; m[3][3]=512;
    if (nxMap(p,192,48,1,a)) return __LINE__;
    m[1][3]=511;
    if (nxMap(p,144,48,1,a)) return __LINE__;
    m[1][3]=512;
    const uint64_t masks[]={4096,131072,UINT64_C(1)<<63};
    for (unsigned i=0;i<3;i++) {
        m[1][4]=masks[i];
        if (nxMap(p,144,48,1,a)) return __LINE__;
    }
    m[1][4]=0;
    for (unsigned i=3;i<4097;i++) {
        m[i][0]=7; m[i][1]=0x1000000+4096*i; m[i][3]=1;
    }
    if (nxMap(p,4096*48,48,1,a)!=24+4093*4) return __LINE__;
    if (nxMap(p,4097*48,48,1,a)) return __LINE__;
    return 0;
}
