extern uint64_t nrInit(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t) __asm__("fk_6_nrInit");
extern uint64_t nrStep(uint64_t,uint64_t) __asm__("fk_2_nrStep");

static int testNvmReset(void) {
    uint64_t buf[18], *s = buf+1;
    const uint64_t a = (uint64_t)(uintptr_t)s;
    const uint64_t cap = (UINT64_C(1)<<37) | 63, vs = 0x10400;
    const uint64_t sq = 0x100001000ULL, cq = 0x7ffffffff000ULL;
    memset(buf, 0xa5, sizeof buf);
    for (unsigned old=0; old<2; ++old) {
        if (nrInit(a,cap | ((uint64_t)old<<36),vs,sq,cq,4+2*old)!=2 || s[0]!=12 || s[1]!=0xffffffff) return __LINE__;
        if (nrStep(a,0)!=1 || s[0]!=20) return __LINE__;
        if (nrStep(a,old)!=1 || s[0]!=28) return __LINE__;
        if (old) {
            if (nrStep(a,0)!=1 || s[0]!=28) return __LINE__;
            if (nrStep(a,1)!=2 || s[0]!=20 || s[1]!=0) return __LINE__;
            if (nrStep(a,0)!=1 || s[0]!=28) return __LINE__;
        }
        if (nrStep(a,1)!=1 || s[0]!=28) return __LINE__;
        if (nrStep(a,0)!=2 || s[0]!=12 || s[1]!=0xffffffff) return __LINE__;
        if (nrStep(a,0)!=2 || s[0]!=36 || s[1]!=0x3f003f) return __LINE__;
        if (nrStep(a,0)!=3 || s[0]!=40 || s[1]!=sq) return __LINE__;
        if (nrStep(a,0)!=3 || s[0]!=48 || s[1]!=cq) return __LINE__;
        if (nrStep(a,0)!=2 || s[0]!=20 || s[1]!=0x460001) return __LINE__;
        if (nrStep(a,0)!=1 || s[0]!=28) return __LINE__;
        if (nrStep(a,0)!=1 || s[0]!=28) return __LINE__;
        if (nrStep(a,1)!=4 || nrStep(a,UINT64_MAX)!=4) return __LINE__;
    }
    if (nrInit(a,cap,vs,sq,cq,1)!=2 || nrStep(a,0)!=1 || nrStep(a,1)!=1 || nrStep(a,0) || nrStep(a,1)) return __LINE__;
    if (nrInit(a,cap,vs,sq,cq,8)!=2 || nrStep(a,0)!=1 || nrStep(a,0)!=1 || nrStep(a,2) || nrStep(a,0)) return __LINE__;
    if (nrInit(a,cap,vs,sq,cq,8)!=2 || nrStep(a,UINT64_MAX) || nrStep(a,0)) return __LINE__;
    if (nrInit(a,cap-1,vs,sq,cq,8) || nrInit(a,63,vs,sq,cq,8)) return __LINE__;
    if (nrInit(a,cap|(1ULL<<48),vs,sq,cq,8) || nrInit(a,cap|(1ULL<<32),vs,sq,cq,8)) return __LINE__;
    if (nrInit(a,cap,0x10300,sq,cq,8) || nrInit(a,cap,vs,sq,cq,0)) return __LINE__;
    if (nrInit(a,cap,vs,0,cq,8) || nrInit(a,cap,vs,sq,sq,8)) return __LINE__;
    if (nrInit(a,cap,vs,sq+1,cq,8) || nrInit(a,cap,vs,sq,cq+1,8)) return __LINE__;
    if (nrInit(a,cap,vs,sq,1ULL<<47,8) || nrStep(a,1)) return __LINE__;
    if (buf[0]!=0xa5a5a5a5a5a5a5a5ULL || buf[17]!=buf[0]) return __LINE__;
    return 0;
}
