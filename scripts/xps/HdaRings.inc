static int testHdaRings(void) {
    extern uint64_t huSet(uint64_t,uint64_t,uint64_t,uint64_t) __asm__("fk_4_huSet");
    extern uint64_t huQueue(uint64_t,uint64_t,uint64_t) __asm__("fk_3_huQueue");
    extern uint64_t huNext(uint64_t,uint64_t,uint64_t) __asm__("fk_3_huNext");
    _Alignas(128) static uint32_t c[256];
    _Alignas(128) static uint64_t r[256];
    uint64_t state[8] = {0};
    const uint64_t s = (uintptr_t)state, ca = (uintptr_t)c, ra = (uintptr_t)r;
    const uint64_t v = 0x203f0009;
    if (huSet(s,4,ca,ra) || huSet(s,2,ca+4,ra) || huSet(s,2,ca,0)) return __LINE__;
    if (huSet(s,2,ca,ra)!=1 || state[0]!=2 || state[1]!=ca || state[2]!=ra) return __LINE__;
    if (huQueue(s,2,v) || huQueue(s,0,0) || huQueue(s,0,0xf0000001)) return __LINE__;
    if (huQueue(s,1,v)!=3 || huNext(s,2,0)!=5 || huNext(s,0,0)) return __LINE__;
    c[0]=0xdeadbeef;
    if (huQueue(s,0,v)!=1 || c[1]!=v || c[0]!=0xdeadbeef || state[3]!=1) return __LINE__;
    if (huQueue(s,1,v+1)!=2 || state[5]!=v || c[0]!=0xdeadbeef) return __LINE__;
    r[1]=0x1340000000ULL;
    if (huNext(s,1,0)!=2 || state[6]!=r[1] || state[5]!=v || state[4]!=1) return __LINE__;
    r[0]=0x3ffffffffULL;
    if (huNext(s,0,0)!=3 || state[6]!=r[0] || state[5]!=v || state[4]) return __LINE__;
    r[1]=0x2ffffffffULL;
    if (huNext(s,1,0)!=1 || state[6]!=r[1] || state[5]) return __LINE__;
    if (huQueue(s,1,v+1)!=1 || c[0]!=v+1 || state[3]) return __LINE__;
    if (huNext(s,0,1)!=4 || state[4]!=1 || state[6]!=r[1] || state[7]!=1) return __LINE__;
    if (huNext(s,0,0)!=4 || huQueue(s,0,v)!=4) return __LINE__;
    for (uint64_t d=16; d<=256; d*=16) {
        if (huSet(s,d,ca,ra)!=1 || state[7] || state[5] || state[6]) return __LINE__;
        for (uint64_t i=0; i<d; ++i) {
            uint64_t n=(i+1)%d;
            if (huQueue(s,i,0x003f0000+i)!=1 || state[3]!=n || c[n]!=0x003f0000+i) return __LINE__;
            r[n]=i;
            if (huNext(s,n,0)!=1 || state[6]!=i || state[4]!=n || state[5]) return __LINE__;
        }
        if (huNext(s,1,0)!=3) return __LINE__;
    }
    return 0;
}
