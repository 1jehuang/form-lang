static int testHdaRoute(void) {
    extern uint64_t hcrCad(uint64_t) __asm__("fk_1_hcrCad");
    extern uint64_t hcrPayload(uint64_t) __asm__("fk_1_hcrPayload");
    extern uint64_t hcrTag(uint64_t) __asm__("fk_1_hcrTag");
    extern uint64_t hcrClass(uint64_t, uint64_t, uint64_t) __asm__("fk_3_hcrClass");
    extern uint64_t hcrVerb(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t) __asm__("fk_6_hcrVerb");
    extern uint64_t hcrNext(uint64_t, uint64_t, uint64_t, uint64_t) __asm__("fk_4_hcrNext");
    const uint64_t event = (UINT64_C(0x12) << 32) | 0xac345678u;
    if (hcrCad(event) != 2 || hcrTag(event) != 43 || hcrPayload(event) != 0xac345678u) return __LINE__;
    if (hcrClass(2,event,1) != 2 || hcrClass(2,event,0) != 0 ||
        hcrClass(2,0,1) != 3 || hcrClass(2,UINT64_C(2)<<32,1) != 1) return __LINE__;
    static const uint64_t verbs[] = {
        0,0x201f0005,0x20170500,0x201f0500,0x202f0009,0x20270500,0x202f0500,
        0x214f0009,0x21470500,0x214f0500,0x214f000c,0x214f000e,0x214f0200,
        0x202f0009,0x201f000a,0x201f000b,0x202f000a,0x202f000b,0x20220011,
        0x202a0000,0x202706f0,0x202f0600,0x21470740,0x214f0700
    };
    static const uint64_t replies[] = {
        0,1,0,0,0x411,0,0,0x400501,0,0,16,1,2,0x411,0x20040,1,
        0x20040,1,0,17,0,0xf0,0,64
    };
    for (uint64_t i=1;i<24;i++) {
        if (hcrVerb(i,2,1,2,20,15) != verbs[i]) return __LINE__;
        if (hcrNext(i,2,15,replies[i]) != (i==13?16:i==15?18:i+1)) return __LINE__;
    }
    if (hcrNext(4,2,1,1)!=7 || hcrNext(7,2,1,0x400101)!=10 ||
        hcrNext(13,2,1,1)!=14 || hcrVerb(20,2,1,2,20,1)!=0x20270610) return __LINE__;
    if (hcrVerb(1,15,1,2,20,1) || hcrVerb(1,2,1,2,20,16) || hcrVerb(1,2,1,2,20,0) ||
        hcrVerb(24,2,1,2,20,1) || hcrVerb(1,2,1,2,2,1)) return __LINE__;
    if (hcrNext(3,2,1,0x30) || hcrNext(4,2,1,0x200001) || hcrNext(7,2,1,0x400105) ||
        hcrNext(10,2,1,0x10010) || hcrNext(11,2,1,2) || hcrNext(12,2,1,3) ||
        hcrNext(14,2,1,64) || hcrNext(16,2,1,0x20000) || hcrNext(17,2,1,2) ||
        hcrNext(19,2,1,16) || hcrNext(21,2,1,32) || hcrNext(23,2,1,0)) return __LINE__;
    return 0;
}
