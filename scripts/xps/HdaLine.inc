static int testHdaLine(void) {
    extern uint64_t halVerb(uint64_t,uint64_t,uint64_t) __asm__("fk_3_halVerb");
    extern uint64_t halNext(uint64_t,uint64_t,uint64_t) __asm__("fk_3_halNext");
    static const uint64_t cmd[] = {
        0, 0x0f0000,0x0f0002,0x0f0004,0x1f0005,0x1f0004,
        0x2f0009,0x2f000a,0x2f000b,0x2f0012,0x3f0009,
        0x3f000c,0x3f000e,0x3f0200,0x3f1c00,0x3f0700,
        0x23b080,0x2ba000,0x2b8000,0x220011,0x2a0000,
        0x270600,0x2f0600,0x23b030,0x2ba000,0x2b8000
    };
    static const uint64_t reply[] = {
        0, 0x1af40012,0x00100101,0x10001,1,0x20002,
        0x1d,0x201fc,1,0x80034a4a,0x400101,
        0x10,1,2,0x4010,0x40,
        0,0x80,0x80,0,0x11,
        0,0,0,0x30,0x30
    };
    for (uint64_t t=1; t<=15; ++t) {
        for (uint64_t i=1; i<=25; ++i) {
            uint64_t p=i==22 ? t*16 : reply[i];
            for (uint64_t c=0; c<=14; ++c) {
                uint64_t want=(c<<28)|cmd[i]|(i==21 ? t*16 : 0);
                if (halVerb(i,c,t)!=want) return __LINE__;
            }
            if (halNext(i,t,p)!=i+1) return __LINE__;
            for (unsigned bit=0; bit<64; ++bit)
                if (halNext(i,t,p^((uint64_t)1<<bit))) return __LINE__;
        }
    }
    if (halNext(1,1,0x1af40011) || halNext(9,1,0) || halNext(25,1,0xb0)) return __LINE__;
    if (halVerb(1,15,1) || halVerb(1,0,0) || halVerb(1,0,16)) return __LINE__;
    if (halNext(25,0,48) || halNext(25,16,48)) return __LINE__;
    if (halVerb(0,0,1) || halVerb(26,0,1) || halNext(0,1,0) || halNext(26,1,0)) return __LINE__;
    return 0;
}
