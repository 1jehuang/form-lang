/* Internal CSR controls, guest RAM only. The public scPort tests also
 * check every positive batch following actual scDispatch / scProbe. */
extern uint64_t scCsrLoad(uint64_t,uint64_t) __asm__("fk_2_scCsrLoad");
extern uint64_t scCsrRom(uint64_t,uint64_t) __asm__("fk_2_scCsrRom");
extern uint64_t scCsrRing(uint64_t,uint64_t,uint64_t) __asm__("fk_3_scCsrRing");

extern uint64_t scCsrIrq(uint64_t,uint64_t,uint64_t) __asm__("fk_3_scCsrIrq");

static int testWlanCsr(void) {
    static _Alignas(4096) uint32_t bar[4096];
    static uint32_t expected[4096];
    uint64_t s[40]={1,9,0x2000000,0,0,0x2000040,32768};
    const uint64_t p=(uintptr_t)s, b=(uintptr_t)bar;
    const uint32_t gp=0x08300040;
    if (scKick(p,9,1,31,gp,0)!=4) return __LINE__;
    memset(bar,0x69,sizeof bar);
    const uint32_t invalid[]={0,0x02400000,0x5a5a5a5a,0xa5a5a5a5,~0u};
    for (unsigned i=0;i<sizeof invalid/sizeof invalid[0];++i) {
        bar[0]=invalid[i];
        memcpy(expected,bar,sizeof bar);
        if (scCsrLoad(p,b) || memcmp(bar,expected,sizeof bar)) return __LINE__;
    }
    bar[0]=0x00480001;
    memcpy(expected,bar,sizeof bar);
    for (int i=8;i<16;++i) {
        s[i]^=1ULL<<32;
        if (scCsrLoad(p,b) || memcmp(bar,expected,sizeof bar)) return __LINE__;
        s[i]^=1ULL<<32;
    }
    const uint64_t sizes[]={0,32769,UINT64_C(0x100000001)};
    for (int i=0;i<3;++i) {
        s[6]=s[13]=sizes[i];
        if (scCsrLoad(p,b) || memcmp(bar,expected,sizeof bar)) return __LINE__;
    }
    s[6]=s[13]=32768;
    const uint32_t pairs[]={0x2000000,0,0x2080000,0,32768};
    memcpy(expected+0x118/4,pairs,sizeof pairs);
    expected[0]|=2;
    if (scCsrLoad(p,b)!=1 || memcmp(bar,expected,sizeof bar) ||
        scKick(p,9,2,31,gp,0)!=2) return __LINE__;
    for (unsigned bit=0;bit<32;++bit) if (0xbb1000c0u & (1u<<bit)) {
        bar[9]=expected[9]=gp^(1u<<bit);
        if (scCsrRom(p,b) || memcmp(bar,expected,sizeof bar)) return __LINE__;
    }
    bar[9]=gp;
    expected[9]=gp|128;
    expected[11]=0x1010101;
    if (scCsrRom(p,b)!=1 || memcmp(bar,expected,sizeof bar) || scCsrRom(p,b)) return __LINE__;
    s[8]=0x100000460;
    for (unsigned i=0;i<32;++i) {
        /* Even matching unrecognized command indices must not post. */
        s[9]=i;
        if (i==2 || i==3) continue;
        if (scCsrRing(p,b,i) || memcmp(bar,expected,sizeof bar)) return __LINE__;
    }
    /* In the integrated path the raw ALIVE sample already equals the W1C
     * operands. Make both stores independently visible on different RAM. */
    const uint64_t w1c[]={0x100002800,0,0x100002808,1};
    memcpy(s+0x120/8,w1c,sizeof w1c);
    expected[0x2800/4]=0;
    expected[0x2808/4]=1;
    if (scCsrIrq(p,b,3)!=1 || memcmp(bar,expected,sizeof bar)) return __LINE__;
    return 0;
}
