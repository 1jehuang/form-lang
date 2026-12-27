extern uint64_t pbiReset(uint64_t,uint64_t,uint64_t,uint64_t) __asm__("fk_4_pbiReset");
extern uint64_t pbiPump(uint64_t,uint64_t,uint64_t,uint64_t) __asm__("fk_4_pbiPump");
static int testPadBus(void) {
    static struct {
        uint64_t state, count, sent, issued, got, nw, nr, budget;
        uint8_t prefix[64], snapshot[16];
        uint32_t cmd[16];
        uint8_t data[4096];
    } m;
    uint64_t p = (uint64_t)(uintptr_t)&m;
    m.prefix[0] = 0xcd;
    m.prefix[1] = 0xab;
    if (pbiReset(p,2,30,8)!=1 || pbiPump(p,16,0,0)!=1) return __LINE__;
    if (m.count!=16 || m.cmd[0]!=0xcd || m.cmd[1]!=0xab || m.cmd[2]!=0x500) return __LINE__;
    for (unsigned i=3;i<16;i++) if (m.cmd[i]!=256) return __LINE__;
    if (pbiPump(p,0,16,0)!=1 || m.count) return __LINE__;
    if (pbiPump(p,0,0,0)!=1 || m.count!=2 || m.issued!=16) return __LINE__;
    if (pbiPump(p,0,0,0)!=1 || m.count) return __LINE__;
    for (unsigned i=0;i<16;i++) m.snapshot[i]=i+1;
    if (pbiPump(p,4,0,16)!=1 || m.count!=14 || m.cmd[13]!=0x300) return __LINE__;
    for (unsigned i=0;i<13;i++) if (m.cmd[i]!=256) return __LINE__;
    for (unsigned i=0;i<14;i++) m.snapshot[i]=i+17;
    if (pbiPump(p,0x204,0,14)!=2 || m.got!=30 || m.count) return __LINE__;
    for (unsigned i=0;i<30;i++) if (m.data[i]!=i+1) return __LINE__;
    if (pbiReset(p,0,32,8)!=1 || m.got || m.sent || m.issued) return __LINE__;
    if (pbiPump(p,0,0,0)!=1 || m.count!=16 || m.cmd[0]!=256) return __LINE__;
    if (pbiPump(p,0,8,8)!=1 || m.count!=8 || m.issued-m.got!=16) return __LINE__;
    if (pbiPump(p,0,0,16)!=1 || m.count!=8 || m.cmd[7]!=0x300) return __LINE__;
    if (pbiPump(p,0,0,8)!=1 || m.count || pbiPump(p,512,0,0)!=2) return __LINE__;
    if (pbiReset(p,2,1,2)!=1 || pbiPump(p,0,0,0)!=1 || m.cmd[2]!=0x700) return __LINE__;
    if (pbiPump(p,0x240,0,0)!=3 || m.count || pbiPump(p,0,0,0)!=3) return __LINE__;
    if (pbiReset(p,2,0,1)!=1 || pbiPump(p,0,0,0)!=1 || m.cmd[1]!=0x2ab) return __LINE__;
    if (pbiPump(p,0,0,0)!=4 || m.count) return __LINE__;
    if (pbiReset(p,0,1,2)!=1 || pbiPump(p,0,0,1)!=5) return __LINE__;
    if (pbiReset(p,0,1,2)!=1 || pbiPump(p,0,17,0)!=5) return __LINE__;
    if (pbiReset(p,0,1,2)!=1 || pbiPump(p,512,0,0)!=5) return __LINE__;
    if (pbiReset(p,0,1,2)!=1 || pbiPump(p,2,0,0)!=5) return __LINE__;
    /* RX_FULL is bit 2, TX_OVER bit 3 is fatal even alongside STOP_DET. */
    if (pbiReset(p,0,1,2)!=1 || pbiPump(p,0,0,0)!=1 || pbiPump(p,0x208,0,1)!=5) return __LINE__;
    if (pbiReset(p,65,1,2)!=5 || pbiReset(p,0,4097,2)!=5 || pbiReset(p,0,0,1)!=5) return __LINE__;
    return 0;
}
