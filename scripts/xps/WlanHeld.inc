/* Exact adjacency in both directions. Neither grant may wrap, overlap,
 * lose its original binding or select the completed/faulted close state. */
extern uint64_t scHeld(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t) __asm__("fk_5_scHeld");

static int testWlanHeld(void) {
    static _Alignas(4096) uint64_t area[0x308000/8];
    const uint64_t p=(uintptr_t)area+0x4000, epoch=UINT64_C(0x100000015);
    uint64_t *s=area+0x11000/8, saved[512];
    const uint64_t bars[]={p-0x4000,p+0x300000};
    for (unsigned i=0;i<2;++i) {
        const uint64_t b=bars[i];
        s[1]=epoch;
        s[0xf00/8]=14;
        s[0xf08/8]=b;
        for (unsigned serial=0;serial<=5;++serial) {
            s[0xe00/8]=serial;
            memcpy(saved,s,sizeof saved);
            if (scHeld(p,epoch,b,0x4000,serial)!=(serial>=1 && serial<=3) ||
                scHeld(p,epoch,b,0x4000,serial+1) || scHeld(p,epoch+1,b,0x4000,serial) ||
                scHeld(p,epoch,bars[!i],0x4000,serial) || memcmp(s,saved,sizeof saved))
                return __LINE__;
        }
    }
    s[0xe00/8]=2;
    const unsigned guards[]={0,1,0xe00/8,0xf00/8,0xf08/8};
    const uint64_t bar=bars[1];
    for (size_t i=0;i<sizeof guards/sizeof *guards;++i) {
        s[guards[i]]^=1;
        if (scHeld(p,epoch,bar,0x4000,2)) return __LINE__;
        s[guards[i]]^=1;
    }
    if (scHeld(p,epoch,bar,0x3fff,2) || scHeld(p,epoch,bar,0x4001,2) ||
        scHeld(0,epoch,bar,0x4000,2) || scHeld(p+1,epoch,bar,0x4000,2) ||
        scHeld(0x7fffffd01000,epoch,bar,0x4000,2)) return __LINE__;
    const uint64_t invalid[]={0,bar+1,p-0x3000,p,p+0x2ff000,0x7fffffffd000,UINT64_MAX-4095};
    for (size_t i=0;i<sizeof invalid/sizeof *invalid;++i) {
        s[0xf08/8]=invalid[i];
        if (scHeld(p,epoch,invalid[i],0x4000,2)) return __LINE__;
    }
    s[0xf08/8]=bar;
    s[1]=0;
    if (scHeld(p,0,bar,0x4000,2)) return __LINE__;
    return 0;
}
