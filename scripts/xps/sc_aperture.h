#ifndef XPS_SC_APERTURE_H
#define XPS_SC_APERTURE_H

/* Only ever included by the two freestanding, disposable guest probes.
 * No passthrough. Compare CPU stores to private RAM, not hardware effects
 * such as interrupt delivery, W1C semantics or DMA transfer completion. */
extern uint64_t scClock(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)
    __asm__("fk_6_scClock");
extern uint64_t scPort(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)
    __asm__("fk_6_scPort");
extern uint64_t scService(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)
    __asm__("fk_6_scService");

/* Include a full page of write canaries on each side. */
static _Alignas(4096) uint32_t scWindow[0x6000/4];
static uint32_t scOracle[0x6000/4];
static uint32_t *const scBar=scWindow+4096/4, *const scWant=scOracle+4096/4;

static int scCompareBar(void) {
    return memcmp(scWindow,scOracle,sizeof scWindow);
}

static void scSample(unsigned offset, uint32_t value) {
    scBar[offset/4]=scWant[offset/4]=value;
}

/* Independent oracle per dispatch/probe batch. Require both the staged
 * records (checked by the caller) and these final aperture bytes. */
static int scBatch(uint8_t *a, uint64_t epoch, unsigned step, uint64_t dma, uint64_t counts) {
    const uint64_t p=(uintptr_t)a, bar=(uintptr_t)scBar, next=step+1;
    const uint64_t grant=step<9 ? 0x21f1f : 0x31f1f;
    const unsigned vectors[]={16,16,16,15,16,16,0,0,0,16,0,0,16,0};
    if (step>=sizeof vectors/sizeof *vectors) return __LINE__;
    const uint64_t vector=vectors[step], irq[]={vector,0,step==3};
    if (vector!=16) {
        /* Simulated notification. Only the vector is passed. The driver
         * must get both cause words from its own dword reads. */
        scSample(0x2800,0);
        scSample(0x2808,step==3);
    }
    /* Test ROM_START both retained and cleared after the launch. */
    if (step==3 && (epoch&1)) scSample(0x24,0x08300040);
    uint8_t before[4096];
    memcpy(before,a+0xd000,sizeof before);
    if (scService(p,epoch+1,step,grant,bar,vector) || scService(p,epoch,step+1,grant,bar,vector) ||
        scPort(p,epoch+1,step,31,bar,0x4000) || scPort(p,epoch,step+1,31,bar,0x4000) ||
        memcmp(a+0xd000,before,sizeof before) || scCompareBar()) return __LINE__;
    switch (step) {
    case 0: {
        const uint8_t fh[]={16,17,19,21}, hw[]={0,1,2,3,6,7,8,26,27,29,30,5};
        uint8_t *vec=(uint8_t *)scWant+0x2890;
        scWant[0x444/4]=0x03d05c00;
        scWant[0x44c/4]=1u<<25;
        vec[-16]=0;
        for (unsigned i=0;i<sizeof fh;++i) vec[fh[i]-16]=0x8f;
        for (unsigned i=0;i<sizeof hw;++i) vec[hw[i]+16]=0x8f;
        scWant[0x280c/4]=~1u;
        scWant[0x2804/4]=~0x2b0001u;
        break;
    }
    case 1: {
        uint64_t length;
        memcpy(&length,a+0xe020,8); /* independent parsed IML length */
        scWant[0x118/4]=dma;
        scWant[0x11c/4]=0;
        scWant[0x120/4]=dma+0x80000;
        scWant[0x124/4]=0;
        scWant[0x128/4]=length;
        scWant[0]|=2;
        break;
    }
    case 2:
        scWant[0x2c/4]=0x01010101;
        scWant[0x24/4]|=128;
        break;
    case 3:
        scWant[0x2800/4]=0;
        scWant[0x2808/4]=1;
        break;
    case 4: scWant[0x460/4]=0x2000040; break;
    case 5: scWant[0x2810/4]=1u<<15; break;
    case 6:
        /* Otherwise skipping the repeated boot FH mask would pass. */
        scSample(0x2804,0);
        scWant[0x2804/4]=~0x2b0001u;
        scWant[0x280c/4]=~0x6c0001efu;
        scWant[0x2810/4]=1;
        scWant[0x444/4]=0x03d05c04;
        scWant[0x44c/4]=1u<<20;
        break;
    case 7: case 8: case 10: case 11: case 13:
        scSample(0x2810,0); /* make every repeated rearm observable */
        scWant[0x2810/4]=1;
        if (step==7) scWant[0x460/4]=1;
        break;
    case 9: scWant[0x460/4]=2; break;
    case 12: scWant[0x460/4]=3; break;
    default: return __LINE__;
    }
    const uint32_t iface=scBar[0], gp=scBar[0x24/4];
    if (scService(p,epoch,step,grant,bar,vector)!=counts || scCompareBar() ||
        (vector!=16 && memcmp(a+0xdd00,irq,sizeof irq)) ||
        (vector==16 && memcmp(a+0xdd00,before+0xd00,sizeof irq)) ||
        memcmp(a+0xdf00,&next,8) || memcmp(a+0xdf08,&bar,8)) return __LINE__;
    /* Invert every output byte, including IVARs and both HBUS ports.
     * Restore the two possible RMW inputs to their pre-issue values so
     * a replay cannot hide behind an idempotent store or a failed RMW. */
    memcpy(before,a+0xd000,sizeof before);
    static uint32_t issued[0x4000/4];
    memcpy(issued,scBar,sizeof issued);
    for (size_t i=0;i<sizeof issued/sizeof *issued;++i) scBar[i]=scWant[i]=~issued[i];
    scSample(0,iface);
    scSample(0x24,gp);
    if (scService(p,epoch,step,grant,bar,vector) ||
        scPort(p,epoch,step,31,bar,0x4000) || scCompareBar() ||
        memcmp(a+0xd000,before,sizeof before)) return __LINE__;
    memcpy(scBar,issued,sizeof issued);
    memcpy(scWant,issued,sizeof issued);
    return 0;
}

#endif
