#ifndef XPS_SC_DRAIN_H
#define XPS_SC_DRAIN_H

#include "sc_aperture.h"

/* Disposable guest only. Already opened by scDrainOpen in the same
 * halted epoch. No real IRQ synchronization, timing, I/O or DMA access. */
extern uint64_t scDrainOpen(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)
    __asm__("fk_6_scDrainOpen");
extern uint64_t scDrainStep(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)
    __asm__("fk_6_scDrainStep");

static int scDrainReplay(uint8_t *a, uint64_t epoch, uint64_t action) {
    static const struct {
        unsigned action, stage, left, rights, addr, value;
    } trace[]={
        {2,1,0,7,0x2804,0x002b0001}, {2,2,0,7,0x280c,0x6c0001ef},
        {5,3,0,15,0,15}, {5,4,0,31,0,31}, {5,5,0,63,0,63}, {5,6,0,127,0,127},
        {1,7,0,127,0x24,0x0c300440}, {6,8,0,127,0xa07880,0},
        {1,9,100,127,0x24,0x0c300040}, {7,9,100,127,0xa07824,0x60000000},
        {3,9,99,127,0xa07824,10},
        {1,9,99,127,0x24,0x0c300440}, {7,9,99,127,0xa07824,0x80000000}
    };
    const uint64_t owner[]={0,epoch}, done[]={0xa07824,0,4,9,0,epoch};
    if (!a || !epoch || memcmp(a+0xd000,owner,sizeof owner)) return __LINE__;
    for (size_t i=0;i<sizeof trace/sizeof trace[0];++i) {
        uint64_t operand=(action==1 || action==7) ? 0 : trace[i].value;
        uint64_t expected[]={trace[i].addr,operand,trace[i].action,trace[i].stage,
                             trace[i].left,epoch};
        if (action!=trace[i].action || memcmp(a+0xdc00,expected,sizeof expected))
            return __LINE__;
        uint32_t value=trace[i].value;
        if (action==6 || action==7) {
            /* Feed the checked PRPH read, not the injected sample, to
             * the drain controller. Only guest RAM backs these ports. */
            if (action==7) scSample(0x450,value);
            uint64_t result=scPrph((uintptr_t)scBar,0x4000,31,action,trace[i].addr,operand);
            if (action==6) {
                if (result!=1) return __LINE__;
                scWant[0x444/4]=0x03d07880;
                scWant[0x44c/4]=0;
            } else {
                if (result!=(UINT64_C(0x100000000)|value)) return __LINE__;
                scWant[0x448/4]=0x03d07824;
                value=(uint32_t)result;
            }
            if (scCompareBar()) return __LINE__;
        }
        action=scDrainStep((uintptr_t)a,epoch,trace[i].rights,action,trace[i].addr,value);
    }
    if (action!=4 || memcmp(a+0xdc00,done,sizeof done) ||
        memcmp(a+0xd000,owner,sizeof owner)) return __LINE__;
    return 0;
}

#endif
