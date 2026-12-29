#ifndef XPS_SC_STOP_H
#define XPS_SC_STOP_H

#include "sc_aperture.h"

/* Disposable guest only. Synthetic D0 ownership, shutdown ACK, IRQ/queue
 * attestations and CSR completions. No actual I/O, timer or DMA teardown. */
extern uint64_t scStopOpen(uint64_t,uint64_t,uint64_t) __asm__("fk_3_scStopOpen");
extern uint64_t scStopStep(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)
    __asm__("fk_6_scStopStep");
extern uint64_t scOff(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)
    __asm__("fk_6_scOff");

/* After scHalt on the same arena. One miss, then DISABLE_STATUS. The
 * fresh sample before SW_RESET deliberately differs from the poll. */
static int scStopReplay(uint8_t *a, uint64_t epoch, uint64_t action) {
    static const struct {
        unsigned action, stage, left, value;
    } trace[]={
        {1,1,0,0x0c300440}, {2,1,0,0x2c300440},
        {1,2,10,0x2c300440}, {3,2,9,10}, {1,2,9,0x3c300440},
        {3,3,0,10000}, {1,4,0,0x3c100040}, {2,4,0,0xbc100040},
        {3,5,0,10000}, {1,6,0,0x0c000440}, {2,6,0,0x0c000400}
    };
    const uint64_t owner[]={0,epoch}, done[]={0x24,0,4,6,0,epoch};
    if (!a || !epoch || memcmp(a+0xd000,owner,sizeof owner)) return __LINE__;
    uint64_t p=(uintptr_t)a;
    for (size_t i=0;i<sizeof trace/sizeof trace[0];++i) {
        uint64_t expected[]={0x24,trace[i].action==1 ? 0 : trace[i].value,
                             trace[i].action,trace[i].stage,trace[i].left,epoch};
        if (action!=trace[i].action || memcmp(a+0xd800,expected,sizeof expected))
            return __LINE__;
        if (action==3) {
            action=scStopStep(p,epoch,127,3,0x24,trace[i].value);
        } else {
            if (action==1) scSample(0x24,trace[i].value);
            else scWant[0x24/4]=trace[i].value;
            action=scOff(p,epoch,127,(uintptr_t)scBar,0x4000,action);
        }
        if (scCompareBar()) return __LINE__;
    }
    if (action!=4 || memcmp(a+0xd800,done,sizeof done) ||
        memcmp(a+0xd000,owner,sizeof owner)) return __LINE__;
    return 0;
}

#endif
