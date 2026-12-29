#ifndef XPS_SC_STOP_H
#define XPS_SC_STOP_H

/* Disposable guest only. Synthetic D0 ownership, shutdown ACK, IRQ/queue
 * attestations and CSR completions. No actual I/O, timer or DMA teardown. */
extern uint64_t scStopOpen(uint64_t,uint64_t,uint64_t) __asm__("fk_3_scStopOpen");
extern uint64_t scStopStep(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)
    __asm__("fk_6_scStopStep");

/* After scHalt on the same arena. One miss, then DISABLE_STATUS. The
 * fresh sample before SW_RESET deliberately differs from the poll. */
static int scStopReplay(uint8_t *a, uint64_t epoch) {
    static const struct {
        unsigned action, stage, left, value;
    } trace[]={
        {1,1,0,0x0c300440}, {2,1,0,0x2c300440},
        {1,2,10,0x2c300440}, {3,2,9,10}, {1,2,9,0x3c300440},
        {3,3,0,10000}, {1,4,0,0x3c100040}, {2,4,0,0xbc100040},
        {3,5,0,10000}, {1,6,0,0x0c000440}, {2,6,0,0x0c000400}
    };
    const uint64_t owner[]={0,epoch}, empty[6]={0}, done[]={0x24,0,4,6,0,epoch};
    if (!a || !epoch || memcmp(a+0xd000,owner,sizeof owner) ||
        memcmp(a+0xd800,empty,sizeof empty)) return __LINE__;
    uint64_t p=(uintptr_t)a, action=scStopOpen(p,epoch,127);
    for (size_t i=0;i<sizeof trace/sizeof trace[0];++i) {
        uint64_t expected[]={0x24,trace[i].action==1 ? 0 : trace[i].value,
                             trace[i].action,trace[i].stage,trace[i].left,epoch};
        if (action!=trace[i].action || memcmp(a+0xd800,expected,sizeof expected))
            return __LINE__;
        action=scStopStep(p,epoch,127,action,0x24,trace[i].value);
    }
    if (action!=4 || memcmp(a+0xd800,done,sizeof done) ||
        memcmp(a+0xd000,owner,sizeof owner)) return __LINE__;
    return 0;
}

#endif
