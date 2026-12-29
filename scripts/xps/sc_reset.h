#ifndef XPS_SC_RESET_H
#define XPS_SC_RESET_H

/* Disposable guest only. No BAR access, interrupt delivery or real clock. */
extern uint64_t scResetOpen(uint64_t,uint64_t,uint64_t,uint64_t)
    __asm__("fk_4_scResetOpen");
extern uint64_t scResetStep(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)
    __asm__("fk_6_scResetStep");

/* Consume the already-opened scClose request on the halted probe arena.
 * Model a fresh SC RESET_DONE, post-W1C SW_READY, then vector-15 rearm. */
static int scResetReplay(uint8_t *a, uint64_t epoch, uint64_t action) {
    const uint64_t halted[]={0,epoch};
    if (!a || !epoch || action!=1 || memcmp(a+0xd000,halted,sizeof halted)) return __LINE__;
    uint64_t p=(uintptr_t)a, now;
    memcpy(&now,a+0xda18,sizeof now);
    if (now>UINT64_MAX-200000) return __LINE__;
    const uint64_t limit=now+200000;
    const uint64_t request[]={1,epoch,limit,now,0x100000130,3,0,0};
    const uint64_t irq[]={15,0,4};
    if (memcmp(a+0xda00,request,sizeof request)) return __LINE__;
    now+=127;
    const uint64_t clear[]={2,epoch,limit,now,0x100002800,0,0x100002808,4};
    if (scResetStep(p,epoch,31,now,1,(uintptr_t)irq)!=2 ||
        memcmp(a+0xda00,clear,sizeof clear)) return __LINE__;
    const uint64_t ipc[]={0x110,0x10,0};
    now+=2;
    const uint64_t arm[]={3,epoch,limit,now,0x100002810,0x8000};
    if (scResetStep(p,epoch,31,now,2,(uintptr_t)ipc)!=3 ||
        memcmp(a+0xda00,arm,sizeof arm)) return __LINE__;
    const uint64_t ack[]={0x2810,0x8000,0};
    ++now;
    const uint64_t done[]={4,epoch,limit,now};
    if (scResetStep(p,epoch,31,now,3,(uintptr_t)ack)!=4 ||
        memcmp(a+0xda00,done,sizeof done) || memcmp(a+0xd000,halted,sizeof halted))
        return __LINE__;
    return 0;
}

#endif
