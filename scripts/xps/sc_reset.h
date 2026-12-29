#ifndef XPS_SC_RESET_H
#define XPS_SC_RESET_H

#include "sc_aperture.h"

extern uint64_t scAck(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)
    __asm__("fk_6_scAck");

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
    const uint64_t bar=(uintptr_t)scBar;
    if (memcmp(a+0xda00,request,sizeof request)) return __LINE__;
    scWant[0x130/4]=3;
    if (scAck(p,epoch,31,bar,now,0)!=1 || scCompareBar()) return __LINE__;
    scSample(0x2800,0);
    scSample(0x2808,4);
    now+=127;
    const uint64_t clear[]={2,epoch,limit,now,0x100002800,0,0x100002808,4};
    if (scAck(p,epoch,31,bar,now,1)!=2 || scCompareBar() ||
        memcmp(a+0xda00,clear,sizeof clear)) return __LINE__;
    /* Distinguish the actual W1Cs from their preceding raw samples.
     * No real W1C behavior is inferred from these final RAM bytes. */
    scBar[0x2800/4]=scBar[0x2808/4]=UINT32_MAX;
    if (scAck(p,epoch,31,bar,now,2)!=3 || scCompareBar()) return __LINE__;
    scSample(0x110,0x10);
    now+=2;
    const uint64_t arm[]={3,epoch,limit,now,0x100002810,0x8000};
    if (scAck(p,epoch,31,bar,now,3)!=4 || scCompareBar() ||
        memcmp(a+0xda00,arm,sizeof arm)) return __LINE__;
    scWant[0x2810/4]=0x8000;
    if (scAck(p,epoch,31,bar,now,4)!=5 || scCompareBar()) return __LINE__;
    ++now;
    const uint64_t done[]={4,epoch,limit,now,0x100002810,0x8000,0x100002808,4,6,0x2810,0x8000,0};
    if (scAck(p,epoch,31,bar,now,5)!=6 || scCompareBar() ||
        memcmp(a+0xda00,done,sizeof done) || memcmp(a+0xd000,halted,sizeof halted))
        return __LINE__;
    return 0;
}

#endif
